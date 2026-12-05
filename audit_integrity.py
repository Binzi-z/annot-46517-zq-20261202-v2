# -*- coding: utf-8 -*-
"""
模拟隔离器双审计采样带 —— 防御性完整性核验（仅 Windows Python 标准库）。

形式化模型（离散时间，整数刻度 t ∈ Z）
=====================================

1. 两条采样带 A、B，周期分别为正整数 p、q：
     A 在 t 处采样当且仅当 t ≡ 0 (mod p)；
     B 在 t 处采样当且仅当 t ≡ d (mod q)。
   各采样器初始相位未知，但在同一轮共享校准，因此绝对零点对齐后只剩一个
   未知量——相对相位 d。d 的全部结构性可能只有 g = gcd(p, q) 个剩余类
   （d mod g），枚举视界为 [0, g)，与周期大小无关。

2. 同一时刻至多一个记录器漏测：若两带在同一刻度都计划采样（“碰撞”），
   该刻度必然至少有一个记录器成功，外部审计一定看得到。因此
     区间 [u, v] 可被整体漏报  ⇔  其中不含任何碰撞刻度。
   漏报只可能发生在碰撞之间的盲段里；这是全部计算的核心判据，核验器
   逐 tick 直接重放该谓词，不相信任何结论字段。

3. 轮换：在刻度 r（轮换窗 0 ≤ r < R 内枚举）重置一条采样带（取 B），
   重置后相对相位变为 d1 ∈ [0, g)。重置前后各是一个周期性格，用区间
   组合拼接，不展开长事件带。

4. 三类边界事件（三条互相独立的枚举路径）：
     C1 同刻漏测：含至少一个“计划采样但被漏掉”的刻度的可漏报区间；
     C2 轮换重置：含重置点 r 的可漏报区间；
     C3 跨周期  ：跨过某条带周期边界 b（b-1 与 b 分属相邻周期）的区间。

5. 大周期数论事实（避免展开 lcm 长度的事件带）：
     碰撞刻度集合 = 线性同余组 t ≡ 0 (mod p), t ≡ d (mod q) 的解集；
     有解当且仅当 g | d；有解时碰撞构成步长 L = lcm(p, q) 的一维格。
     有碰撞 ⇒ 任意连续 L 个刻度内必有碰撞，最长盲段恰为 L-1（机器可核）；
     无碰撞（g ∤ d）⇒ 全程无碰撞，可漏报区间无界（审计红旗 UNBOUNDED）。

输出证书为 JSON，结论字段全部附带见证与最小性证明，并由独立 verify
命令从原始参数重算、逐谓词复核，再校验 sha256。
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import time
from dataclasses import dataclass, field, asdict
from typing import Callable, Optional

# ---------------------------------------------------------------------------
# 结果哨兵
# ---------------------------------------------------------------------------
UNBOUNDED = "UNBOUNDED"   # 可漏报区间无界（持续越界可能永远不被外部看见）
NONE = "NONE"             # 该类事件不存在任何可漏报区间（每个候选点都是碰撞）


# ---------------------------------------------------------------------------
# 工作量计数器：让“重查规模”成为可复核的实测数字，而不是感觉
# ---------------------------------------------------------------------------
class WorkCounter:
    """按步骤累计原语次数（tick 检查、同余求解、gcd 等）。"""

    def __init__(self) -> None:
        self.steps: dict[str, int] = {}

    def add(self, name: str, n: int = 1) -> None:
        self.steps[name] = self.steps.get(name, 0) + n

    def total(self) -> int:
        return sum(self.steps.values())

    def as_dict(self) -> dict[str, int]:
        d = dict(self.steps)
        d["_total"] = self.total()
        return d


# ---------------------------------------------------------------------------
# 数论原语（标准库之外不使用任何第三方包）
# ---------------------------------------------------------------------------
def egcd(a: int, b: int) -> tuple[int, int, int]:
    """扩展欧几里得：返回 (g, x, y) 使 ax + by = g = gcd(a, b)。"""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def lcm(a: int, b: int) -> int:
    return a // gcd(a, b) * b


def lc_solve(a: int, c: int, m: int) -> Optional[tuple[int, int]]:
    """
    解线性同余 a x ≡ c (mod m)。
    有解返回 (x0, mod)，全体解 x ≡ x0 (mod mod)；无解返回 None。
    """
    g = gcd(a, m)
    if c % g != 0:
        return None
    a1, c1, m1 = a // g, c // g, m // g
    if m1 == 1:
        return 0, 1
    inv = egcd(a1 % m1, m1)[1] % m1
    return (c1 * inv) % m1, m1


def crt2(r1: int, m1: int, r2: int, m2: int) -> Optional[tuple[int, int]]:
    """两个同余式 x ≡ r1 (mod m1), x ≡ r2 (mod m2) 的 CRT 合并。"""
    g = gcd(m1, m2)
    if (r2 - r1) % g != 0:
        return None
    M = m1 // g * m2
    if g == m2:  # 第二个模数整除第一个，且已相容
        return r1 % M, M
    _, x, _ = egcd(m1 // g, m2 // g)
    t = ((r2 - r1) // g * x) % (m2 // g)
    return (r1 + m1 * t) % M, M


# ---------------------------------------------------------------------------
# 场景：两条采样带 + 轮换窗
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class Scenario:
    p: int
    q: int
    d: int          # 共享校准后的相对相位，0 <= d < q
    R: int          # 轮换窗大小，重置点 r ∈ [0, R)

    def __post_init__(self) -> None:
        if self.p < 1 or self.q < 1 or self.R < 1:
            raise ValueError("p、q、R 必须为正整数")
        if not (0 <= self.d < self.q):
            raise ValueError("相对相位 d 必须满足 0 <= d < q")

    @property
    def g(self) -> int:
        return gcd(self.p, self.q)

    @property
    def L(self) -> int:
        return lcm(self.p, self.q)

    def is_a_tick(self, t: int) -> bool:
        return t % self.p == 0

    def is_b_tick(self, t: int, d: Optional[int] = None) -> bool:
        if d is None:
            d = self.d
        return t % self.q == d % self.q

    def is_scheduled(self, t: int, d: Optional[int] = None) -> bool:
        return self.is_a_tick(t) or self.is_b_tick(t, d)

    def is_collision(self, t: int, d: Optional[int] = None) -> bool:
        """碰撞 = 两带同刻都计划采样（该刻度不可能被整体漏报）。"""
        return self.is_a_tick(t) and self.is_b_tick(t, d)

    def has_collision(self) -> bool:
        """数论判据：碰撞存在 ⇔ gcd(p,q) | d。"""
        return self.d % self.g == 0

    def first_collision(self) -> Optional[int]:
        """最小非负碰撞刻度（CRT），无碰撞返回 None。"""
        sol = crt2(0, self.p, self.d, self.q)
        return None if sol is None else sol[0]


# ---------------------------------------------------------------------------
# 事件结果与证书结构
# ---------------------------------------------------------------------------
@dataclass
class EventResult:
    event_id: str
    title: str
    lmin: object                     # int（最短可漏报区间长度）| NONE
    lmin_witness: Optional[list]     # [u, v] 或 None
    lmax: object                     # int | UNBOUNDED
    lmax_witness: Optional[list]
    proof: dict = field(default_factory=dict)
    enumeration: Optional[dict] = None
    work: dict = field(default_factory=dict)


# ---------------------------------------------------------------------------
# 通用枚举工具：在有限视界上按碰撞谓词切盲段
# ---------------------------------------------------------------------------
def blind_runs(pred: Callable[[int], bool], lo: int, hi: int,
               work: WorkCounter, step_name: str = "tick_check") -> list[tuple[int, int]]:
    """
    扫描整数区间 [lo, hi)，返回全部盲段（连续无碰撞刻度）的 (u, v) 闭区间。
    pred(t) 为 True 表示 t 是碰撞刻度。
    """
    runs: list[tuple[int, int]] = []
    start: Optional[int] = None
    for t in range(lo, hi):
        work.add(step_name)
        if pred(t):
            if start is not None:
                runs.append((start, t - 1))
                start = None
        elif start is None:
            start = t
    if start is not None:
        runs.append((start, hi - 1))
    return runs


def run_length(run: tuple[int, int]) -> int:
    return run[1] - run[0] + 1


# ===========================================================================
# C1 同刻漏测
# ===========================================================================
def c1_analytic(s: Scenario, work: WorkCounter) -> EventResult:
    """
    数论路径。结论：
      * 无碰撞（g ∤ d）：lmin=1（任一计划采样刻度都可单独漏掉），lmax 无界；
      * 有碰撞且 L=p=q（两带完全重合）：每个计划刻度都是碰撞，lmin=NONE；
      * 有碰撞且至少一条带有非碰撞计划刻度：lmin=1，lmax=L-1。
    """
    g, L = s.g, s.L
    work.add("gcd_lcm", 2)
    proof: dict = {"collision_criterion": "gcd(p,q) divides d",
                   "g": g, "L": L}

    if not s.has_collision():
        work.add("divisibility_check")
        # 刻度 0 恒为 A 计划点；无碰撞时 B 不在 0（否则 d=0 必有碰撞）。
        proof["reason"] = "g 不整除 d，CRT 无解，全程无碰撞"
        return EventResult(
            "C1", "同刻漏测", 1, [0, 0], UNBOUNDED, None,
            proof=proof, work=work.as_dict())

    work.add("crt")
    c0 = s.first_collision()
    proof["first_collision"] = c0
    proof["lattice_step"] = L

    if L == s.p and L == s.q:
        proof["reason"] = "L=p=q 且 d=0：两带在每个计划刻度完全重合，不存在盲段"
        return EventResult(
            "C1", "同刻漏测", NONE, None, NONE, None,
            proof=proof, work=work.as_dict())

    # 找一个非碰撞的计划采样刻度（同余类推导，不展开事件带）
    n = s.q // g  # A 指标 k 上碰撞解的模
    if n > 1:
        # kp ≡ d (mod q)，约化后 (p/g)k ≡ d/g (mod q/g)
        sol = lc_solve(s.p // g, s.d // g, n)
        work.add("lc_solve")
        k1 = sol[0]
        k = 1 if k1 != 1 else 2          # n>1 保证 k 与碰撞剩余类不同
        t = k * s.p
        side = "A"
    else:
        # L=p：A 的每个刻度都碰撞，改从 B 侧找非碰撞计划点
        # d+jq ≡ 0 (mod p) ⇒ (q/g)j ≡ -d/g (mod p/g)，m=p/g>1
        m = s.p // g
        sol = lc_solve(s.q // g, (-s.d // g) % m, m)
        work.add("lc_solve")
        j0 = sol[0]
        j = 1 if j0 != 1 else 2
        t = s.d + j * s.q
        side = "B"

    assert not s.is_collision(t) and s.is_scheduled(t)
    proof["noncollision_tick"] = {"tick": t, "band": side,
                                  "note": "线性同余剩余类外的计划采样点"}
    proof["lmin_minimality"] = "长度 1 是非空整数区间的最小可能长度"
    proof["lmax_derivation"] = ("碰撞格步长 L，相邻碰撞间恰有 L-1 个连续无碰撞刻度；"
                                "任意连续 L 个刻度必含碰撞，故不存在更长盲段")
    return EventResult(
        "C1", "同刻漏测", 1, [t, t], L - 1,
        [c0 + 1, c0 + L - 1], proof=proof, work=work.as_dict())


def c1_enumerate(s: Scenario, work: WorkCounter,
                 horizon: Optional[int] = None) -> EventResult:
    """独立枚举路径：在有限视界上逐 tick 重放碰撞谓词。"""
    H = horizon if horizon is not None else 2 * s.L + 2
    lo, hi = -H // 2, H // 2
    runs = blind_runs(s.is_collision, lo, hi, work)
    scheduled_runs = [r for r in runs
                      if any(s.is_scheduled(t) for t in range(r[0], r[1] + 1))]
    work.add("scheduled_check", sum(run_length(r) for r in scheduled_runs))

    if not s.has_collision():
        lmin = 1 if scheduled_runs else NONE
        wit = [scheduled_runs[0][0], scheduled_runs[0][0]] if scheduled_runs else None
        enum = {"horizon": [lo, hi], "lmin": lmin,
                "longest_run_in_horizon": max(map(run_length, runs)),
                "note": "视界内零碰撞，与 UNBOUNDED 分析结论相容"}
        return EventResult("C1", "同刻漏测", lmin, wit, UNBOUNDED, None,
                           proof={"enum_only": True}, enumeration=enum,
                           work=work.as_dict())

    if not scheduled_runs:
        # 全部计划采样刻度都是碰撞（L=p=q,d=0）：不存在 C1 可漏报区间
        enum = {"horizon": [lo, hi], "candidate_ticks": hi - lo,
                "lmin": NONE, "lmax": NONE,
                "note": "盲段内无任何计划采样刻度，不构成同刻漏测事件"}
        return EventResult("C1", "同刻漏测", NONE, None, NONE, None,
                           proof={"enum_only": True}, enumeration=enum,
                           work=work.as_dict())
    lmax_run = max(scheduled_runs, key=run_length)
    lmin = 1 if scheduled_runs else NONE
    wit = [scheduled_runs[0][0], scheduled_runs[0][0]] if scheduled_runs else None
    enum = {"horizon": [lo, hi],
            "candidate_ticks": hi - lo,
            "lmin": lmin, "lmax": run_length(lmax_run),
            "lmax_witness": list(lmax_run),
            "exhaustive": "视界覆盖两个完整 lcm 周期，碰撞周期性格已完整呈现"}
    return EventResult("C1", "同刻漏测", lmin, wit, run_length(lmax_run),
                       list(lmax_run), proof={"enum_only": True},
                       enumeration=enum, work=work.as_dict())


# ===========================================================================
# C2 轮换重置
# ===========================================================================
def _rotation_pred(s: Scenario, r: int, d1: int) -> Callable[[int], bool]:
    """重置点 r、重置后相位 d1 下的碰撞谓词。"""
    def pred(t: int) -> bool:
        return s.is_collision(t, s.d if t < r else d1)
    return pred


def c2_analytic(s: Scenario, work: WorkCounter) -> EventResult:
    """
    数论/区间组合路径。重置点 r ∈ [0,R)，重置前相位 d 由场景固定，重置后
    相位 d1 ∈ [0,q) 自由（q 个取值；g=gcd(p,q) 个只决定碰撞“有无”，
    位置仍随 d1 变化，故自由度是 q 不是 g）。

    无界红旗：g ∤ d 时旧半线 CRT 无解，且 g>1 时可取 g ∤ d1 使新半线也无解，
    全程无碰撞。否则两侧各是一个碰撞格，跨 r 的盲段由两个独立格的最近锚点
    区间组合给出，逐 r 取 O(R) 最大值，上界 2L-2，不展开事件带。

    最短可漏报区间：p=q=1 时每个刻度两带都采样，恒碰撞 ⇒ NONE；
    否则长度 1（取 r=0，d1=1 mod q 即可让 B 不在 0，仅剩 A 可被漏）。
    """
    g, L, R, q = s.g, s.L, s.R, s.q
    work.add("gcd_lcm", 2)
    proof: dict = {"rotation_window": R, "post_phase_freedom": q,
                   "phase_enumeration_size": q * R}

    # ---- 最短可漏报区间（lmin）----
    # 存在含 r 的长度 1 盲段 ⇔ 存在 r∈[0,R)、d1 使 r 不是碰撞：
    #   优先取 p ∤ r（A 缺席则不可能碰撞）；窗口全是 A 刻度时再让 B 缺席。
    if R == 1 and q == 1:
        proof["lmin_minimality"] = (
            "R=1 且 q=1：唯一重置点 r=0 上 B 必采样、A 也在 0 采样，"
            "任何 d1 下 r=0 恒为碰撞，含重置点的区间无一可漏报")
        lmin, lmin_wit = NONE, None
    else:
        r_star = next((r for r in range(R) if r % s.p != 0), None)
        if r_star is not None:
            d1_pick = 0                      # A 已缺席，d1 任取
        else:
            r_star, d1_pick = 0, 1           # 此分支保证 q>1：B 可避开 0
        lmin, lmin_wit = 1, [r_star, r_star]
        proof["lmin_witness_construction"] = {
            "r": r_star, "d1": d1_pick,
            "note": "r* 处两带不同时采样（A 缺席或 B 相位被避开），该刻度可单独漏报"}
        proof["lmin_minimality"] = "长度 1 是非空整数区间的最小可能长度"

    # ---- 最长可漏报区间（lmax）----
    if R == 1 and q == 1:
        # 唯一重置点 r=0 恒为碰撞：不存在任何含 r 的盲段，lmin/lmax 同为 NONE
        proof["lmax_minimality"] = (
            "含 r=0 的区间必含碰撞刻度 0，故不存在任何长度的含重置点可漏报区间")
        return EventResult("C2", "轮换重置", NONE, None, NONE, None,
                           proof=proof, work=work.as_dict())
    if g > 1:
        d1_free = next(x for x in range(1, g + 1) if x % g != 0)  # 必为 1
        proof["lmax_reason"] = (
            f"g={g}>1：重置后相位可取 d1={d1_free}，g ∤ d1 使新半线碰撞同余组"
            "无解；含重置点 r 的盲段在新半线一侧无界延伸（旧半线碰撞只截断左端）")
        proof["unbounded_witness_construction"] = {
            "d1": d1_free,
            "note": "对任意 r∈[0,R)，取该 d1 后 [r 之后最后一个旧半线碰撞+1, +∞) 全程无碰撞"}
        return EventResult("C2", "轮换重置", lmin, lmin_wit, UNBOUNDED, None,
                           proof=proof, work=work.as_dict())

    # 有界：旧半线碰撞格（相位 d 固定）+ 新半线碰撞格（d1 自由），区间组合。
    # 注意 lmin=NONE 只表示不存在“长度 1”的含 r 盲段，含 r 的更长盲段依旧存在。
    # 所有锚点均为 O(1) 算术（CRT 解 + 整除取整），不扫描长度 L 的窗口。
    c0 = s.first_collision()                    # 旧半线碰撞格首点，步长 L
    best = None
    for r in range(R):
        work.add("window_scan")
        # 旧半线：< r 的最大碰撞格点
        kL = (r - 1 - c0) // L
        aL = c0 + kL * L
        # 新半线：[r, r+L) 内最大 A 刻度（d1 自由，令 d1 = aR mod q 即成碰撞）
        aR = ((r + L - 1) // s.p) * s.p
        work.add("anchor_arithmetic", 2)
        assert aL < r <= aR and aL % s.p == 0 and aL % q == s.d
        assert aR % s.p == 0 and r + L - 1 - s.p < aR <= r + L - 1
        gap = aR - aL - 1
        if best is None or gap > best["gap"]:
            best = {"r": r, "aL": aL, "aR": aR, "gap": gap,
                    "d0": s.d, "d1": aR % q,
                    "witness": [aL + 1, aR - 1]}
    if best is None:
        # 退化情形 p=q=R=1：每个刻度都是碰撞，不存在任何含 r 的可漏报区间
        return EventResult("C2", "轮换重置", NONE, None, NONE, None,
                           proof=proof, work=work.as_dict())
    proof["lmax_derivation"] = (
        "两侧碰撞格步长均为 L：aL 是旧半线 [r-L,r) 内唯一碰撞，"
        "aR 是新半线可选相位下 [r,r+L) 内最远碰撞锚点；"
        "(aL,aR) 内无其它碰撞且包含 r，盲段长度 aR-aL-1；枚举全部 r 取最大")
    proof["upper_bound"] = 2 * L - 2
    return EventResult(
        "C2", "轮换重置", lmin, lmin_wit, best["gap"], best["witness"],
        proof={**proof, "construction": best}, work=work.as_dict())


def c2_enumerate(s: Scenario, work: WorkCounter) -> EventResult:
    """独立枚举路径：r ∈ [0,R) × 重置后相位 d1 ∈ [0,q) 全组合，逐 tick 扫描。"""
    L, R, q = s.L, s.R, s.q
    lo, hi = -L - 1, R + L + 1             # 两侧各覆盖一个完整 lcm 周期
    combos = 0
    any_blind = False
    best_lmax = None
    new_half_collision_free = False
    for r in range(R):
        for d1 in range(q):
            combos += 1
            work.add("phase_combo")
            pred = _rotation_pred(s, r, d1)
            # 新半线碰撞格步长为 L：整窗 L 无碰撞 ⇔ 该格 CRT 无解（g ∤ d1）
            if not any(pred(t) for t in range(r, r + L)):
                new_half_collision_free = True
            runs = blind_runs(pred, lo, hi, work)
            for run in runs:
                if run[0] <= r <= run[1]:
                    any_blind = True
                    length = run_length(run)
                    if best_lmax is None or length > best_lmax[0]:
                        best_lmax = (length, list(run), r, d1)

    enum = {"horizon": [lo, hi], "phase_combos": combos,
            "exhaustive_phases": "重置后相位 d1 枚举全部 q 个取值",
            "horizon_coverage": "每个半线窗口长度 ≥ L=lcm，周期性格完整呈现",
            "lmin_rule": "含 r 的盲段的任意子区间均可漏报，故存在盲段即 lmin=1"}
    if not any_blind:
        # 全部 r×d1 组合下重置点都在碰撞刻度上（R=1 且 q=1）
        enum["lmin"] = NONE
        enum["lmax"] = NONE
        return EventResult("C2", "轮换重置", NONE, None, NONE, None,
                           proof={"enum_only": True},
                           enumeration=enum, work=work.as_dict())
    r_star = next((r for r in range(R) if r % s.p != 0), None)
    if r_star is not None:
        lmin_r, lmin_d1 = r_star, 0
    else:
        lmin_r, lmin_d1 = 0, 1
    lmin, lmin_wit = 1, [lmin_r, lmin_r]
    lmin_proof = {"enum_only": True,
                  "lmin_witness_construction": {"r": lmin_r, "d1": lmin_d1}}
    if new_half_collision_free:
        enum["lmin"] = 1
        enum["lmax"] = UNBOUNDED
        return EventResult("C2", "轮换重置", lmin, lmin_wit,
                           UNBOUNDED, None, proof=lmin_proof,
                           enumeration=enum, work=work.as_dict())

    enum["lmin"] = 1
    enum["lmax"] = best_lmax[0]
    return EventResult("C2", "轮换重置", lmin, lmin_wit,
                       best_lmax[0], best_lmax[1],
                       proof={**lmin_proof, "enum_context": {
                           "r": best_lmax[2], "d1": best_lmax[3]}},
                       enumeration=enum, work=work.as_dict())


# ===========================================================================
# C3 跨周期
# ===========================================================================
def _forbidden_residue(a: int, c: int, mod: int, g: int) -> Optional[int]:
    """
    约化线性同余 a·k ≡ c (mod mod) 的单个解剩余类（无解返回 None）。
    调用前提保证：有解时解恰为一个剩余类（约化后系数与模数互素，或模为 1）。
    """
    if c % g != 0:
        return None
    m = mod // g
    if m == 1:
        return 0
    inv = egcd((a // g) % m, m)[1] % m
    return (c // g * inv) % m


def _c3_forbidden(s: Scenario, band: str) -> tuple[int, set]:
    """
    返回 (modulus, forbidden_k_residues)：指标 k 取 forbidden 中剩余类时，
    跨边界区间 [b-1, b] 含碰撞刻度。关键守卫——碰撞要求两带同时在该刻度采样：

    A 带边界 b=kp：b 恒为 A 刻度，碰撞仅取决于 B（同余 kp≡d mod q）；
      b-1=kp-1 在 p>1 时根本不是 A 刻度，不可能碰撞；p=1 时 A 每刻度采样，
      碰撞条件退化为 k≡d+1 (mod q)。
    B 带边界 b=kq：b 仅在 d=0 时是 B 刻度；b-1 仅在 d=q-1 时是 B 刻度。
      两个位置各带一个带成员守卫，再各配一个 A 侧线性同余。
    """
    g, p, q, d = s.g, s.p, s.q, s.d
    if band == "A":
        if p == 1:
            return q, {d % q, (d + 1) % q}
        n = q // g
        r = _forbidden_residue(p, d, q, g)     # b 处碰撞，无解则无禁止类
        return n, set() if r is None else {r}

    # B 带：统一放到模数 p 上收集禁止的 k 剩余类
    forbidden: set = set()
    if d == 0:                                # 守卫：b=kq 是 B 刻度
        m = p // g
        r0 = _forbidden_residue(q, 0, p, g)   # kq≡0 (mod p)，必有解
        forbidden.update((r0 + j * m) % p for j in range(g))
    if d == q - 1 and q > 1:                  # 守卫：b-1 是 B 刻度
        r1 = _forbidden_residue(q, 1, p, g)   # kq≡1 (mod p)，g>1 时无解
        if r1 is not None:
            forbidden.add(r1)
    if q == 1:                                # d=0=q-1，两个守卫同时成立
        r1 = _forbidden_residue(q, 1, p, g)
        if r1 is not None:
            forbidden.add(r1)
    return p, forbidden


def c3_analytic_band(s: Scenario, band: str, work: WorkCounter) -> EventResult:
    """
    跨边界 b（b-1 与 b 分属相邻周期）的最短可漏报区间为长度 2 的 [b-1, b]；
    可漏报当且仅当两个刻度都不是碰撞。碰撞指标 k 的禁止剩余类由带成员守卫 +
    线性同余求出，剩余类若覆盖全模数则 NONE，否则取并集外最小 k；
    全程只用同余可解性推导，不展开周期带。
    """
    g, L = s.g, s.L
    work.add("gcd_lcm", 2)
    eid = "C3A" if band == "A" else "C3B"
    title = f"跨周期（{band} 带边界）"
    period = s.p if band == "A" else s.q
    modulus, forbidden = _c3_forbidden(s, band)
    work.add("lc_solve", 2)

    proof: dict = {"band": band,
                   "boundary_form": "b = k*p" if band == "A" else "b = k*q",
                   "crossing_interval": "[b-1, b]", "length": 2,
                   "membership_guards": (
                       "b 恒为 A 刻度；p>1 时 b-1 不是 A 刻度" if band == "A" else
                       "b 仅在 d=0 时为 B 刻度，b-1 仅在 d=q-1 时为 B 刻度"),
                   "indicator_modulus": modulus,
                   "forbidden_residues": sorted(forbidden)}

    if not s.has_collision() and not forbidden:
        work.add("divisibility_check")
        proof["reason"] = "g ∤ d 且守卫不成立：两个刻度都不可能碰撞"
        b = period
        assert not s.is_collision(b) and not s.is_collision(b - 1)
        return EventResult(eid, title, 2, [b - 1, b], UNBOUNDED, None,
                           proof=proof, work=work.as_dict())

    if len(forbidden) >= modulus:
        proof["lmin_minimality"] = (
            f"指标 k 的全部 {modulus} 个剩余类被碰撞条件覆盖：任意边界 b，"
            "b 与 b-1 中必有一个碰撞，任何跨周期区间都不可漏报")
        return EventResult(eid, title, NONE, None, NONE, None,
                           proof=proof, work=work.as_dict())

    k = next(k for k in range(1, modulus + 1) if k % modulus not in forbidden)
    b = k * period
    assert not s.is_collision(b) and not s.is_collision(b - 1)
    proof["chosen_k"] = k
    proof["lmin_minimality"] = (
        "跨周期事件至少占用相邻两个刻度 b-1、b，故长度 1 不可能构成跨周期区间；"
        "禁止剩余类并未覆盖全模数，k 给出长度 2 的可漏报候选，2 即最小值")

    if not s.has_collision():
        proof["lmax_reason"] = "g ∤ d：CRT 无解，全程无碰撞"
        return EventResult(eid, title, 2, [b - 1, b], UNBOUNDED, None,
                           proof=proof, work=work.as_dict())

    proof["lmax_derivation"] = (
        f"碰撞格步长 L={L}，最长盲段恰为 L-1；该盲段内必含本带边界"
        "（边界步长 period ≤ L，且边界本身未被禁止剩余类全覆盖）")
    c0tick = s.first_collision()
    return EventResult(eid, title, 2, [b - 1, b], L - 1,
                       [c0tick + 1, c0tick + L - 1],
                       proof=proof, work=work.as_dict())


def c3_enumerate(s: Scenario, work: WorkCounter) -> list[EventResult]:
    """独立枚举路径：视界内枚举 A、B 全部周期边界并逐 tick 核验。"""
    L = s.L
    lo, hi = -L, L + max(s.p, s.q)
    results = []
    for band, period in (("A", s.p), ("B", s.q)):
        eid = "C3A" if band == "A" else "C3B"
        boundaries = [k * period for k in range(lo // period, hi // period + 1)
                      if lo <= k * period < hi]
        work.add("boundary_enumeration", len(boundaries))
        good = []
        for b in boundaries:
            work.add("tick_check", 2)
            if not s.is_collision(b) and not s.is_collision(b - 1):
                good.append(b)
        # lmax：盲段中是否含本带边界（边界刻度 b 必须严格落在盲段内）
        runs = blind_runs(s.is_collision, lo, hi, work)
        best_run = None
        for run in runs:
            inside = [k * period for k in
                      range(run[0] // period, run[1] // period + 1)
                      if run[0] < k * period <= run[1]]
            work.add("boundary_scan", 1)
            if inside and (best_run is None or run_length(run) > run_length(best_run)):
                best_run = run
        enum = {"horizon": [lo, hi], "boundaries_tested": len(boundaries),
                "good_boundaries": len(good)}
        if not s.has_collision():
            enum["lmax"] = UNBOUNDED
            results.append(EventResult(eid, f"跨周期（{band} 带边界）",
                                       2 if good else NONE,
                                       [good[0] - 1, good[0]] if good else None,
                                       UNBOUNDED, None,
                                       proof={"enum_only": True},
                                       enumeration=enum, work=work.as_dict()))
            continue
        lmin = 2 if good else NONE
        results.append(EventResult(
            eid, f"跨周期（{band} 带边界）", lmin,
            [good[0] - 1, good[0]] if good else None,
            run_length(best_run) if best_run else NONE,
            list(best_run) if best_run else None,
            proof={"enum_only": True}, enumeration=enum, work=work.as_dict()))
    return results


# ===========================================================================
# 证书生成
# ===========================================================================
SMALL_LIMIT = 4096          # 小周期阈值：低于它才实际展开枚举做交叉核验


def analyze(s: Scenario, run_enum: bool = True) -> dict:
    """运行全部分析路径；小周期自动补独立枚举交叉核验。"""
    wa = WorkCounter()
    c1 = c1_analytic(s, wa)
    c2 = c2_analytic(s, wa)
    c3a = c3_analytic_band(s, "A", wa)
    c3b = c3_analytic_band(s, "B", wa)
    events = {e.event_id: asdict(e) for e in (c1, c2, c3a, c3b)}

    crosscheck = None
    if run_enum and s.L <= SMALL_LIMIT:
        we = WorkCounter()
        e1 = c1_enumerate(s, we)
        e2 = c2_enumerate(s, we)
        e3 = c3_enumerate(s, we)
        got = {e.event_id: asdict(e) for e in [e1, e2, *e3]}
        crosscheck = {
            "work": we.as_dict(),
            "compared": {
                k: {"analytic_lmin": events[k]["lmin"],
                    "enum_lmin": got[k]["lmin"],
                    "analytic_lmax": events[k]["lmax"],
                    "enum_lmax": got[k]["lmax"],
                    "agree": events[k]["lmin"] == got[k]["lmin"]
                    and events[k]["lmax"] == got[k]["lmax"]}
                for k in events},
        }
        crosscheck["all_agree"] = all(v["agree"]
                                      for v in crosscheck["compared"].values())
    return {
        "model_version": "audit-bands-1.0",
        "model": {
            "time": "离散整数刻度",
            "band_A": "t ≡ 0 (mod p)",
            "band_B": "t ≡ d (mod q)，共享校准后仅相对相位 d 未知",
            "miss_rule": "同一时刻至多一个记录器漏测",
            "blind_interval_predicate": "区间内无碰撞刻度（两带同刻计划采样）",
            "rotation": "r ∈ [0,R) 重置 B 带，重置后相位 d1 ∈ [0,g)",
            "event_classes": {
                "C1": "同刻漏测：含至少一个被漏计划采样刻度",
                "C2": "轮换重置：含重置点 r",
                "C3A": "跨 A 带周期边界",
                "C3B": "跨 B 带周期边界"}},
        "params": asdict(s),
        "facts": {"g": s.g, "L_lcm": s.L,
                  "has_collision": s.has_collision(),
                  "first_collision": s.first_collision(),
                  "audit_verdict":
                      "RED: 存在无界可漏报区间，持续越界可能永不被外部审计看见"
                      if not s.has_collision() else
                      "GREEN: 碰撞格覆盖全程，任意持续越界最迟在 L 个刻度内被看见"},
        "events": events,
        "enumeration_crosscheck": crosscheck,
    }


def build_certificate(s: Scenario, benchmark: Optional[dict] = None) -> dict:
    cert = analyze(s)
    cert["benchmark"] = benchmark
    payload = json.dumps(cert, ensure_ascii=False, sort_keys=True,
                         separators=(",", ":")).encode("utf-8")
    cert["sha256"] = hashlib.sha256(payload).hexdigest()
    return cert


# ===========================================================================
# 独立核验器：只信原始参数与谓词，重算一切
# ===========================================================================
class VerifyError(Exception):
    pass


def _check(cond: bool, msg: str, errors: list[str]) -> None:
    if not cond:
        errors.append(msg)


def verify_certificate(cert: dict, full_scan_limit: int = SMALL_LIMIT) -> list[str]:
    """返回错误列表；空列表表示证书全部结论可独立复核通过。"""
    errors: list[str] = []
    claimed_hash = cert.get("sha256")
    body = {k: v for k, v in cert.items() if k != "sha256"}
    payload = json.dumps(body, ensure_ascii=False, sort_keys=True,
                         separators=(",", ":")).encode("utf-8")
    _check(hashlib.sha256(payload).hexdigest() == claimed_hash,
           "sha256 不匹配：证书内容被篡改", errors)

    p = cert["params"]
    try:
        s = Scenario(p["p"], p["q"], p["d"], p["R"])
    except (KeyError, ValueError) as e:
        errors.append(f"参数非法：{e}")
        return errors

    rebuilt = analyze(s, run_enum=False)

    # 1) 全局事实重算
    f = cert["facts"]
    _check(f["g"] == s.g and f["L_lcm"] == s.L, "g/lcm 事实错误", errors)
    _check(f["has_collision"] == s.has_collision(), "碰撞存在性事实错误", errors)
    if s.has_collision():
        c0 = s.first_collision()
        _check(f["first_collision"] == c0 and s.is_collision(c0),
               "首个碰撞刻度错误", errors)

    # 2) 每个事件：结论一致性 + 见证逐谓词直接复核 + 最小性论证复核
    for eid, ev in cert["events"].items():
        rv = rebuilt["events"][eid]
        _check(ev["lmin"] == rv["lmin"], f"{eid}: lmin 与独立重算不符", errors)
        _check(ev["lmax"] == rv["lmax"], f"{eid}: lmax 与独立重算不符", errors)

        if isinstance(ev["lmin_witness"], list):
            u, v = ev["lmin_witness"]
            _check(u <= v, f"{eid}: lmin 见证区间方向错误", errors)
            ticks = range(u, v + 1) if v - u < 64 else [u, v]
            _check(all(not _witness_collision(s, ev, t) for t in ticks),
                   f"{eid}: lmin 见证中存在碰撞刻度，谓词复核失败", errors)
            _check(ev["lmin"] == run_length((u, v)),
                   f"{eid}: lmin 见证长度与声明不符", errors)
            if eid == "C1":
                _check(any(s.is_scheduled(t) for t in range(u, v + 1)),
                       "C1: 见证区间内没有计划采样刻度", errors)
            if eid in ("C3A", "C3B"):
                period = s.p if eid == "C3A" else s.q
                _check(any((t + 1) % period == 0 or t % period == 0
                           for t in range(u, v + 1)),
                       f"{eid}: 见证未跨越声明带的周期边界", errors)

        if isinstance(ev["lmax_witness"], list):
            u, v = ev["lmax_witness"]
            _check(all(not _witness_collision(s, ev, t)
                       for t in (u, v, (u + v) // 2)),
                   f"{eid}: lmax 见证谓词复核失败", errors)
            if s.L <= full_scan_limit:
                if eid == "C2":
                    # 横跨重置点：用构造/枚举上下文中的双相位谓词整段展开
                    cons = ev["proof"].get("construction")
                    if cons:
                        r_, d0_, d1_ = cons["r"], cons["d0"], cons["d1"]
                    else:
                        ctx = ev["proof"]["enum_context"]
                        r_, d0_, d1_ = ctx["r"], s.d, ctx["d1"]
                    pred = lambda t: s.is_collision(
                        t, d0_ if t < r_ else d1_)
                    _check(all(not pred(t) for t in range(u, v + 1)),
                           "C2: 小周期全展开复核发现盲段内碰撞", errors)
                    _check(pred(u - 1) and pred(v + 1),
                           "C2: 盲段两端应为两侧碰撞格点", errors)
                    _check(run_length((u, v)) == ev["lmax"],
                           "C2: 见证长度与声明 lmax 不符", errors)
                elif s.has_collision():
                    _check(all(not s.is_collision(t) for t in range(u, v + 1)),
                           f"{eid}: 小周期全展开复核发现盲段内碰撞", errors)
                    _check(s.is_collision(u - 1) and s.is_collision(v + 1),
                           f"{eid}: 盲段两端应为碰撞刻度", errors)
                    _check(run_length((u, v)) == s.L - 1,
                           f"{eid}: 最长盲段应为 L-1", errors)

        if ev["lmin"] == NONE:
            _check(_none_proof_holds(s, eid, ev),
                   f"{eid}: NONE 最小性证明不成立", errors)
        if ev["lmax"] == UNBOUNDED:
            if eid == "C2":
                _check(s.g > 1,
                       "C2: UNBOUNDED 要求 g>1（存在使新半线碰撞格消失的 d1）", errors)
            else:
                _check(not s.has_collision(),
                       f"{eid}: UNBOUNDED 结论与碰撞格存在矛盾", errors)

    # 3) 枚举交叉核验（若证书带了小周期枚举）
    cc = cert.get("enumeration_crosscheck")
    if cc is not None:
        _check(cc.get("all_agree") is True,
               "证书内枚举交叉核验未全部一致", errors)
        fresh = analyze(s, run_enum=True)["enumeration_crosscheck"]
        _check(fresh["all_agree"] is True,
               "独立重跑枚举交叉核验失败", errors)
    return errors


def _witness_collision(s: Scenario, ev: dict, t: int) -> bool:
    """按事件类型用最朴素的谓词复核刻度 t 是否碰撞（含轮换构造）。"""
    if ev["event_id"] == "C2":
        cons = ev["proof"].get("construction")
        if cons and isinstance(ev.get("lmax_witness"), list) and \
                cons["witness"] == ev["lmax_witness"]:
            r, d0, d1 = cons["r"], cons["d0"], cons["d1"]
            return s.is_collision(t, d0 if t < r else d1)
        lmin_cons = ev["proof"].get("lmin_witness_construction")
        if lmin_cons and ev.get("lmin_witness") == [lmin_cons["r"], lmin_cons["r"]]:
            return s.is_collision(t, s.d if t < lmin_cons["r"]
                                  else lmin_cons["d1"])
        ctx = ev["proof"].get("enum_context")
        if ctx:
            return s.is_collision(t, s.d if t < ctx["r"] else ctx["d1"])
    return s.is_collision(t)


def _none_proof_holds(s: Scenario, eid: str, ev: dict) -> bool:
    """独立复核 NONE：对应候选集合是否被碰撞剩余类全覆盖（重新求同余，不读结论）。"""
    g = s.g
    if eid == "C1":
        return s.L == s.p and s.L == s.q and s.has_collision()
    if eid == "C2":
        return s.R == 1 and s.q == 1
    if eid in ("C3A", "C3B"):
        band = "A" if eid == "C3A" else "B"
        modulus, forbidden = _c3_forbidden(s, band)
        return len(forbidden) >= modulus
    return False


# ===========================================================================
# 重查规模实测：变更一个周期后的全量重枚举 vs 增量数论重查
# ===========================================================================
def benchmark_recheck(p: int, q: int, d: int, R: int,
                      new_p: int, execute_full: bool) -> dict:
    s = Scenario(p, q, d, R)
    s2 = Scenario(new_p, q, min(d, q - 1), R)

    inc = WorkCounter()
    t0 = time.perf_counter()
    c1_analytic(s2, inc)
    c2_analytic(s2, inc)
    c3_analytic_band(s2, "A", inc)
    c3_analytic_band(s2, "B", inc)
    inc_time = time.perf_counter() - t0

    # 全量重枚举的理论规模：视界 2L 个 tick × 相位组合
    full_ticks = 2 * s2.L
    full_phase_combos = s2.q * R
    row = {
        "old": asdict(s), "new": asdict(s2),
        "incremental_number_theoretic": {
            "work": inc.as_dict(), "wall_seconds": round(inc_time, 6)},
        "full_re_enumeration": {
            "required_tick_checks": full_ticks,
            "rotation_phase_combos": full_phase_combos,
            "total_primitive_ops_estimate": full_ticks * full_phase_combos,
            "executed": False},
        "scale_ratio_estimate": None,
    }
    if execute_full:
        full = WorkCounter()
        t0 = time.perf_counter()
        c1_enumerate(s2, full)
        c2_enumerate(s2, full)
        c3_enumerate(s2, full)
        full_time = time.perf_counter() - t0
        row["full_re_enumeration"].update(
            executed=True, work=full.as_dict(),
            wall_seconds=round(full_time, 6))
        row["scale_ratio_estimate"] = round(full.total() / max(inc.total(), 1), 2)
    return row


def run_benchmark() -> dict:
    rows = [
        # 小规模：全量重枚举可实际执行，给出真实工作量与耗时比值
        benchmark_recheck(p=12, q=18, d=3, R=4, new_p=13, execute_full=True),
        # 中规模 L≈10^6、巨规模 L≈10^24：全量枚举仅算术估计，绝不展开事件带；
        # 增量数论路径仍然实跑并记录真实原语次数与墙钟时间
        benchmark_recheck(p=1009, q=1013, d=7, R=8, new_p=1013,
                          execute_full=False),
        benchmark_recheck(p=10**12 + 7, q=10**12 + 9, d=11, R=8,
                          new_p=10**12 + 13, execute_full=False),
    ]
    return {"rows": rows,
            "note": "中/大周期不展开事件带：全量枚举仅给算术估计，"
                    "实际只跑增量数论路径；小规模行提供实测比值校准估计口径"}


# ===========================================================================
# 随机 fuzz：小实例上枚举路径与数论路径必须逐条一致
# ===========================================================================
def fuzz_crosscheck(seed: int = 20261206, trials: int = 200) -> dict:
    rng = random.Random(seed)
    failures = []
    for _ in range(trials):
        p = rng.randint(1, 9)
        q = rng.randint(1, 9)
        R = rng.randint(1, 4)
        for d in range(q):
            s = Scenario(p, q, d, R)
            ref = analyze(s, run_enum=False)["events"]
            we = WorkCounter()
            got = {e.event_id: asdict(e) for e in (
                c1_enumerate(s, we), c2_enumerate(s, we),
                *c3_enumerate(s, we))}
            for eid, ev in ref.items():
                if ev["lmin"] != got[eid]["lmin"] or ev["lmax"] != got[eid]["lmax"]:
                    failures.append({"params": asdict(s), "event": eid,
                                     "analytic": (ev["lmin"], ev["lmax"]),
                                     "enum": (got[eid]["lmin"], got[eid]["lmax"])})
            # 完整证书必须能通过独立核验器（见证谓词、NONE 证明、散列全查）
            vf = verify_certificate(build_certificate(s))
            if vf:
                failures.append({"params": asdict(s), "event": "VERIFY",
                                 "errors": vf})
    return {"seed": seed, "trials": trials,
            "phase_variants_per_trial": "all d in [0,q)",
            "failures": failures, "passed": not failures}


# ---------------------------------------------------------------------------
# 演示配置
# ---------------------------------------------------------------------------
DEMO_CONFIGS = [
    Scenario(p=12, q=18, d=6, R=4),       # g=6 且 g|d：有碰撞，GREEN 有界
    Scenario(p=12, q=18, d=1, R=4),       # g=6 且 g∤d：UNBOUNDED 红旗
    Scenario(p=1009, q=1013, d=7, R=8),   # 互素大周期，L ≈ 10^6
    Scenario(p=10**12 + 7, q=10**12 + 9, d=11, R=8),  # 互素巨周期，禁止展开
]


def _fmt(v: object) -> str:
    return str(v)


def print_summary(cert: dict) -> None:
    print(f"参数 p={cert['params']['p']} q={cert['params']['q']} "
          f"d={cert['params']['d']} R={cert['params']['R']}")
    print(f"  g={cert['facts']['g']}  L=lcm={cert['facts']['L_lcm']}  "
          f"碰撞={cert['facts']['has_collision']}  结论={cert['facts']['audit_verdict']}")
    for eid, ev in cert["events"].items():
        print(f"  {eid:4s} {ev['title']:<14} 最短可漏报={_fmt(ev['lmin']):>9s} "
              f"见证={ev['lmin_witness']}  最长={_fmt(ev['lmax']):>9s}")
    cc = cert.get("enumeration_crosscheck")
    if cc:
        print(f"  枚举交叉核验: {'全部一致' if cc['all_agree'] else '不一致'} "
              f"（枚举工作量 {cc['work']['_total']} 次原语）")
    print(f"  sha256={cert['sha256'][:16]}…")


def main(argv: Optional[list[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="双审计采样带防御性完整性核验")
    sub = ap.add_subparsers(dest="cmd", required=True)

    sp = sub.add_parser("cert", help="生成完整性证书")
    sp.add_argument("--p", type=int, required=True)
    sp.add_argument("--q", type=int, required=True)
    sp.add_argument("--d", type=int, required=True)
    sp.add_argument("--R", type=int, required=True)
    sp.add_argument("-o", "--out", default=None)

    sub.add_parser("demo", help="四组演示配置 + fuzz + 重查规模实测")
    vp = sub.add_parser("verify", help="独立核验证书 JSON 文件")
    vp.add_argument("path")
    sub.add_parser("selftest", help="fuzz 交叉核验 + 证书往返 + 篡改检测")
    sub.add_parser("benchmark", help="变更一个周期后的重查规模实测")

    args = ap.parse_args(argv)

    if args.cmd == "cert":
        s = Scenario(args.p, args.q, args.d, args.R)
        cert = build_certificate(s)
        text = json.dumps(cert, ensure_ascii=False, indent=2)
        if args.out:
            with open(args.out, "w", encoding="utf-8") as f:
                f.write(text)
            print(f"证书已写入 {args.out}")
        print_summary(cert)
        return 0

    if args.cmd == "verify":
        with open(args.path, encoding="utf-8") as f:
            cert = json.load(f)
        errors = verify_certificate(cert)
        if errors:
            print("核验失败：")
            for e in errors:
                print(f"  - {e}")
            return 1
        print("核验通过：全部结论、见证、最小性证明与散列均可独立复核。")
        return 0

    if args.cmd == "selftest":
        r = fuzz_crosscheck()
        print(f"fuzz: {r['trials']} 组随机小实例 × 全部相位，"
              f"{'通过' if r['passed'] else '失败'}")
        if not r["passed"]:
            print(json.dumps(r["failures"][:5], ensure_ascii=False, indent=2))
            return 1
        s = DEMO_CONFIGS[0]
        cert = build_certificate(s)
        errors = verify_certificate(cert)
        assert not errors, errors
        tampered = json.loads(json.dumps(cert))
        tampered["events"]["C1"]["lmin"] = NONE
        assert verify_certificate(tampered), "篡改未被检出"
        print("证书往返 + 篡改检测：通过")
        return 0

    if args.cmd == "benchmark":
        print(json.dumps(run_benchmark(), ensure_ascii=False, indent=2))
        return 0

    if args.cmd == "demo":
        for s in DEMO_CONFIGS:
            print_summary(build_certificate(s))
            print("-" * 72)
        r = fuzz_crosscheck()
        print(f"fuzz 交叉核验：{'通过' if r['passed'] else '失败'}（{r['trials']} 组）")
        bm = run_benchmark()
        for row in bm["rows"]:
            inc = row["incremental_number_theoretic"]["work"]["_total"]
            full = row["full_re_enumeration"]
            print(f"重查 p {row['old']['p']} -> {row['new']['p']}: "
                  f"增量数论 {inc} 次原语；全量枚举需 "
                  f"{full['total_primitive_ops_estimate']} 次 tick 操作"
                  + (f"，实测比值 {row['scale_ratio_estimate']}"
                     if full["executed"] else "（巨周期不展开，仅算术估计）"))
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
