# -*- coding: utf-8 -*-
"""audit_integrity 的 unittest 覆盖。

含一套测试内独立实现的朴素暴力模型（不调用被测模块的枚举器），
用于从第三方视角交叉确认最短/最长可漏报区间。
"""
import json
import unittest
from pathlib import Path

import audit_integrity as ai
from audit_integrity import (Scenario, analyze, build_certificate,
                             verify_certificate, egcd, lc_solve, crt2,
                             gcd, lcm, UNBOUNDED, NONE, fuzz_crosscheck,
                             benchmark_recheck)


def naive_blind_runs(p, q, d, lo, hi, r=None, d1=None):
    """测试自带的朴素碰撞谓词 + 盲段扫描（独立于被测枚举器）。"""
    def coll(t):
        dd = d if (r is None or t < r) else d1
        return t % p == 0 and t % q == dd % q
    runs, start = [], None
    for t in range(lo, hi):
        if coll(t):
            if start is not None:
                runs.append((start, t - 1))
                start = None
        elif start is None:
            start = t
    if start is not None:
        runs.append((start, hi - 1))
    return runs


class NumberTheory(unittest.TestCase):
    def test_egcd_bezout(self):
        for a, b in [(12, 18), (1009, 1013), (1, 1), (7, 1)]:
            g, x, y = egcd(a, b)
            self.assertEqual(g, gcd(a, b))
            self.assertEqual(a * x + b * y, g)

    def test_lc_solve(self):
        # 无解：gcd(2,4)=2 不整除右端 1
        self.assertIsNone(lc_solve(2, 1, 4))
        # 2k≡4 (mod 10)：解模 5
        x0, mod = lc_solve(2, 4, 10)
        self.assertEqual((2 * x0) % 10, 4)
        self.assertEqual(mod, 5)
        # 4k≡2 (mod 6)：gcd=2 整除 2，约化后解模 3
        x0, mod = lc_solve(4, 2, 6)
        self.assertEqual((4 * x0) % 6, 2)
        self.assertEqual(mod, 3)
        # 退化：模数约化到 1
        self.assertEqual(lc_solve(4, 8, 2), (0, 1))

    def test_crt2_consistency(self):
        sol = crt2(0, 12, 6, 18)
        self.assertIsNotNone(sol)
        t, M = sol
        self.assertEqual(M, lcm(12, 18))
        self.assertEqual(t % 12, 0)
        self.assertEqual(t % 18, 6)
        self.assertIsNone(crt2(0, 12, 1, 18))             # g=6 不整除 1


class IndependentBruteForce(unittest.TestCase):
    def test_c1_against_naive(self):
        for p, q, d in [(12, 18, 6), (12, 18, 1), (5, 7, 3), (3, 3, 0)]:
            s = Scenario(p, q, d, 4)
            cert = analyze(s, run_enum=False)
            runs = naive_blind_runs(p, q, d, -2 * s.L, 2 * s.L)
            ev = cert["events"]["C1"]
            if not s.has_collision():
                self.assertEqual(ev["lmax"], UNBOUNDED)
                continue
            # C1 盲段必须含至少一个计划采样刻度（两带之一在该刻度采样）
            scheduled = [(u, v) for u, v in runs
                         if any(t % p == 0 or t % q == d
                                for t in range(u, v + 1))]
            if not scheduled:
                self.assertEqual(ev["lmax"], NONE)
                continue
            naive_lmax = max(v - u + 1 for u, v in scheduled)
            self.assertEqual(ev["lmax"], naive_lmax)
            if ev["lmin"] != NONE:
                u, v = ev["lmin_witness"]
                self.assertEqual(v - u + 1, 1)
                self.assertTrue(any(s.is_scheduled(t) for t in range(u, v + 1)))

    def test_c2_rotation_against_naive(self):
        p, q, d, R = 9, 6, 3, 4
        s = Scenario(p, q, d, R)
        ev = analyze(s, run_enum=False)["events"]["C2"]
        # g=3>1 ⇒ 存在 d1 使新半线无碰撞 ⇒ UNBOUNDED
        self.assertEqual(ev["lmax"], UNBOUNDED)
        # 朴素验证：d1=1 时 [r, r+L) 确实零碰撞
        self.assertFalse(any(t % p == 0 and t % q == 1 % q
                             for t in range(0, s.L)))

    def test_c2_bounded_g1_naive(self):
        p, q, d, R = 5, 7, 2, 3
        s = Scenario(p, q, d, R)
        ev = analyze(s, run_enum=False)["events"]["C2"]
        self.assertNotEqual(ev["lmax"], UNBOUNDED)
        best = 0
        for r in range(R):
            for d1 in range(q):
                runs = naive_blind_runs(p, q, d, -s.L - 1, R + s.L + 1,
                                        r=r, d1=d1)
                local = [v - u + 1 for u, v in runs if u <= r <= v]
                if local:
                    best = max(best, max(local))
        self.assertEqual(ev["lmax"], best)
        # 见证逐刻度复核
        u, v = ev["lmax_witness"]
        cons = ev["proof"]["construction"]
        for t in (u, v, (u + v) // 2):
            dd = d if t < cons["r"] else cons["d1"]
            self.assertFalse(s.is_collision(t, dd))

    def test_c3_crossing_naive(self):
        for p, q, d in [(12, 18, 6), (2, 5, 1), (5, 7, 0), (4, 2, 0)]:
            s = Scenario(p, q, d, 4)
            for band, eid, period in (("A", "C3A", p), ("B", "C3B", q)):
                ev = analyze(s, run_enum=False)["events"][eid]
                lo, hi = 1, 2 * s.L + max(p, q)   # 仅正半轴，与见证构造同域
                good = [b for b in range(lo, hi) if b % period == 0
                        and not s.is_collision(b) and not s.is_collision(b - 1)]
                if ev["lmin"] == NONE:
                    self.assertEqual(good, [])
                else:
                    self.assertTrue(good)
                    self.assertEqual(ev["lmin"], 2)
                    u, v = ev["lmin_witness"]
                    self.assertEqual([u, v], [good[0] - 1, good[0]])
                    self.assertFalse(s.is_collision(u) or s.is_collision(v))


class NoneAndUnboundedEdges(unittest.TestCase):
    def test_c1_none_when_bands_coincide(self):
        ev = analyze(Scenario(3, 3, 0, 2), run_enum=False)["events"]["C1"]
        self.assertEqual(ev["lmin"], NONE)

    def test_p1q1_certificate_self_verifies(self):
        # 退化情形：每个刻度都是碰撞，C1/C2 均 NONE 且证书必须能通过自身核验
        cert = build_certificate(Scenario(1, 1, 0, 1))
        self.assertEqual(cert["events"]["C1"]["lmax"], NONE)
        self.assertEqual(cert["events"]["C2"]["lmax"], NONE)
        self.assertEqual(verify_certificate(cert), [])

    def test_c2_none_when_single_rotation_always_collides(self):
        ev = analyze(Scenario(8, 1, 0, 1), run_enum=False)["events"]["C2"]
        self.assertEqual(ev["lmin"], NONE)
        self.assertEqual(ev["lmax"], NONE)

    def test_c2_bounded_when_g1(self):
        ev = analyze(Scenario(5, 7, 2, 3), run_enum=False)["events"]["C2"]
        self.assertIsInstance(ev["lmax"], int)

    def test_red_flag_when_no_collision(self):
        cert = analyze(Scenario(12, 18, 1, 4), run_enum=False)
        self.assertFalse(cert["facts"]["has_collision"])
        self.assertTrue(cert["facts"]["audit_verdict"].startswith("RED"))
        for ev in cert["events"].values():
            self.assertEqual(ev["lmax"], UNBOUNDED)


class CertificateAndTamper(unittest.TestCase):
    def test_roundtrip_and_tamper(self):
        cert = build_certificate(Scenario(12, 18, 6, 4))
        self.assertEqual(verify_certificate(cert), [])
        tampered = json.loads(json.dumps(cert))
        tampered["events"]["C1"]["lmin"] = NONE
        self.assertTrue(verify_certificate(tampered))
        tampered2 = json.loads(json.dumps(cert))
        tampered2["params"]["p"] = 999
        self.assertTrue(verify_certificate(tampered2))

    def test_giant_period_verify(self):
        cert = build_certificate(Scenario(10**12 + 7, 10**12 + 9, 11, 8))
        self.assertEqual(verify_certificate(cert), [])


class RecheckScale(unittest.TestCase):
    def test_giant_recheck_is_constant_work_no_expansion(self):
        row = benchmark_recheck(10**12 + 7, 10**12 + 9, 11, 8,
                                10**12 + 13, execute_full=False)
        inc = row["incremental_number_theoretic"]["work"]["_total"]
        self.assertLess(inc, 200)                 # 与周期大小无关的常数级
        self.assertFalse(row["full_re_enumeration"]["executed"])
        # 全量估计随 L 增长到 10^36 量级，证明显式不可行
        self.assertGreater(
            row["full_re_enumeration"]["total_primitive_ops_estimate"], 10**30)

    def test_small_recheck_measured_ratio(self):
        row = benchmark_recheck(12, 18, 3, 4, 13, execute_full=True)
        self.assertTrue(row["full_re_enumeration"]["executed"])
        self.assertGreater(row["scale_ratio_estimate"], 100)


class Fuzz(unittest.TestCase):
    def test_fuzz_all_agree(self):
        r = fuzz_crosscheck(trials=80)
        self.assertTrue(r["passed"], msg=json.dumps(r["failures"][:3],
                                                     ensure_ascii=False))


if __name__ == "__main__":
    unittest.main(verbosity=2)
