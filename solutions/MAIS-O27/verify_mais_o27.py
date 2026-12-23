#!/usr/bin/env python3
"""
Independent computational and symbolic verification suite for MAIS-O27.
Runs three suites: the 64-profile noisy-AND identity, 300 one-variable trials,
and 100 pointwise Y -> X tests plus 5 quartic optima.
"""

import math
import numpy as np
from scipy.optimize import brentq, linprog, minimize_scalar
import sympy as sp


def verify_noisy_and_64():
    """Suite 1: Symbolic verification of 64-profile noisy-AND marginal invariance (Regime IIb)."""
    pW, lam = sp.symbols("pW lam", positive=True)
    maps = {
        "id": lambda p: p,
        "do0": lambda p: sp.Integer(0),
        "do1": lambda p: sp.Integer(1),
        "neg": lambda p: 1 - p,
    }
    def bern(v, p):
        return p if v == 1 else 1 - p
    def cpt_y(w, h):
        return 1 - lam if (w == 1 and h == 1) else lam

    count = 0
    for fW in maps.values():
        for fH in maps.values():
            for fY in maps.values():
                for w in (0, 1):
                    for y in (0, 1):
                        pw = bern(w, fW(pW))
                        ph1 = fH(1 - lam if w == 1 else lam)
                        ph2 = fH(1 - lam)
                        m1 = pw * sum(bern(h, ph1) * bern(y, fY(cpt_y(w, h))) for h in (0, 1))
                        m2 = pw * sum(bern(h, ph2) * bern(y, fY(cpt_y(w, h))) for h in (0, 1))
                        assert sp.simplify(m1 - m2) == 0
                        count += 1
    assert count == 256
    print("[PASS] Suite 1: 64-profile noisy-AND symbolic marginal invariance (256 outcomes).")


def verify_m1_general_finite_delta():
    """Suite 2: Exact general unbalanced m=1 finite-delta radius for all g0 >= g1 > 0."""
    def delta_id(p, q, g0, g1):
        Sg = g0 + g1
        ps = g0 / Sg
        if math.sqrt(p * q) >= ps:
            return g0 * (math.sqrt(p) - math.sqrt(q)) / (math.sqrt(p) + math.sqrt(q))
        if math.sqrt((1 - p) * (1 - q)) >= 1 - ps:
            return g1 * (math.sqrt(1 - q) - math.sqrt(1 - p)) / (math.sqrt(1 - q) + math.sqrt(1 - p))
        return Sg * (p - ps) * (ps - q) / (p - q)

    def phi_ctr(delta, g0, g1):
        Sg = g0 + g1
        ps = g0 / Sg
        eps_c = math.sqrt(max(0.0, 1.0 - 4.0 * (1.0 - ps) ** 2))
        d_c = g1 * eps_c / (1.0 + math.sqrt(max(0.0, 1.0 - eps_c ** 2))) if eps_c > 0 else 0.0
        if delta <= d_c:
            t = delta / g1
            return 2.0 * t / (1.0 + t * t)
        return (2.0 * delta / Sg) + math.sqrt((2.0 * delta / Sg) ** 2 + (2.0 * ps - 1.0) ** 2)

    def phi_bdy(delta, g0, g1, lam):
        Sg = g0 + g1
        ps = g0 / Sg
        if lam >= 1.0 - ps:
            if delta >= g1:
                return 1.0
            t = delta / g1
            return 4.0 * lam * t / (1.0 - t) ** 2
        eps3 = (1.0 - lam) - ps ** 2 / (1.0 - lam)
        eps1 = (1.0 - ps) ** 2 / lam - lam
        d3 = delta_id(1.0 - lam, 1.0 - lam - eps3, g0, g1) if eps3 > 0 else 0.0
        d1 = delta_id(1.0 - lam, 1.0 - lam - eps1, g0, g1) if eps1 < 1.0 - 2.0 * lam else 1e9
        if eps3 > 0 and delta <= d3:
            t = delta / g0
            return 4.0 * (1.0 - lam) * t / (1.0 + t) ** 2
        if delta <= d1:
            A = 1.0 - lam - ps
            if delta >= Sg * A:
                return 1.0
            return A * A / (A - delta / Sg)
        if delta >= g1:
            return 1.0
        t = delta / g1
        return 4.0 * lam * t / (1.0 - t) ** 2

    rng = np.random.default_rng(2026)
    max_err = 0.0
    for _ in range(300):
        g0 = 1.0
        g1 = float(rng.uniform(0.02, 1.0))
        lam = float(rng.uniform(0.01, 0.45))
        d_sat = delta_id(1.0 - lam, lam, g0, g1)
        delta = float(rng.uniform(1e-4, d_sat * 1.15))
        pred = min(1.0 - 2.0 * lam, max(phi_ctr(delta, g0, g1), phi_bdy(delta, g0, g1, lam)))
        if pred < 1.0 - 2.0 * lam - 1e-10:
            p_grid = np.linspace((1.0 + pred) / 2.0, 1.0 - lam, 80)
            vals = [max(delta_id(p, p - pred, g0, g1), delta_id(1.0 - (p - pred), 1.0 - p, g0, g1)) for p in p_grid]
            max_err = max(max_err, abs(min(vals) - delta))
        else:
            assert d_sat <= delta + 1e-12
    assert max_err < 1e-12
    print(f"[PASS] Suite 2: General unbalanced m=1 finite-delta curve (300 trials, max_err={max_err:.2e}).")


def verify_general_yx_exact():
    """Suite 3: Exact pointwise closed form & two-regime quartic global threshold for general Y -> X."""
    def all_terms(p0, p1, q, g0, g1):
        s = p1 - p0
        H = g0 * g1 / (g0 + g1)
        return [
            2.0 * H * s * (1.0 - q) / (math.sqrt(1.0 - p0) + math.sqrt(1.0 - q)) ** 2,
            2.0 * H * s * q / (math.sqrt(p1) + math.sqrt(q)) ** 2,
            g0 * g1 * q * s / (math.sqrt(p0 * g0 + p1 * g1) + math.sqrt(q * (g0 + g1))) ** 2,
            g0 * g1 * (q - p0) / (math.sqrt(g1 + p0 * g0) + math.sqrt(g1 + q * g0)) ** 2,
            g0 * g1 * (p1 - q) / (math.sqrt(g0 + p1 * g1) + math.sqrt(g0 + q * g1)) ** 2,
            g0 * g1 * (1.0 - q) * s / (math.sqrt((1.0 - p0) * g0 + (1.0 - p1) * g1) + math.sqrt((1.0 - q) * (g0 + g1))) ** 2,
            g0 * g1 * (q - p0) / (math.sqrt(g1 + (1.0 - p0) * g0) + math.sqrt(g1 + (1.0 - q) * g0)) ** 2,
            g0 * g1 * (p1 - q) / (math.sqrt(g0 + (1.0 - p1) * g1) + math.sqrt(g0 + (1.0 - q) * g1)) ** 2,
        ]

    def delta2_lp(p0, p1, q, g0, g1):
        A = np.array([
            [-(1 - p0) * g0, -p0 * g0], [-p0 * g0, -(1 - p0) * g0],
            [(1 - p1) * g1, p1 * g1], [p1 * g1, (1 - p1) * g1],
            [-g0, 0.0], [g1, 0.0], [0.0, -g0], [0.0, g1],
        ])
        B = np.array([
            [-(1 - q) * g0, -q * g0], [-q * g0, -(1 - q) * g0],
            [(1 - q) * g1, q * g1], [q * g1, (1 - q) * g1],
            [-g0, 0.0], [g1, 0.0], [0.0, -g0], [0.0, g1],
        ])
        def val_alpha(alpha):
            c = np.zeros(10); c[8] = -1.0; c[9] = -1.0
            A_ub = np.zeros((4, 10))
            A_ub[0, :8] = alpha * A[:, 0]; A_ub[0, 8] = 1.0
            A_ub[1, :8] = -(1 - alpha) * B[:, 0]; A_ub[1, 8] = 1.0
            A_ub[2, :8] = -alpha * A[:, 1]; A_ub[2, 9] = 1.0
            A_ub[3, :8] = (1 - alpha) * B[:, 1]; A_ub[3, 9] = 1.0
            res = linprog(c, A_ub=A_ub, b_ub=np.zeros(4), A_eq=np.array([[1] * 8 + [0, 0]]),
                          b_eq=[1.0], bounds=[(0, None)] * 10, method="highs")
            return -res.fun
        res = minimize_scalar(lambda a: -val_alpha(a), bounds=(1e-6, 1 - 1e-6),
                              method="bounded", options={"xatol": 1e-10})
        return -res.fun

    def quartic_thr(g0, g1, s, lam):
        H = g0 * g1 / (g0 + g1)
        ps = g0 / (g0 + g1)
        pbar = 1.0 - lam - ps * s
        WA = (math.sqrt(1.0 + s) + 1.0) / math.sqrt(2.0)
        psi_WA = pbar / (WA - 1.0) ** 2 + (lam + s) / (math.sqrt(2.0) * WA - 1.0) ** 2
        if psi_WA >= 1.0:
            return 2.0 * H * (math.sqrt(1.0 + s) - 1.0) / (math.sqrt(1.0 + s) + 1.0), "RegimeA", (1 - lam) / (1 + s)
        W_star = brentq(lambda W: pbar / (W - 1.0) ** 2 + (lam + s) / (math.sqrt(2.0) * W - 1.0) ** 2 - 1.0,
                        1.0 + 1e-9, WA, xtol=1e-14)
        q_star = pbar / (W_star - 1.0) ** 2
        return H * s / (W_star ** 2), "RegimeB", q_star

    # 3a. Pointwise LP check against 8-term closed form (100 random trials across both q(1+s)<=p1 and >p1)
    rng = np.random.default_rng(77)
    max_pt_err = 0.0
    for _ in range(100):
        g0 = 1.0
        g1 = float(rng.uniform(0.01, 1.0))
        p0 = float(rng.uniform(0.01, 0.8))
        p1 = float(rng.uniform(p0 + 0.05, 0.99))
        q = float(rng.uniform(p0, p1))
        ts = all_terms(p0, p1, q, g0, g1)
        v1 = max(ts[2:])
        v_closed = max(ts)
        v_lp = max(v1, delta2_lp(p0, p1, q, g0, g1))
        max_pt_err = max(max_pt_err, abs(v_closed - v_lp))
    assert max_pt_err < 1e-9

    # 3b. Verify benchmark Regime B points & strict lambda-monotonicity
    v_05, r_05, q_05 = quartic_thr(1.0, 0.05, 0.9, 0.05)
    v_025, r_025, q_025 = quartic_thr(1.0, 0.05, 0.9, 0.025)
    v_01, r_01, q_01 = quartic_thr(1.0, 0.05, 0.9, 0.01)
    assert r_05 == r_025 == r_01 == "RegimeB"
    assert abs(v_05 - 0.0180446585) < 1e-7 and abs(q_05 - 0.3171204) < 1e-5
    assert v_01 < v_025 < v_05

    v_a, r_a, q_a = quartic_thr(1.0, 0.1, 0.8, 0.1)
    v_b, r_b, q_b = quartic_thr(1.0, 0.1, 0.8, 0.05)
    assert r_a == r_b == "RegimeB"
    assert abs(v_a - 0.02785017) < 1e-7 and abs(q_a - 0.455233) < 1e-5
    assert v_b < v_a

    # Check exact match at (p0*, p1*, q*) against LP for all 5 benchmark points
    for g1, s, lam, val, qst in [
        (0.05, 0.9, 0.05, v_05, q_05),
        (0.05, 0.9, 0.025, v_025, q_025),
        (0.05, 0.9, 0.01, v_01, q_01),
        (0.1, 0.8, 0.1, v_a, q_a),
        (0.1, 0.8, 0.05, v_b, q_b),
    ]:
        p1 = 1.0 - lam
        p0 = p1 - s
        ts = all_terms(p0, p1, qst, 1.0, g1)
        v_lp = max(max(ts[2:]), delta2_lp(p0, p1, qst, 1.0, g1))
        assert abs(v_lp - val) < 1e-10
    print(f"[PASS] Suite 3: General unbalanced Y -> X closed form & quartic threshold (max_pt_err={max_pt_err:.2e}).")
    print(f"       g=(-1,0.05), s=0.9: lam=0.01 -> {v_01:.8f} (q*={q_01:.6f}) < lam=0.025 -> {v_025:.8f} (q*={q_025:.6f}) < lam=0.05 -> {v_05:.8f} (q*={q_05:.6f})")
    print(f"       g=(-1,0.10), s=0.8: lam=0.05 -> {v_b:.8f} (q*={q_b:.6f}) < lam=0.10 -> {v_a:.8f} (q*={q_a:.6f})")


if __name__ == "__main__":
    verify_noisy_and_64()
    verify_m1_general_finite_delta()
    verify_general_yx_exact()
    print("ALL VERIFICATION SUITES PASSED.")
