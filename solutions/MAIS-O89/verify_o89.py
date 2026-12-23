#!/usr/bin/env python3
"""
Reproducible verification script for MAIS-O89 (MAIS-A8, Problem 7.1):
Boundary-state residual of max-margin gradient descent on the coin line.

Verifies:
  1. Exact H-step MDP dynamic programming vs closed-form hitting probabilities P_H(p, c)
     for all L in {2, ..., 8} and H in {0, ..., 2L + 1}, using exact rational arithmetic.
  2. Exact H = 2L test return sum formula and rational/polynomial closed form V_L(rho),
     plus the concrete d_inf = 0 values (e.g., L = 4: 6207/6400).
  3. Numerical comparison of the logarithmic coefficient B in exp(u_k),
     using a residual tail estimate for d_inf.
  4. One-step Jacobian folding gap eta_fold(L) < eta_mono(L) at four lengths.
  5. Numerical flow estimates at L=4 and for the infinite-sum equation,
     plus return scaling at d_inf = log(L / lambda).
"""

import math
from fractions import Fraction
import mpmath as mp


def mdp_dp_exact(L: int, H: int, rho: Fraction):
    P = [[Fraction(1) if p == c else Fraction(0) for c in range(L + 1)] for p in range(L + 1)]
    for _ in range(H):
        Pnew = [[Fraction(0) for _ in range(L + 1)] for _ in range(L + 1)]
        for p in range(L + 1):
            for c in range(L + 1):
                if p == c:
                    Pnew[p][c] = Fraction(1)
                elif p < c:
                    Pnew[p][c] = P[min(p + 1, L)][c]
                elif p == c + 1:
                    Pnew[p][c] = rho * P[min(p + 1, L)][c] + (1 - rho) * P[max(p - 1, 0)][c]
                else:
                    Pnew[p][c] = P[max(p - 1, 0)][c]
        P = Pnew
    return P


def closed_form_P(L: int, H: int, rho: Fraction, p: int, c: int) -> Fraction:
    if p <= c:
        return Fraction(1) if c - p <= H else Fraction(0)
    if p == L and c == L - 1:
        return Fraction(1) - rho**H
    j = p - c
    if H < j:
        return Fraction(0)
    return Fraction(1) - rho ** ((H - j) // 2 + 1)


def closed_form_V_sum(L: int, rho: Fraction) -> Fraction:
    total_fail = rho ** (2 * L) + (L - 1) * (rho**L)
    for j in range(2, L + 1):
        exp_j = L - (j + 1) // 2 + 1
        total_fail += (L + 1 - j) * (rho**exp_j)
    return Fraction(1) - total_fail / Fraction((L + 1) ** 2)


def closed_form_V_rational(L: int, rho: Fraction) -> Fraction:
    K = L // 2 + 1
    dL = 3 if L % 2 == 0 else 1
    num = (
        (dL + (4 - dL) * rho) * (rho**K)
        - rho**L
        - (2 * L + 1) * (rho ** (L + 1))
        + 2 * (L - 1) * (rho ** (L + 2))
    )
    S = num / ((1 - rho) ** 2)
    return Fraction(1) - (rho ** (2 * L) + S) / Fraction((L + 1) ** 2)


def verify_mdp():
    print("[1/5] Verifying exact MDP Bellman recursion & H = 2L closed forms...")
    rho = Fraction(3, 7)
    for L in range(2, 9):
        for H in range(2 * L + 2):
            P = mdp_dp_exact(L, H, rho)
            for p in range(L + 1):
                for c in range(L + 1):
                    assert P[p][c] == closed_form_P(L, H, rho, p, c), (L, H, p, c)
            if H == 2 * L:
                P2L = P
        V_dp = sum(P2L[p][c] for p in range(L + 1) for c in range(L + 1)) / Fraction((L + 1) ** 2)
        V_s = closed_form_V_sum(L, rho)
        V_r = closed_form_V_rational(L, rho)
        assert V_dp == V_s == V_r, (L, V_dp, V_s, V_r)
        assert closed_form_V_sum(L, Fraction(0)) == Fraction(1)
        assert closed_form_V_sum(L, Fraction(1)) == Fraction(L + 2, 2 * (L + 1))
    # At distance two, a right step clips at L=2 and costs a chance to hit.
    P3 = mdp_dp_exact(2, 3, rho)
    assert P3[2][0] - P3[1][0] == -rho * (1 - rho)
    v4_half = closed_form_V_rational(4, Fraction(1, 2))
    assert v4_half == Fraction(6207, 6400), v4_half
    print(f"      PASS: All L=2..8, H<=2L+1 exact DP match. V_4(1/2) = {v4_half} = {float(v4_half):.8f}")


def verify_three_term_asymptotics():
    print("[2/5] Comparing the log coefficient B in exp(u_k)...")
    for L, eta in [(2, 0.7), (4, 0.5), (4, 4.0), (5, 1.2)]:
        alpha = 2.0 * eta / L
        cL = 2.0 if L == 2 else 1.0
        w0, w1 = 0.0, 0.0
        vals = {}
        for k in range(1, 400001):
            s0 = 0.0
            s1 = 0.0
            for r in range(1, L + 1):
                m = w0 + r * w1
                p = 1.0 / (1.0 + math.exp(m)) if m < 700 else 0.0
                s0 += p
                s1 += r * p
            w0 += (eta / L) * s0
            w1 += (eta / L) * s1
            if k in (100000, 200000, 400000):
                vals[k] = (w0 + w1, w0 - w1)
        u4, d4 = vals[400000]
        tau4 = math.exp(d4 / 2.0) / math.sqrt(alpha * 400000)
        d_inf = d4 - tau4 + cL * tau4 * tau4
        B_pred = eta / L - 1.0 + (0.5 if L >= 3 else -1.5) * math.exp(d_inf)

        def R(k):
            uk, _ = vals[k]
            return math.exp(uk) - alpha * k - 3.0 * math.sqrt(alpha) * math.exp(d_inf / 2.0) * math.sqrt(k)

        d1 = (R(200000) - R(100000)) / math.log(2.0)
        d2 = (R(400000) - R(200000)) / math.log(2.0)
        B_rich = (math.sqrt(2.0) * d2 - d1) / (math.sqrt(2.0) - 1.0)
        err = abs(B_rich - B_pred)
        assert err < 6e-3, (L, eta, B_pred, B_rich, err)
        print(f"      L={L}, eta={eta:3.1f}: d_inf={d_inf:.8f}, B_pred={B_pred:+.6f}, B_rich={B_rich:+.6f} (err={err:.2e})")


def verify_jacobian_regimes():
    print("[3/5] Verifying folding gap eta_fold < eta_mono...")
    for L in [2, 3, 4, 6]:
        A0 = (2 * L * L + 9 * L + 13) / 48.0
        C0 = (L - 1) * (2 * L - 1) / 48.0
        B0 = sum(r * r - 1 for r in range(1, L + 1)) / (8.0 * L)
        lmax = 0.5 * ((A0 + C0) + math.sqrt((A0 - C0) ** 2 + 4.0 * B0 * B0))
        eta_fold = 1.0 / lmax
        eta_mono = 1.0 / A0
        assert eta_fold < eta_mono
        eta_mid = 0.5 * (eta_fold + eta_mono)
        det_mid = (1.0 - eta_mid * A0) * (1.0 - eta_mid * C0) - (eta_mid * B0) ** 2
        assert 1.0 - eta_mid * A0 > 0 and 1.0 - eta_mid * C0 > 0 and det_mid < 0

        print(f"      L={L}: eta_fold={eta_fold:.4f} < eta_mono={eta_mono:.4f}, det(mid)={det_mid:.4f}")


def solve_gf(L=None, dps=25):
    mp.mp.dps = dps

    def rhs(w1, d):
        if w1 == 0:
            return mp.mpf(-1) if L is None else -mp.mpf(L - 1) / mp.mpf(L + 1)
        if L is None and w1 < mp.mpf("0.1"):
            w0 = d + w1
            z = mp.exp(-w0)
            I0 = mp.log(1 + z) / w1
            I1 = -mp.polylog(2, -z) / (w1 * w1)
            p = 1 / (1 + mp.exp(w0))
            q = 1 - p
            p1 = -p * q
            p2 = p * q * (1 - 2 * p)
            p3 = -p * q * (1 - 6 * p + 6 * p**2)
            p4 = p * q * (1 - 14 * p + 36 * p**2 - 24 * p**3)
            p5 = -p * q * (1 - 30 * p + 150 * p**2 - 240 * p**3 + 120 * p**4)
            s0 = I0 - p / 2 - (w1 * p1) / 12 + (w1**3 * p3) / 720 - (w1**5 * p5) / 30240
            s1 = I1 - p / 12 + (3 * w1**2 * p2) / 720 - (5 * w1**4 * p4) / 30240
            return (s0 / s1) - 1
        r_max = L if L is not None else int(mp.ceil(75 / w1)) + 3
        num = mp.mpf(0)
        den = mp.mpf(0)
        for r in range(1, r_max + 1):
            p = 1 / (1 + mp.exp(d + (r + 1) * w1))
            den += r * p
            if r >= 2:
                num += (r - 1) * p
        return -num / den

    d = mp.mpf(0)
    edges = [(0, 0.1, 100), (0.1, 1.0, 200), (1.0, 5.0, 300), (5.0, 20.0, 400), (20.0, 50.0, 400)]
    for a, b, n in edges:
        h = (mp.mpf(b) - mp.mpf(a)) / n
        x = mp.mpf(a)
        for _ in range(n):
            k1 = rhs(x, d)
            k2 = rhs(x + h / 2, d + h * k1 / 2)
            k3 = rhs(x + h / 2, d + h * k2 / 2)
            k4 = rhs(x + h, d + h * k3)
            d += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
            x += h
    return d


def verify_gf_and_scaling():
    print("[4/5] Estimating flow values by RK4 to w1=50...")
    v4 = solve_gf(4, dps=20)
    v_inf = solve_gf(None, dps=25)
    # Regression comparison with a prior numerical run, not a truncation bound.
    assert abs(v_inf - mp.mpf("-1.04522064348")) < mp.mpf("1e-10"), v_inf
    print(f"      GF(0; L=4) estimate: {mp.nstr(v4, 14)}")
    print(f"      Infinite-sum estimate: {mp.nstr(v_inf, 12)}")

    print("[5/5] Verifying return scaling transition at d_inf = log(L / lambda)...")
    for lam in [1, 2, 4]:
        limit_val = 1.0 - (4.0 / (lam * lam)) * math.exp(-lam / 2.0) + (
            2.0 / lam + 4.0 / (lam * lam)
        ) * math.exp(-lam)
        L = 2000
        rho = Fraction(L, L + lam)
        V_num = float(closed_form_V_rational(L, rho))
        assert abs(V_num - limit_val) < 3e-3, (lam, V_num, limit_val)
        print(f"      lambda={lam:.1f}: V_2000={V_num:.6f} vs limit={limit_val:.6f}")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    verify_mdp()
    verify_three_term_asymptotics()
    verify_jacobian_regimes()
    verify_gf_and_scaling()
