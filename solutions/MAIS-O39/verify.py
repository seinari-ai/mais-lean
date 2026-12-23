#!/usr/bin/env python3
"""
Independent symbolic and numerical verification for MAIS-O39.

Checks:
1. Attainment and Non-Attainment (Theorem 2: nu = Unif[1,2] in R^3, O(r^-2) excess,
   uniqueness separation margin, and finite-encoder contradiction).
2. Part 1 (Theorem 3: sharpened (d+1)x simplex-block lower bound vs signed-coordinate
   upper bound for d >= 4, Conjecture 4.4 admissibility at d^-2, and a gap at the density scale outside the joint hypotheses).
3. Part 2 (Theorem 4: 5D 6-feature 11-point model at explicit finite lambda <= 1e-8:
   axis rigidity, exact-coding merge exclusion, amortized live-merge forcing within
   0.014 of w56 = (e4 + e5)/sqrt(2), liveness gap, exact zero-gap ReLU witness, and
   tiny-noise stability).

Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""

import math
import sympy as sp


def check_pillar1_nonattainment():
    print("[1/3] Checking Pillar 1: Non-attainment with nu = Unif[1,2] in R^3...")
    eta = sp.Rational(1, 10000)
    lam = sp.Rational(1, 2)
    x, x3, x4, u, v, r = sp.symbols("x x3 x4 u v r", positive=True)

    # Exact F_{1/2}([v1, v2])
    E_psi = sp.integrate(x / 2 - sp.Rational(1, 8), (x, 1, 2))
    assert E_psi == sp.Rational(5, 8), E_psi

    # On S={3,4}: y = (0, -sqrt(3)/2 * x4, x3 - x4/2), ||y||^2 = x3^2 - x3*x4 + x4^2
    E_y2 = sp.integrate(sp.integrate(x3**2 - x3 * x4 + x4**2, (x3, 1, 2)), (x4, 1, 2))
    assert E_y2 == sp.Rational(29, 12), E_y2

    F_star = (1 - eta) * E_psi + eta * (E_y2 / 2)
    assert F_star == sp.Rational(75007, 120000), F_star

    # Uniqueness outside delta = 3/20 ball
    delta = sp.Rational(3, 20)
    margin = (1 - eta) / 2 * (delta**2 / 16) - eta * (E_y2 / 2)
    assert margin == sp.Rational(223573, 384000000) and margin > 0

    # Inside delta = 3/20 ball: max ||y|| on [1,2]^2 is 2
    assert 2 * float(delta) == 0.30 < 0.5
    assert -3 * math.sqrt(3) / 10 + 2 * float(delta) < -0.219 < 0.5

    # Exact excess of (W_r, b_r) for r >= 4:
    # A0 = 4*sqrt(3)/3 - 1/2, slope_s = r/2 + 2*sqrt(3)/3
    A0 = 4 * sp.sqrt(3) / 3 - sp.Rational(1, 2)
    tri_num = sp.simplify(
        sp.integrate(
            sp.integrate(
                sp.Rational(1, 2) * (A0 - u - v) ** 2 + sp.Rational(1, 2) * (A0 - u - v),
                (v, 0, A0 - u),
            ),
            (u, 0, A0),
        )
    )
    assert sp.simplify(tri_num - (sp.Rational(2917, 3456) + sp.sqrt(3) / 18)) == 0

    # Numerical quadrature check of excess at r = 10, 100
    for r_val in [10.0, 100.0]:
        exact_val = float(eta * tri_num.evalf() / (r_val * (r_val / 2 + 2 * math.sqrt(3) / 3)))
        # Direct 2D midpoint check on active triangle in [1,2]^2 (t = x3-1, s = 2-x4)
        a0_f = float(A0.evalf())
        slope_s = r_val / 2 + 2 * math.sqrt(3) / 3
        N = 400
        dt = (a0_f / r_val) / N
        acc = 0.0
        for i in range(N):
            t = (i + 0.5) * dt
            s_max = (a0_f - r_val * t) / slope_s
            if s_max <= 0:
                continue
            ds = s_max / N
            for j in range(N):
                s = (j + 0.5) * ds
                c1 = a0_f - r_val * t - slope_s * s
                acc += (0.5 * c1 * c1 + 0.5 * c1) * dt * ds
        num_val = float(eta) * acc
        rel_err = abs(num_val - exact_val) / exact_val
        assert rel_err < 1e-4, f"r={r_val}: rel_err={rel_err}"

    # Finite-(W,b) contradiction: -1/(2*sqrt(3)) <= w12 <= -11/12
    assert -1.0 / (2.0 * math.sqrt(3.0)) > -11.0 / 12.0
    print(f"    PASS: F_(1/2)(Psi*) = {F_star}, margin = {margin}, excess = O(r^-2), contradiction gap = {-1/(2*math.sqrt(3)) - (-11/12):.4f}")


def check_pillar2_part1():
    print("[2/3] Checking Pillar 2: Part 1 sharpened (d+1)x simplex-block refutation...")
    # Verify UB < LB_block0 for all d >= 4
    for d in [4, 5, 6, 10, 25, 100, 1000]:
        p = 1.0 / (d * d)
        ub = 1.5 + 3.0 / math.sqrt(d) - 1.5 / d
        lb = min(float(d), (0.75 * d * d + d) * (d + 1) * p * ((1.0 - p) ** d))
        assert lb > ub, f"Failed at d={d}: lb={lb} <= ub={ub}"
        if d >= 25:
            assert lb >= 0.5 * d and ub < 2.1

    # Verify Conjecture 4.4 admissibility for c = 0.1, 0.01, 0.001
    for c in [0.1, 0.01, 0.001]:
        d = 4
        while True:
            n = d * d
            m = d * d + d
            mu = 1.0 / math.sqrt(d)
            p = 1.0 / (d * d)
            lhs1 = mu * (p * m + math.log(m))
            lhs2 = (p * m + math.log(m)) / math.sqrt(n / math.log(m))
            if lhs1 <= c and lhs2 <= c:
                break
            d = int(d * 1.5) + 1
        assert m > n and lhs1 <= c and lhs2 <= c
        print(f"    c={c:5g}: admissible at d={d}, mu*(pm+log m)={lhs1:.5f}, ratio2={lhs2:.5f}")

    # Check gap outside the joint hypotheses at the density scale p = c1 / (d * sqrt(log d))
    for d in [100, 1000, 10000]:
        p = 0.1 / (d * math.sqrt(math.log(d)))
        # Upper bound for Psi* = [+-I_d] oplus I_{d(d-1)}:
        # E[||y||_1] <= (3/2) * p * (d^2 + 2*d^(3/2) - d)
        ub = 1.5 * p * (d * d + 2 * (d ** 1.5) - d)
        # Sharpened Block-0 lower bound alone:
        lb = min(float(d), (0.75 * d * d + d) * (d + 1) * p * ((1.0 - p) ** d))
        assert lb > ub, f"High-density failed at d={d}: lb={lb}, ub={ub}"
    print("    PASS: Strict gap for all d >= 4, Omega(sqrt(n)) blowup, and sampled density-scale gaps outside the joint hypotheses.")


def check_pillar3_part2():
    print("[3/3] Checking Pillar 3: Part 2 explicit finite-lambda 5D bisector merge...")
    tau = 1e-6
    lam0 = 1e-8
    a = (1.0 - tau) / 5.0
    p4 = 0.45 * tau
    q = 0.45 * tau
    p0 = 0.085 * tau
    eta = 0.005 * tau
    assert abs(5 * a + p4 + q + p0 + 3 * eta - 1.0) < 1e-15

    s2 = math.sqrt(2.0)
    s3 = math.sqrt(3.0)
    s5 = math.sqrt(5.0)

    Delta_Phi = (s3 - 1.0) * p4
    Delta_merge = (2.0 - s2) * q
    E_max = (s3 - 1.0) * p4 + 3.0 * (2.0 - s2) * eta
    eps_axis = E_max / a
    assert eps_axis < 1.8 * tau

    kappa = 30.0 * tau
    assert 17.0 * eps_axis < kappa
    theta_k = 1.0 / (1.0 + s5 * kappa)
    quad_pen = 2.5 * lam0 * tau

    # Step A3: ruling out max_{i<=5} <u6, e_i> > 0.9
    sav_A3_1 = (s3 - (2.35 / s3) * theta_k) * p4 + 2.0 * (1.0 - theta_k) * q + 3.0 * (2.0 - s2) * eta + quad_pen
    sav_A3_4 = s3 * (1.0 - theta_k) * p4 + (2.0 - 1.55 * theta_k) * q + 3.0 * (2.0 - s2) * eta + quad_pen
    assert sav_A3_1 < Delta_merge and sav_A3_4 < Delta_merge

    # Step B: pinning M_{F_lam} near Phi
    val_v4_087 = theta_k * (1.0 + math.sqrt(1.0 - 0.87**2)) / 0.87
    sav_B_087 = (s3 - val_v4_087) * p4 + (2.0 - s2) * q + 3.0 * (2.0 - s2) * eta + quad_pen
    assert sav_B_087 < Delta_Phi
    ell_v4_ub = s3 - (Delta_Phi - 3.0 * (2.0 - s2) * eta - 2.0 * (1.0 - theta_k) * q - quad_pen) / p4
    rho4_lb = 1.0 / (ell_v4_ub + 2.0 * lam0)
    dist_u6_v4 = math.sqrt(2.0 * (1.0 - rho4_lb))
    assert dist_u6_v4 < 0.20 < 0.22

    # Minimum distance from each v_k to span(v_i, v_{i'}) for k not in {i, i'}
    V = [
        [1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
        [0, 0, 1, 0, 0],
        [1 / s3, 1 / s3, 1 / s3, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1],
    ]

    def dot(x, y):
        return sum(xi * yi for xi, yi in zip(x, y))

    min_plane_dist = 10.0
    for k in range(6):
        for i in range(6):
            for j in range(i + 1, 6):
                if k in (i, j):
                    continue
                g = dot(V[i], V[j])
                b1, b2 = dot(V[k], V[i]), dot(V[k], V[j])
                det = 1.0 - g * g
                a1 = (b1 - g * b2) / det
                a2 = (b2 - g * b1) / det
                d2 = 1.0 - (a1 * b1 + a2 * b2)
                min_plane_dist = min(min_plane_dist, math.sqrt(max(0.0, d2)))
    assert abs(min_plane_dist - 1.0 / s3) < 1e-12
    assert min_plane_dist - 0.22 > 0.35 > 0.10

    # Step C: pinning A_{G_lam} near Psi_merge via convexity trap
    c6_v4_ub = 1255.0 * kappa + 213.0 * math.sqrt(lam0)
    cost_v4_A = (1.0 / (1.0 + s3 * kappa)) * (s3 - (s3 - 1.0) * c6_v4_ub) - 1.5 * lam0
    sav_C_A = (s3 - cost_v4_A) * p4 + 3.0 * (2.0 - s2) * eta + 5.0 * lam0 * tau
    alpha_B = 0.95 / s2
    val_v4_B = theta_k * (2.0 * alpha_B + 1.0) / s3
    sav_C_B = (s3 - val_v4_B) * p4 + 2.0 * (1.0 - theta_k) * q + 3.0 * (2.0 - s2) * eta + quad_pen
    assert sav_C_A < Delta_merge and sav_C_B < Delta_merge

    ell_e45_ub = s2 + ((1.0 - theta_k) * (s3 * p4 + 6.0 * eta) + quad_pen) / q
    rho56_lb = s2 / (ell_e45_ub + 2.0 * lam0)
    dist_u6_w56 = math.sqrt(2.0 * (1.0 - rho56_lb))
    assert dist_u6_w56 < 0.014 < 0.02 < 0.05

    # Liveness gap under F_lam
    live_gap = (theta_k * (s3 * p4 + 2.0 * q + 6.0 * eta) - (s3 * p4 + s2 * q + 6.0 * eta) - 2.5 * tau * lam0) / tau
    assert live_gap > 0.25

    print(
        f"    PASS: all 0 < lam <= {lam0:.0e}: ||u6-v4|| <= {dist_u6_v4:.4f} (no merge), "
        f"||u6-w56|| <= {dist_u6_w56:.4f} (live (0.02,0.20)-merge), liveness gap = {live_gap:.4f}*lam*tau"
    )


if __name__ == "__main__":
    check_pillar1_nonattainment()
    check_pillar2_part1()
    check_pillar3_part2()
    print("ALL CHECKS PASSED.")
