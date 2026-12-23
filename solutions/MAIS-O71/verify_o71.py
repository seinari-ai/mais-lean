#!/usr/bin/env python3
"""
Numerical verification suite for MAIS-O71 (Free Energy Asymptotics for Continuous-Input ReLU Networks).

Checks:
1. Exact Kirchhoff path-Laplacian determinant identity D_{H-2}(y) * prod(y) = sum(y) for H = 3..8.
2. Exact 3-knot triangular bump L^2 norm squared identity against numerical quadrature.
3. Truncated importance-sampling estimates for the auxiliary H=4 integral.
4. Arithmetic comparisons of candidate weights, without model volume assumptions.
5. Numerical evaluation of the overlap variance bound.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""

import math
import numpy as np


def path_laplacian_matrix(y):
    """Build the (H-2) x (H-2) tridiagonal path-Laplacian matrix for edge lengths y[0..H-2]."""
    m = len(y) - 1
    M = np.zeros((m, m), dtype=np.float64)
    for i in range(m):
        M[i, i] = 1.0 / y[i] + 1.0 / y[i + 1]
        if i + 1 < m:
            M[i, i + 1] = -1.0 / y[i + 1]
            M[i + 1, i] = -1.0 / y[i + 1]
    return M


def check_kirchhoff_determinant():
    rng = np.random.default_rng(2026)
    max_rel_err = 0.0
    for H in range(3, 9):
        for _ in range(25):
            y = rng.uniform(0.1, 3.0, size=H - 1)
            det_val = np.linalg.det(path_laplacian_matrix(y))
            exact = np.sum(y) / np.prod(y)
            rel_err = abs(det_val - exact) / exact
            max_rel_err = max(max_rel_err, rel_err)
    assert max_rel_err < 1e-11, f"Kirchhoff mismatch: {max_rel_err}"
    print(f"[PASS] Kirchhoff path-Laplacian determinant (H=3..8, 150 trials): max rel err = {max_rel_err:.2e}")


def check_tent_bump_l2():
    rng = np.random.default_rng(71)
    max_err = 0.0
    xs = np.linspace(-1.0, 1.0, 20001)
    dx = xs[1] - xs[0]
    for _ in range(20):
        t1 = rng.uniform(-0.4, 0.1)
        d1 = rng.uniform(0.05, 0.2)
        d2 = rng.uniform(0.05, 0.2)
        a2 = rng.uniform(-1.0, 1.0)
        d = d1 + d2
        a1 = -a2 * d2 / d
        a3 = -a2 * d1 / d
        vals = (
            a1 * np.maximum(xs - t1, 0.0)
            + a2 * np.maximum(xs - (t1 + d1), 0.0)
            + a3 * np.maximum(xs - (t1 + d), 0.0)
        )
        num_l2 = np.trapezoid(vals**2, xs)
        exact_l2 = (a2**2 * d1**2 * d2**2) / (3.0 * d)
        max_err = max(max_err, abs(num_l2 - exact_l2))
    assert max_err < 1e-7, f"Tent bump L2 mismatch: {max_err}"
    print(f"[PASS] 3-knot triangular bump L^2 formula (20 trials): max abs err = {max_err:.2e}")


def check_scale_free_integral_convergence():
    rng = np.random.default_rng(123)
    N = 1_500_000
    # H = 3 exact analytic value of J_3 = int_{y1,y2>0, |a2|<=1, K_bump<=1} dy1 dy2 da2 / (y1+y2)
    # Using y1 = u*Y, y2 = (1-u)*Y: a2^2 u^2 (1-u)^2 Y^3 <= 3 -> Y <= (3/(a2^2 u^2 (1-u)^2))^(1/3)
    # Wait: with |a1|, |a3| <= 1 automatically satisfied when |a2| <= 1, check convergence of H=4:
    u = rng.uniform(-3.0, 5.0, size=(N, 3))
    y = 10.0**u
    y1, y2, y3 = y[:, 0], y[:, 1], y[:, 2]
    Y = y1 + y2 + y3
    w_y = y1 * y2 * y3 * (8.0 * math.log(10.0)) ** 3
    a2 = rng.uniform(-1.0, 1.0, size=N)
    a3 = rng.uniform(-1.0, 1.0, size=N)
    a4 = -(y1 * a2 + (y1 + y2) * a3) / Y
    a1 = -(a2 + a3 + a4)
    mask = (np.abs(a1) <= 1.0) & (np.abs(a4) <= 1.0)
    z1 = a1 * y1
    z2 = z1 + (a1 + a2) * y2
    L2sq = (z1**2 * y1 + (z1**2 + z1 * z2 + z2**2) * y2 + z2**2 * y3) / 3.0
    w = (w_y * 4.0 / Y) * mask / N
    vals = [float(np.sum(w[(L2sq <= 1.0) & (Y <= R)])) for R in [10.0, 1e2, 1e3, 1e4, 1e5]]
    assert vals[-1] < 1.05 * vals[-2], f"J_4 tail did not stabilize: {vals}"
    print(f"[PASS] Truncated J_4(R) estimates: R=10..1e5 -> {[round(v, 2) for v in vals]}")


def cluster_lambda(r, k):
    if k == 0:
        return 0.0
    if k == 1:
        return 0.5
    if k == 2:
        return 1.0
    return (r + 1) / 2.0 + r * (k - 2) / 3.0


def check_phase_diagram():
    # r = 1: single cluster strictly optimal for H = 3..12
    for H in range(3, 13):
        single = 0.5 + cluster_lambda(1, H)
        reg = (H + 1) / 2.0
        assert abs(single - (2 * H + 5) / 6.0) < 1e-12
        assert single < reg - 1e-12
        for k1 in range(1, H):
            k2 = H - k1
            split2 = 0.5 + cluster_lambda(1, k1) + cluster_lambda(1, k2)
            assert split2 >= single + 1.0 / 6.0 - 1e-12
    # r >= 2: regular stratum strictly beats every cluster of size k >= 3 by >= 2/3
    for r in range(2, 10):
        for k in range(3, 15):
            gap = cluster_lambda(r, k) - k / 2.0
            assert gap >= 2.0 / 3.0 - 1e-12, f"Unexpected gap at r={r}, k={k}: {gap}"
    print("[PASS] (r, H) candidate weights compared for r=1..9, H=3..14")


def check_second_moment_concentration():
    # Exact analytical bound check for Var(A_n) <= (delta_n / T) * exp(C_b^2 * n * delta_n^3)
    C_b = 0.5
    T = 0.25
    kappa = (1.0 / (6.0 * C_b**2)) ** (1.0 / 3.0)
    bounds = []
    for n in [10**6, 10**9, 10**12, 10**15, 10**18]:
        delta = kappa * (math.log(n) / n) ** (1.0 / 3.0)
        b = (delta / T) * math.exp(C_b**2 * n * delta**3)
        bounds.append((n, b))
    assert bounds[-1][1] < bounds[0][1] and bounds[-1][1] < 0.02
    print(f"[PASS] Moving-bump overlap variance decay: " + ", ".join(f"n=1e{int(math.log10(n))}: {b:.4f}" for n, b in bounds))


if __name__ == "__main__":
    check_kirchhoff_determinant()
    check_tent_bump_l2()
    check_scale_free_integral_convergence()
    check_phase_diagram()
    check_second_moment_concentration()
    print("ALL MAIS-O71 NUMERICAL CHECKS PASSED.")
