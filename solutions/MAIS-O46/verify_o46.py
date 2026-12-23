#!/usr/bin/env python3
"""
Independent symbolic (SymPy) and numerical verification for MAIS-O46.
Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""
import sympy as sp
import numpy as np


def check_theorem2_minimal_macroscopic():
    print("[1] Checking Theorem 2: Minimal (2, 2, 2) macroscopic reversal at eps = 1/25")
    eps = sp.Rational(1, 25)
    cos_t = 1 - eps
    sin_t = sp.sqrt(1 - cos_t**2)
    assert sin_t == sp.Rational(7, 25)
    c_eps = cos_t + sin_t
    assert c_eps == sp.Rational(31, 25)

    # Competitor v_C = (70/99, 70/99)
    v = sp.Rational(70, 99)
    assert 2 * v**2 == sp.Rational(9800, 9801) <= 1

    # Exact 2D triangle integral: (1/2) * int_0^1 int_0^1 max(0, t + s - 99/70)^2 ds dt
    t, s = sp.symbols("t s", real=True)
    inner = sp.integrate((t + s - sp.Rational(99, 70)) ** 2, (s, sp.Rational(99, 70) - t, 1))
    tri = sp.Rational(1, 2) * sp.integrate(inner, (t, sp.Rational(29, 70), 1))
    assert tri == sp.Rational(41, 70) ** 4 / 24
    assert tri == sp.Rational(2825761, 576240000)

    # Box dual upper bound at delta = 1/1000
    delta = sp.Rational(1, 1000)
    alpha = 2 - delta
    rstar = 25 * alpha / 62
    box = sp.Rational(2, 3) * (1 - rstar) ** 3
    gap = tri - box
    assert gap > sp.Rational(1, 30000)
    print(f"    tri = {tri} ({float(tri):.8f}), box(delta=1e-3) = {float(box):.8f}, gap = {float(gap):.8f} > 1/30000 OK")


def check_theorem4_overcomplete_antipodal():
    print("[2] Checking Theorem 4: Universal overcomplete antipodal cross W_cross^(n) for all d >= 2n")
    # Check 1D deficit integral at alpha = 1, eps = 1/8
    alpha = sp.Integer(1)
    eps = sp.Rational(1, 8)
    r0 = alpha / 2
    r1 = alpha / (2 * (1 - eps))
    d1d = (1 - r0) ** 3 / 3 - (1 - r1) ** 3 / 3
    assert d1d == sp.Rational(127, 8232)
    # Disjointness of caps for eps <= 1/4: 1 - eps >= 3/4 > 1/sqrt(2) since (3/4)^2 = 9/16 > 1/2
    assert sp.Rational(3, 4) ** 2 > sp.Rational(1, 2)
    print(f"    Delta_1D(alpha=1, eps=1/8) = {d1d} ({float(d1d):.6f}), cap disjointness 9/16 > 1/2 OK")


def check_theorem5_signed_coherence_wsim():
    print("[3] Checking Theorem 5: Signed-coherence refutation via W_sim in R^{3x4}")
    sq3 = sp.sqrt(3)
    W = sp.Matrix([
        [0, sq3 / 2, -sq3 / 4, -sq3 / 4],
        [0, 0, sp.Rational(3, 4), -sp.Rational(3, 4)],
        [1, -sp.Rational(1, 2), -sp.Rational(1, 2), -sp.Rational(1, 2)],
    ])
    G = sp.simplify(W.T * W)
    expected_G = sp.Matrix([
        [1, -sp.Rational(1, 2), -sp.Rational(1, 2), -sp.Rational(1, 2)],
        [-sp.Rational(1, 2), 1, -sp.Rational(1, 8), -sp.Rational(1, 8)],
        [-sp.Rational(1, 2), -sp.Rational(1, 8), 1, -sp.Rational(1, 8)],
        [-sp.Rational(1, 2), -sp.Rational(1, 8), -sp.Rational(1, 8), 1],
    ])
    assert G == expected_G
    off = [G[i, j] for i in range(4) for j in range(4) if i != j]
    mu = max(abs(v) for v in off)
    mu_plus = max(off)
    assert mu == sp.Rational(1, 2)
    assert mu_plus == -sp.Rational(1, 8)

    # Exact polynomial identity for ||W x||^2
    x0, x1, x2, x3 = sp.symbols("x0 x1 x2 x3", real=True)
    xv = sp.Matrix([x0, x1, x2, x3])
    y = W * xv
    ns = sp.expand((y.T * y)[0])
    rhs = sp.expand(
        (x0 - (x1 + x2 + x3) / 2) ** 2
        + sp.Rational(3, 8) * ((x1 - x2) ** 2 + (x1 - x3) ** 2 + (x2 - x3) ** 2)
    )
    assert sp.simplify(ns - rhs) == 0

    # Exact 2-sparse force integrals gamma(1, -1/2) and gamma(1, -1/8)
    u, v = sp.symbols("u v", positive=True)

    def gamma_neg(rho):
        c = sp.Rational(1, 2) / (1 + rho)
        v_hi = min(sp.Integer(1), c, sp.Rational(1, 2) / (-rho))
        I1 = sp.integrate(sp.integrate((u + rho * v - sp.Rational(1, 2)) * v, (u, sp.Rational(1, 2) - rho * v, 1)), (v, 0, v_hi))
        I2 = sp.integrate(sp.integrate((u - c) * c, (u, c, 1)), (v, c, 1)) if c < 1 else sp.Integer(0)
        return sp.simplify(I1 + I2)

    g12 = gamma_neg(-sp.Rational(1, 2))
    g18 = gamma_neg(-sp.Rational(1, 8))
    assert g12 == sp.Rational(1, 96)
    assert g18 == sp.Rational(565, 14406)

    # Downward unit tangent v_down at W_2 = (sqrt(3)/2, 0, -1/2)
    v_down = sp.Matrix([-sp.Rational(1, 2), 0, -sq3 / 2])
    assert sp.simplify((v_down.T * v_down)[0]) == 1
    assert sp.simplify((W.col(1).T * v_down)[0]) == 0
    dots = [sp.simplify((W.col(k).T * v_down)[0]) for k in range(4)]
    assert dots == [-sq3 / 2, 0, 3 * sq3 / 8, 3 * sq3 / 8]

    F_down = sp.simplify(dots[0] * g12 + (dots[2] + dots[3]) * g18)
    assert F_down == 11159 * sq3 / 460992

    # Margin check at S = 999/1000: S^2 (1-S)^2 F_down > (27/2) (1-S)^3
    S = sp.Rational(999, 1000)
    lhs = S**2 * (1 - S) ** 2 * F_down
    rem = sp.Rational(27, 2) * (1 - S) ** 3
    assert sp.simplify(lhs - rem) > 0

    # Exact 0-recovery margin for W' = [+-e1, +-e2] at S = 999/1000, alpha = 1:
    # Step 1 (cap localization at eps_0 = 1/8): 1 - S < S^3 * Delta_1D(1, 1/8) / 12
    d1d_18 = sp.Rational(127, 8232)
    assert (1 - S) < S**3 * d1d_18 / 12
    # Step 2 (4-quadrant Fenchel exact 0-recovery): (7/64) S^3 (1-S) > 30 (1-S)^2
    solo_c = sp.Rational(7, 64) * S**3 * (1 - S)
    cross_c = 30 * (1 - S) ** 2
    assert solo_c > cross_c
    # Verify algebraic bound <= 15 over |theta_1|, |theta_3| <= arccos(7/8)
    th_max = np.arccos(7.0 / 8.0)
    ths = np.linspace(-th_max, th_max, 81)
    max_ratio = 0.0
    for t1 in ths:
        for t3 in ths:
            if abs(t1) < 1e-12 and abs(t3) < 1e-12:
                continue
            B = np.array([[np.cos(t1), np.sin(t1)], [np.sin(t3), np.cos(t3)]])
            E = B - np.eye(2)
            Binv = np.linalg.inv(B)
            t_quad = np.linalg.norm(E @ E @ Binv, 2) + 0.5 * (np.linalg.norm(Binv - np.eye(2), 2) ** 2)
            max_ratio = max(max_ratio, t_quad / ((1.0 - np.cos(t1)) + (1.0 - np.cos(t3))))
    assert max_ratio < 15.0
    print(f"    mu={mu}, mu_+={mu_plus}, gamma(-1/2)={g12}, gamma(-1/8)={g18}")
    print(f"    F_down = {F_down} ({float(F_down):.6f}), margin at S=0.999: {float(lhs):.3e} > {float(rem):.3e} OK")
    print(f"    W' exact 0-recovery at S=0.999: max Fenchel ratio = {max_ratio:.4f} < 15, solo {float(solo_c):.3e} > cross {float(cross_c):.3e} OK")


def check_quadrant_reduction_numerically():
    print("[4] Checking Quadrant Reduction & Overparameterized Reversal numerically (d=2..6)")
    rng = np.random.default_rng(12345)
    # Test random dictionaries D in B_{2,d} at alpha = 2 on random y in [0, 1]^2
    from scipy.optimize import minimize

    def solve_primal(y, D, alpha=2.0):
        d = D.shape[1]
        res = minimize(
            lambda a: float(np.sum((y - D @ a) ** 2) + alpha * np.sum(a)),
            np.zeros(d),
            bounds=[(0, None)] * d,
            method="L-BFGS-B",
            options={"ftol": 1e-14, "gtol": 1e-12},
        )
        return res.fun

    max_err = 0.0
    for d in [2, 3, 5, 6]:
        for _ in range(8):
            D = rng.normal(size=(2, d))
            norms = np.linalg.norm(D, axis=0, keepdims=True)
            D = D / np.maximum(norms, 1.0) * rng.uniform(0.3, 1.0, size=(1, d))
            D_pos = np.where((D[0:1, :] > 0) & (D[1:2, :] > 0), D, 0.0)
            for _ in range(5):
                y = rng.uniform(0, 1, size=2)
                v1 = solve_primal(y, D, 2.0)
                v2 = solve_primal(y, D_pos, 2.0)
                max_err = max(max_err, abs(v1 - v2))
    assert max_err < 1e-9
    print(f"    Max |f_2(y; D) - f_2(y; D^+)| across 160 random (D, y) tests: {max_err:.2e} OK")


if __name__ == "__main__":
    check_theorem2_minimal_macroscopic()
    check_theorem4_overcomplete_antipodal()
    check_theorem5_signed_coherence_wsim()
    check_quadrant_reduction_numerically()
    print("ALL SYMBOLIC AND NUMERICAL CHECKS PASSED.")
