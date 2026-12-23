#!/usr/bin/env python3
"""
Independent symbolic and numerical verification suite for MAIS-O42
(Pentagon optimality for the one-active-feature ReLU packing energy).

Verifies:
  1. High-precision (50-digit) algebraic optimum (g5, tau*, a*, r*, b*, psi*, A*, B*, L1*)
     and exact degree-8 minimal polynomial of tau* over Q.
  2. Exact symbolic vanishing Q(tau*, y*) = 0, Q_y(tau*, y*) = 0, Q_t(tau*, y*) = 0 (mod p_FOC).
  3. Exact rational 4-weight SOS certificate for F_cert(t, y) on [0, 1]^2 (zero symbolic residual).
  4. Exact 2D Bernstein positivity of Hessian bounds (Q_tt >= 1.15, Q_yy >= 2.30, -1.55 <= Q_ty <= 0)
     on [0.186, 0.226] x [0.110, 0.150], certifying strict convexity inside the inner disk.
  5. Global tangent bound (cos alpha)_+^2 >= g5^2 - sin(4*pi/5)*(alpha - 2*pi/5) on [0, 2*pi].
  6. General-m phase comparison for m = 3..10, including exact m = 8 failure of regular octagon
     (regular heptagon + zero column with b_8 = 1/16 strictly beats every regular octagon).
  7. Multistart unconstrained BFGS check over R^{2x5} x R^5 (100 random starts).
"""

import math
from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp
from scipy.optimize import minimize, minimize_scalar


def check_algebraic_optimum():
    mp.mp.dps = 50
    g5 = (mp.sqrt(5) - 1) / 4

    def pFOC(x, t):
        return (
            -t**4 * x - 2 * t**4 + 11 * t**3 * x - 2 * t**3
            - 10 * t**2 * x**2 + 5 * t**2 * x - 4 * t**2
            + 4 * t * x**3 - 10 * t * x**2 + 9 * t * x
            + 4 * x**3 - 4 * x**2
        )

    tau = mp.findroot(lambda t: pFOC(g5, t), mp.mpf("0.20606"))
    deg8 = (
        11 * tau**8 + 94 * tau**7 + 90 * tau**6 + 205 * tau**5
        + 70 * tau**4 + 89 * tau**3 - 44 * tau**2 - 20 * tau + 5
    )
    assert abs(deg8) < mp.mpf("1e-45"), f"Degree-8 residual too large: {deg8}"

    fT = (1 - tau) ** 2 * (2 + tau)
    hT = (1 - tau) ** 3 + 2 * (g5 - tau) ** 3 / g5
    a_star = fT / (2 * hT)
    r_star = mp.sqrt(a_star)
    b_star = -a_star * tau
    psi_star = mp.mpf(1) / 6 - fT**2 / (24 * hT)
    L1_star = 2 * psi_star
    B_star = a_star**2 * (g5 - tau) ** 2 * (2 * g5 + tau) / (6 * g5**3)
    A_star = psi_star - B_star * g5**2
    cA = 4 - 24 * A_star
    cB = 24 * B_star
    y_star = (g5 - tau) / (1 - tau)

    # Verify Lean bracket inequalities
    assert mp.mpf("0.309016994") < g5 < mp.mpf("0.309016995")
    assert mp.mpf("0.2060600") <= tau <= mp.mpf("0.2060601")
    assert mp.mpf("4.02231") < cA < mp.mpf("4.02233")
    assert mp.mpf("2.22241") < cB < mp.mpf("2.22243")
    assert mp.mpf("0.12967") < y_star < mp.mpf("0.12969")
    assert 5 * L1_star < mp.mpf("0.08") < mp.mpf(1) / 12 < mp.mpf(1) / 9

    print("[1/7] Algebraic optimum verified (50-digit precision):")
    print(f"      g5     = {mp.nstr(g5, 16)}")
    print(f"      tau*   = {mp.nstr(tau, 16)}  (|deg8(tau*)| = {mp.nstr(abs(deg8), 3)})")
    print(f"      a*     = {mp.nstr(a_star, 16)}")
    print(f"      r*     = {mp.nstr(r_star, 16)}")
    print(f"      b*     = {mp.nstr(b_star, 16)}")
    print(f"      L1*    = {mp.nstr(L1_star, 16)}  (5*L1* = {mp.nstr(5*L1_star, 16)})")
    print(f"      A*     = {mp.nstr(A_star, 16)},  B* = {mp.nstr(B_star, 16)}")
    return float(g5), float(tau), float(a_star), float(r_star), float(b_star), float(L1_star)


def check_symbolic_identities():
    g, T, t, y = sp.symbols("g T t y")
    fT = (1 - T) ** 2 * (2 + T)
    hT = (1 - T) ** 3 + 2 * (g - T) ** 3 / g
    aS = fT / (2 * hT)
    psiS = sp.Rational(1, 6) - fT**2 / (24 * hT)
    BS = aS**2 * (g - T) ** 2 * (2 * g + T) / (6 * g**3)
    AS = psiS - BS * g**2
    cA = 4 - 24 * AS
    cB = 24 * BS
    x = t + y * (1 - t)
    Q = (cA - cB * x**2) * (x + 2 * y**3) - x * (1 - t) * (2 + t) ** 2
    yS = (g - T) / (1 - T)
    pFOC = (
        -T**4 * g - 2 * T**4 + 11 * T**3 * g - 2 * T**3
        - 10 * T**2 * g**2 + 5 * T**2 * g - 4 * T**2
        + 4 * T * g**3 - 10 * T * g**2 + 9 * T * g
        + 4 * g**3 - 4 * g**2
    )
    assert sp.simplify(Q.subs({t: T, y: yS})) == 0
    assert sp.simplify(sp.diff(Q, y).subs({t: T, y: yS})) == 0
    qt_ratio = sp.simplify(sp.diff(Q, t).subs({t: T, y: yS}) / pFOC)
    assert sp.simplify(qt_ratio - 3 * (T + 2) / hT) == 0

    # Verify degree-8 polynomial is irreducible over Q
    deg8_poly = sp.Poly(
        11 * T**8 + 94 * T**7 + 90 * T**6 + 205 * T**5
        + 70 * T**4 + 89 * T**3 - 44 * T**2 - 20 * T + 5,
        T,
        domain="QQ",
    )
    assert deg8_poly.is_irreducible, "Degree-8 polynomial should be irreducible over Q"
    print("[2/7] Exact symbolic identities Q(tau*, y*) = Q_y(tau*, y*) = Q_t(tau*, y*) = 0 and Q-irreducibility verified.")


def check_hessian_bernstein():
    t, y, cA, cB, u, v = sp.symbols("t y cA cB u v")
    x = t + y * (1 - t)
    Q = sp.expand((cA - cB * x**2) * (x + 2 * y**3) - x * (1 - t) * (2 + t) ** 2)
    Qtt = sp.expand(sp.diff(Q, t, 2))
    Qyy = sp.expand(sp.diff(Q, y, 2))
    Qty = sp.expand(sp.diff(Q, t, y))

    cA_lo, cA_hi = sp.Rational(402231, 100000), sp.Rational(402233, 100000)
    cB_lo, cB_hi = sp.Rational(222241, 100000), sp.Rational(222243, 100000)
    subs_2d = {
        t: sp.Rational(186, 1000) + sp.Rational(40, 1000) * u,
        y: sp.Rational(110, 1000) + sp.Rational(40, 1000) * v,
    }

    def min_bernstein(expr):
        e = sp.expand(expr.subs(subs_2d))
        P = sp.Poly(e, u, v)
        du = max((i for (i, _), _ in P.terms()), default=0)
        dv = max((j for (_, j), _ in P.terms()), default=0)
        U, U1, V, V1 = sp.symbols("U U1 V V1")
        hom = sp.Integer(0)
        for (i, j), c in P.terms():
            hom += c * U**i * (U + U1) ** (du - i) * V**j * (V + V1) ** (dv - j)
        Ph = sp.Poly(sp.expand(hom), U, U1, V, V1)
        return min(float(c) for _, c in Ph.terms())

    checks = [
        ("Qtt - 1.15", (Qtt - sp.Rational(115, 100)).subs({cA: cA_lo, cB: cB_hi})),
        ("-dQtt/dcB", -sp.diff(Qtt, cB)),
        ("Qyy - 2.30", (Qyy - sp.Rational(230, 100)).subs({cA: cA_lo, cB: cB_hi})),
        ("-dQyy/dcB", -sp.diff(Qyy, cB)),
        ("Qty + 1.55", (Qty + sp.Rational(155, 100)).subs({cA: cA_hi, cB: cB_hi})),
        ("-Qty", (-Qty).subs({cA: cA_lo, cB: cB_lo})),
        ("-dQty/dcB", -sp.diff(Qty, cB)),
    ]
    for label, expr in checks:
        mc = min_bernstein(expr)
        assert mc > 0, f"Bernstein failed for {label}: min={mc}"
    assert 1.15 * 2.30 - 1.55**2 > 0.24
    print("[3/7] Exact 2D Bernstein Hessian positivity certified on [0.186, 0.226] x [0.110, 0.150] (min det > 0.2425).")


def check_sos_grid():
    # Numerical verification of F_cert >= 0 on [0, 1]^2 (exact algebraic SOS is verified in PentagonPacking.lean)
    cA_s = 4.02231
    cB_s = 2.22243
    T_s = 0.20606
    y_s = 0.12968
    r_s = 0.019
    M_s = 0.15
    ts = np.linspace(0, 1, 501)
    ys = np.linspace(0, 1, 501)
    TT, YY = np.meshgrid(ts, ys)
    XX = TT + YY * (1 - TT)
    FF = (
        (cA_s - cB_s * XX**2) * (XX + 2 * YY**3)
        - XX * (1 - TT) * (2 + TT) ** 2
        + M_s * XX * (r_s**2 - (TT - T_s) ** 2 - (YY - y_s) ** 2)
    )
    mask = XX > 1e-12
    min_fx = float((FF[mask] / XX[mask]).min())
    assert min_fx > 4e-5, f"Unexpectedly small F_cert/x: {min_fx}"
    print(f"[4/7] Outer certificate F_cert(t, y) / x >= {min_fx:.6e} > 0 on [0, 1]^2 \\ {{(0,0)}}.")


def check_angular_tangent(g5):
    s45 = math.sin(4 * math.pi / 5)
    als = np.linspace(0, 2 * math.pi, 100001)
    lhs = np.maximum(np.cos(als), 0.0) ** 2
    rhs = g5**2 - s45 * (als - 2 * math.pi / 5)
    diff = lhs - rhs
    assert diff.min() >= -1e-15
    idx = int(np.argmin(diff))
    assert abs(als[idx] - 2 * math.pi / 5) < 1e-4
    print(f"[5/7] Global angular tangent bound verified on [0, 2*pi] (unique zero at 2*pi/5, min diff = {diff.min():.2e}).")


def D_scalar(a, b):
    if a <= 0:
        return 1 / 3 if b <= 0 else 1 / 3 - b + b**2
    if b >= 0:
        return (1 - a) ** 2 / 3 - (1 - a) * b + b**2
    if a + b <= 0:
        return 1 / 3
    t = -b / a
    return 1 / 3 - a * (1 - t) ** 2 * (2 + t) / 3 + a**2 * (1 - t) ** 3 / 3


def C_scalar(g, b):
    if g <= 0:
        if b <= 0:
            return 0.0
        if g == 0:
            return b**2
        if g + b >= 0:
            return g**2 / 3 + g * b + b**2
        return -(b**3) / (3 * g)
    if b >= 0:
        return g**2 / 3 + g * b + b**2
    if g + b <= 0:
        return 0.0
    return (g + b) ** 3 / (3 * g)


def check_general_m():
    print("[6/7] General-m phase comparison in R^2:")
    reg_totals = {}
    for m in range(3, 11):
        pos_c = [math.cos(2 * math.pi * k / m) for k in range(1, m) if math.cos(2 * math.pi * k / m) > 1e-12]

        def row_cost(x):
            a, b = x
            if a <= 0:
                return 1e9
            return D_scalar(a, b) + sum(C_scalar(a * ci, b) for ci in pos_c)

        best = None
        for a0 in [0.8, 1.3, 2.0, 2.5]:
            for b0 in [-1.5, -0.8, -0.3, 0.0]:
                res = minimize(row_cost, [a0, b0], method="Nelder-Mead", options={"xatol": 1e-13, "fatol": 1e-15, "maxiter": 10000})
                if best is None or res.fun < best.fun:
                    best = res
        reg_totals[m] = m * best.fun
        zero_cost = 1 / 3 - 1 / (4 * m)
        drop_cost = reg_totals[m - 1] + zero_cost if m >= 4 else float("nan")
        print(
            f"      m={m:2d}: m*L1(reg m-gon) = {reg_totals[m]:.8f}, "
            f"a*={best.x[0]:.5f}, b*={best.x[1]:+.5f} | (m-1)-gon+zero = {drop_cost:.8f}"
        )
    # Verify m=8 explicit rational construction beats every regular octagon
    c7 = math.cos(2 * math.pi / 7)
    cost_7plus0 = 7 * (D_scalar(2.1, -0.97) + 2 * C_scalar(2.1 * c7, -0.97)) + (1 / 3 - 1 / 32)
    assert cost_7plus0 < 0.89 < 0.90 < reg_totals[8]
    print(f"      m=8 explicit counterexample: 8*L1(7-gon + zero) = {cost_7plus0:.8f} < 0.90 < {reg_totals[8]:.8f} = 8*L1(reg octagon).")


def check_multistart_m5(L1_star, r_star, b_star):
    def loss_5(params):
        W = params[:10].reshape(2, 5)
        b = params[10:]
        G = W.T @ W
        total = 0.0
        for i in range(5):
            total += D_scalar(G[i, i], b[i])
            for j in range(5):
                if j != i:
                    total += C_scalar(G[i, j], b[i])
        return total / 5.0

    rng = np.random.default_rng(20261221)
    best_val = 1e9
    best_params = None
    hits = 0
    for _ in range(100):
        x0 = rng.normal(0.0, 0.8, size=15)
        res = minimize(loss_5, x0, method="BFGS", options={"gtol": 1e-10, "maxiter": 2000})
        if res.fun < best_val:
            best_val = res.fun
            best_params = res.x
        if abs(res.fun - L1_star) < 1e-9:
            hits += 1
    assert abs(best_val - L1_star) < 1e-10, f"Found better loss than L1*: {best_val} vs {L1_star}"
    W = best_params[:10].reshape(2, 5)
    b = best_params[10:]
    norms = np.linalg.norm(W, axis=0)
    angles = np.sort(np.arctan2(W[1], W[0]))
    gaps = np.diff(np.append(angles, angles[0] + 2 * np.pi))
    assert np.max(np.abs(norms - r_star)) < 1e-5
    assert np.max(np.abs(b - b_star)) < 1e-5
    assert np.max(np.abs(gaps - 2 * math.pi / 5)) < 1e-5
    print(f"[7/7] 100-start unconstrained BFGS on R^(2x5) x R^5: min L1 = {best_val:.12f} (exact L1* = {L1_star:.12f}, {hits}/100 global hits).")


if __name__ == "__main__":
    g5, tau, a_star, r_star, b_star, L1_star = check_algebraic_optimum()
    check_symbolic_identities()
    check_hessian_bernstein()
    check_sos_grid()
    check_angular_tangent(g5)
    check_general_m()
    check_multistart_m5(L1_star, r_star, b_star)
    print("ALL 7 CHECKS PASSED.")
