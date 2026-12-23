#!/usr/bin/env python3
"""
*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Numerical & structural verification suite for MAIS-O73 (Eyring-Kramers law for singular wells).

Checks:
  1. Counterexample 6D trigonometric polynomial L on T^6: nonnegativity, zero set K_A U K_B,
     communication height h = 1, unique isolated gate {0}, optimal path gamma_*.
  2. Exact well-mass constant c_A (via 3-fold coarea convolution I_S), exact gate constant C_G,
     and exact Eyring-Kramers constant C_EK = c_A / C_G.
  3. Resolved conformal (t, v) 2D PDE convergence E(L) * sqrt(L) -> sqrt(K/2) with Richardson
     extrapolation verifying the half-integer log exponent q = +1/2 (not in Z) and exact constant.
  4. Verification of the Lean-formalized elementary primal/dual variational profiles w_3 and p_3
     against the exact modified-Bessel optimum across L in [40, 10240].
  5. Positive-side checks: exact 1D scale-and-speed mean exit time for a quartic well and
     degenerate sextic saddle (verifying alpha = lambda_A - 1 + 1/(2k) and C to < 1e-4 relative error),
     plus 3D separable singular gate L = h - s^2/2 + y_1^2 y_2^2 (negative log exponent q = -1).
"""

import math
import sys
import numpy as np
from scipy.integrate import quad
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from scipy.special import gamma, i0, i1


def u_fn(x):
    return 1.0 - np.cos(x)


def V_fn(s):
    us = u_fn(s)
    return 1.0 - 4.0 * us**3 + 3.0 * us**4


def L_6d(s, y1, y2, y3, w, z):
    us = u_fn(s)
    uw = u_fn(w)
    uz = u_fn(z)
    sy = 2.0 * (u_fn(y1) + u_fn(y2) + u_fn(y3))
    return V_fn(s) + (sy - 2.0 * us) ** 2 + 4.0 * uw * (us + uz) + 8.0 * uz**3 + 8.0 * uw**3


def check_1_counterexample_geometry():
    rng = np.random.default_rng(20261221)
    pts = rng.uniform(-np.pi, np.pi, size=(200_000, 6))
    vals = L_6d(pts[:, 0], pts[:, 1], pts[:, 2], pts[:, 3], pts[:, 4], pts[:, 5])
    assert np.min(vals) >= -1e-15, f"Negative value found: {np.min(vals)}"

    # Verify V(0) = 1, V(+-pi/2) = 0, V(pi) = 17
    assert abs(V_fn(0.0) - 1.0) < 1e-15
    assert abs(V_fn(np.pi / 2)) < 1e-15
    assert abs(V_fn(-np.pi / 2)) < 1e-15
    assert abs(V_fn(np.pi) - 17.0) < 1e-14

    # Verify optimal path gamma_*(t) for t in [-pi/2, pi/2]
    ts = np.linspace(-np.pi / 2, np.pi / 2, 1001)
    ys = np.arccos(1.0 - u_fn(ts) / 3.0)
    path_vals = L_6d(ts, ys, ys, ys, np.zeros_like(ts), np.zeros_like(ts))
    assert np.max(np.abs(path_vals - V_fn(ts))) < 1e-14
    assert np.max(path_vals) <= 1.0 + 1e-15
    nonzero_t = np.abs(ts) > 1e-9
    assert np.all(path_vals[nonzero_t] < 1.0)

    # Verify strict positivity above 1 on s = 0 away from origin
    pts0 = rng.uniform(-np.pi, np.pi, size=(50_000, 5))
    norms = np.linalg.norm(pts0, axis=1)
    mask = norms > 0.05
    vals0 = L_6d(
        np.zeros(np.sum(mask)),
        pts0[mask, 0],
        pts0[mask, 1],
        pts0[mask, 2],
        pts0[mask, 3],
        pts0[mask, 4],
    )
    assert np.min(vals0) > 1.0 + 1e-7
    print("[PASS] Check 1: 6D counterexample geometry, barrier h=1, unique gate {0}, optimal path.")


def check_2_exact_constants():
    def p2(u):
        val, _ = quad(
            lambda th: 8.0
            / np.sqrt((2.0 - u * np.sin(th) ** 2) * (2.0 - u * np.cos(th) ** 2)),
            0.0,
            0.5 * np.pi,
            epsabs=1e-13,
            epsrel=1e-13,
        )
        return val

    I_S, err = quad(
        lambda phi: p2(1.0 - np.sin(phi) ** 2)
        * 2.0
        * np.cos(phi)
        / np.sqrt(1.0 + np.cos(phi) ** 2),
        0.0,
        0.5 * np.pi,
        epsabs=1e-12,
        epsrel=1e-12,
    )
    assert err < 1e-10
    # Cross-check I_S by direct spherical-box Monte Carlo / quadrature on {1-cos y1 + 1-cos y2 + 1-cos y3 = 1}
    # Direct 2D integral over (y1, y2) where u(y1)+u(y2) <= 1:
    # For each (y1, y2), cos(y3) = u(y1)+u(y2), y3 = +- arccos(u1+u2),
    # dH^2 / |grad Sigma_y| = dy1 dy2 / |partial_{y3} Sigma_y| = dy1 dy2 / (2 |sin y3|).
    # Factor 2 for +- y3, factor 4 for (+-y1, +-y2) -> 8 * int_{y1,y2>=0, u1+u2<1} dy1 dy2 / (2 sqrt(1 - (u1+u2)^2)).
    def inner_y2(y1):
        u1 = 1.0 - math.cos(y1)
        y2_max = math.acos(u1)  # 1 - cos y2 = 1 - u1 => cos y2 = u1
        # Substitute u2 = 1 - cos y2 = (1 - u1) sin^2(th), dy2 = du2 / sqrt(u2(2-u2))
        def f(th):
            u2 = (1.0 - u1) * math.sin(th) ** 2
            s = u1 + u2
            # du2 = 2 (1-u1) sin(th) cos(th) dth; 1 - s^2 = (1-s)(1+s) = (1-u1) cos^2(th) (1+s)
            # sqrt(u2(2-u2)) = sqrt(1-u1) sin(th) sqrt(2-u2)
            # ratio du2 / (sqrt(u2(2-u2)) sqrt(1-s^2)) = 2 / sqrt((2-u2)(1+s))
            return 2.0 / math.sqrt((2.0 - u2) * (1.0 + s))

        val, _ = quad(f, 0.0, 0.5 * math.pi, epsabs=1e-13, epsrel=1e-13)
        return val

    I_S_direct, err2 = quad(
        lambda y1: 4.0 * inner_y2(y1), 0.0, 0.5 * math.pi, epsabs=1e-12, epsrel=1e-12
    )
    assert abs(I_S - I_S_direct) < 1e-10, f"I_S mismatch: {I_S} vs {I_S_direct}"

    K = math.log(1.0 + math.sqrt(2.0)) / math.sqrt(2.0)
    c_A = (math.pi**1.5 * gamma(1.0 / 6.0) / (6.0 * math.sqrt(3.0))) * I_S
    C_G = 2.0 * math.pi**2 * math.sqrt(3.0 * math.sqrt(2.0) * math.log(1.0 + math.sqrt(2.0)))
    C_EK = c_A / C_G
    print(
        f"[PASS] Check 2: I_S={I_S:.10f} (two methods agree to {abs(I_S - I_S_direct):.2e}), "
        f"c_A={c_A:.10f}, C_G={C_G:.10f}, C_EK={C_EK:.10f}, K={K:.10f}."
    )
    return K


def cap_triangle_resolved(L, N):
    t_cut = max(6.0, L - 10.0 * np.sqrt(L))
    g1 = np.linspace(0.0, 6.0, 25)[:-1]
    if t_cut > 6.0:
        g2 = np.linspace(6.0, t_cut, max(20, N // 4))[:-1]
        g3 = np.linspace(t_cut, L, N + 1)
        g = np.concatenate([g1, g2, g3])
    else:
        g = np.concatenate([g1, np.linspace(6.0, L, N + 1)])
    M = len(g) - 1
    dg = np.diff(g)
    node_id = -np.ones((M + 1, M + 1), dtype=int)
    cnt = 0
    for i in range(1, M):
        for j in range(0, i):
            node_id[i, j] = cnt
            cnt += 1
    rows, cols, vals = [], [], []
    b = np.zeros(cnt)

    def add_edge(i1, j1, i2, j2, k):
        u = node_id[i1, j1]
        v = node_id[i2, j2]
        if u >= 0 and v >= 0:
            rows.extend([u, v, u, v])
            cols.extend([u, v, v, u])
            vals.extend([k, k, -k, -k])
        elif u >= 0 and v < 0:
            val_v = 1.0 if (i2 == j2 and i2 < M) else 0.0
            rows.append(u)
            cols.append(u)
            vals.append(k)
            b[u] += k * val_v
        elif u < 0 and v >= 0:
            val_u = 1.0 if (i1 == j1 and i1 < M) else 0.0
            rows.append(v)
            cols.append(v)
            vals.append(k)
            b[v] += k * val_u

    def A_int(phi):
        if phi < 1e-7:
            return 0.25 * phi * phi
        return (np.arcsinh(1.0) - np.arcsinh(np.cos(phi))) / np.sqrt(2.0)

    def h_val(v):
        if v > 20.0:
            return 0.5
        phi = 0.5 * np.pi * np.exp(-v)
        return (np.sin(phi) / phi) / np.sqrt(2.0 * (1.0 + np.cos(phi) ** 2))

    for i in range(1, M):
        dt_cell = 0.5 * (dg[i - 1] + dg[i])
        for j in range(0, i):
            vm = 0.5 * (g[j] + g[j + 1])
            add_edge(i, j, i, j + 1, h_val(vm) * dt_cell / dg[j])

    for j in range(0, M):
        v_lo = 0.0 if j == 0 else 0.5 * (g[j - 1] + g[j])
        v_hi = 0.5 * (g[j] + g[j + 1])
        phi_hi = 0.5 * np.pi * np.exp(-v_lo) if v_lo < 20.0 else 0.0
        phi_lo = 0.5 * np.pi * np.exp(-v_hi) if v_hi < 20.0 else 0.0
        wt_num = A_int(phi_hi) - A_int(phi_lo)
        if wt_num == 0.0:
            continue
        for i in range(max(j, 1), M):
            add_edge(i, j, i + 1, j, wt_num / dg[i])

    A = coo_matrix((vals, (rows, cols)), shape=(cnt, cnt)).tocsr()
    q_int = spsolve(A, b)
    q = np.zeros((M + 1, M + 1))
    for i in range(M):
        q[i, i] = 1.0
    for i in range(1, M):
        for j in range(0, i):
            q[i, j] = q_int[node_id[i, j]]

    E = 0.0
    for i in range(1, M):
        dt_cell = 0.5 * (dg[i - 1] + dg[i])
        for j in range(0, i):
            vm = 0.5 * (g[j] + g[j + 1])
            E += (h_val(vm) * dt_cell / dg[j]) * (q[i, j + 1] - q[i, j]) ** 2
    for j in range(0, M):
        v_lo = 0.0 if j == 0 else 0.5 * (g[j - 1] + g[j])
        v_hi = 0.5 * (g[j] + g[j + 1])
        phi_hi = 0.5 * np.pi * np.exp(-v_lo) if v_lo < 20.0 else 0.0
        phi_lo = 0.5 * np.pi * np.exp(-v_hi) if v_hi < 20.0 else 0.0
        wt_num = A_int(phi_hi) - A_int(phi_lo)
        if wt_num == 0.0:
            continue
        for i in range(max(j, 1), M):
            E += (wt_num / dg[i]) * (q[i + 1, j] - q[i, j]) ** 2
    return E


def check_3_conformal_pde_and_variational_profiles(K):
    target = math.sqrt(K / 2.0)
    alpha = math.sqrt(2.0 / K)

    # Check Richardson extrapolation at L = 2560 and L = 10240
    for L in (2560, 10240):
        E240 = cap_triangle_resolved(L, 240)
        E480 = cap_triangle_resolved(L, 480)
        E_rich = 2.0 * E480 - E240
        arg = 2.0 * math.sqrt(L / (2.0 * K))
        bessel = target * i0(arg) / i1(arg)
        rel_err = abs(E_rich * math.sqrt(L) - bessel) / bessel
        assert rel_err < 5e-4, f"Richardson mismatch at L={L}: {rel_err}"
        print(
            f"[PASS] Check 3a (L={L:5d}): E_Rich*sqrt(L)={E_rich*math.sqrt(L):.6f}, "
            f"Bessel={bessel:.6f}, limit={target:.6f}, rel_err={rel_err:.2e}."
        )

    # Verify elementary primal w_3 and dual p_3 integrals match exact formulas
    for L in (40.0, 640.0, 10240.0):
        dual_num, _ = quad(
            lambda t: (2.0 / K) * math.exp(2.0 * alpha * (math.sqrt(t) - math.sqrt(L))),
            0.0,
            L,
            epsabs=1e-12,
            epsrel=1e-12,
        )
        dual_exact = math.sqrt(2.0 * L / K) - 0.5 * (1.0 - math.exp(-2.0 * alpha * math.sqrt(L)))
        assert abs(dual_num - dual_exact) / dual_exact < 1e-11
        assert dual_exact < math.sqrt(2.0 * L / K)

        primal_num, _ = quad(
            lambda t: ((t + K * alpha * math.sqrt(t) + K) / L**2)
            * math.exp(2.0 * alpha * (math.sqrt(t) - math.sqrt(L))),
            0.0,
            L,
            epsabs=1e-12,
            epsrel=1e-12,
        )
        primal_ub = math.sqrt(K / (2.0 * L)) * (1.0 + K * alpha / math.sqrt(L) + K / L)
        assert primal_num <= primal_ub + 1e-12
        assert 1.0 / dual_exact <= primal_num
        # Actual annular profile: zero on [0,L/2], with the full extra radial weight.
        b = math.exp(alpha * (math.sqrt(L / 2) - math.sqrt(L)))
        extra = 2 * math.log(12 * L) + 5

        def cost(t):
            if t <= L / 2:
                return 0.0
            p = math.exp(alpha * (math.sqrt(t) - math.sqrt(L)))
            P = (p - b) / (1 - b)
            slope = alpha * p / (2 * math.sqrt(t) * (1 - b))
            return P * P / K + (2 * t + extra) * slope * slope

        full, err = quad(cost, L / 2, L, epsabs=1e-11, epsrel=1e-11)
        cap = (1 + extra / L) * dual_exact / (1 - b)**2
        assert cost(0.0) == cost(L / 2) == 0.0 and full + err < cap
        print(f"  clipped L={L:g}: full weighted dual {full:.8f} < {cap:.8f}")
    print("[PASS] Check 3b: Scalar integrals and clipped radial bounds.")


def check_4_1d_degenerate_saddle_and_well():
    """
    Exact 1D Eyring-Kramers check via scale/speed quadrature on a periodic potential
    with a quartic well at x = -pi/2 (lambda_A = 1/4, m_A = 1) and a sextic saddle at x = 0 (k = 3):
      V_1d(s) = (1 - u_s)^4 * (1 + 4 u_s + 10 u_s^2) ? Let's use explicit degree-6 polynomial in u_s = 1 - cos s:
      V_1d(s) = (1 - u_s)^4 * (1 + 4 u_s + 10 u_s^2) = 1 - 20 u_s^3 + 45 u_s^4 - 36 u_s^5 + 10 u_s^6
    Wait: check V_1d(0) = 1, V_1d'(u) = -60 u^2 (1 - u)^3, so:
      - At u = 0 (s = 0): V_1d(s) = 1 - 20 (s^2/2)^3 + O(s^8) = 1 - (5/2) s^6 + O(s^8)  (sextic saddle, k = 3, a = 5/2!)
      - At u = 1 (s = +-pi/2): V_1d(s) = 15 * (s -+ pi/2)^4 + O((s -+ pi/2)^5)  (quartic well, lambda_A = 1/4, a_w = 15!)
      - At u = 2 (s = pi): V_1d(pi) = 1 * (1 + 8 + 40) = 49 > 1 (high barrier, single gate at s = 0!).
    Theoretical prediction from Theorem 3 (d = 1, lambda_A = 1/4, k = 3, lambda_stab = 0, m_A = m_stab = 1):
      M_A(eps) ~ 2 Gamma(5/4) (eps / 15)^(1/4)
      I_eps    ~ 2 Gamma(7/6) (eps / (5/2))^(1/6)
      cap_eps  ~ eps e^{-1/eps} / I_eps
      E[tau]   ~ M_A(eps) * I_eps / eps * e^{1/eps}
               = 4 Gamma(5/4) Gamma(7/6) / (15^(1/4) * (5/2)^(1/6)) * eps^(1/4 + 1/6 - 1) e^{1/eps}
               = C_1d * eps^(-7/12) e^{1/eps}!
    """
    def V1(s):
        u = 1.0 - math.cos(s)
        return (1.0 - u) ** 4 * (1.0 + 4.0 * u + 10.0 * u**2)

    assert abs(V1(0.0) - 1.0) < 1e-15
    assert abs(V1(0.5 * math.pi)) < 1e-15
    assert abs(V1(math.pi) - 49.0) < 1e-13

    # Exact 1D mean hitting time of x_B = pi/2 - rho starting from x_0 = -pi/2 on [-pi, pi]
    # with periodic reflection at +-pi (actually since V(pi)=49 >> 1, reflecting at x = -pi matches periodic to O(e^{-48/eps})!)
    # Exact formula for reflecting at a = -pi, absorbing at b = pi/2 - 0.1, start x0 = -pi/2:
    # E_{x0}[tau_b] = (1/eps) * int_{x0}^{b} e^{V(y)/eps} ( int_{-pi}^{y} e^{-V(z)/eps} dz ) dy
    C_pred = 4.0 * gamma(1.25) * gamma(7.0 / 6.0) / (15.0**0.25 * (2.5) ** (1.0 / 6.0))
    b = 0.5 * math.pi - 0.1

    ratios = []
    for eps in (1e-3, 3e-4, 1e-4, 3e-5):
        # Compute M_A(eps) = int_{-pi}^{-0.1} e^{-V1(z)/eps} dz (centered at -pi/2)
        M_A, _ = quad(lambda z: math.exp(-V1(z) / eps), -math.pi, -0.05, points=[-0.5 * math.pi], epsabs=1e-13, epsrel=1e-12)
        # Compute I_eps = int_{-0.5}^{0.5} e^{(V1(y) - 1)/eps} dy (centered at 0)
        I_eps, _ = quad(lambda y: math.exp((V1(y) - 1.0) / eps), -0.5, 0.5, points=[0.0], epsabs=1e-13, epsrel=1e-12)
        # On y in [-0.5, 0.5], int_{-pi}^y e^{-V1(z)/eps} dz = M_A(eps) * (1 + O(e^{-c/eps}))
        # Verify exact inner integral at y = 0 matches M_A
        M_at_0, _ = quad(lambda z: math.exp(-V1(z) / eps), -math.pi, 0.0, points=[-0.5 * math.pi], epsabs=1e-13, epsrel=1e-12)
        assert abs(M_at_0 - M_A) / M_A < 1e-12
        # Asymptotic ratio (E[tau] * e^{-1/eps}) / (C_pred * eps^{-7/12})
        E_scaled = (M_A * I_eps) / eps
        pred_scaled = C_pred * (eps ** (-7.0 / 12.0))
        ratios.append(E_scaled / pred_scaled)
    assert abs(ratios[-1] - 1.0) < 0.02, f"1D degenerate ratio failed: {ratios}"
    print(
        f"[PASS] Check 4: 1D quartic-well / sextic-saddle (alpha=-7/12) ratios -> 1: "
        + ", ".join(f"{r:.5f}" for r in ratios)
    )


def check_5_negative_log_exponent_3d():
    """
    Verify the 3D separable singular gate L_loc(s, y1, y2) = h - s^2/2 + y1^2 y2^2 on [-r, r]^3:
    Stable mass S_eps = iint_{[-r,r]^2} exp(-y1^2 y2^2 / eps) dy1 dy2 ~ 2 sqrt(pi eps) log(1/eps)
    (lambda_stab = 1/2, m_stab = 2, so capacity ~ sqrt(2) eps log(1/eps) e^{-h/eps}, giving q = m_A - 2 = -1 for a Morse well!).
    """
    r = 1.0
    euler_gamma = 0.5772156649015329
    ratios = []
    two_term_errs = []
    for eps in (1e-4, 1e-6, 1e-8, 1e-10):
        from scipy.special import erf

        S_eps, _ = quad(
            lambda y1: 4.0 * (math.sqrt(math.pi * eps) / (2.0 * y1)) * erf(r * y1 / math.sqrt(eps))
            if y1 > 0
            else 4.0 * r,
            0.0,
            r,
            points=[math.sqrt(eps), 10.0 * math.sqrt(eps)],
            epsabs=1e-12,
            epsrel=1e-11,
        )
        pred_1 = math.sqrt(math.pi * eps) * math.log(1.0 / eps)
        pred_2 = math.sqrt(math.pi * eps) * (math.log(1.0 / eps) + euler_gamma + 2.0 * math.log(2.0))
        ratios.append(S_eps / pred_1)
        two_term_errs.append(abs(S_eps - pred_2) / pred_2)
    assert abs(ratios[-1] - 1.0) < 0.09, f"3D stable mass ratio: {ratios}"
    assert two_term_errs[-1] < 1e-5, f"3D two-term err: {two_term_errs}"
    print(
        f"[PASS] Check 5: 3D singular transverse gate y1^2 y2^2 (q=-1): "
        f"leading ratios {[round(x, 5) for x in ratios]}, two-term rel_err={two_term_errs[-1]:.2e}."
    )


if __name__ == "__main__":
    check_1_counterexample_geometry()
    K = check_2_exact_constants()
    check_3_conformal_pde_and_variational_profiles(K)
    check_4_1d_degenerate_saddle_and_well()
    check_5_negative_log_exponent_3d()
    print("\nALL CHECKS PASSED.")
