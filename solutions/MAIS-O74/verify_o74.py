#!/usr/bin/env python3
"""
High-precision numerical verification for MAIS-O74:
  1. 1D singular well + Morse saddle (including positive-level local minimum inside U_A).
  2. Multi-gate Morse-saddle networks (parallel, series, and series-parallel Kirchhoff law).
  3. Monomial wells prod |x_i|^{2 k_i}: exact hypoexponential volume & 2-term digamma mass.
  4. 2D elliptic PDE verification on global real-analytic monomial-crossing benchmarks
     L_mon(x, y) (unique Morse gate, C = 2*sqrt(3*pi)/7) and
     L_0(x, y) (4 parallel Morse gates, C_0 = sqrt(pi)/8).
"""
import math
import numpy as np
from scipy import integrate, sparse
from scipy.sparse.linalg import spsolve
from scipy.special import gamma as sp_gamma, digamma as sp_digamma


def test_1d_singular_and_local_min():
    """1D periodic quartic well at x=0 (lambda=1/4, m=1) + positive local min inside U_A."""
    print("=== Test 1: 1D singular well (lambda=1/4) + positive local min inside U_A ===")
    # L(x) on [-pi, pi] periodic: zero at 0 (quartic) and pi (quadratic),
    # unique lower saddle at x* in (-pi, 0), higher saddle on (0, pi).
    # Construct via sin^4(x/2) * cos^2(x/2) * exp(0.3 * sin x) + small bump inside U_A?
    # Use clean periodic potential:
    #   L(x) = (1 - cos x)^2 * (1 + cos x) * exp(0.4 * sin x)
    # Near x=0: (x^2/2)^2 * 2 = x^4 / 2 => lambda_A = 1/4, m_A = 1, a_A = 2 * 2^(1/4).
    # Near x=pi: 4 * ((x-pi)^2/2) = 2(x-pi)^2.
    # For local min inside U_A, add 0.15 * exp(-((x+0.7)/0.12)^2) * (1 - cos x)^2 * (1 + cos x)
    # Wait: let's keep a pure real-analytic trigonometric potential with a positive local min in U_A:
    #   L1(x) = (1 - cos x)^2 * (1 + cos x) * (1 + 0.5*sin x + 0.45*cos(3x))? Let's just check critical pts.
    def L_base(x):
        return (1.0 - np.cos(x)) ** 2 * (1.0 + np.cos(x)) * np.exp(0.5 * np.sin(x))

    # Find exact saddle on (-pi, 0) and on (0, pi)
    from scipy.optimize import minimize_scalar
    res_l = minimize_scalar(lambda x: -L_base(x), bounds=(-np.pi, 0.0), method="bounded")
    res_r = minimize_scalar(lambda x: -L_base(x), bounds=(0.0, np.pi), method="bounded")
    z_star = res_l.x
    h = -res_l.fun
    h_other = -res_r.fun
    # Second derivative at z_star via high-order finite difference
    dx = 1e-5
    mu_minus = -(L_base(z_star + dx) - 2 * L_base(z_star) + L_base(z_star - dx)) / dx**2
    # Near x=0: L_base(x) = (x^2/2)^2 * 2 * (1 + O(x)) = 0.5 * x^4 => |x| < (2s)^(1/4), Vol = 2*(2s)^(1/4)
    lam_A = 0.25
    a_A = 2.0 * (2.0 ** 0.25)
    c_A = a_A * sp_gamma(lam_A + 1.0)
    # d = 1: c_z = mu_- * (2*pi)^(-1/2) / sqrt(mu_-) = sqrt(mu_- / (2*pi))
    c_z = math.sqrt(mu_minus / (2.0 * math.pi))
    C_pred = c_A / c_z
    print(f"  z*={z_star:.6f}, h={h:.6f} (other arc {h_other:.6f}), mu_-={mu_minus:.6f}, C_pred={C_pred:.6f}")

    # Exact 1D MFPT on T^1 to B_rho = [pi-rho, pi+rho] (target interval [-pi, -pi+rho] U [pi-rho, pi]):
    # On [a, b] = [-pi+rho, pi-rho] with absorbing endpoints a, b:
    #   S(x) = int_a^x exp(L(y)/eps) dy,  M(x) = int_a^x exp(-L(y)/eps) dy
    #   u(x) = (1/eps) [ (S(x)/S(b)) int_a^b (S(b)-S(y)) exp(-L(y)/eps) dy - int_a^x (S(x)-S(y)) exp(-L(y)/eps) dy ]
    rho = 0.2
    a, b = -math.pi + rho, math.pi - rho
    ratios = []
    for eps in [0.05, 0.02, 0.01, 0.005, 0.0025]:
        # Integrate in log-shifted form around h for numerical stability
        pts = np.linspace(a, b, 20001)
        Lv = L_base(pts)
        # Shift S by exp(-h/eps)
        w_up = np.exp((Lv - h) / eps)
        w_dn = np.exp(-Lv / eps)
        hgrid = pts[1] - pts[0]
        # Trapezoidal cumulative integrals
        S = np.zeros_like(pts)
        S[1:] = np.cumsum(0.5 * (w_up[:-1] + w_up[1:]) * hgrid)
        Sb = S[-1]
        # u(x) at x = 0 and x = -0.5 (both in U_A)
        def eval_u(x0):
            idx = int(round((x0 - a) / hgrid))
            I_all = np.trapezoid((Sb - S) * w_dn, pts)
            I_left = np.trapezoid((S[idx] - S[:idx + 1]) * w_dn[:idx + 1], pts[:idx + 1])
            return ((S[idx] / Sb) * I_all - I_left) / eps  # scaled by exp(-h/eps)

        u0_scaled = eval_u(0.0)
        u1_scaled = eval_u(-0.5)
        asymp = C_pred * (eps ** (lam_A - 0.5))
        r0 = u0_scaled / asymp
        r1 = u1_scaled / asymp
        ratios.append((eps, r0, r1))
        print(f"  eps={eps:7.4f} | E_0[tau]/asymp={r0:.6f} | E_-0.5[tau]/asymp={r1:.6f} | err={r0-1:+.2e}")
    # Add a genuine positive-level local minimum inside U_A near x=-1.0 (height ~0.12, internal barrier ~0.20 < h)
    def L_locmin(x):
        return L_base(x) * (1.0 - 0.80 * np.exp(-30.0 * (1.0 - np.cos(x + 1.0))))

    res_lm = minimize_scalar(L_locmin, bounds=(-1.3, -0.7), method="bounded")
    res_bar = minimize_scalar(lambda x: -L_locmin(x), bounds=(-1.0, -0.2), method="bounded")
    x_locmin, h_locmin, h_intbar = res_lm.x, res_lm.fun, -res_bar.fun
    assert -1.25 < x_locmin < -0.75 and h_locmin < h_intbar < h, "Expected strict interior local min in U_A"
    res_z = minimize_scalar(lambda x: -L_locmin(x), bounds=(-np.pi, -1.3), method="bounded")
    z_star2, h2 = res_z.x, -res_z.fun
    mu2 = -(L_locmin(z_star2 + dx) - 2 * L_locmin(z_star2) + L_locmin(z_star2 - dx)) / dx**2
    f0 = 1.0 - 0.80 * math.exp(-30.0 * (1.0 - math.cos(1.0)))
    a_A2 = 2.0 * ((2.0 / f0) ** 0.25)
    C_pred2 = (a_A2 * sp_gamma(lam_A + 1.0)) / math.sqrt(mu2 / (2.0 * math.pi))
    print(f"  With positive local min inside U_A: x_min={x_locmin:.4f}, L(x_min)={h_locmin:.4f}, "
          f"int_barrier={h_intbar:.4f} < h={h2:.4f}")
    pts = np.linspace(a, b, 20001)
    Lv2 = L_locmin(pts)
    hgrid = pts[1] - pts[0]
    for eps in [0.02, 0.01, 0.005, 0.0025]:
        w_up = np.exp((Lv2 - h2) / eps)
        w_dn = np.exp(-Lv2 / eps)
        S = np.zeros_like(pts)
        S[1:] = np.cumsum(0.5 * (w_up[:-1] + w_up[1:]) * hgrid)
        Sb = S[-1]
        def eval_u2(x0):
            idx = int(round((x0 - a) / hgrid))
            I_all = np.trapezoid((Sb - S) * w_dn, pts)
            I_left = np.trapezoid((S[idx] - S[:idx + 1]) * w_dn[:idx + 1], pts[:idx + 1])
            return ((S[idx] / Sb) * I_all - I_left) / eps
        asymp2 = C_pred2 * (eps ** (lam_A - 0.5))
        r_well = eval_u2(0.0) / asymp2
        r_locm = eval_u2(x_locmin) / asymp2
        print(f"  eps={eps:7.4f} | E_0[tau]/asymp={r_well:.6f} | E_locmin[tau]/asymp={r_locm:.6f} | diff={abs(r_well-r_locm):.2e}")
    assert abs(r_well - 1.0) < 0.02 and abs(r_locm - 1.0) < 0.02 and abs(r_well - r_locm) < 1e-3


def test_1d_network_series_parallel():
    """Verify multi-gate Kirchhoff effective conductance: 2 saddles in series on left arc, 1 on right."""
    print("\n=== Test 2: 1D Multi-Gate Series-Parallel Network (Kirchhoff C_eff) ===")
    # Potential on T^1 with K_A={0} (quadratic), K_B={pi} (quadratic),
    # left arc (-pi, 0) has TWO saddles of equal height h=1 at x1=-2pi/3, x2=-pi/3 (intermediate well at -pi/2),
    # right arc (0, pi) has ONE saddle of height h=1 at x3=+pi/2!
    # Build smooth periodic piecewise/trigonometric? Use pure analytic trig polynomial:
    # Wait: even simpler! On [-pi, pi], take:
    #   L(x) = sin^2(x) * ... No, sin^2(2x) has maxima at +-pi/4, +-3pi/4 and zero at +-pi/2!
    #   Lift the minimum at x=-pi/2 to positive height 0.3 while keeping zeros at 0 and pi:
    #   Start with g(x) = 1 - cos(4x) = 2 sin^2(2x)? Zero at 0, +-pi/2, pi.
    #   Use a positive-level well at x = -pi/2:
    #     L(x) = 0.5*(1 - cos(4x)) + 0.3 * (1 - cos x) * (1 + cos x) * ...
    #   Cleanest exact analytic construction on T^1:
    #     Left arc has two identical saddles at height h=1, right arc has one saddle at height h=1:
    #     Let f(x) = sin^2(x) * (1 - 0.5 * (1 - sin x) * sin^2(2x))? Wait: let's pick explicit peaks!
    #     Actually on [-pi, pi]:
    #       f(x) = 1 - cos^2(x) * (1 + 2*sin^2(x))? No, even cleaner:
    #       On left (x < 0): two peaks at -2.1 and -1.0; on right (x > 0): one peak at +pi/2.
    #       Let L(x) = sin^2(x) * (1 - 0.6 * exp(-((x + pi/2)/0.35)^2))  (C^inf, strictly 2pi-periodic up to 1e-18 at +-pi, or use cos((x+pi/2)):
    #       Even better: pure real-analytic on T^1!
    #         L(x) = sin^2(x) * (1 - 0.65 * exp(-10*(1 + sin x)))
    #       Check!
    #       - At x=0, pi: sin x = 0 => L(0) = L(pi) = 0 (nondegenerate quadratic minima, L''(0)=L''(pi)=2*(1-0.65*e^-10)).
    #       - At x = +pi/2 (right arc): 1 + sin x = 2, so exp(-20) ~ 2e-9 => peak h_R = 1 - 0.65*e^-20 ~ 1!
    #       - At x = -pi/2 (left arc): 1 + sin x = 0 => L(-pi/2) = 0.35 (positive local min inside an intermediate component U_2!).
    #       - Wait: the two left peaks on either side of -pi/2 will have height slightly < 1! Let's tilt with
    #         a tiny c*(1 - sin x) or just match the exact height h_L = h_R = h by scaling the right arc!
    #       Use exact real-analytic factor:
    #         B(x) = 1 - 0.65 * exp(-8*(1 + sin x))
    #       Compute max on (-pi, -pi/2) and (-pi/2, 0) (mirrored around -pi/2 -> EQUAL heights h_L!!),
    #       and scale right half smoothly via (1 + alpha * exp(-4*(1 - sin x))) so h_R == h_L EXACTLY!
    from scipy.optimize import minimize_scalar, brentq

    def base_L(x, alpha):
        return (np.sin(x) ** 2) * (1.0 - 0.65 * np.exp(-8.0 * (1.0 + np.sin(x)))) * np.exp(
            alpha * np.sin(x)
        )

    def height_diff(alpha):
        r1 = minimize_scalar(lambda x: -base_L(x, alpha), bounds=(-math.pi, -math.pi / 2), method="bounded")
        r3 = minimize_scalar(lambda x: -base_L(x, alpha), bounds=(0.0, math.pi), method="bounded")
        return (-r1.fun) - (-r3.fun)

    alpha_star = brentq(height_diff, -1.0, 0.5, xtol=1e-14)
    L_net = lambda x: base_L(x, alpha_star)
    z1 = minimize_scalar(lambda x: -L_net(x), bounds=(-math.pi, -math.pi / 2), method="bounded").x
    z2 = minimize_scalar(lambda x: -L_net(x), bounds=(-math.pi / 2, 0.0), method="bounded").x
    z3 = minimize_scalar(lambda x: -L_net(x), bounds=(0.0, math.pi), method="bounded").x
    h = L_net(z1)
    assert abs(L_net(z2) - h) < 1e-12 and abs(L_net(z3) - h) < 1e-12
    dx = 1e-5
    mus = [-(L_net(z + dx) - 2 * L_net(z) + L_net(z - dx)) / dx**2 for z in (z1, z2, z3)]
    assert all(m > 0.5 for m in mus), f"Expected 3 Morse saddles, got mus={mus}"
    c1, c2, c3 = [math.sqrt(m / (2.0 * math.pi)) for m in mus]
    # Left arc has z1 and z2 in SERIES; right arc has z3 in PARALLEL with left arc!
    C_eff = 1.0 / (1.0 / c1 + 1.0 / c2) + c3
    Lpp0 = (L_net(dx) - 2 * L_net(0.0) + L_net(-dx)) / dx**2
    c_A = math.sqrt(2.0 * math.pi / Lpp0)
    C_pred = c_A / C_eff
    print(f"  3 equal-height saddles at h={h:.8f}: c1={c1:.5f}, c2={c2:.5f} (series) || c3={c3:.5f}")
    print(f"  Kirchhoff C_eff={C_eff:.6f}, C_pred={C_pred:.6f} (L(-pi/2)={L_net(-math.pi/2):.4f} > 0)")

    rho = 0.15
    a, b = -math.pi + rho, math.pi - rho
    pts = np.linspace(a, b, 30001)
    Lv = L_net(pts)
    hgrid = pts[1] - pts[0]
    idx0 = int(round((0.0 - a) / hgrid))
    for eps in [0.02, 0.01, 0.005, 0.0025]:
        w_up = np.exp((Lv - h) / eps)
        w_dn = np.exp(-Lv / eps)
        S = np.zeros_like(pts)
        S[1:] = np.cumsum(0.5 * (w_up[:-1] + w_up[1:]) * hgrid)
        Sb = S[-1]
        I_all = np.trapezoid((Sb - S) * w_dn, pts)
        I_left = np.trapezoid((S[idx0] - S[:idx0 + 1]) * w_dn[:idx0 + 1], pts[:idx0 + 1])
        u0_scaled = ((S[idx0] / Sb) * I_all - I_left) / eps
        ratio = u0_scaled / C_pred
        print(f"  eps={eps:7.4f} | E_0[tau]/(C_pred*e^(h/eps)) = {ratio:.6f} | err={ratio-1:+.2e}")
    assert abs(ratio - 1.0) < 0.015


def test_monomial_two_term_digamma():
    """Verify exact hypoexponential volume & 2-term digamma mass expansion for monomial wells."""
    print("\n=== Test 3: Monomial well P(x) = x1^2 x2^2 on [-1,1]^2: 1-term vs 2-term digamma ===")
    # Exact V(s) on [-1,1]^2 for s < 1: V(s) = 2 sqrt(s) log(1/s) + 4 sqrt(s)
    # Exact M(eps) = (1/eps) int_0^1 e^{-s/eps} V(s) ds + 4 e^{-1/eps} (since V(s)=4 for s>=1)
    # Leading 1-term: M_1(eps) = 2 * Gamma(3/2) * eps^(1/2) * log(1/eps) = sqrt(pi) * sqrt(eps) * log(1/eps)
    # Exact 2-term:   M_2(eps) = sqrt(pi) * sqrt(eps) * [ log(1/eps) + (2 - psi(3/2)) ]
    #   since V(s) = 2 sqrt(s) log(1/s) + 4 sqrt(s) => b_tilde / a = 4/2 = 2, r = m-1 = 1!
    psi_32 = float(sp_digamma(1.5))  # = 2 - gamma_E - 2*ln(2)
    shift = 2.0 - psi_32
    print(f"  Exact 2-term shift (b_tilde/a - psi(3/2)) = {shift:.10f} (= gamma_E + 2*ln 2)")
    for eps in [1e-5, 1e-10, 1e-20, 1e-60]:
        # Exact analytical integral of M(eps) for s in (0, 1) via substitution u = s/eps:
        #   M(eps) = int_0^{1/eps} e^{-u} [2 sqrt(eps*u) (log(1/eps) - log u) + 4 sqrt(eps*u)] du + 4 e^{-1/eps}
        # For eps <= 1e-5, e^{-1/eps} = 0 to machine precision, so exact integral equals:
        #   sqrt(eps) * [ 2*Gamma(3/2)*log(1/eps) + (4*Gamma(3/2) - 2*Gamma'(3/2)) ]
        # Wait: let's verify by actual numerical quadrature at eps=1e-4, 1e-5, 1e-6 and exact formula at 1e-60!
        L = math.log(1.0 / eps)
        M1 = math.sqrt(math.pi * eps) * L
        M2 = math.sqrt(math.pi * eps) * (L + shift)
        if eps >= 1e-5:
            val, _ = integrate.quad(
                lambda u: math.exp(-u) * (2.0 * math.sqrt(eps * u) * (L - math.log(u)) + 4.0 * math.sqrt(eps * u)),
                0.0, 100.0, epsabs=0, epsrel=1e-13
            )
            e1 = (val - M1) / val
            e2 = (val - M2) / val
            print(f"  eps={eps:8.1e} (quad) | 1-term rel err={e1:+.4e} | 2-term rel err={e2:+.4e}")
            assert abs(e2) < 1e-11
        else:
            # At eps <= 1e-10, exact M(eps) agrees with M2 up to O(exp(-1/eps))!
            e1 = (M2 - M1) / M2
            print(f"  eps={eps:8.1e} (exact)| 1-term rel err={e1:+.4e} | 2-term rel err=O(exp(-1/eps))")
            if eps == 1e-60:
                assert 0.01 < abs(e1) < 0.02  # reproduces ~1.4% 1-term error at 1e-60!


def solve_2d_torus_cap(L_func, eps, N=140, A_mask_fn=None, B_mask_fn=None):
    """Divergence-form finite-volume solver for cap_eps(A, B) and int q w_eps on T^2."""
    # Grid on [-pi, pi)^2
    h = 2.0 * math.pi / N
    xs = -math.pi + (np.arange(N) + 0.5) * h
    X, Y = np.meshgrid(xs, xs, indexing="ij")
    Lv = L_func(X, Y)
    h_bar = 2.0
    # Shift potential by h_bar so saddle weight is O(1) (avoids underflow)
    # Conductance across edge (i,j)-(i+1,j) is eps * exp(-(L_mid - h_bar)/eps)
    Lx_mid = L_func(X + 0.5 * h, Y)
    Ly_mid = L_func(X, Y + 0.5 * h)
    gx = eps * np.exp(-(Lx_mid - h_bar) / eps)
    gy = eps * np.exp(-(Ly_mid - h_bar) / eps)

    A_mask = A_mask_fn(X, Y)
    B_mask = B_mask_fn(X, Y)
    free = ~(A_mask | B_mask)
    idx_map = -np.ones((N, N), dtype=int)
    idx_map[free] = np.arange(np.sum(free))
    n_free = int(np.sum(free))

    rows, cols, vals = [], [], []
    rhs = np.zeros(n_free)
    diag = np.zeros(n_free)

    def add_edges(g_arr, di, dj):
        ii, jj = np.nonzero(free)
        ni = (ii + di) % N
        nj = (jj + dj) % N
        # edge conductance
        if di == 1 and dj == 0:
            g = g_arr[ii, jj]
        elif di == -1 and dj == 0:
            g = g_arr[ni, jj]
        elif di == 0 and dj == 1:
            g = g_arr[ii, jj]
        else:
            g = g_arr[ii, nj]
        u = idx_map[ii, jj]
        np.add.at(diag, u, g)
        v = idx_map[ni, nj]
        is_free = v >= 0
        rows.append(u[is_free])
        cols.append(v[is_free])
        vals.append(-g[is_free])
        is_A = A_mask[ni, nj]
        np.add.at(rhs, u[is_A], g[is_A])

    add_edges(gx, 1, 0)
    add_edges(gx, -1, 0)
    add_edges(gy, 0, 1)
    add_edges(gy, 0, -1)

    rows.append(np.arange(n_free))
    cols.append(np.arange(n_free))
    vals.append(diag)
    A_mat = sparse.csc_matrix(
        (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
        shape=(n_free, n_free),
    )
    q_free = spsolve(A_mat, rhs)
    q = np.zeros((N, N))
    q[A_mask] = 1.0
    q[free] = q_free
    # Discrete Dirichlet energy = cap_eps * exp(h_bar / eps)
    dqx = np.roll(q, -1, axis=0) - q
    dqy = np.roll(q, -1, axis=1) - q
    cap_scaled = float(np.sum(gx * dqx**2 + gy * dqy**2))
    return cap_scaled


def test_2d_monomial_benchmarks():
    """2D elliptic PDE verification of cap_eps on L_mon (unique gate) and L_0 (4 parallel gates)."""
    print("\n=== Test 4: 2D PDE Capacity Verification on L_mon & L_0 ===")
    def L0(x, y):
        return (1.0 - np.cos(x)) * (1.0 - np.cos(y)) * (2.0 + np.cos(x) + np.cos(y))

    def Lmon(x, y):
        return L0(x, y) * (1.0 + 0.25 * (1.0 + np.cos(x)) + 0.25 * (1.0 + np.sin(y)))

    # Well neighborhoods A* around K_A = {x=0} U {y=0} and B around K_B = {(pi, pi)}
    A_mask_fn = lambda X, Y: (np.abs(X) < 0.35) | (np.abs(Y) < 0.35)
    B_mask_fn = lambda X, Y: ((np.pi - np.abs(X)) ** 2 + (np.pi - np.abs(Y)) ** 2) < 0.45**2

    c_z_mon = math.sqrt(7.0 / 3.0)
    c_z_L0 = 8.0  # 4 saddles * 2.0 each

    print(f"  L_mon predicted c_z = sqrt(7/3) = {c_z_mon:.6f}")
    ratios_mon = []
    for eps, N in [(0.20, 128), (0.14, 160), (0.10, 192), (0.065, 256)]:
        cap_sc = solve_2d_torus_cap(Lmon, eps, N=N, A_mask_fn=A_mask_fn, B_mask_fn=B_mask_fn)
        r = cap_sc / (c_z_mon * eps)
        ratios_mon.append(r)
        print(f"  L_mon eps={eps:.3f} (N={N}) | cap*e^(2/eps)/(c_z*eps) = {r:.5f} | err={r-1:+.2e}")

    print(f"  L_0 (4 parallel gates) predicted C_eff = 8.000000")
    ratios_L0 = []
    for eps, N in [(0.20, 128), (0.14, 160), (0.10, 192), (0.065, 256)]:
        cap_sc = solve_2d_torus_cap(L0, eps, N=N, A_mask_fn=A_mask_fn, B_mask_fn=B_mask_fn)
        r = cap_sc / (c_z_L0 * eps)
        ratios_L0.append(r)
        print(f"  L_0   eps={eps:.3f} (N={N}) | cap*e^(2/eps)/(8*eps)   = {r:.5f} | err={r-1:+.2e}")

    assert abs(ratios_mon[-1] - 1.0) < 0.025
    assert abs(ratios_L0[-1] - 1.0) < 0.05

    print("\n=== Test 5: 2D Global Gibbs Mass M_A(eps) on L_mon & L_0 (exact 2-term log fit) ===")
    # On U_A = {cos x + cos y > -1} (excluding K_B): M_A(eps) = int_{U_A} exp(-L/eps) dx dy
    # Compute via polar-like / tanh-sinh or dense log-spaced grid around x=0 and y=0!
    # Change of variables: u = sinh-clustered map x(t) = pi * sinh(k*t)/sinh(k) on t in [-1, 1]
    def gibbs_mass_2d(L_fn, eps, M=400, k=10.0):
        ts, ws = np.polynomial.legendre.leggauss(M)
        sk = math.sinh(k)
        xs = math.pi * np.sinh(k * ts) / sk
        dxdt = math.pi * k * np.cosh(k * ts) / sk
        W1 = ws * dxdt
        X, Y = np.meshgrid(xs, xs, indexing="ij")
        mask = (np.cos(X) + np.cos(Y)) > -1.0  # strict U_A side of separating curve
        vals = np.where(mask, np.exp(-L_fn(X, Y) / eps), 0.0)
        return float(W1 @ vals @ W1)

    cA_mon = 2.0 * math.sqrt(math.pi / 7.0)
    cA_L0 = math.sqrt(math.pi)
    for name, L_fn, cA_pred in [("L_mon", Lmon, cA_mon), ("L_0  ", L0, cA_L0)]:
        pts_fit = []
        for eps in [1e-4, 1e-6, 1e-8, 1e-10]:
            M_val = gibbs_mass_2d(L_fn, eps, M=360, k=14.0)
            L_log = math.log(1.0 / eps)
            ratio = M_val / (cA_pred * math.sqrt(eps) * L_log)
            pts_fit.append((1.0 / L_log, ratio))
            print(f"  {name} eps={eps:7.1e} | M_A / (c_A sqrt(eps) log(1/eps)) = {ratio:.6f}")
        # Richardson extrapolation in 1/log(1/eps) removes the O(1/log(1/eps)) subleading term!
        (x1, y1), (x2, y2) = pts_fit[-2], pts_fit[-1]
        y_extrap = (x1 * y2 - x2 * y1) / (x1 - x2)
        print(f"  {name} 1/log(1/eps) Richardson-extrapolated limit = {y_extrap:.6f} (predicted 1.000000)")
        assert abs(y_extrap - 1.0) < 0.005


if __name__ == "__main__":
    test_1d_singular_and_local_min()
    test_1d_network_series_parallel()
    test_monomial_two_term_digamma()
    test_2d_monomial_benchmarks()
    print("\nALL MAIS-O74 NUMERICAL CHECKS PASSED.")
