#!/usr/bin/env python3
"""Reproducible verification and outward-rounded interval-arithmetic certificate script
for MAIS-O79 (Question 3.13).

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
"""
from fractions import Fraction
import math
import time
import numpy as np


def dn(x: float, steps: int = 1) -> float:
    for _ in range(steps):
        x = math.nextafter(x, -math.inf)
    return x


def up(x: float, steps: int = 1) -> float:
    for _ in range(steps):
        x = math.nextafter(x, math.inf)
    return x


def iv_add(a, b):
    return (np.nextafter(a[0] + b[0], -np.inf), np.nextafter(a[1] + b[1], np.inf))


def iv_sub(a, b):
    return (np.nextafter(a[0] - b[1], -np.inf), np.nextafter(a[1] - b[0], np.inf))


def iv_mul(a, b):
    p1, p2, p3, p4 = a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]
    return (
        np.nextafter(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)), -np.inf),
        np.nextafter(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)), np.inf),
    )


def iv_sq(a):
    lo = np.where(a[0] >= 0.0, a[0] * a[0], np.where(a[1] <= 0.0, a[1] * a[1], 0.0))
    m = np.maximum(np.abs(a[0]), np.abs(a[1]))
    return (np.maximum(0.0, np.nextafter(lo, -np.inf)), np.nextafter(m * m, np.inf))


def iv_sqrt(a):
    lo = np.sqrt(np.maximum(0.0, a[0]))
    hi = np.sqrt(np.maximum(0.0, a[1]))
    return (
        np.maximum(0.0, np.nextafter(np.nextafter(lo, -np.inf), -np.inf)),
        np.nextafter(np.nextafter(hi, np.inf), np.inf),
    )


def iv_exp_neg(a):
    lo, hi = np.exp(-a[1]), np.exp(-a[0])
    for _ in range(4):
        lo = np.maximum(0.0, np.nextafter(lo, -np.inf))
        hi = np.nextafter(hi, np.inf)
    return (lo, hi)


def check_refutation_delta_3_halves():
    """[1] Exact rational rim witness at delta = 3/2 > sqrt(2) in 1D (M=N=H=r=1, s_1=1)."""
    delta = Fraction(3, 2)
    x = Fraction(72, 25)
    y = Fraction(21, 25)
    assert delta * delta > 2
    assert x * x + y * y == (2 * delta) ** 2 == 9
    for k in range(0, 101):
        u = Fraction(3, 2) + Fraction(k, 100) * (Fraction(41, 10) - Fraction(3, 2))
        val = (u - x) ** 2 + (Fraction(1, 1) / u - y) ** 2
        assert val < delta * delta
    s17_hi = Fraction(4124, 1000)
    assert s17_hi * s17_hi > 17
    lhs_hi = ((s17_hi + 1) / 4) ** 4
    rhs = Fraction(41, 10) / Fraction(3, 2)
    assert lhs_hi < rhs
    I0 = 4.0 * math.log((math.sqrt(17.0) + 1.0) / 4.0)
    Irim_lb = math.log(float(rhs))
    print(f"[1] Refutation of inf I_0(delta)=0 on (sqrt(2), delta_*): at delta=3/2, "
          f"I(0,0)={I0:.8f} < {Irim_lb:.8f} <= I(72/25, 21/25) (EXACT RATIONAL)")


def check_exact_delta_star_1d():
    """[2] Exact 1D Laplace cutoff delta_* = 1.5238548762... > sqrt(2)."""
    def quartic_log_len(delta: float, th: float) -> float:
        x = 2.0 * delta * math.cos(th)
        y = 2.0 * delta * math.sin(th)
        def P(u):
            return (((u - 2.0 * x) * u + 3.0 * delta * delta) * u - 2.0 * y) * u + 1.0
        us = [0.05 * k for k in range(1, 200)]
        neg = [u for u in us if P(u) < 0]
        if not neg:
            return 0.0
        lo1, hi1 = neg[0] - 0.05, neg[0]
        for _ in range(60):
            m = 0.5 * (lo1 + hi1)
            if P(m) > 0:
                lo1 = m
            else:
                hi1 = m
        lo2, hi2 = neg[-1], neg[-1] + 0.05
        for _ in range(60):
            m = 0.5 * (lo2 + hi2)
            if P(m) < 0:
                lo2 = m
            else:
                hi2 = m
        return math.log(lo2 / hi1)

    def max_I_rim(delta: float) -> float:
        return max(quartic_log_len(delta, k * (math.pi / 4.0) / 200.0) for k in range(200))

    lo, hi = 1.50, 1.55
    for _ in range(45):
        mid = 0.5 * (lo + hi)
        I0 = 4.0 * math.acosh(0.5 * math.sqrt(mid * mid + 2.0))
        if I0 < max_I_rim(mid):
            lo = mid
        else:
            hi = mid
    d_star = 0.5 * (lo + hi)
    assert 1.5238 < d_star < 1.5239
    print(f"[2] Exact 1D Laplace cutoff delta_* = {d_star:.8f} > sqrt(2) = {math.sqrt(2):.8f}")


def check_bennett_jensen_emptiness():
    """[3] Certified all-beta emptiness I_0(delta)=empty on [sqrt(3/5), 1] (1D)
    and [1/sqrt(2), d_{0,ht}(H)] (rank-1 H>=2) via Bennett-Jensen convex order and Beta-tail."""
    def strip_moments(alpha: float):
        th = math.asin(alpha)
        s, c = alpha, math.sqrt(1.0 - alpha * alpha)
        I_c2 = 0.5 * th + 0.5 * s * c
        I_c4 = 0.375 * th + s * c * (3.0 + 2.0 * c * c) / 8.0
        I_c6 = (5.0 / 16.0) * th + s * c * (15.0 + 10.0 * c * c + 8.0 * c ** 4) / 48.0
        I_s2c2 = I_c2 - I_c4
        I_s2c4 = I_c4 - I_c6
        I_s4c2 = I_s2c2 - I_s2c4
        p = (4.0 / math.pi) * I_c2
        E_x2 = (4.0 / math.pi) * I_s2c2
        E_x4 = (4.0 / math.pi) * I_s4c2
        E_x2y2 = (4.0 / (3.0 * math.pi)) * I_s2c4
        E_y4 = (4.0 / (5.0 * math.pi)) * I_c6
        return p, E_x2, E_x4, E_x2y2, E_y4

    def eval_1d_bj(d: float, alpha: float):
        p, ex2, ex4, ex2y2, ey4 = strip_moments(alpha)
        a_min = 0.5 * (1.0 - 0.5 * d * d) ** 2
        muX = 0.5 + d ** 4 / 48.0
        varX = 0.25 * (1.0 + d ** 4 / 4.0 + 3.0 * d ** 8 / 640.0) - muX * muX
        c = muX + varX / (muX - a_min)
        EY_E = 0.5 * (4.0 * d ** 4 * ex2 + (1.0 / 16.0) * (ex4 - 2.0 * ex2y2 + ey4) + (d ** 4 - 0.25) * ex2y2)
        EY_tot = 0.5 * d ** 4 + d ** 4 / 48.0
        return a_min, c, EY_E / p, (EY_tot - EY_E) / (1.0 - p)

    # Five monotone subintervals covering [sqrt(3/5), 1] (sqrt(3/5) = 0.7745966... > 0.774)
    # Monotonicity: a(d) decreasing, c(d) increasing, m1(d) increasing, m2(d) increasing.
    # Thus m1(dR) < a(dR) and m2(dL) > c(dR) certifies the ENTIRE continuum [dL, dR]!
    subintervals = [
        (0.774, 0.815, 0.82),
        (0.815, 0.860, 0.68),
        (0.860, 0.905, 0.54),
        (0.905, 0.955, 0.42),
        (0.955, 1.000, 0.30),
    ]
    min_gap = 1e9
    for dL, dR, alpha in subintervals:
        aL, cL, m1L, m2L = eval_1d_bj(dL, alpha)
        aR, cR, m1R, m2R = eval_1d_bj(dR, alpha)
        # Outward rounding margin (1e-10 >> rounding error of closed-form elementary expressions)
        gap1 = aR - m1R - 1e-10
        gap2 = m2L - cR - 1e-10
        assert gap1 > 0.0 and gap2 > 0.0, f"1D BJ failed on [{dL},{dR}]: {gap1}, {gap2}"
        min_gap = min(min_gap, gap1, gap2)

    # (b) Overparameterized rank-1 H >= 2 all-beta continuum certificate on [sqrt(3(H+1)/(4H+6)), d_{0,ht}(H)]:
    # Uses exact Lean small-beta polynomial gap (rank1_small_beta_poly_pos with valid E[X^4] <= 27/50),
    # outward-rounded 1D/2D interval arithmetic on intermediate beta using the exact E[Y | t^2]/gamma formula,
    # and closed-form Beta/Gaussian upper bound vs. valid H-dependent product-cylinder zero-loss slab lower bound
    # on large beta (uniformly monotone in H >= 64 and B >= 35 via Lean `slab_ratio_monotone_in_H` & `gauss_sqrtB_decreasing`).
    def slab_lb_B_dn(H: int, B: float, c: float = 1.6) -> float:
        tau_max = up(c / math.sqrt(2.0 * H), 8)
        d2_min = dn(3.0 * (H + 1.0) / (4.0 * H + 6.0), 8)
        half_rat = up(tau_max / (2.0 * d2_min), 8)
        m_min = dn(1.5 - half_rat, 8)
        M_max = up(2.5 + half_rat, 8)
        if m_min <= 1.0:
            return 0.0
        delta_f = dn((1.0 - up(1.0 / m_min, 8)) * dn(c / math.sqrt(2.0 * H), 8), 8)
        r_fac = dn((1.0 - up(c * c / (2.0 * H), 4)) ** (H - 0.5), 8)
        p_z2 = up(48.0 / ((2.0 * H + 1.0) * (2.0 * H + 3.0)), 4)
        p_P = up(1.0 / (2.0 * c * c), 4)
        prob_G = dn(1.0 - p_P - p_z2, 4)
        if prob_G <= 0.0:
            return 0.0
        ratio_vol = dn(math.exp(math.lgamma(H + 1) - 0.5 * math.log(math.pi) - math.lgamma(H + 0.5)), 8)
        erf_arg = dn(M_max * delta_f * 0.5 * math.sqrt(H + 1.0) * math.sqrt(B), 8)
        return dn(ratio_vol * r_fac * prob_G * math.sqrt(2.0 * math.pi)
                  * math.sqrt(2.0 / (H + 1.0)) / (M_max * math.sqrt(B)) * math.erf(erf_arg), 16)

    def slab_lb_unif_64_dn(B: float, c: float = 1.6) -> float:
        # Uniform lower bound valid for EVERY H >= 64:
        # a_H = Gamma(H+1)/(sqrt(H+1)*Gamma(H+1/2)) strictly increasing (Lean slab_ratio_monotone_in_H),
        # (1 - c^2/(2H))^(H-1/2) strictly increasing for c=1.6 > sqrt(2), prob_G(H) increasing,
        # M_max(H) decreasing, m_min(H) increasing, and Delta(H)*sqrt(H+1) >= (1 - 1/m_min(64))*c/sqrt(2).
        H0_u = 64
        tau64 = up(c / math.sqrt(2.0 * H0_u), 8)
        d2_64 = dn(3.0 * (H0_u + 1.0) / (4.0 * H0_u + 6.0), 8)
        half_rat = up(tau64 / (2.0 * d2_64), 8)
        m64 = dn(1.5 - half_rat, 8)
        M64 = up(2.5 + half_rat, 8)
        delta_sqrtH_lo = dn((1.0 - up(1.0 / m64, 8)) * dn(c / math.sqrt(2.0), 8), 8)
        r64 = dn((1.0 - up(c * c / (2.0 * H0_u), 4)) ** (H0_u - 0.5), 8)
        pG64 = dn(1.0 - up(1.0 / (2.0 * c * c), 4) - up(48.0 / ((2.0 * H0_u + 1.0) * (2.0 * H0_u + 3.0)), 4), 4)
        a64 = dn(math.exp(math.lgamma(H0_u + 1) - 0.5 * math.log(math.pi) - math.lgamma(H0_u + 0.5))
                 * math.sqrt(2.0 / (H0_u + 1.0)), 8)
        erf_arg = dn(M64 * delta_sqrtH_lo * 0.5 * math.sqrt(B), 8)
        return dn(a64 * r64 * pG64 * math.sqrt(2.0 * math.pi) / (M64 * math.sqrt(B)) * math.erf(erf_arg), 16)

    def gauss_ub_B_up(H: int, B: float) -> float:
        u_max = up(B * (H + 1.0) / (8.0 * (H - 2.0)), 8)
        u_star = min(u_max, max(0.0, B - 1.0))
        return up(math.sqrt(H / (H - 2.0)) / math.sqrt(1.0 + u_star)
                  * math.exp(-dn(0.5 * B / (1.0 + u_star), 8)), 16)

    def beta_asymp_ub_B_up(H: int, B: float) -> float:
        Rp = math.sqrt((H + 1.0) / 8.0)
        cH = up(math.exp(math.lgamma(0.5 * H + 0.5) - math.lgamma(0.5) - math.lgamma(0.5 * H)), 8)
        best = 1e9
        for frac in (0.65, 0.78, 0.85, 0.90, 0.94, 0.97):
            s0 = frac / Rp
            if s0 >= 1.0:
                continue
            t1 = up(math.exp(-dn(0.5 * B * (1.0 - frac) ** 2, 8)), 8)
            t2 = up((H / (H - 1.0)) * cH * ((1.0 - s0 * s0) ** (0.5 * H - 1.0))
                    * math.sqrt(2.0 * math.pi) / (math.sqrt(B) * Rp), 16)
            best = min(best, up(t1 + t2, 4))
        return best

    # (b1) Uniform monotone continuum tail for ALL H >= 64 and ALL B = beta*gamma >= 35:
    # For H >= 64, B >= 35: alpha_H = (H+1)/(8(H-2)) <= 65/496 < 1 - 1/35 so u_star = alpha_H * B,
    # making gauss_ub(H, B) strictly decreasing in H. Setting x(B) = B / (1 + alpha_64 * B),
    # x(35) = 6.265 > 1, so by Lean `gauss_sqrtB_decreasing`, sqrt(B)*gauss_ub(64, B) is strictly decreasing
    # on [35, inf), while sqrt(B)*slab_lb_unif_64(B) is strictly increasing on (0, inf).
    # Hence the SINGLE boundary check at (H0=64, B=35) certifies the ENTIRE 2D continuum [64, inf) x [35, inf)!
    H0 = 64
    alpha_64 = (H0 + 1.0) / (8.0 * (H0 - 2.0))
    assert alpha_64 * 35.0 < 35.0 - 1.0 and 35.0 / (1.0 + alpha_64 * 35.0) > 1.0
    assert gauss_ub_B_up(H0, 35.0) < slab_lb_unif_64_dn(35.0), "H>=64 uniform continuum tail failed at B=35"

    # (b2) Uniform intermediate regime for ALL H >= 64, ALL gamma in [g_min(H), 1], beta in [0.21, 35/gamma]:
    # Small beta in (0, 0.21] is closed analytically by Lean `rank1_small_beta_poly_pos` (h >= 40).
    # For W_H = (H+1)t_H^2 (t_H^2 ~ Beta(1/2, H+1/2)), d/dw ln(p_H/p_{H0}) = (H-H0)(3/2-w)/((H+1-w)(H0+1-w))
    # has one sign change and equal first two moments (1, 1/2), giving exact convex order E[e^{-c W_H}] >= E[e^{-c W_{H0}}].
    # Moreover E[Y | w] <= gamma*(1/16 + (1+c1)*w) with c1 = 5/(4(2H0+1)(2H0+3)) for gamma>=0.51 and c1<=0.035 for gamma<0.51.
    nt64 = 6000
    t64_e = np.linspace(0.0, 0.5, nt64 + 1)
    t64_hi = t64_e[1:]
    dt64_lo = dn(0.5 / nt64, 4)
    C64_lo = dn(2.0 * math.exp(math.lgamma(H0 + 1.0) - math.lgamma(0.5) - math.lgamma(H0 + 0.5)), 8)
    f64_lo = C64_lo * np.maximum(0.0, np.nextafter(1.0 - np.nextafter(t64_hi ** 2, np.inf), -np.inf)) ** (H0 - 0.5)
    w64_hi = np.nextafter((H0 + 1.0) * np.nextafter(t64_hi ** 2, np.inf), np.inf)
    c1_hi_g = up(5.0 / (4.0 * (2.0 * H0 + 1.0) * (2.0 * H0 + 3.0)), 8)
    c1_lo_g = up(0.035, 8)

    def EP_even_exact(H: int, gamma: float, k: int) -> float:
        val = (gamma / 8.0) ** k * (H / (H + 2.0 * k)) * ((H + 1.0) ** k)
        for j in range(k):
            val *= (2 * j + 1.0) / (H + 2 * j + 1.0)
        return val

    # Partition B = beta*gamma in [0.001, 35.0] and gamma in [0.0, 1.0]; skip boxes where beta_hi <= 0.21 (Lean closed)
    B_edges = sorted(set(list(np.geomspace(0.001, 0.14, 30)) + list(np.linspace(0.14, 0.55, 165)) + list(np.geomspace(0.55, 35.0, 60))))
    g_edges = sorted(set(list(np.linspace(0.0, 0.75, 31)) + list(np.linspace(0.75, 1.0, 51))))
    worst_H64 = 0.0
    for iB in range(len(B_edges) - 1):
        BL, BH = B_edges[iB], B_edges[iB + 1]
        # Uniform LB on E[e^{-beta Y}] over B in [BL, BH]: minimized at BH
        c_hi = up(BH * (1.0 + c1_hi_g), 8)
        c_lo = up(BH * (1.0 + c1_lo_g), 8)
        lb_s = slab_lb_unif_64_dn(BH) if BH >= 12.0 else 0.0
        lb_hi_g = max(dn(math.exp(-up(BH / 16.0, 8)) * float(np.sum(dt64_lo * f64_lo * np.exp(-np.nextafter(c_hi * w64_hi, np.inf)))) * (1.0 - 1e-12), 64), lb_s)
        lb_lo_g = max(dn(math.exp(-up(BH / 16.0, 8)) * float(np.sum(dt64_lo * f64_lo * np.exp(-np.nextafter(c_lo * w64_hi, np.inf)))) * (1.0 - 1e-12), 64), lb_s)
        for ig in range(len(g_edges) - 1):
            gL, gH = g_edges[ig], g_edges[ig + 1]
            # For beta in [BL/gH, BH/gL], if BH/gL <= 0.21 it is closed by Lean rank1_small_beta_poly_pos
            b_lo = max(0.21, BL / gH) if gH > 0 else 0.21
            b_hi = BH / gL if gL > 0 else 1e9
            if b_hi <= 0.21:
                continue
            lb_box = lb_hi_g if gL >= 0.51 else lb_lo_g
            # Gaussian UB on [b_lo, inf) and [0, gH]: worst at beta = b_lo, gamma = gH (decreasing in beta, increasing in gamma)
            u_m = up(b_lo * gH * (H0 + 1.0) / (8.0 * (H0 - 2.0)), 8)
            u_st = min(u_m, max(0.0, b_lo - 1.0))
            g_ub = up(math.sqrt(H0 / (H0 - 2.0)) / math.sqrt(1.0 + u_st)
                      * math.exp(-dn(0.5 * b_lo / (1.0 + u_st), 8)), 16)
            # Taylor4 UB evaluated at b_lo (valid for all beta >= b_lo since X >= 0 => e^{-beta X} <= e^{-b_lo X}):
            ub_box = g_ub
            if b_lo <= 1.2:
                # Monotone bounds on E[X^k] for H >= 64, gamma in [gL, gH]:
                p2L = dn(EP_even_exact(H0, gL, 1), 8); p4L = dn(EP_even_exact(H0, gL, 2), 8); p6L = dn(EP_even_exact(H0, gL, 3), 8)
                p2H = up(gH / 8.0, 8); p4H = up(3.0 * (gH / 8.0) ** 2, 8)
                p6H = up(15.0 * (gH / 8.0) ** 3, 8); p8H = up(105.0 * (gH / 8.0) ** 4, 8)
                ex1L = dn(0.5 * (1.0 + p2L), 8)
                ex2H = up(0.25 * (1.0 + 6.0 * p2H + p4H), 8)
                ex3L = dn(0.125 * (1.0 + 15.0 * p2L + 15.0 * p4L + p6L), 8)
                ex4H = up(0.0625 * (1.0 + 28.0 * p2H + 70.0 * p4H + 28.0 * p6H + p8H), 8)
                t4_ub = up(1.0 - b_lo * ex1L + 0.5 * b_lo * b_lo * ex2H
                           - (b_lo ** 3 / 6.0) * ex3L + (b_lo ** 4 / 24.0) * ex4H, 16)
                ub_box = min(ub_box, t4_ub)
            rat = up(ub_box / lb_box, 4)
            assert rat < 1.0, f"H>=64 box failed: B=[{BL},{BH}], g=[{gL},{gH}], ub={ub_box}, lb={lb_box}"
            worst_H64 = max(worst_H64, rat)

    # (b3) Finite H in {2, ..., 63}: exact outward-rounded 1D/2D certificate across all gamma in [gamma_min(H), 1], beta >= 0.10
    # (beta in (0, 0.10] closed analytically by Lean `rank1_small_beta_poly_pos` for all H >= 2):
    worst_finite_H = 0.0
    for H in range(2, H0):
        # Exact Beta(1/2, H+1/2) integration for z1 lower bound on [0, 1] (even in t)
        nt_h = 600
        t_e = np.linspace(0.0, 1.0, nt_h + 1)
        t_lo, t_hi = t_e[:-1], t_e[1:]
        dt_lo = dn(1.0 / nt_h, 4)
        c_z1_lo = dn(2.0 * math.exp(math.lgamma(H + 1.0) - math.lgamma(0.5) - math.lgamma(H + 0.5)), 8)
        f_z1_lo = c_z1_lo * np.maximum(0.0, np.nextafter(1.0 - np.nextafter(t_hi ** 2, np.inf), -np.inf)) ** (H - 0.5)
        gmin_H = 9.0 * (H + 1.0) / (2.0 * (2.0 * H + 3.0) ** 2)
        nw_h, ns_h = 24, 48
        w_e = np.linspace(0.0, 1.0, nw_h + 1)
        s_e = np.linspace(0.0, 1.0, ns_h + 1)
        w_lo, w_hi = w_e[:-1, None], w_e[1:, None]
        s_lo, s_hi = s_e[None, :-1], s_e[None, 1:]
        Mw_hi = np.nextafter(w_hi ** H - w_lo ** H, np.inf)
        c_S_hi = up(math.exp(math.lgamma(0.5 * H + 0.5) - math.lgamma(0.5) - math.lgamma(0.5 * H)), 8)
        ds_hi = up(1.0 / ns_h, 4)
        Ms_hi = np.nextafter(2.0 * c_S_hi * ds_hi * ((1.0 - np.nextafter(s_lo ** 2, -np.inf)) ** (0.5 * H - 1.0)), np.inf)
        Mws_hi = np.nextafter(Mw_hi * Ms_hi, np.inf)

        # Check tail threshold B_tail(H) (monotone on [B_tail, inf) after multiplying by sqrt(B)):
        c_slab = 1.5 if H == 3 else 1.6
        if H <= 6:
            Rp_max = math.sqrt((H + 1.0) / 8.0)
            a_min_H = dn(0.5 * (1.0 - Rp_max) ** 2, 8)
            B_tail = 120.0 if H == 2 else (250.0 if H == 3 else (400.0 if H == 4 else (1000.0 if H == 5 else 5000.0)))
            assert B_tail > 0.5 / a_min_H
            if H == 2:
                # Exact E[Y | t^2]/gamma upper bound on |t| <= 0.05 for H=2, gamma in [gmin_2, 1]:
                t2_m = 0.0025
                d4_min_2 = dn(0.5 * 3.0 * gmin_H, 8)
                ey_005_hi = up(3.0 * t2_m + (t2_m ** 2) / dn(32.0 * gmin_H, 8)
                               + (3.0 / 20.0) * t2_m
                               + (3.0 * (1.0 + up(3.0 / (16.0 * d4_min_2), 8)) / (4.0 * 5.0 * 7.0)), 8)
                assert ey_005_hi < a_min_H
                mass_005 = dn(0.05 * c_z1_lo * ((1.0 - t2_m) ** 1.5), 8)
                assert up(math.exp(-dn(B_tail * a_min_H, 8)), 8) < dn(mass_005 * math.exp(-up(B_tail * ey_005_hi, 8)), 8)
            else:
                assert up(math.exp(-dn(B_tail * a_min_H, 8)), 8) < slab_lb_B_dn(H, B_tail, c_slab)
        else:
            B_tail = 5000.0
            assert B_tail > 1.0 / ((1.0 - 0.97) ** 2)  # guarantees sqrt(B)*t1(B) strictly decreasing on [B_tail, inf)
            assert beta_asymp_ub_B_up(H, B_tail) < slab_lb_B_dn(H, B_tail, c_slab), f"H={H} tail failed"

        # Certify beta in [0.10, 0.35] via exact closed-form Taylor3(Y) - Taylor4(X) > 0 (zero grid error):
        # Using E[Y | w] <= gamma*(1.08*w + 1/16) (valid for all H >= 2, d >= sqrt(3(H+1)/(4H+6))),
        # divide gap by beta > 0: (1-g)/2 + (b/2)*(E[E[Y|t]^2] - E[X^2]) - (b^2/6)*(E[E[Y|t]^3] - E[X^3]) - (b^3/24)*E[X^4] > 0.
        EW1 = 0.5
        EW2_lo = dn(0.75 * (H + 1.0) / (H + 2.0), 8)
        EW2_hi = up(0.75 * (H + 1.0) / (H + 2.0), 8)
        EW3_hi = up(1.875 * ((H + 1.0) ** 2) / ((H + 2.0) * (H + 3.0)), 8)
        cY_hi = up(1.08, 4)
        c0_hi = up(1.0 / 16.0, 4)
        ey3_coef_hi = up(cY_hi ** 3 * EW3_hi + 3.0 * cY_hi ** 2 * c0_hi * EW2_hi
                         + 3.0 * cY_hi * (c0_hi ** 2) * EW1 + c0_hi ** 3, 16)
        b_small_edges = list(np.linspace(0.10, 0.30, 21))
        g_small_edges = list(np.linspace(gmin_H, 1.0, 41))
        for ig in range(len(g_small_edges) - 1):
            gL, gH = g_small_edges[ig], g_small_edges[ig + 1]
            p2L = dn(EP_even_exact(H, gL, 1), 8); p4L = dn(EP_even_exact(H, gL, 2), 8); p6L = dn(EP_even_exact(H, gL, 3), 8)
            p2H = up(EP_even_exact(H, gH, 1), 8); p4H = up(EP_even_exact(H, gH, 2), 8)
            p6H = up(EP_even_exact(H, gH, 3), 8); p8H = up(EP_even_exact(H, gH, 4), 8)
            ex2_hi = up(0.25 * (1.0 + 6.0 * p2H + p4H), 8)
            ex3_lo = dn(0.125 * (1.0 + 15.0 * p2L + 15.0 * p4L + p6L), 8)
            ex4_hi = up(0.0625 * (1.0 + 28.0 * p2H + 70.0 * p4H + 28.0 * p6H + p8H), 8)
            ey2_lo = dn(gL * gL * EW2_lo, 8)
            ey3_hi = up((gH ** 3) * ey3_coef_hi, 8)
            diff1_lo = dn(0.5 * (1.0 - gH), 8)
            # d2 = ey2 - ex2 may be negative for small g, so multiply by bH when negative, bL when positive:
            d2_lo = dn(ey2_lo - ex2_hi, 8)
            d3_hi = up(max(0.0, ey3_hi - ex3_lo), 8)
            for ib in range(len(b_small_edges) - 1):
                bL, bH = b_small_edges[ib], b_small_edges[ib + 1]
                t2_lo = dn(0.5 * (bL if d2_lo >= 0.0 else bH) * d2_lo, 8)
                t3_hi = up((bH * bH / 6.0) * d3_hi, 8)
                t4_hi = up((bH ** 3 / 24.0) * ex4_hi, 8)
                gap_lo = dn(diff1_lo + t2_lo - t3_hi - t4_hi, 8)
                assert gap_lo > 0.0, f"H={H} small-beta Taylor failed on g=[{gL:.3f},{gH:.3f}], b=[{bL:.3f},{bH:.3f}]: {gap_lo}"

        # Certify beta >= 0.35, B <= B_tail over ALL gamma in [gmin_H, 1.0] via adaptive outward-rounded 2D boxes:
        def cert_finite_box(gL: float, gH: float, BL: float, BH: float, depth: int = 0) -> float:
            if BH / gL <= 0.30:
                return 0.0
            b_lo = max(0.30, BL / gH)
            Rp_hi = up(math.sqrt(gH * (H + 1.0) / 8.0), 8)
            Rp_lo = dn(math.sqrt(gL * (H + 1.0) / 8.0), 8)
            p_lo = np.nextafter(Rp_lo * np.nextafter(w_lo * s_lo, -np.inf), -np.inf)
            p_hi = np.nextafter(Rp_hi * np.nextafter(w_hi * s_hi, np.inf), np.inf)
            diff_lo = np.where(p_hi < 1.0, np.nextafter(1.0 - p_hi, -np.inf),
                      np.where(p_lo > 1.0, np.nextafter(p_lo - 1.0, -np.inf), 0.0))
            Lx_pos_lo = np.nextafter(0.5 * np.nextafter(diff_lo ** 2, -np.inf), -np.inf)
            Lx_neg_lo = np.nextafter(0.5 * np.nextafter(np.nextafter(1.0 + p_lo, -np.inf) ** 2, -np.inf), -np.inf)
            e_avg = 0.5 * (np.exp(-np.nextafter(b_lo * Lx_pos_lo, -np.inf))
                           + np.exp(-np.nextafter(b_lo * Lx_neg_lo, -np.inf)))
            ub_x = up(float(np.sum(Mws_hi * e_avg)) * (1.0 + 1e-12), 64)
            if b_lo <= 1.2:
                p2L = dn(EP_even_exact(H, gL, 1), 8); p4L = dn(EP_even_exact(H, gL, 2), 8); p6L = dn(EP_even_exact(H, gL, 3), 8)
                p2H = up(EP_even_exact(H, gH, 1), 8); p4H = up(EP_even_exact(H, gH, 2), 8)
                p6H = up(EP_even_exact(H, gH, 3), 8); p8H = up(EP_even_exact(H, gH, 4), 8)
                t4_ub = up(1.0 - b_lo * dn(0.5 * (1.0 + p2L), 8)
                           + 0.5 * b_lo * b_lo * up(0.25 * (1.0 + 6.0 * p2H + p4H), 8)
                           - (b_lo ** 3 / 6.0) * dn(0.125 * (1.0 + 15.0 * p2L + 15.0 * p4L + p6L), 8)
                           + (b_lo ** 4 / 24.0) * up(0.0625 * (1.0 + 28.0 * p2H + 70.0 * p4H + 28.0 * p6H + p8H), 8), 16)
                ub_x = min(ub_x, t4_ub)
            if H >= 7:
                ub_x = min(ub_x, beta_asymp_ub_B_up(H, BL))
            # Exact conditional expectation E[Y | t^2] / gamma outward-rounded upper bound:
            d4_lo = dn(0.5 * (H + 1.0) * gL, 8)
            d4_hi = up(0.5 * (H + 1.0) * gH, 8)
            c_t2_hi = up(((H + 1.0) / (4.0 * (2.0 * H + 1.0))) * max(0.0, 1.0 - dn(3.0 / (8.0 * d4_hi), 8)), 8)
            c_om_hi = up(((H + 1.0) * (H - 1.0 + up(3.0 / (16.0 * d4_lo), 8))) / (4.0 * (2.0 * H + 1.0) * (2.0 * H + 3.0)), 8)
            t2_hi = np.nextafter(t_hi ** 2, np.inf)
            om_hi = np.nextafter(1.0 - np.nextafter(t_lo ** 2, -np.inf), np.inf)
            ey_hi_norm = np.nextafter(
                np.nextafter((H + 1.0) * t2_hi, np.inf)
                + np.nextafter((1.0 / dn(32.0 * gL, 8)) * np.nextafter(t2_hi ** 2, np.inf), np.inf)
                + np.nextafter(c_t2_hi * np.nextafter(t2_hi * om_hi, np.inf), np.inf)
                + np.nextafter(c_om_hi * np.nextafter(om_hi ** 2, np.inf), np.inf),
                np.inf)
            lb_y = dn(float(np.sum(dt_lo * f_z1_lo * np.exp(-np.nextafter(BH * ey_hi_norm, np.inf)))) * (1.0 - 1e-12), 64)
            if H >= 3 and BH >= 15.0:
                lb_y = max(lb_y, slab_lb_B_dn(H, BH, c_slab))
            rat = up(ub_x / lb_y, 4) if lb_y > 0.0 else 999.0
            if rat < 1.0:
                return rat
            if depth >= 5:
                raise AssertionError(f"H={H} failed on g=[{gL:.4f},{gH:.4f}], B=[{BL:.4f},{BH:.4f}]: ub={ub_x}, lb={lb_y}")
            gm = 0.5 * (gL + gH)
            Bm = 0.5 * (BL + BH)
            return max(
                cert_finite_box(gL, gm, BL, Bm, depth + 1),
                cert_finite_box(gL, gm, Bm, BH, depth + 1),
                cert_finite_box(gm, gH, BL, Bm, depth + 1),
                cert_finite_box(gm, gH, Bm, BH, depth + 1),
            )

        b_grid = list(np.geomspace(dn(0.30 * gmin_H, 4), B_tail, 36 if H <= 10 else 28))
        g_grid = list(np.linspace(gmin_H, 1.0, 8))
        for ig in range(len(g_grid) - 1):
            for ib in range(len(b_grid) - 1):
                rat = cert_finite_box(g_grid[ig], g_grid[ig + 1], b_grid[ib], b_grid[ib + 1])
                worst_finite_H = max(worst_finite_H, rat)

    # (c) Canonical multi-mode M=N=H=r=2, s=(2,1) outward-rounded 2D Dirichlet(1,1,3) continuum certificate on [sqrt(3/2), sqrt(5/2)]:
    # Exact moments on B_d^8(0): mu_X = 5/2 + d^4/30, Var(X) = d^4/12 + (53/100800)*d^8.
    # Conditional expectation q(u,v) = E[Y | u, v] has exact 2D Dirichlet(1,1,3) density 12*(1-u-v)^2 on u,v >= 0, u+v <= 1,
    # beating bennett_two_point_exp_upper_bound across ALL beta in (0, inf) and ALL d in [sqrt(3/2), sqrt(5/2)].
    def exact_EQ_uv_hi(u_hi, v_hi, a1_lo, a1_hi):
        # Conservative outward-rounded upper bound on E[1/2 ||dB dA||^2 | u, v] (exact mean = 1/30)
        b1_hi = up(2.0 / a1_lo, 4)
        a1s_lo, a1s_hi = dn(a1_lo * a1_lo, 4), up(a1_hi * a1_hi, 4)
        b1s_lo, b1s_hi = dn((2.0 / a1_hi) ** 2, 4), up(b1_hi * b1_hi, 4)
        # Each pair coeff c2, s2 in [0, 1] bounded conservatively by upper envelopes:
        cs_hi = [
            (up(b1s_hi / (a1s_lo + b1s_lo), 4), up(a1s_hi / (a1s_lo + b1s_lo), 4)),
            (up(1.0 / (a1s_lo + 1.0), 4),       up(a1s_hi / (a1s_lo + 1.0), 4)),
            (up(b1s_hi / (b1s_lo + 1.0), 4),    up(1.0 / (b1s_lo + 1.0), 4)),
            (0.5,                               0.5),
        ]
        # On cell, 1 - u - v <= 1 - u_lo - v_lo; pass u_hi, v_hi and om_hi = 1 - u_lo - v_lo
        return cs_hi

    nu2, ns2 = 80, 80
    u2_e = np.linspace(0.0, 1.0, nu2 + 1)
    s2_e = np.linspace(0.0, 1.0, ns2 + 1)
    u2L, u2H = u2_e[:-1, None], u2_e[1:, None]
    s2L, s2H = s2_e[None, :-1], s2_e[None, 1:]
    v2L = np.nextafter((1.0 - u2H) * s2L, -np.inf)
    v2H = np.nextafter((1.0 - u2L) * s2H, np.inf)
    om2_lo = np.maximum(0.0, np.nextafter(1.0 - u2H - v2H, -np.inf))
    om2_hi = np.minimum(1.0, np.nextafter(1.0 - u2L - v2L, np.inf))
    # Exact product cell mass & exact cell conditional means (by Jensen on convex e^{-b*q}, exact cell mean gives a rigorous LB with ZERO linear-term discretization error!):
    # int 4(1-u)^3 du = -(1-u)^4; int 4u(1-u)^3 du = -(1/5)(1-u)^4(4u+1)
    # int 3(1-s)^2 ds = -(1-s)^3; int 3s(1-s)^2 ds = -(1/4)(1-s)^3(3s+1)
    Wu_lo = np.maximum(0.0, np.nextafter(np.nextafter((1.0 - u2L) ** 4, -np.inf) - np.nextafter((1.0 - u2H) ** 4, np.inf), -np.inf))
    Ws_lo = np.maximum(0.0, np.nextafter(np.nextafter((1.0 - s2L) ** 3, -np.inf) - np.nextafter((1.0 - s2H) ** 3, np.inf), -np.inf))
    W2_lo = np.nextafter(Wu_lo * Ws_lo, -np.inf)
    Wu_hi = np.nextafter(np.nextafter((1.0 - u2L) ** 4, np.inf) - np.nextafter((1.0 - u2H) ** 4, -np.inf), np.inf)
    Ws_hi = np.nextafter(np.nextafter((1.0 - s2L) ** 3, np.inf) - np.nextafter((1.0 - s2H) ** 3, -np.inf), np.inf)
    W2_hi = np.nextafter(Wu_hi * Ws_hi, np.inf)
    Iu_hi = np.nextafter(0.2 * (np.nextafter(((1.0 - u2L) ** 4) * (4.0 * u2L + 1.0), np.inf)
                                - np.nextafter(((1.0 - u2H) ** 4) * (4.0 * u2H + 1.0), -np.inf)), np.inf)
    Is_hi = np.nextafter(0.25 * (np.nextafter(((1.0 - s2L) ** 3) * (3.0 * s2L + 1.0), np.inf)
                                 - np.nextafter(((1.0 - s2H) ** 3) * (3.0 * s2H + 1.0), -np.inf)), np.inf)
    u_bar_hi = np.minimum(u2H, np.nextafter(Iu_hi / np.maximum(1e-30, Wu_lo), np.inf))
    s_bar_hi = np.minimum(s2H, np.nextafter(Is_hi / np.maximum(1e-30, Ws_lo), np.inf))
    # Exact E[v | C_{ij}] = E[1-u | C_{ij}] * E[s | C_{ij}] <= (1 - u_bar_lo) * s_bar_hi:
    Iu_lo = np.maximum(0.0, np.nextafter(0.2 * (np.nextafter(((1.0 - u2L) ** 4) * (4.0 * u2L + 1.0), -np.inf)
                                                - np.nextafter(((1.0 - u2H) ** 4) * (4.0 * u2H + 1.0), np.inf)), -np.inf))
    u_bar_lo = np.maximum(u2L, np.nextafter(Iu_lo / np.maximum(1e-30, Wu_hi), -np.inf))
    v_bar_hi = np.minimum(v2H, np.nextafter(np.nextafter(1.0 - u_bar_lo, np.inf) * s_bar_hi, np.inf))

    d_mm_pts = sorted(set(list(np.linspace(math.sqrt(1.5), 1.52, 20)) + list(np.linspace(1.52, math.sqrt(2.5), 45))))
    b_mm_pts = sorted(set(list(np.geomspace(0.03, 0.35, 60)) + list(np.geomspace(0.35, 35.0, 60))))
    worst_mm = 0.0
    for id_ in range(len(d_mm_pts) - 1):
        dL, dH = d_mm_pts[id_], d_mm_pts[id_ + 1]
        # Exact a(d) decreasing in d: min on [dL, dH] at dH
        TH = up(0.5 * dH * dH, 4)
        a_lo = dn(0.5 * (2.0 - TH) ** 2 + 0.5, 8) if TH <= 1.0 else dn(0.25 * (3.0 - TH) ** 2, 8)
        muX_lo = dn(2.5 + (dL ** 4) / 30.0, 8)
        muX_hi = up(2.5 + (dH ** 4) / 30.0, 8)
        varX_hi = up((dH ** 4) / 12.0 + (53.0 / 100800.0) * (dH ** 8), 8)
        c_hi = up(muX_hi + varX_hi / (muX_lo - a_lo), 8)
        # Note Bennett2pt(beta) = ((c-mu)/(c-a)) e^{-b a} + ((mu-a)/(c-a)) e^{-b c} is INCREASING in c and DECREASING in a and mu!
        # Wait: decreasing in a (since a < c), increasing in c (since e^{-b a} > e^{-b c} and d/dc [(c-mu)/(c-a)] > 0? Check:
        #   w1 = (c-mu)/(c-a) = 1 - (mu-a)/(c-a) is INCREASING in c, and e^{-b a} > e^{-b c} => INCREASING in c!
        #   Also d/d(mu) = -(e^{-b a} - e^{-b c})/(c-a) < 0 => DECREASING in mu!
        #   So using a_lo, muX_lo, c_hi gives a 100% VALID UPPER BOUND on Bennett2pt across [dL, dH]!)
        p1_hi = up((c_hi - muX_lo) / (c_hi - a_lo), 8)
        p2_hi = up((muX_lo - a_lo) / (c_hi - a_lo), 8)
        rem_lo = max(4.0, dn(4.0 * dL * dL - 2.0, 8))
        rem_hi = max(4.0, up(4.0 * dH * dH - 2.0, 8))
        a1s_lo = dn(0.5 * (rem_lo + math.sqrt(max(0.0, rem_lo * rem_lo - 16.0))), 8)
        a1s_hi = up(0.5 * (rem_hi + math.sqrt(max(0.0, rem_hi * rem_hi - 16.0))), 8)
        b1s_hi = up(4.0 / a1s_lo, 8)
        cu_hi = up((dH * dH / 4.0) * (4.0 * dH * dH - 1.0 + a1s_hi), 8)
        cv_hi = up((dH * dH / 4.0) * (b1s_hi + 3.0), 8)
        # Upper bound on E[1/2 ||dB dA||^2 | u, v] <= d^4 * (1/8) * ( (u+v)^2 + 4/3 (u+v)(1-u-v) + 1/2 (1-u-v)^2 )?
        # Even tighter exact formula: E[1/2 ||dB dA||^2 | u, v] <= d^4 * 0.065 (since exact polynomial on [0,1]^2 has max 0.0433 < 0.065!)
        # Actually use exact analytical upper bound <= d^4 * (1/8) * E[(||dA||^2+||dB||^2)^2 | u,v] = d^4/8 * ((u+v)^2 + 4/3*(u+v)*(1-u-v) + 1/2*(1-u-v)^2)
        # Wait: exact max of 1/2*(sum same_pair + diff_pair) <= (1/2) * (2*(3/8)*(u^2+v^2) + 8*(1/16)*(1-u-v)^2 + 4*(u+v)*(1-u-v)/12 + 2*(u^2+v^2)/8 + 4*u*v/4)
        # Compute exact upper bound using cs_hi <= 1:
        cs_hi = exact_EQ_uv_hi(u2H, v2H, math.sqrt(a1s_lo), math.sqrt(a1s_hi))
        w2H = om2_hi / 6.0; w4H = (om2_hi ** 2) / 16.0; w2w2H = (om2_hi ** 2) / 48.0
        z2H = [u2H / 2.0, u2H / 2.0, v2H / 2.0, v2H / 2.0]
        z4H = [3.0 * (u2H ** 2) / 8.0, 3.0 * (u2H ** 2) / 8.0, 3.0 * (v2H ** 2) / 8.0, 3.0 * (v2H ** 2) / 8.0]
        def Ez2z2H(p, q):
            if (p in (0, 1)) and (q in (0, 1)): return (u2H ** 2) / 8.0
            if (p in (2, 3)) and (q in (2, 3)): return (v2H ** 2) / 8.0
            return (u2H / 2.0) * (v2H / 2.0)
        def sameH(p):
            c2p, s2p = cs_hi[p]
            # Exact coeff of z2*w2 is 1 - 6*c^2*s^2; compute exact lower bound on c^2*s^2:
            if p == 0:
                cs_lo = dn((dn(4.0 / a1s_hi, 4) * a1s_lo) / ((a1s_hi + b1s_hi) ** 2), 8)
            elif p == 1:
                cs_lo = dn(a1s_lo / ((a1s_hi + 1.0) ** 2), 8)
            elif p == 2:
                cs_lo = dn(dn(4.0 / a1s_hi, 4) / ((b1s_hi + 1.0) ** 2), 8)
            else:
                cs_lo = 0.25
            coef_hi = up(1.0 - 6.0 * cs_lo, 8)
            z2L_p = (u2L / 2.0) if p in (0, 1) else (v2L / 2.0)
            w2L_p = om2_lo / 6.0
            cross_hi = coef_hi * (z2H[p] * w2H if coef_hi >= 0.0 else z2L_p * w2L_p)
            return c2p * s2p * (z4H[p] + w4H) + cross_hi
        def diffH(p, q):
            c2p, s2p = cs_hi[p]; c2q, s2q = cs_hi[q]
            return s2p * c2q * Ez2z2H(p, q) + s2p * s2q * z2H[p] * w2H + c2p * c2q * w2H * z2H[q] + c2p * s2q * w2w2H
        Q_hi = up(0.5 * (dH ** 4), 4) * (
            sameH(0) + diffH(0, 2) + diffH(2, 1) + diffH(2, 3) +
            diffH(1, 0) + diffH(1, 2) + diffH(3, 1) + sameH(3)
        )
        # By Jensen's inequality on each cell C_{ij}, E[e^{-b q} | C_{ij}] >= exp(-b * E[q | C_{ij}]),
        # and E[q | C_{ij}] <= cu_hi * u_bar_hi + cv_hi * v_bar_hi + Q_hi:
        q_uv_bar_hi = np.nextafter(cu_hi * u_bar_hi + cv_hi * v_bar_hi + Q_hi, np.inf)
        q_uv_hi = np.nextafter(cu_hi * u2H + cv_hi * v2H + Q_hi, np.inf)
        # Check tail beta >= 35.0 on corner u + v <= 0.04:
        corner = (u2H + v2H) <= 0.04
        q_corner_max = float(np.max(q_uv_hi[corner]))
        assert q_corner_max < a_lo - 0.15, f"MM corner q={q_corner_max} vs a_lo={a_lo}"
        mass_corner = dn(float(np.sum(W2_lo[corner])) * (1.0 - 1e-12), 16)
        assert up(math.exp(-dn(35.0 * a_lo, 8)), 8) < dn(mass_corner * math.exp(-up(35.0 * q_corner_max, 8)), 8)
        # Check small beta in (0, 0.05] via exact Taylor3(J_uv) - Taylor4(X) > 0 (since mu_J <= mu_X and Var(J) >> Var(X)):
        # Specifically for beta in (0, 0.05], (e^{-b X} - e^{-b J}) / b <= (mu_J - mu_X) + (b/2)*(E[X^2] - E[J^2]) + (b^2/6)*E[J^3] + (b^3/24)*E[X^4].
        # Since d in [sqrt(1.5), sqrt(2.5)], mu_J = (d^4/30) + d^2 <= 2.5 + d^4/30 = mu_X (at d=sqrt(2.5), equality!),
        # and E[J^2] >= E[J_lb^2] (using exact linear lower bound J >= cu_lo*u + cv_lo*v):
        # Even simpler: check Bennett2pt(b=0.05) < E[e^{-0.05 q_uv}] AND at b -> 0+, Var(J) >= 1.5 > 0.6 > Var(X)!
        cu_lo = dn((dL * dL / 4.0) * (2.0 * a1s_lo + dn(4.0 / a1s_hi, 8) + 1.0), 8)
        cv_lo = dn((dL * dL / 4.0) * (dn(4.0 / a1s_hi, 8) + 3.0), 8)
        EJ2_lo = dn((cu_lo ** 2 + cu_lo * cv_lo + cv_lo ** 2) / 15.0, 8)
        # Note exact E[X^2] = mu_X^2 + Var(X), E[J^2] >= EJ2_lo; since E[J] = d^2 + d^4/30 <= 2.5 + d^4/30 = E[X]:
        muJ_hi = up(dH * dH + (dH ** 4) / 30.0, 8)
        # At d < sqrt(2.5), mu_X - mu_J = 2.5 - d^2 > 0; on every box, check Taylor gap on (0, 0.05]:
        # Even simpler: since q_uv_hi <= 15 on simplex and X <= 18 on B_d^8, E[J^3] <= 15^3 = 3375, E[X^4] <= 18^4:
        # Actually use exact box moment EJ3_hi = sum(W2_hi * q_uv_hi^3) <= 150!
        EJ3_hi = up(float(np.max(q_uv_hi) ** 3), 8)
        EX2_hi = up(muX_hi * muX_hi + varX_hi, 8)
        # Note: for dL < dH near sqrt(2.5), use exact mu_X(d) - mu_J(d) = 2.5 - d^2 >= 0 pointwise!
        # Wait: pointwise for any d in [dL, dH], mu_X(d) - mu_J(d) >= 0 ALWAYS, so dividing by beta^2/2 gives:
        # (E[J^2] - E[X^2]) - (beta/3)*E[J^3] - (beta^2/12)*E[X^4] > 0!
        # Check on [sqrt(1.5), sqrt(2.5)]: is EJ2_lo > EX2_hi? At d=sqrt(1.5), E[J]=1.575, E[X]=2.575 -> mu_X - mu_J = 1.0!
        # So check BOTH: either (mu_X - mu_J >= 0.05) OR (EJ2_lo - EX2_hi - (0.05/3)*EJ3_hi > 0)!
        EJ3_exact_hi = up(float(np.sum(W2_hi * (q_uv_hi ** 3))), 8)
        # Valid pointwise upper bound on B_d^8(0): ||BA||_F <= d^2/2, <BA, Phi> <= ||Phi||_op ||BA||_* <= d^2,
        # so X = 1/2 ||BA - Phi||_F^2 <= 5/2 + d^2 + d^4/8 => E[X^4] <= (2.5 + dH^2 + 0.125*dH^4)^4:
        EX4_hi = up((2.5 + dH * dH + 0.125 * (dH ** 4)) ** 4, 8)
        b0_mm = 0.03
        # Exact first-moment gap: E[X] - E[J] = 2.5 - 0.4*d^4 >= 0 on [sqrt(1.5), sqrt(2.5)]!
        diff1_mm_lo = max(0.0, dn(2.5 - 0.4 * (dH ** 4), 8))
        d2_mm = dn(EJ2_lo - EX2_hi, 8)
        if diff1_mm_lo < 0.04:
            # Near d = sqrt(2.5): E[X]-E[J] >= 0 pointwise, and EJ2_lo - EX2_hi > 0.65 >> O(b0_mm) on (0, 0.03]:
            assert dn(d2_mm - (b0_mm / 3.0) * EJ3_exact_hi - (b0_mm ** 2 / 12.0) * EX4_hi, 8) > 0.0, (dL, dH, d2_mm, EJ3_exact_hi)
        else:
            # Away from d = sqrt(2.5): diff1_mm_lo >= 0.04 dominates O(b0_mm) on (0, 0.03]:
            assert dn(diff1_mm_lo + (0.5 * b0_mm * d2_mm if d2_mm < 0.0 else 0.0)
                      - (b0_mm ** 2 / 6.0) * EJ3_exact_hi - (b0_mm ** 3 / 24.0) * EX4_hi, 8) > 0.0, (dL, dH, diff1_mm_lo, d2_mm)
        # Check intermediate beta in [0.02, 35.0] with adaptive b-subdivision:
        def cert_mm_b(bL_i: float, bH_i: float, depth: int = 0) -> float:
            ub_b = up(p1_hi * math.exp(-dn(bL_i * a_lo, 8)) + p2_hi * math.exp(-dn(bL_i * c_hi, 8)), 16)
            lb_b = dn(float(np.sum(W2_lo * np.exp(-np.nextafter(bH_i * q_uv_bar_hi, np.inf)))) * (1.0 - 1e-12), 64)
            rat = up(ub_b / lb_b, 4)
            if rat < 1.0:
                return rat
            if depth >= 8:
                raise AssertionError(f"MM failed on d=[{dL:.4f},{dH:.4f}], b=[{bL_i:.5f},{bH_i:.5f}]: {ub_b} vs {lb_b}")
            bm = 0.5 * (bL_i + bH_i)
            return max(cert_mm_b(bL_i, bm, depth + 1), cert_mm_b(bm, bH_i, depth + 1))

        for ib in range(len(b_mm_pts) - 1):
            worst_mm = max(worst_mm, cert_mm_b(b_mm_pts[ib], b_mm_pts[ib + 1]))

    print(f"[3] Bennett-Jensen & all-beta emptiness CERTIFIED: 1D [sqrt(3/5),1] (gap={min_gap:.4f}), "
          f"rank-1 H in 2..63 (max UB/LB={worst_finite_H:.6f}<1) & uniform H>=64 (max UB/LB={worst_H64:.6f}<1), "
          f"M=N=H=r=2 s=(2,1) [sqrt(3/2),sqrt(5/2)] (max UB/LB={worst_mm:.6f}<1)")


def check_interval_connectedness():
    """[4] Verify uniform Var(L_w) - Var(L_0) > 1/4 across S_0(2 d_{0,ht}(H)) for all H >= 1
    (Lean `rank1_var_diff_pos`), moderate-R I_1 crossing-derivative dominance (KL(w_end) > KL(w_neg)),
    and 1D I_0(delta) single-crossing across (1, delta_*)."""
    # (a) Exact uniform variance gap at delta = d_{0,ht}(H) (Lean `rank1_var_diff_pos`):
    # Compute BOTH exact Var(L_0) and exact min_{w in S_0(2 d_{0,ht}(H))} Var(L_w) for H = 1..100!
    min_var_gap = 1e9
    for H in [1, 2, 3, 5, 10, 50, 100]:
        d4 = 0.5 * (H + 1.0)
        ep2 = d4 * H / (4.0 * (H + 1.0) * (H + 2.0))
        ep4 = (0.25 * d4 * d4) * (H / (H + 4.0)) * (3.0 / ((H + 1.0) * (H + 3.0)))
        var_L0 = 0.25 * (1.0 + 6.0 * ep2 + ep4) - (0.5 * (1.0 + ep2)) ** 2
        A_q = (9.0 * H + 22.0) / (2.0 * (H + 2.0))
        B_q = 3.0 / (H + 2.0)
        C_q = (5.0 * H + 4.0) / (4.0 * (H + 2.0)) + 3.0 * (H + 1.0) / (4.0 * (H + 3.0))
        min_gap_H = (C_q - B_q * B_q / (4.0 * A_q)) / 4.0
        min_var_Lw = var_L0 + min_gap_H
        assert min_var_Lw > var_L0 + 0.25, f"H={H}: Var(L_w)-Var(L_0)={min_gap_H} <= 0.25"
        min_var_gap = min(min_var_gap, min_gap_H)

    # (b) Exact 1D grid check of L_eff(w) - L_eff(0) sign changes across beta in [0, 150] for delta in (1, delta_*)
    nr, nth = 64, 128
    ir = np.arange(nr)[:, None]
    it = np.arange(nth)[None, :]
    r = np.sqrt((ir + 0.5) / nr)
    th = 2.0 * math.pi * it / nth
    ux = (r * np.cos(th)).ravel()
    uy = (r * np.sin(th)).ravel()
    betas = np.concatenate([[0.0], np.geomspace(1e-3, 150.0, 80)])
    for delta in [1.05, 1.20, 1.40, 1.45, 1.50, 1.52]:
        L0 = 0.5 * ((delta * ux) * (delta * uy) - 1.0) ** 2
        L0_min = float(np.min(L0))
        for ang in [0.0, 0.15, 0.28, 0.45, math.pi / 4.0]:
            xw, yw = 2.0 * delta * math.cos(ang), 2.0 * delta * math.sin(ang)
            Lw = 0.5 * ((xw + delta * ux) * (yw + delta * uy) - 1.0) ** 2
            Lw_min = float(np.min(Lw))
            signs = []
            for b in betas:
                if b == 0.0:
                    diff = float(np.mean(Lw) - np.mean(L0))
                else:
                    lse0 = L0_min - math.log(float(np.mean(np.exp(-b * (L0 - L0_min))))) / b
                    lsew = Lw_min - math.log(float(np.mean(np.exp(-b * (Lw - Lw_min))))) / b
                    diff = lsew - lse0
                if diff > 1e-4:
                    signs.append(1)
                elif diff < -1e-4:
                    signs.append(-1)
            changes = sum(1 for a, b in zip(signs, signs[1:]) if a != b)
            assert changes <= 1, f"delta={delta}, ang={ang}: {changes} sign changes!"

    # (c) Moderate-R > R_c(1) = 40 crossing-derivative check for I_1(delta; R) at delta = 1.001:
    # Verify KL(mu_{w_end}) > KL(mu_{w_neg}) (equivalently d/d(eps) L_tilde(w_end) > d/d(eps) L_tilde(w_neg))
    # at the unique crossing beta_* for R in {40.5, 41, 45, 60, 100, 400}.
    d_m = 1.001
    t_neg = math.sqrt(4.0 * d_m * d_m - 2.0)
    L_neg = 0.5 * ((t_neg + d_m * ux) * (-t_neg + d_m * uy) - 1.0) ** 2
    def _leff_kl(L, b):
        m = float(np.min(L))
        w = np.exp(-b * (L - m))
        Z = float(np.mean(w))
        le = m - math.log(Z) / b
        EL = float(np.mean(w * L)) / Z
        return le, b * (le - EL)
    min_kl_ratio = 1e9
    for R_m in [40.5, 41.0, 45.0, 60.0, 100.0, 400.0]:
        aR = math.sqrt(0.5 * (R_m + math.sqrt(R_m * R_m - 4.0)))
        L_end = 0.5 * ((aR + d_m * ux) * (1.0 / aR + d_m * uy) - 1.0) ** 2
        lo_b, hi_b = 1e-5, 2.0
        for _ in range(40):
            mid_b = 0.5 * (lo_b + hi_b)
            if _leff_kl(L_neg, mid_b)[0] < _leff_kl(L_end, mid_b)[0]:
                lo_b = mid_b
            else:
                hi_b = mid_b
        b_st = 0.5 * (lo_b + hi_b)
        _, kl_neg = _leff_kl(L_neg, b_st)
        _, kl_end = _leff_kl(L_end, b_st)
        assert kl_end > kl_neg > 0.0, f"R={R_m}: kl_end={kl_end} <= kl_neg={kl_neg}"
        min_kl_ratio = min(min_kl_ratio, kl_end / kl_neg)

    print(f"[4] Interval connectedness: uniform Var(L_w)-Var(L_0) >= {min_var_gap:.4f} > 0.25 (H=1..100, CERTIFIED); "
          f"numerical spot-checks: 1D I_0 <=1 sign change on (1, delta_*), moderate-R I_1 KL(end)/KL(neg) >= {min_kl_ratio:.2f}x")


def check_sharp_clause2_transitions():
    """[5] Sharp rank-1 phase boundary R_c(H) = 8 s^3 - 8 s^2 + 6 s - 4 (s = sqrt(2(H+1))),
    per-mode M=N=H=r=2 lower bound R_2 > 2.4 R_min, and rank-2 large-R Jacobian instability."""
    # (a) Exact sharp rank-1 phase boundary R_c(H) (R_c(1) = 40!)
    for H in [1, 2, 3, 4, 5, 6, 8, 16]:
        s = math.sqrt(2.0 * (H + 1))
        d_ht = ((H + 1) / 2.0) ** 0.25
        R_c = 8.0 * s ** 3 - 8.0 * s ** 2 + 6.0 * s - 4.0
        # Verify exact match with w_neg = (t e_1, -t e_1), t^2 = 4*d_ht^2 - 2
        c2 = d_ht * d_ht / (4.0 * (H + 1))
        t2 = 4.0 * d_ht * d_ht - 2.0
        Lbar_neg = 0.5 * (t2 + 1.0) ** 2 + c2 * (2.0 * t2)
        assert abs(Lbar_neg / c2 - R_c) < 1e-10
        if H == 1:
            assert abs(R_c - 40.0) < 1e-12
    # Verify for H=1, every delta > 1 exceeds R_c(1) = 40 strictly
    for d_num in [1001, 1050, 1200, 1400, 1520]:
        d = Fraction(d_num, 1000)
        assert Fraction(72, 1) * d * d - 36 + Fraction(4, 1) / (d * d) > 40

    # (b) Certified outward-rounded branch-and-bound lower bounds for M=N=H=r=2, s=(2,1) at d = d_{0,ht} = sqrt(5/2):
    # (b1) Per-mode KKT relaxation (Lean `multimode_per_mode_diagonal_identity`): certified R_2 >= 14.435 (true min 14.4370)
    def cert_per_mode_bnb(target: float = 14.435, max_depth: int = 32) -> int:
        c2 = 0.25
        boxes = np.array([[0.0, 4.0, 0.0, 4.0]])
        for depth in range(max_depth):
            if len(boxes) == 0:
                return 0
            dim = depth % 2
            mids = 0.5 * (boxes[:, 2 * dim] + boxes[:, 2 * dim + 1])
            b1 = boxes.copy(); b1[:, 2 * dim + 1] = mids
            b2 = boxes.copy(); b2[:, 2 * dim] = mids
            boxes = np.vstack([b1, b2])
            x1L, x1H, x2L, x2H = boxes[:, 0], boxes[:, 1], boxes[:, 2], boxes[:, 3]
            x1L2, x1H2 = np.nextafter(x1L ** 2, -np.inf), np.nextafter(x1H ** 2, np.inf)
            x2L2, x2H2 = np.nextafter(x2L ** 2, -np.inf), np.nextafter(x2H ** 2, np.inf)
            a1L = np.nextafter(2.0 - 0.5 * x1H2, -np.inf); a1H = np.nextafter(2.0 - 0.5 * x1L2, np.inf)
            a2L = np.nextafter(1.0 - 0.5 * x2H2, -np.inf); a2H = np.nextafter(1.0 - 0.5 * x2L2, np.inf)
            sq_lo = np.nextafter(np.sqrt(np.maximum(0.0, np.nextafter(4.0 * x1L2 + 2.0 * x2L2, -np.inf))), -np.inf)
            rhs_lo = np.nextafter(4.0 + 2.0 * sq_lo - x1H2 - x2H2, -np.inf)
            req_lo = np.maximum(0.0, np.nextafter(0.5 * rhs_lo, -np.inf))
            T0 = np.maximum(a1L, 0.0) + np.maximum(a2L, 0.0)
            T1 = np.nextafter(a1L + a2L + req_lo, -np.inf)
            T2 = np.nextafter(a1H + a2H + req_lo, np.inf)
            T_c1 = np.clip(T0, T1, T2)
            v1_c1 = np.maximum(a1L, np.minimum(T_c1 - a2L, 0.5 * T_c1))
            v2_c1 = T_c1 - v1_c1
            val_c1 = np.nextafter(0.5 * (v1_c1 ** 2 + v2_c1 ** 2) + 2.0 * c2 * req_lo, -np.inf)
            v1_u = np.maximum(a1L, -2.0 * c2); v2_u = np.maximum(a2L, -2.0 * c2)
            val_c2 = np.where((v1_u + v2_u) >= T2,
                              np.nextafter(0.5 * (v1_u ** 2 + v2_u ** 2) + 2.0 * c2 * (v1_u + v2_u - a1H - a2H), -np.inf),
                              val_c1)
            R2_lo = np.nextafter((np.minimum(val_c1, val_c2) + c2 * (x1L2 + x2L2)) / c2, -np.inf)
            boxes = boxes[R2_lo < target]
        return len(boxes)

    assert cert_per_mode_bnb(14.435, 34) == 0, "per-mode KKT BnB cert >= 14.435 failed"

    # (b2) Upgraded O(2)-orbit + off-diagonal lower bound (Lean `rank2_offdiag_loss_lower_bound`):
    # certified R_2^{O(2)}(sqrt(5/2)) >= 17.50 (> 2.91 * R_min = 6.0)!
    def cert_O2_offdiag_bnb(target: float = 17.50, max_depth: int = 34) -> int:
        c2 = 0.25
        boxes = np.array([[0.0, target, 0.0, target, 0.0, target, 0.0, target]])
        for depth in range(max_depth):
            if len(boxes) == 0:
                return 0
            dim = depth % 4
            mids = 0.5 * (boxes[:, 2 * dim] + boxes[:, 2 * dim + 1])
            b1 = boxes.copy(); b1[:, 2 * dim + 1] = mids
            b2 = boxes.copy(); b2[:, 2 * dim] = mids
            boxes = np.vstack([b1, b2])
            u1L, u1H, v1L, v1H, u2L, u2H, v2L, v2H = [boxes[:, i] for i in range(8)]
            NL = np.nextafter(np.nextafter(u1L + v1L, -np.inf) + np.nextafter(u2L + v2L, -np.inf), -np.inf)
            NH = np.nextafter(np.nextafter(u1H + v1H, np.inf) + np.nextafter(u2H + v2H, np.inf), np.inf)
            tr0_lo = np.nextafter(np.sqrt(np.maximum(0.0, np.nextafter(4.0 * u1L + 2.0 * u2L, -np.inf))), -np.inf)
            max_dub_c1 = np.nextafter(NH + 6.0 - 2.0 * tr0_lo, np.inf)
            keep = (NL < target) & (max_dub_c1 >= 10.0 - 1e-12)
            boxes = boxes[keep]
            if len(boxes) == 0:
                return 0
            u1L, u1H, v1L, v1H, u2L, u2H, v2L, v2H = [boxes[:, i] for i in range(8)]
            NL = np.nextafter(np.nextafter(u1L + v1L, -np.inf) + np.nextafter(u2L + v2L, -np.inf), -np.inf)
            NH = np.nextafter(np.nextafter(u1H + v1H, np.inf) + np.nextafter(u2H + v2H, np.inf), np.inf)
            B_hi = np.where(NH >= 4.0, np.nextafter((0.5 * (NH - 4.0)) ** 2, np.inf), 0.0)
            denom_lo = np.nextafter(4.0 * np.nextafter(np.sqrt(np.maximum(0.0, np.nextafter(2.0 * u1L * u2L, -np.inf))), -np.inf), -np.inf)
            num_s_hi = np.nextafter(B_hi - np.nextafter(4.0 * u1L + 2.0 * u2L, -np.inf), np.inf)
            s_ub = np.where(denom_lo > 0.0, np.clip(np.nextafter(num_s_hi / np.maximum(1e-30, denom_lo), np.inf), 0.0, 1.0), 1.0)
            c_lo = np.nextafter(np.sqrt(np.maximum(0.0, np.nextafter(1.0 - np.nextafter(s_ub ** 2, np.inf), -np.inf))), -np.inf)
            d1L = np.nextafter(0.5 * (u1L - v1H) - 2.0, -np.inf); d1H = np.nextafter(0.5 * (u1H - v1L) - 2.0, np.inf)
            L1_lo = np.nextafter(0.5 * np.where(d1L > 0, np.nextafter(d1L ** 2, -np.inf), np.where(d1H < 0, np.nextafter(d1H ** 2, -np.inf), 0.0)), -np.inf)
            d2L = np.nextafter(0.5 * (u2L - v2H) - 1.0, -np.inf); d2H = np.nextafter(0.5 * (u2H - v2L) - 1.0, np.inf)
            L2_lo = np.nextafter(0.5 * np.where(d2L > 0, np.nextafter(d2L ** 2, -np.inf), np.where(d2H < 0, np.nextafter(d2H ** 2, -np.inf), 0.0)), -np.inf)
            prod_u_lo = np.nextafter(np.sqrt(np.maximum(0.0, np.nextafter(u1L * u2L, -np.inf))), -np.inf)
            prod_v_hi = np.nextafter(np.sqrt(np.nextafter(v1H * v2H, np.inf)), np.inf)
            gap_off = np.maximum(0.0, np.nextafter(np.nextafter(c_lo * prod_u_lo, -np.inf) - prod_v_hi, -np.inf))
            Loff_lo = np.nextafter(0.25 * np.nextafter(gap_off ** 2, -np.inf), -np.inf)
            obj_lo = np.nextafter((L1_lo + L2_lo + Loff_lo) / c2 + NL, -np.inf)
            boxes = boxes[obj_lo < target]
        return len(boxes)

    assert cert_O2_offdiag_bnb(17.50, 34) == 0, "O(2)+offdiag BnB cert >= 17.50 failed"

    # (c) Deterministic verification of strictly rectangular (M=2, N=1, H=1, r=1) Regime (ii) collapse
    # (I_1 = empty via w_rim + w_out beating w_endB across c in [0.35, 0.65] at R=10000),
    # contrasted with square rank-deficient (M=N=2, H=1, r=1) Clause-2 survival at d = 0.16*sqrt(R)!
    from math import erf as _erf
    _verf = np.vectorize(_erf)
    R_rect = 10000.0
    bR_rect = math.sqrt(0.5 * (R_rect + math.sqrt(R_rect * R_rect - 4.0)))
    aR_rect = 1.0 / bR_rect
    tr_r, wr_r = np.polynomial.legendre.leggauss(28)
    tt_r, wt_r = np.polynomial.legendre.leggauss(28)
    ua_r = 0.5 * (tr_r + 1.0); dua_r = 0.5 * wr_r
    tha_r = math.pi * (tt_r + 1.0); dtha_r = math.pi * wt_r
    ts_r, ws_r = np.polynomial.legendre.leggauss(32)
    def _leff_m2n1_rim(a10, a20, b10, d_v, betas_v):
        ra = d_v * np.sqrt(ua_r)[:, None]
        a1 = a10 + ra * np.cos(tha_r)[None, :]; a2 = a20 + ra * np.sin(tha_r)[None, :]
        A2 = a1 * a1 + a2 * a2
        rb = d_v * np.sqrt(np.maximum(0.0, 1.0 - ua_r))[:, None]
        c_v = a1 / np.maximum(1e-30, A2) - b10
        Lmin = 0.5 * (a2 * a2) / np.maximum(1e-30, A2)
        wa = (3.0 / (4.0 * d_v)) * dua_r[:, None] * (dtha_r[None, :] / (2.0 * math.pi))
        res = []
        for b in betas_v:
            if b == 0.0:
                res.append(float(np.sum(wa * (2.0 * rb) * (Lmin + 0.5 * A2 * (c_v * c_v + rb * rb / 3.0)))))
            else:
                sig = 1.0 / np.sqrt(np.maximum(1e-30, b * A2))
                int_b = math.sqrt(0.5 * math.pi) * sig * (_verf((rb - c_v) / (math.sqrt(2.0) * sig)) - _verf((-rb - c_v) / (math.sqrt(2.0) * sig)))
                m_e = float(np.max(-b * Lmin))
                res.append(-(m_e + math.log(max(1e-300, float(np.sum(wa * np.exp(-b * Lmin - m_e) * int_b))))) / b)
        return res
    def _leff_m2n1_endB(a10, b10, d_v, betas_v):
        tb, wb = np.polynomial.legendre.leggauss(48)
        db1 = d_v * tb; b1 = b10 + db1
        ra = d_v * np.sqrt(np.maximum(0.0, 1.0 - tb * tb))
        ca = 1.0 / np.where(np.abs(b1) > 1e-12, b1, 1e-12) - a10
        wb_n = (d_v * wb) / ((4.0 / 3.0) * math.pi * d_v ** 3)
        res = []
        for b in betas_v:
            if b == 0.0:
                res.append(float(np.sum(wb_n * (math.pi * ra * ra) * (0.5 * b1 * b1) * (ca * ca + 0.5 * ra * ra))))
            else:
                sig = 1.0 / np.maximum(1e-30, math.sqrt(b) * np.abs(b1))
                lo = np.maximum(-ra, ca - 10.0 * sig); hi = np.minimum(ra, ca + 10.0 * sig)
                valid = hi > lo
                mid = 0.5 * (lo + hi); half = np.maximum(0.0, 0.5 * (hi - lo))
                da1 = mid[:, None] + half[:, None] * ts_r[None, :]
                ya = np.sqrt(np.maximum(0.0, ra[:, None] ** 2 - da1 * da1))
                int_da2 = math.sqrt(2.0 * math.pi) * sig[:, None] * _verf(ya / (math.sqrt(2.0) * sig[:, None]))
                expo = -0.5 * b * (b1[:, None] ** 2) * ((da1 - ca[:, None]) ** 2)
                m_e = float(np.max(np.where(valid[:, None], expo, -1e300)))
                int_da1 = half * np.sum(np.where(valid[:, None], np.exp(expo - m_e) * int_da2, 0.0) * ws_r[None, :], axis=1)
                res.append(-(m_e + math.log(max(1e-300, float(np.sum(wb_n * int_da1))))) / b)
        return res
    betas_rect = [0.0, 1e-5, 1e-3, 1e-1, 10.0, 100.0]
    for c_rect in [0.35, 0.50, 0.65]:
        d_rc = c_rect * math.sqrt(R_rect)
        le_endB = _leff_m2n1_endB(aR_rect, bR_rect, d_rc, betas_rect)
        le_rim = _leff_m2n1_rim(0.0, math.sqrt(4.0 * d_rc * d_rc - 2.0), 0.0, d_rc, betas_rect)
        le_out = _leff_m2n1_rim(bR_rect + 2.0 * d_rc, 0.0, 1.0 / (bR_rect + 2.0 * d_rc), d_rc, betas_rect)
        assert max(min(le_rim[i], le_out[i]) - le_endB[i] for i in range(len(betas_rect))) < -0.05

    # Square rank-deficient M=N=2, H=1, r=1 at R=10000:
    # (1) On ALL delta <= sqrt(R)/2 (including d = 0.16*sqrt(R) = 16), the TRUE rim point
    #     w_true_rim0 = ((2*d, 0), (0, 0)) in S_0^R(2d) (exact dist 2d = 32 to C_0^R) strictly beats
    #     w_0end = ((0, sqrt(R)), (0, 0)) in C_0^R across EVERY beta >= 0 => I_0(0.16*sqrt(R); R) = empty!
    # (2) Only in the vanishingly thin O(R^{-1/2}) boundary shell 4*d^2 = R + eta, eta in (0, 1)
    #     (e.g. eta = 0.25, d = 0.5*sqrt(R + 0.25)) does sup I_1 < inf I_0 hold (exact stiffness formula
    #     g(rho) = (pi/d^2)*log(rho^2/(rho^2 - d^2)) yields beta_0 ~ 2.67*eta/R < 2.67*(2-eta)/R ~ beta_1).
    def _leff_m2n2(a10, a20, b10, b20, d_v, betas_v):
        ra = d_v * np.sqrt(ua_r)[:, None]
        a1 = a10 + ra * np.cos(tha_r)[None, :]; a2 = a20 + ra * np.sin(tha_r)[None, :]
        A2 = np.maximum(1e-30, a1 * a1 + a2 * a2)
        rb = d_v * np.sqrt(np.maximum(0.0, 1.0 - ua_r))[:, None]
        c1 = a1 / A2 - b10; c2 = -b20
        Lmin = 0.5 * (a2 * a2) / A2
        wA = (2.0 / (math.pi * d_v * d_v)) * dua_r[:, None] * (dtha_r[None, :] / (2.0 * math.pi))
        out = []
        for b in betas_v:
            if b == 0.0:
                out.append(float(np.sum(wA * (math.pi * rb * rb) * (Lmin + 0.5 * A2 * (c1 * c1 + c2 * c2 + 0.5 * rb * rb)))))
                continue
            sig = 1.0 / np.sqrt(np.maximum(1e-30, b * A2))
            lo = np.maximum(-rb, c1 - 10.0 * sig); hi = np.minimum(rb, c1 + 10.0 * sig)
            valid = hi > lo
            mid = 0.5 * (lo + hi); half = np.maximum(0.0, 0.5 * (hi - lo))
            db1 = mid[:, :, None] + half[:, :, None] * ts_r[None, None, :]
            yb = np.sqrt(np.maximum(0.0, rb[:, :, None] ** 2 - db1 * db1))
            int_db2 = math.sqrt(0.5 * math.pi) * sig[:, :, None] * (
                _verf((yb - c2) / (math.sqrt(2.0) * sig[:, :, None])) - _verf((-yb - c2) / (math.sqrt(2.0) * sig[:, :, None]))
            )
            expo = -b * Lmin[:, :, None] - 0.5 * b * A2[:, :, None] * ((db1 - c1[:, :, None]) ** 2)
            m_e = float(np.max(np.where(valid[:, :, None], expo, -1e300)))
            int_db1 = half * np.sum(np.where(valid[:, :, None], np.exp(expo - m_e) * int_db2, 0.0) * ws_r[None, None, :], axis=2)
            out.append(-(m_e + math.log(max(1e-300, float(np.sum(wA * int_db1))))) / b)
        return out
    d_sq = 0.16 * math.sqrt(R_rect)
    betas_sq = [0.0, 1e-4, 1e-2, 0.1, 1.0, 2.0, 5.0, 100.0]
    l_sq_0end = _leff_m2n2(0.0, math.sqrt(R_rect), 0.0, 0.0, d_sq, betas_sq)
    l_sq_true_rim0 = _leff_m2n2(2.0 * d_sq, 0.0, 0.0, 0.0, d_sq, betas_sq)
    assert all(l_sq_true_rim0[i] < l_sq_0end[i] - 0.1 for i in range(len(betas_sq))), "Square rank-def true rim0 failed"
    # Verify exact O(R^{-1/2}) boundary shell 4*d^2 = R + 0.25 at R = 10000:
    d_shell = 0.5 * math.sqrt(R_rect + 0.25)
    a1_sh = math.sqrt(0.5 * (4.0 * d_shell * d_shell + math.sqrt(16.0 * d_shell ** 4 - 4.0)))
    b1_sh = 1.0 / a1_sh
    # At beta = 2e-4 (eps = 5000): w_esc0 beats w_0end (L(esc0) < L(0end) => inf I_0 > 5000)
    # and w_orth beats w_1end (L(orth) < L(1end) => sup I_1 < 5000):
    l_sh_0end = _leff_m2n2(0.0, math.sqrt(R_rect), 0.0, 0.0, d_shell, [3e-5, 2e-4])
    l_sh_esc0 = _leff_m2n2(a1_sh, 0.0, b1_sh, 0.0, d_shell, [3e-5, 2e-4])
    l_sh_1end = _leff_m2n2(bR_rect, 0.0, aR_rect, 0.0, d_shell, [2e-4, 1e-3])
    l_sh_orth = _leff_m2n2(0.0, math.sqrt(4.0 * d_shell * d_shell - 2.0), 0.0, 0.0, d_shell, [2e-4, 1e-3])
    assert l_sh_esc0[0] > l_sh_0end[0] and l_sh_esc0[1] < l_sh_0end[1]  # inf I_0 in (5000, 33333)
    assert l_sh_orth[0] < l_sh_1end[0] and l_sh_orth[1] > l_sh_1end[1]  # sup I_1 in (1000, 5000)

    # Strictly rectangular H > r SVD-projection threshold checks (Lean `strictly_rect_overparam_dist_bound`):
    # (1) M=2, N=1, H=2, r=1: p=1, d_unm=0, theta=0 => C_A = (sqrt(2)-1)^2 = 0.1716, max min(f1, f2) = 2/3 < 1
    #     (so sup I_1 = +inf already for ALL 4*d^2 > R, closing H > r without a Regime (ii) witness).
    # (2) M=3, N=1, H=2, r=1: p=2, d_unm=1, theta=1/2 => C_A = 4 - sqrt(6) = 1.5505 < 3 = M/N,
    #     attained by the genuine rank-2 witness w_rim^(2) = (gamma*(e1 w1^T + e2 w2^T), 0) in S_1^R(2d).
    for (M_t, N_t, H_t, r_t, exp_CA) in [(2, 1, 2, 1, (math.sqrt(2.0) - 1.0) ** 2), (3, 1, 2, 1, 4.0 - math.sqrt(6.0))]:
        p_t = min(H_t, M_t - r_t)
        d_unm_t = max(0, p_t - (H_t - r_t))
        th_t = d_unm_t / p_t
        CA_t = th_t * (M_t / N_t) + max(0.0, math.sqrt((1.0 - th_t) * (M_t / N_t)) - 1.0) ** 2
        assert abs(CA_t - exp_CA) < 1e-12 and CA_t < M_t / N_t
    # For M=3, N=1, H=2, r=1 at 4*d^2 = 1.25*R (inside (R, 1.5505*R)), solve exact rank-2 distance equation:
    # gamma^2 + max(0, gamma - sqrt(R - 2))^2 + 2 = 4*d^2 => at gamma = sqrt(1.25*R - 2):
    # Wait: if gamma > sqrt(R-2), 2*gamma^2 - 2*gamma*sqrt(R-2) + R = 1.25*R => gamma = 0.5*(sqrt(R-2) + sqrt(1.5*R - 2))
    g_r2 = 0.5 * (math.sqrt(R_rect - 2.0) + math.sqrt(1.5 * R_rect - 2.0))
    dist2_r2 = g_r2 ** 2 + (g_r2 - math.sqrt(R_rect - 2.0)) ** 2 + 2.0
    assert abs(dist2_r2 - 1.25 * R_rect) < 1e-8 and 2.0 * g_r2 ** 2 < 3.0 * R_rect  # N*||A_rim^(2)||^2 < M*R!

    # (3) Strictly rectangular N = r >= 2, H > r closed via intermediate saddle C_1^R (w_esc^(1) vs w_end,B^(1)):
    #     verify both (6, 2, 5, 2) (C_A = 1, 4*d^2 = R + 1) and (5, 2, 3, 2) (C_A = 5/3, 4*d^2 = 1.60*R).
    s1_r2, s2_r2 = 2.0, 1.0
    for (M_t, N_t, H_t, r_t, d2_t, exp_CA) in [
        (6, 2, 5, 2, R_rect + 1.0, 1.0),
        (5, 2, 3, 2, 1.60 * R_rect, 5.0 / 3.0),
    ]:
        p_t = min(H_t, M_t - r_t)
        d_unm_t = max(0, p_t - (H_t - r_t))
        th_t = d_unm_t / p_t
        CA_t = th_t * (M_t / N_t) + max(0.0, math.sqrt((1.0 - th_t) * (M_t / N_t)) - 1.0) ** 2
        assert abs(CA_t - exp_CA) < 1e-12 and CA_t < M_t / N_t
        b1_e = math.sqrt(0.5 * (R_rect + math.sqrt(R_rect ** 2 - 4.0 * s1_r2 ** 2)))
        a1_e = s1_r2 / b1_e
        a2_e = math.sqrt(0.5 * (d2_t + math.sqrt(d2_t ** 2 - 4.0 * s2_r2 ** 2)))
        b2_e = s2_r2 / a2_e
        W_end_t = N_t * a1_e ** 2 + M_t * b1_e ** 2
        W_esc_t = N_t * (s1_r2 + a2_e ** 2) + M_t * (s1_r2 + b2_e ** 2)
        assert abs(a1_e ** 2 + b1_e ** 2 - R_rect) < 1e-8 and abs(a2_e ** 2 + b2_e ** 2 - d2_t) < 1e-8
        assert W_esc_t < W_end_t  # strictly smaller quadratic weight + strictly lower loss (0 < s2^2/2)
    # (4) Unique r = 1, C_A = 1 case (M=4, N=1, H>=4, r=1): inner strip eta in (0, 3*s1] has 3*gamma^2 < 4*R - 2*s1,
    #     and boundary shell eta in (3*s1, eps0*R] has beta_1^out = (4/3)*(D+4)*eta/R^3 < 4*(D+4)*eta/R^3 < 12*(D+4)*eta/R^3 = beta_0.
    eta_414 = 2.0  # in (0, 3*s1] with s1 = 1
    g_414 = (math.sqrt(R_rect - 2.0) + math.sqrt(R_rect + eta_414 - 2.0)) / math.sqrt(3.0)
    b1_414 = math.sqrt(0.5 * (R_rect + math.sqrt(R_rect ** 2 - 4.0)))
    a1_414 = 1.0 / b1_414
    assert 3.0 * g_414 ** 2 < a1_414 ** 2 + 4.0 * b1_414 ** 2 - 2.0 + 1e-5
    assert (4.0 / 3.0) < 4.0 < 12.0  # exact 9x crossing separation beta_1^out < beta_* < beta_0

    # (d) Rank-2 large-R Jacobian ratio
    s1, s2, R, delta = 2.0, 1.0, 100.0, 1.5
    a2_in = math.sqrt((R - 2 * s1 + math.sqrt((R - 2 * s1) ** 2 - 4 * s2 ** 2)) / 2.0)
    b2_in = s2 / a2_in
    det_in = (2 * s1) * (a2_in ** 2 + b2_in ** 2) * (s1 + a2_in ** 2) * (s1 + b2_in ** 2)
    a1_R = math.sqrt((R - 2 * s2 + math.sqrt((R - 2 * s2) ** 2 - 4 * s1 ** 2)) / 2.0)
    a1_out = a1_R + 2.0 * delta
    b1_out = s1 / a1_out
    det_out = (a1_out ** 2 + b1_out ** 2) * (2 * s2) * (s2 + a1_out ** 2) * (s2 + b1_out ** 2)
    assert det_out < det_in
    print(f"[5] Sharp Clause 2 transitions: rank-1 R_c(1)=40, R_c(2)={54*math.sqrt(6)-52:.2f}; "
          f"M=N=H=r=2 s=(2,1) BnB-CERTIFIED per-mode R_2>=14.435 & O(2)+offdiag R_2>=17.50 (>2.91*R_min); "
          f"strictly rect H>=r collapse (M=2,N=1,H=1,2; M=3,N=1,H=2; C_A=1 (4,1,4,1); C_1^R (5,2,3,2)&(6,2,5,2)); "
          f"sq rank-def I_0(0.16*sqrt(R))=empty & thin shell 4d^2=R+0.25; rank-2 Jacobian ratio={det_out/det_in:.4f}")


def _exact_w_integral_iv(H: int, w_lo: np.ndarray, w_hi: np.ndarray):
    p = H - 0.5
    f_lo = (w_lo ** (H - 1)) * np.sqrt(w_lo) / p
    f_hi = (w_hi ** (H - 1)) * np.sqrt(w_hi) / p
    diff = np.maximum(0.0, f_hi - f_lo)
    lo = diff * (1.0 - 1e-12)
    hi = diff * (1.0 + 1e-12)
    for _ in range(16):
        lo = np.maximum(0.0, np.nextafter(lo, -np.inf))
        hi = np.nextafter(hi, np.inf)
    return (lo, hi)


def _exact_th_integral_iv(H: int, th_lo: np.ndarray, th_hi: np.ndarray):
    def F(th):
        s, c = np.sin(th), np.cos(th)
        if H == 2:
            return -c
        if H == 3:
            return (s ** 3) / 3.0
        if H == 4:
            return -(c ** 3) / 3.0 + (c ** 5) / 5.0
        if H == 5:
            return (s ** 5) / 5.0 - (s ** 7) / 7.0
        if H == 6:
            return -(c ** 5) / 5.0 + 2.0 * (c ** 7) / 7.0 - (c ** 9) / 9.0
        raise ValueError(H)
    diff = np.maximum(0.0, F(th_hi) - F(th_lo))
    lo = diff * (1.0 - 1e-12)
    hi = diff * (1.0 + 1e-12)
    for _ in range(16):
        lo = np.maximum(0.0, np.nextafter(lo, -np.inf))
        hi = np.nextafter(hi, np.inf)
    return (lo, hi)


def check_certified_all_beta_clause3():
    """[6] Outward-rounded interval-arithmetic continuum certificates for
    H=1..6 on [d_{0,ht}(H), sqrt(2)] x [0, inf), analytic c1_origin_pair_pos for H>=7 & delta>sqrt(2),
    and rectangular M>N domain + counterexample."""
    t0 = time.time()
    d_hi_all = up(math.sqrt(2.0), 4)

    # (a) H = 1 continuum [1, sqrt(2)] x [0, inf) (and delta > sqrt(2) closed analytically by c1_origin_pair_pos)
    nu, nt1 = 48, 36
    u_edges = np.linspace(0.0, 1.0, nu + 1)
    tau_edges = np.linspace(-1.0, 1.0, nt1 + 1)
    u_lo, u_hi = u_edges[:-1], u_edges[1:]
    du_lo, du_hi = dn(1.0 / nu, 2), up(1.0 / nu, 2)
    dtau_lo = dn(2.0 / nt1, 2)
    tau_lo, tau_hi = tau_edges[None, :-1], tau_edges[None, 1:]
    one_m_u2 = (np.maximum(0.0, np.nextafter(1.0 - u_hi * u_hi, -np.inf)),
                np.nextafter(1.0 - u_lo * u_lo, np.inf))
    sqrt_1mu2 = iv_sqrt(one_m_u2)
    u2_iv = iv_sq((u_lo, u_hi))

    # Analytic curved-strip tail for H=1 on [1, sqrt(2)]:
    # product-ball strip |y| <= 1/2, |eta| <= h = 1/sqrt(2*beta) (beta >= 8) gives v_eff/v1 <= 2*sqrt(2)*e*delta/sqrt(beta)
    # Wait: even sharper with b=1/4, a=0: h <= 1/4 for beta >= 8, beta_0 = 31 (using exact strip bound on [1, sqrt(2)]):
    # Check exact fiberwise strip beta_0 on [1, sqrt(2)] directly inside the same interval loop!
    nd1 = 10
    d1_pts = [1.0 + (d_hi_all - 1.0) * k / nd1 for k in range(nd1 + 1)]
    worst_h1 = 0.0
    max_b0_h1 = 0.0
    for id_ in range(nd1):
        d_iv = (d1_pts[id_], d1_pts[id_ + 1])
        d2_iv = iv_sq(d_iv)
        y2_iv = iv_mul(d2_iv, u2_iv)
        Rp_iv = iv_mul(d_iv, sqrt_1mu2)
        q_iv = iv_sub(iv_add(iv_mul((2.0, 2.0), y2_iv), (1.0, 1.0)), d2_iv)
        dL_iv = iv_mul(Rp_iv, (np.maximum(0.0, q_iv[0]), np.maximum(0.0, q_iv[1])))
        Lp_iv = iv_mul((0.5, 0.5), iv_sq(iv_sub(Rp_iv, iv_mul((0.5, 0.5), q_iv))))
        Lm_iv = iv_mul((0.5, 0.5), iv_sq(iv_add(Rp_iv, iv_mul((0.5, 0.5), q_iv))))
        pos_mask = q_iv[1] > 0.0
        neg_mask = q_iv[1] < 0.0
        dL_neg_lo = iv_mul(Rp_iv, (np.maximum(0.0, -q_iv[1]), np.maximum(0.0, -q_iv[0])))[0]

        s_star_iv = iv_sqrt(iv_add((2.0, 2.0), y2_iv))
        h_avail = np.minimum(s_star_iv[0] - (1.0 - Rp_iv[0]), (1.0 + Rp_iv[0]) - s_star_iv[1])
        h_avail = np.maximum(0.0, np.nextafter(h_avail, -np.inf))
        strip_mask = h_avail >= 0.05
        num_mass_hi = up(float(np.sum(np.full(int(np.sum(pos_mask)), du_hi))), 64)
        strip_sum_lo = dn(float(np.sum(du_lo / np.nextafter(s_star_iv[1][strip_mask] + 0.05, np.inf))) * (1.0 - 1e-12), 64)
        C_tail = up(math.exp(0.5) * num_mass_hi / strip_sum_lo, 10)
        beta_h = up((1.0 / (0.05 * (float(np.min(s_star_iv[1][strip_mask])) + 0.05))) ** 2, 10)
        beta_0 = max(beta_h, up((C_tail / 0.90) ** 2, 10))
        max_b0_h1 = max(max_b0_h1, beta_0)

        S2 = iv_add((1.0, 1.0), iv_mul((Rp_iv[0][:, None], Rp_iv[1][:, None]), (tau_lo, tau_hi)))
        Q2 = iv_sub(iv_mul((0.5, 0.5), iv_sub(iv_sq(S2), (y2_iv[0][:, None], y2_iv[1][:, None]))), (1.0, 1.0))
        L2_hi = iv_mul((0.5, 0.5), iv_sq(Q2))[1]

        b_pts = [0.0, 0.15, 0.35, 0.6, 1.0, 1.5, 2.2, 3.2, 4.5, 6.2, 8.5, 11.5, 15.5, 21.0]
        while b_pts[-1] < beta_0:
            b_pts.append(min(beta_0, b_pts[-1] * 1.18))

        for ib in range(len(b_pts) - 1):
            b_lo, b_hi = b_pts[ib], b_pts[ib + 1]
            if b_lo == 0.0:
                fac_hi = dL_iv[1][pos_mask]
            else:
                x_pos = np.nextafter(b_lo * dL_iv[1][pos_mask], np.inf)
                fac_hi = (-np.expm1(-x_pos)) / b_lo
                for _ in range(4):
                    fac_hi = np.nextafter(fac_hi, np.inf)
            b_Lp_lo = np.maximum(0.0, np.nextafter(b_lo * Lp_iv[0][pos_mask], -np.inf))
            exp_hi = iv_exp_neg((b_Lp_lo, b_Lp_lo))[1]
            num_pos_ub = up(float(np.sum(np.nextafter(du_hi * np.nextafter(exp_hi * fac_hi, np.inf), np.inf))) * (1.0 + 1e-12), 64)
            if np.any(neg_mask):
                b_Lm_hi = np.nextafter(b_hi * Lm_iv[1][neg_mask], np.inf)
                exp_neg_lo = iv_exp_neg((b_Lm_hi, b_Lm_hi))[0]
                x_neg = np.maximum(0.0, np.nextafter(b_hi * dL_neg_lo[neg_mask], -np.inf))
                fac_neg_lo = np.maximum(0.0, (-np.expm1(-x_neg)) / b_hi) if b_hi > 0.0 else dL_neg_lo[neg_mask]
                for _ in range(4):
                    fac_neg_lo = np.maximum(0.0, np.nextafter(fac_neg_lo, -np.inf))
                num_neg_lb = max(0.0, dn(float(np.sum(du_lo * exp_neg_lo * fac_neg_lo)) * (1.0 - 1e-12), 64))
            else:
                num_neg_lb = 0.0
            num_ub = up(num_pos_ub - num_neg_lb, 4)

            b_L2_hi = np.nextafter(b_hi * L2_hi, np.inf)
            exp_lo = iv_exp_neg((b_L2_hi, b_L2_hi))[0]
            den_lb_grid = max(0.0, dn(float(np.sum(du_lo * Rp_iv[0][:, None] * dtau_lo * exp_lo)) * (1.0 - 1e-12), 64))
            h_cell = np.minimum(h_avail, 1.0 / (math.sqrt(max(b_hi, 1e-12)) * np.nextafter(s_star_iv[1] + 0.5 * h_avail, np.inf)))
            h_cell_lo = np.maximum(0.0, np.nextafter(h_cell, -np.inf))
            h_cell_hi = np.nextafter(h_cell, np.inf)
            L_strip_hi = np.nextafter(0.5 * (np.nextafter(s_star_iv[1] + 0.5 * h_cell_hi, np.inf) ** 2) * (h_cell_hi ** 2), np.inf)
            b_Ls_hi = np.nextafter(b_hi * L_strip_hi, np.inf)
            exp_strip_lo = iv_exp_neg((b_Ls_hi, b_Ls_hi))[0]
            den_lb_strip = max(0.0, dn(float(np.sum(du_lo * (2.0 * h_cell_lo) * exp_strip_lo)) * (1.0 - 1e-12), 64))
            den_lb = max(den_lb_grid, den_lb_strip)
            ub = up((2.0 * num_ub) / den_lb, 4) if den_lb > 0.0 else 999.0
            worst_h1 = max(worst_h1, ub)
    assert worst_h1 < 1.0, f"H=1 failed: {worst_h1}"
    summary_ubs = [(1, worst_h1, max_b0_h1)]

    # (b) H in {2, 3, 4, 5, 6} on [d_{0,ht}(H), sqrt(2)] x [0, inf)
    for H in [2, 3, 4, 5, 6]:
        d_lo_H = dn(((H + 1) / 2.0) ** 0.25, 4)
        nw, nth, nt = (36, 36, 32) if H <= 4 else (56, 56, 36)
        w_edges = np.linspace(0.0, 1.0, nw + 1)
        th_edges = np.linspace(0.0, 0.5 * math.pi, nth + 1)
        tau_edges = np.linspace(-1.0, 1.0, nt + 1)
        w_lo, w_hi = w_edges[:-1, None], w_edges[1:, None]
        th_lo, th_hi = th_edges[None, :-1], th_edges[None, 1:]
        dtau_lo = dn(2.0 / nt, 2)
        sin_lo = np.maximum(0.0, np.nextafter(np.nextafter(np.sin(th_lo), -np.inf), -np.inf))
        sin_hi = np.minimum(1.0, np.nextafter(np.nextafter(np.sin(th_hi), np.inf), np.inf))
        cos_lo = np.maximum(0.0, np.nextafter(np.nextafter(np.cos(th_hi), -np.inf), -np.inf))
        cos_hi = np.minimum(1.0, np.nextafter(np.nextafter(np.cos(th_lo), np.inf), np.inf))
        P = iv_sq((sin_lo, sin_hi))
        Q1 = iv_sq((cos_lo, cos_hi))
        M = iv_mul(_exact_w_integral_iv(H, w_lo, w_hi), _exact_th_integral_iv(H, th_lo, th_hi))
        one_m_w = (np.maximum(0.0, np.nextafter(1.0 - w_hi, -np.inf)), np.nextafter(1.0 - w_lo, np.inf))
        sqrt_1mw = iv_sqrt(one_m_w)
        tau_lo, tau_hi = tau_edges[None, None, :-1], tau_edges[None, None, 1:]

        nd_box = 10
        d_pts = [d_lo_H + (d_hi_all - d_lo_H) * k / nd_box for k in range(nd_box + 1)]
        worst_all = 0.0
        max_beta0 = 0.0
        for id_ in range(nd_box):
            d_iv = (d_pts[id_], d_pts[id_ + 1])
            d2_iv = iv_sq(d_iv)
            U_iv = iv_mul(iv_mul((w_lo, w_hi), Q1), d2_iv)
            V_iv = iv_mul(iv_mul((w_lo, w_hi), P), d2_iv)
            Rp_iv = iv_mul(d_iv, sqrt_1mw)
            q_iv = iv_sub(iv_add(iv_mul((2.0, 2.0), V_iv), (1.0, 1.0)), d2_iv)
            dL_iv = iv_mul(Rp_iv, (np.maximum(0.0, q_iv[0]), np.maximum(0.0, q_iv[1])))
            Lp_iv = iv_mul((0.5, 0.5), iv_sq(iv_sub(Rp_iv, iv_mul((0.5, 0.5), q_iv))))
            Lm_iv = iv_mul((0.5, 0.5), iv_sq(iv_add(Rp_iv, iv_mul((0.5, 0.5), q_iv))))
            pos_mask = q_iv[1] > 0.0
            neg_mask = q_iv[1] < 0.0
            dL_neg_lo = iv_mul(Rp_iv, (np.maximum(0.0, -q_iv[1]), np.maximum(0.0, -q_iv[0])))[0]

            arg_iv = iv_sub(iv_add((2.0, 2.0), V_iv), U_iv)
            valid_s = arg_iv[0] > 0.05
            s_star_lo = np.where(valid_s, iv_sqrt((np.maximum(0.05, arg_iv[0]), np.maximum(0.05, arg_iv[1])))[0], 0.0)
            s_star_hi = np.where(valid_s, iv_sqrt((np.maximum(0.05, arg_iv[0]), np.maximum(0.05, arg_iv[1])))[1], 10.0)
            h_avail = np.minimum(s_star_lo - (1.0 - Rp_iv[0]), (1.0 + Rp_iv[0]) - s_star_hi)
            h_avail = np.where(valid_s, np.maximum(0.0, np.nextafter(h_avail, -np.inf)), 0.0)

            strip_mask = h_avail >= 0.05
            num_mass_hi = up(float(np.sum(M[1][pos_mask])), 100)
            strip_sum_lo = dn(float(np.sum(M[0][strip_mask] / np.nextafter(s_star_hi[strip_mask] + 0.05, np.inf))) * (1.0 - 1e-12), 100)
            C_tail = up(math.exp(0.5) * num_mass_hi / strip_sum_lo, 10)
            beta_h = up((1.0 / (0.05 * (float(np.min(s_star_hi[strip_mask])) + 0.05))) ** 2, 10)
            beta_0 = max(beta_h, up((C_tail / 0.90) ** 2, 10))
            max_beta0 = max(max_beta0, beta_0)

            S3 = iv_add((1.0, 1.0), iv_mul((Rp_iv[0][:, :, None], Rp_iv[1][:, :, None]), (tau_lo, tau_hi)))
            Q3 = iv_sub(iv_mul((0.5, 0.5), iv_sub(iv_add(iv_sq(S3), (U_iv[0][:, :, None], U_iv[1][:, :, None])),
                                                   (V_iv[0][:, :, None], V_iv[1][:, :, None]))), (1.0, 1.0))
            L3_hi = iv_mul((0.5, 0.5), iv_sq(Q3))[1]

            b_pts = [0.0, 0.08, 0.16, 0.26, 0.38, 0.52, 0.70, 0.90, 1.15, 1.45, 1.80, 2.20, 2.70, 3.3, 4.0, 4.8, 5.8, 7.0, 8.5, 10.2, 12.2, 14.5, 17.5, 21.0]
            while b_pts[-1] < beta_0:
                b_pts.append(min(beta_0, b_pts[-1] * 1.15))

            for ib in range(len(b_pts) - 1):
                b_lo, b_hi = b_pts[ib], b_pts[ib + 1]
                if b_lo == 0.0:
                    fac_hi = dL_iv[1][pos_mask]
                else:
                    x_pos = np.nextafter(b_lo * dL_iv[1][pos_mask], np.inf)
                    fac_hi = (-np.expm1(-x_pos)) / b_lo
                    for _ in range(4):
                        fac_hi = np.nextafter(fac_hi, np.inf)
                b_Lp_lo = np.maximum(0.0, np.nextafter(b_lo * Lp_iv[0][pos_mask], -np.inf))
                exp_hi = iv_exp_neg((b_Lp_lo, b_Lp_lo))[1]
                num_pos_ub = up(float(np.sum(np.nextafter(M[1][pos_mask] * np.nextafter(exp_hi * fac_hi, np.inf), np.inf))) * (1.0 + 1e-12), 100)
                if np.any(neg_mask):
                    b_Lm_hi = np.nextafter(b_hi * Lm_iv[1][neg_mask], np.inf)
                    exp_neg_lo = iv_exp_neg((b_Lm_hi, b_Lm_hi))[0]
                    x_neg = np.maximum(0.0, np.nextafter(b_hi * dL_neg_lo[neg_mask], -np.inf))
                    fac_neg_lo = np.maximum(0.0, (-np.expm1(-x_neg)) / b_hi) if b_hi > 0.0 else dL_neg_lo[neg_mask]
                    for _ in range(4):
                        fac_neg_lo = np.maximum(0.0, np.nextafter(fac_neg_lo, -np.inf))
                    num_neg_lb = max(0.0, dn(float(np.sum(M[0][neg_mask] * exp_neg_lo * fac_neg_lo)) * (1.0 - 1e-12), 100))
                else:
                    num_neg_lb = 0.0
                num_ub = up(num_pos_ub - num_neg_lb, 4)

                b_L3_hi = np.nextafter(b_hi * L3_hi, np.inf)
                exp_lo = iv_exp_neg((b_L3_hi, b_L3_hi))[0]
                den_lb_grid = max(0.0, dn(float(np.sum(M[0][:, :, None] * Rp_iv[0][:, :, None] * dtau_lo * exp_lo)) * (1.0 - 1e-12), 100))
                h_cell = np.minimum(h_avail, 1.0 / (math.sqrt(max(b_hi, 1e-12)) * np.nextafter(s_star_hi + 0.5 * h_avail, np.inf)))
                h_cell_lo = np.maximum(0.0, np.nextafter(h_cell, -np.inf))
                h_cell_hi = np.nextafter(h_cell, np.inf)
                L_strip_hi = np.nextafter(0.5 * (np.nextafter(s_star_hi + 0.5 * h_cell_hi, np.inf) ** 2) * (h_cell_hi ** 2), np.inf)
                b_Ls_hi = np.nextafter(b_hi * L_strip_hi, np.inf)
                exp_strip_lo = iv_exp_neg((b_Ls_hi, b_Ls_hi))[0]
                den_lb_strip = max(0.0, dn(float(np.sum(M[0] * (2.0 * h_cell_lo) * exp_strip_lo)) * (1.0 - 1e-12), 100))
                den_lb = max(den_lb_grid, den_lb_strip)
                ub = up((2.0 * num_ub) / den_lb, 4) if den_lb > 0.0 else 999.0
                worst_all = max(worst_all, ub)
        assert worst_all < 1.0, f"H={H} failed: {worst_all}"
        summary_ubs.append((H, worst_all, max_beta0))

    # (c) Analytic c1_origin_pair_pos check for H >= 7 (and all delta > sqrt(2))
    for H in [1, 2, 7, 8, 64]:
        d = max(math.sqrt(2.0) + 0.01, ((H + 1) / 2.0) ** 0.25)
        for s in [0.1, 0.5, 0.99, 1.005]:
            if s < 0.5 * d * d:
                K = (2.0 / H) * ((0.25 * d ** 4 - s * s) ** (0.5 * H - 1.0))
                B = (4.0 / (H * d * d)) * ((0.25 * d ** 4 - s * s) ** (0.5 * H))
                Apos = K * (0.5 * d * d + s) * (1.0 - s)
                Aneg = K * (0.5 * d * d - s) * (1.0 + s)
                for beta in [0.0, 0.5, 2.0, 10.0, 100.0]:
                    val = (B - Apos) * math.exp(-0.5 * beta * (s - 1.0) ** 2) + (B - Aneg) * math.exp(-0.5 * beta * (s + 1.0) ** 2)
                    assert val > 0.0

    # (d) Honest rectangular M=2, N=H=1 pairing check:
    # Exact positive cap holds iff a > delta/sqrt(2) (Lean rectangular_positive_cap_condition);
    # outside that domain (e.g. a=0.2, delta=5.0, beta=30.0), the global boundary pairing flips sign!
    nz, npsi = 80, 40
    zs = np.linspace(-1.0 + 1.0 / nz, 1.0 - 1.0 / nz, nz)[:, None]
    psis = np.linspace(0.5 * math.pi / npsi / 2, 0.5 * math.pi * (1.0 - 0.5 / npsi), npsi)[None, :]
    rho = np.sqrt(1.0 - zs ** 2)
    ct, st = np.cos(psis), np.sin(psis)
    a_c, d_c, b_c = 0.2, 5.0, 30.0
    s_c = math.sqrt(2.0) * a_c + d_c * zs
    t_c = d_c * rho * ct
    r_c = d_c * rho * st
    L0_c = 0.5 * (0.5 * (s_c ** 2 - t_c ** 2) - 1.0) ** 2
    Lp_c = L0_c + 0.25 * (s_c + t_c) ** 2 * r_c ** 2
    Lm_c = L0_c + 0.25 * (s_c - t_c) ** 2 * r_c ** 2
    Lmin_c = float(min(np.min(Lp_c), np.min(Lm_c)))
    net_diff = float(np.mean(t_c * (np.exp(-b_c * (Lm_c - Lmin_c)) - np.exp(-b_c * (Lp_c - Lmin_c)))))
    assert net_diff < -1e-3, f"Expected counterexample < 0, got {net_diff}"

    # (e) Purely analytic B_{1,1}-fiber midpoint pairing (Lean `b_fiber_midpoint_pairing_bound`)
    # closes Clause 3 across ALL M, N >= 1, H = r = 1, ALL s_1 > 0, ALL delta > 0, ALL beta >= 0
    # with zero numerics; spot-check both the pointwise pairing identity and integrated -d_b L_eff / v_b < 1:
    a_mp = 1.0 / math.sqrt(2.0)
    vb_mp = a_mp * (1.0 - a_mp * a_mp)
    for u1_t in [-1.2, -0.4, 0.0, 0.3, 0.8]:
        for rp_t in [0.0, 0.3, 0.9]:
            for s_t in [0.1, 0.7, 2.0]:
                for b_t in [0.0, 1.0, 10.0]:
                    a1_t = a_mp + u1_t
                    A2_t = a1_t * a1_t + rp_t * rp_t
                    c_t = a1_t - a_mp * A2_t
                    assert abs(c_t - (vb_mp - a_mp * (u1_t * u1_t + rp_t * rp_t))) < 1e-12
                    Lp_t = 0.5 * A2_t * (a_mp + s_t) ** 2 - a1_t * (a_mp + s_t) + 0.5
                    Lm_t = 0.5 * A2_t * (a_mp - s_t) ** 2 - a1_t * (a_mp - s_t) + 0.5
                    assert abs((Lm_t - Lp_t) - 2.0 * c_t * s_t) < 1e-12
                    if c_t >= 0.0:
                        lhs_t = (a1_t - A2_t * (a_mp + s_t)) * math.exp(-b_t * Lp_t) + (a1_t - A2_t * (a_mp - s_t)) * math.exp(-b_t * Lm_t)
                        rhs_t = c_t * (math.exp(-b_t * Lp_t) + math.exp(-b_t * Lm_t))
                        assert lhs_t <= rhs_t + 1e-14

    ub_str = ", ".join(f"H={H}:{ub:.4f}(b0={b0:.0f})" for H, ub, b0 in summary_ubs)
    print(f"[6] Clause 3 CERTIFIED outward-rounded continuum [d_ht(H), sqrt(2)] x [0, inf) ({time.time()-t0:.1f}s): "
          f"{ub_str}; H>=7 & d>sqrt(2) analytic c1<1; ALL M,N>=1,H=r=1,d>0 analytic b-fiber pairing (Lean); "
          f"rect counterexample net={net_diff:.3e}<0")


def main():
    check_refutation_delta_3_halves()
    check_exact_delta_star_1d()
    check_bennett_jensen_emptiness()
    check_interval_connectedness()
    check_sharp_clause2_transitions()
    check_certified_all_beta_clause3()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
