#!/usr/bin/env python3
"""
Exact rational certificate suite for MAIS-O40 (Regular pentagon as global
minimizer of the 2x5 ReLU autoencoder) and its corollaries MAIS-O42 and
MAIS-O47(1).

Every inequality below is certified using exact rational arithmetic
(fractions.Fraction) and integer Bernstein expansions, with zero floating-point
decisions.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""

import math
from fractions import Fraction
from math import comb


# =============================================================================
# 1. Exact rational interval arithmetic
# =============================================================================

class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = Fraction(lo)
        self.hi = Fraction(lo if hi is None else hi)
        if self.lo > self.hi:
            raise ValueError(f"Invalid interval [{self.lo}, {self.hi}]")

    def __add__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, o):
        return IV(o) + self

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __sub__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return IV(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IV(min(ps), max(ps))

    def __rmul__(self, o):
        return IV(o) * self

    def __truediv__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        if o.lo <= 0 <= o.hi:
            raise ZeroDivisionError(f"Interval contains zero: [{o.lo}, {o.hi}]")
        return self * IV(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)

    def __rtruediv__(self, o):
        return IV(o) / self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        if n == 0:
            return IV(1)
        if n == 1:
            return self
        if n % 2 == 1:
            return IV(self.lo ** n, self.hi ** n)
        if self.lo >= 0:
            return IV(self.lo ** n, self.hi ** n)
        if self.hi <= 0:
            return IV(self.hi ** n, self.lo ** n)
        return IV(0, max(self.lo ** n, self.hi ** n))

    def __repr__(self):
        return f"[{float(self.lo):.12f}, {float(self.hi):.12f}]"


def iv_sqrt(x: IV, bits: int = 44) -> IV:
    assert x.lo >= 0
    S = 1 << bits

    def sqrt_lo(q: Fraction) -> Fraction:
        n = (q.numerator * S * S) // q.denominator
        r = math.isqrt(n)
        assert Fraction(r, S) ** 2 <= q
        return Fraction(r, S)

    def sqrt_hi(q: Fraction) -> Fraction:
        n = q.numerator * S * S
        d = q.denominator
        q_ceil = (n + d - 1) // d
        r = math.isqrt(q_ceil)
        if r * r < q_ceil:
            r += 1
        assert Fraction(r, S) ** 2 >= q
        return Fraction(r, S)

    return IV(sqrt_lo(x.lo), sqrt_hi(x.hi))


# Exact rational enclosures for pi, log 2, log 5 via alternating series
def iv_atan_unit_inv(k: int, terms: int = 20) -> IV:
    """Enclose arctan(1/k) via alternating Taylor series."""
    s = Fraction(0)
    for n in range(terms):
        term = Fraction((-1) ** n, (2 * n + 1) * (k ** (2 * n + 1)))
        s += term
    # Alternating series: next term gives opposite endpoint
    nxt = Fraction((-1) ** terms, (2 * terms + 1) * (k ** (2 * terms + 1)))
    return IV(min(s, s + nxt), max(s, s + nxt))


def iv_pi() -> IV:
    # Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)
    return 16 * iv_atan_unit_inv(5, 18) - 4 * iv_atan_unit_inv(239, 8)


def iv_log_ratio(num: int, den: int, terms: int = 28) -> IV:
    """Enclose log(num/den) = 2 * sum_{n>=0} z^(2n+1)/(2n+1), z=(num-den)/(num+den) in (0,1)."""
    z = Fraction(num - den, num + den)
    assert 0 < z < 1
    s = Fraction(0)
    zp = z
    for n in range(terms):
        s += zp / (2 * n + 1)
        zp *= z * z
    # Tail <= zp / ((2*terms+1) * (1 - z^2))
    tail = zp / ((2 * terms + 1) * (1 - z * z))
    return IV(2 * s, 2 * (s + tail))


# =============================================================================
# 2. Exact bivariate integer polynomial & Bernstein engine
# =============================================================================

def add1d(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def mul1d(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def pow1d(p, n):
    res = [1]
    for _ in range(n):
        res = mul1d(res, p)
    return res


def poly2d_add(A, B):
    n = max(len(A), len(B))
    return [add1d(A[i] if i < len(A) else [], B[i] if i < len(B) else []) for i in range(n)]


def poly2d_sub(A, B):
    return poly2d_add(A, [[-c for c in row] for row in B])


def poly2d_scale(k, A):
    return [[k * c for c in row] for row in A]


def poly2d_mul(A, B):
    if not A or not B:
        return []
    out = [[] for _ in range(len(A) + len(B) - 1)]
    for i, ra in enumerate(A):
        for j, rb in enumerate(B):
            out[i + j] = add1d(out[i + j], mul1d(ra, rb))
    return out


def poly2d_pow(A, n):
    res = [[1]]
    for _ in range(n):
        res = poly2d_mul(res, A)
    return res


def poly2d_trim(A):
    B = []
    for row in A:
        r = list(row)
        while r and r[-1] == 0:
            r.pop()
        B.append(r)
    while B and not B[-1]:
        B.pop()
    return B


def poly2d_div_exact(num, den):
    """Exact polynomial division in Z[s, u] (lex order on s then u)."""
    # Compute via SymPy-free dense division in s with coefficients in Q[u]
    # Convert to Fraction rows
    def trim_q(P):
        P = [list(r) for r in P]
        for r in P:
            while r and r[-1] == 0:
                r.pop()
        while P and not P[-1]:
            P.pop()
        return P

    def div_1d(a, b):
        a = list(a)
        while a and a[-1] == 0:
            a.pop()
        while b and b[-1] == 0:
            b.pop()
        q = [Fraction(0)] * max(0, len(a) - len(b) + 1)
        while len(a) >= len(b):
            c = a[-1] / b[-1]
            sh = len(a) - len(b)
            q[sh] = c
            for i, bv in enumerate(b):
                a[sh + i] -= c * bv
            while a and a[-1] == 0:
                a.pop()
        assert not a, "Nonzero 1D remainder"
        return q

    R = trim_q([[Fraction(c) for c in r] for r in num])
    D = trim_q([[Fraction(c) for c in r] for r in den])
    deg_d = len(D) - 1
    lc_d = D[-1]
    Q = [[] for _ in range(max(0, len(R) - deg_d))]
    while len(R) - 1 >= deg_d:
        sh = len(R) - 1 - deg_d
        q_row = div_1d(R[-1], lc_d)
        Q[sh] = q_row
        # Subtract s^sh * q_row * D from R
        for i, d_row in enumerate(D):
            prod = [Fraction(0)] * (len(q_row) + len(d_row) - 1) if q_row and d_row else []
            for a_i, av in enumerate(q_row):
                for b_i, bv in enumerate(d_row):
                    prod[a_i + b_i] += av * bv
            target = R[sh + i]
            if len(target) < len(prod):
                target.extend([Fraction(0)] * (len(prod) - len(target)))
            for k, pv in enumerate(prod):
                target[k] -= pv
        R = trim_q(R)
    assert not R, "Nonzero 2D remainder"
    # Verify integrality and exact product
    Q_int = [[int(c) for c in r] for r in Q]
    for r_q, r_i in zip(Q, Q_int):
        for cq, ci in zip(r_q, r_i):
            assert cq == ci
    assert poly2d_trim(poly2d_mul(Q_int, den)) == poly2d_trim(num)
    return poly2d_trim(Q_int)


def to_bernstein_1d(a, b, den, deg, cs):
    out = [0] * (deg + 1)
    for i, c in enumerate(cs):
        if c:
            term = mul1d(pow1d([a, b], i), pow1d([den, den], deg - i))
            for k, tv in enumerate(term):
                out[k] += c * tv
    return out


def to_bernstein_2d(a1, b1, d1, a2, b2, d2, P):
    P = poly2d_trim(P)
    ds = len(P) - 1
    du = max(len(r) for r in P) - 1
    rows_u = [to_bernstein_1d(a2, b2, d2, du, r) for r in P]
    res = []
    for j in range(du + 1):
        col = [rows_u[i][j] for i in range(ds + 1)]
        res.append(to_bernstein_1d(a1, b1, d1, ds, col))
    return res, ds, du


def certify_bernstein_pos(name, P, a1, b1, d1, a2, b2, d2):
    B, ds, du = to_bernstein_2d(a1, b1, d1, a2, b2, d2, P)
    mn = min(c for row in B for c in row)
    scale = (d1 ** ds) * (d2 ** du)
    assert mn > 0, f"FAILED {name}: min Bernstein coeff = {mn}"
    print(f"  [PASS] {name:34s} box=[{a1}/{d1},{b1}/{d1}]x[{a2}/{d2},{b2}/{d2}] deg=({ds},{du}) min={float(Fraction(mn, scale)):.6e}")
    return B


# =============================================================================
# 3. Build exact bivariate polynomials in (s, u) from Psi(t, u)
# =============================================================================

def poly2d_diff_t_u():
    """Construct D_hat, C_tt, C_tu, C_uu, P_su, Q_lin directly in Z[s, u]."""
    # Variables in Z[t, u]: T = [[0], [1]], U = [[0, 1]]
    T = [[0], [1]]
    U = [[0, 1]]
    ONE = [[1]]
    omT = poly2d_sub(ONE, T)
    umT = poly2d_sub(U, T)

    N_tu = poly2d_add(
        poly2d_mul(poly2d_mul(poly2d_pow(T, 2), poly2d_add([[3]], T)),
                   poly2d_mul(poly2d_pow(omT, 3), U)),
        poly2d_scale(8, poly2d_pow(umT, 3)),
    )
    D_tu = poly2d_add(
        poly2d_mul(U, poly2d_pow(omT, 3)),
        poly2d_scale(2, poly2d_pow(umT, 3)),
    )

    def d_t(P):
        return [poly2d_scale(i, [P[i]])[0] for i in range(1, len(P))]

    def d_u(P):
        return [[j * row[j] for j in range(1, len(row))] for row in P]

    Nt, Dt = d_t(N_tu), d_t(D_tu)
    Nu, Du = d_u(N_tu), d_u(D_tu)
    At = poly2d_sub(poly2d_mul(Nt, D_tu), poly2d_mul(N_tu, Dt))
    Au = poly2d_sub(poly2d_mul(Nu, D_tu), poly2d_mul(N_tu, Du))
    Btt = poly2d_sub(poly2d_mul(d_t(At), D_tu), poly2d_scale(2, poly2d_mul(At, Dt)))
    Btu = poly2d_sub(poly2d_mul(d_u(At), D_tu), poly2d_scale(2, poly2d_mul(At, Du)))
    Buu = poly2d_sub(poly2d_mul(d_u(Au), D_tu), poly2d_scale(2, poly2d_mul(Au, Du)))

    def sub_t_su(P):
        # Substitute t = s * u: term c * t^i * u^j -> c * s^i * u^{i+j}
        out = []
        for i, row in enumerate(P):
            new_row = [0] * i + list(row)
            out.append(new_row)
        return poly2d_trim(out)

    def div_u_pow(P, k):
        out = []
        for row in P:
            for j in range(min(k, len(row))):
                assert row[j] == 0, "Not divisible by u^k"
            out.append(row[k:])
        return poly2d_trim(out)

    D_hat = div_u_pow(sub_t_su(D_tu), 1)
    C_tt = div_u_pow(sub_t_su(Btt), 3)
    C_tu = div_u_pow(sub_t_su(Btu), 3)
    C_uu = div_u_pow(sub_t_su(Buu), 3)

    # P_su(s, u): factor of dPsi(s*u, u)/ds
    # P_su = s^4 u^3 + 2 s^4 u^2 - 11 s^3 u^2 + 2 s^3 u + 10 s^2 u^2 - 5 s^2 u + 4 s^2
    #        - 4 s u^2 + 10 s u - 9 s - 4 u + 4
    P_su = [
        [4, -4],
        [-9, 10, -4],
        [4, -5, 10],
        [0, 2, -11],
        [0, 0, 2, 1],
    ]
    # Verify exact relation with At(s*u, u):
    # At(s*u, u) = -3 * u^3 * (1 - s*u)^3 * (2 + s*u) * P_su(s, u)
    S = [[0], [1]]
    SU = poly2d_mul(S, U)
    rhs_At = poly2d_scale(-3, poly2d_mul(
        poly2d_mul(poly2d_pow(poly2d_sub(ONE, SU), 3), poly2d_add([[2]], SU)),
        P_su,
    ))
    assert poly2d_trim(div_u_pow(sub_t_su(At), 3)) == poly2d_trim(rhs_At)

    # Q_lin = 25 * (4 * N_su - 48 * D_hat * (33/100 * u - 1/8)) = 100*N_su - 12*D_hat*(33*u - 12.5? -> *2: 200*N_su - 12*D_hat*(66*u - 25))
    N_su = div_u_pow(sub_t_su(N_tu), 1)
    # 100 * (N_su - 12 * D_hat * (33/100 u - 1/8)) * 2 = 200*N_su - 12*D_hat*(66*u - 25)
    Q_lin = poly2d_sub(
        poly2d_scale(200, N_su),
        poly2d_scale(12, poly2d_mul(D_hat, [[-25, 66]])),
    )

    D3 = poly2d_pow(D_hat, 3)
    # 5*C_tt - 12*D3 (certifies Psi_tt > 1/5)
    H_tt_shift = poly2d_sub(poly2d_scale(5, C_tt), poly2d_scale(12, D3))
    # det5 = (5*C_tt - 12*D3)*(C_uu - 2*D3) - 5*C_tu^2 = D_hat * Q_det5
    det5 = poly2d_sub(
        poly2d_mul(H_tt_shift, poly2d_sub(C_uu, poly2d_scale(2, D3))),
        poly2d_scale(5, poly2d_pow(C_tu, 2)),
    )
    Q_det5 = poly2d_div_exact(det5, D_hat)

    return D_hat, P_su, H_tt_shift, Q_det5, Q_lin


# =============================================================================
# 4. Exact rational obstruction at p = 2/5 and p = 3/10
# =============================================================================

def gp_lower_scaled(p_num: int, p_den: int, a_num: int, s_num: int, Q: int) -> int:
    """Exact integer lower bound floor(Q * g_p(a_num/Q, s_num/Q)) using pure integer arithmetic.
    All inputs are exact integers representing fractions with common denominator Q."""
    # (1 - p) * max(s, 0)^2 + p * D(a, s)
    # Term 1: ((p_den - p_num) * s_pos^2) // (p_den * Q)
    s_pos = s_num if s_num > 0 else 0
    t1 = ((p_den - p_num) * s_pos * s_pos) // (p_den * Q)
    # Term 2: D(a, s) scaled by Q:
    if s_num >= 0:
        # D = ((Q - a)^2 - 3*(Q - a)*s + 3*s^2) / (3 * Q^2) -> scaled by Q:
        oma = Q - a_num
        d_num = oma * oma - 3 * oma * s_num + 3 * s_num * s_num
        d_q = d_num // (3 * Q)
    elif a_num + s_num <= 0:
        d_q = Q // 3
    else:
        # -a < s < 0, a > 0: D = 1/3 + (a+s)^2*(a^2 + a*s - 2*a*Q + s*Q) / (3 * a^2 * Q^2)
        ap = a_num + s_num
        num = a_num * a_num * Q * Q + ap * ap * (a_num * ap - 2 * a_num * Q + s_num * Q)
        den = 3 * a_num * a_num * Q
        d_q = num // den if num >= 0 else 0
    if d_q < 0:
        d_q = 0
    t2 = (p_num * d_q) // p_den
    return t1 + t2


def cert_pent_box_int(p_num: int, p_den: int, a0: int, a1: int, b0: int, b1: int,
                      u_lo: int, u_hi: int, v_lo: int, v_hi: int, bins_int, Q: int, W_tot: int) -> int:
    """Exact integer lower bound floor(Q * inf_{(a,b) in [a0,a1]x[b0,b1]} L_p(pent(a, b))).
    Uses exact unimodality of g_p(a, s) in s and exact 1D Lipschitz |dD/da| <= max(1, a1 + s_+) in a."""
    # sm(a) is strictly decreasing in a >= 0:
    def sm_bounds(av: int):
        if av <= Q:
            lo = (p_num * (Q - av)) // (2 * p_den)
            return lo, lo + 1
        num = av * (av - Q)
        den = av + Q
        hi = -(num // den)
        return hi - 1, hi

    sm_lo, _ = sm_bounds(a1)
    _, sm_hi = sm_bounds(a0)

    if a0 >= Q:
        am1 = a0 - Q
        ap1 = a0 + Q
        g_min = (p_num * am1 * am1 * Q) // (3 * p_den * ap1 * ap1)
    elif a1 <= Q:
        oma = Q - a1
        g_min = (p_num * (4 * p_den - 3 * p_num) * oma * oma) // (12 * p_den * p_den * Q)
    else:
        g_min = 0

    am = (a0 + a1) // 2
    hw = max(am - a0, a1 - am)
    # Precompute exact floor/ceil of a*u*x and a*v*x (single division, exact for all signs)
    Q2 = Q * Q
    p_lo = [(a0 * u_lo * lp) // Q2 for lp, rp, _ in bins_int]
    p_hi = [(a1 * u_hi * rp + Q2 - 1) // Q2 for lp, rp, _ in bins_int]
    m_lo = [(a1 * v_lo * rm) // Q2 for lm, rm, _ in bins_int]
    m_hi = [(a0 * v_hi * lm + Q2 - 1) // Q2 for lm, rm, _ in bins_int]
    ws = [w for _, _, w in bins_int]
    n = len(bins_int)

    total = 0
    for i in range(n):
        wi = ws[i]
        li_base = p_lo[i] + b0
        ri_base = p_hi[i] + b1
        for j in range(n):
            L = li_base + m_lo[j]
            R = ri_base + m_hi[j]
            if R <= sm_lo:
                s_pos = R if R > 0 else 0
                La = a1 + s_pos if a1 + s_pos > Q else Q
                pen_d = (hw * La + Q - 1) // Q
                v_q = gp_lower_scaled(p_num, p_den, am, R, Q) - (p_num * pen_d + p_den - 1) // p_den
                if v_q < g_min:
                    v_q = g_min
            elif L >= sm_hi:
                s_pos = L if L > 0 else 0
                La = a1 + s_pos if a1 + s_pos > Q else Q
                pen_d = (hw * La + Q - 1) // Q
                v_q = gp_lower_scaled(p_num, p_den, am, L, Q) - (p_num * pen_d + p_den - 1) // p_den
                if v_q < g_min:
                    v_q = g_min
            else:
                v_q = g_min
            total += wi * ws[j] * v_q
    return (5 * total) // (W_tot * W_tot)


def certify_obstruction(p: Fraction, u_iv: IV, v_iv: IV, M: int = 24):
    """Certify inf_{a >= 0, b in R} L_p(pent(a, b)) > p/3 + 5/12*p^2 using exact scaled-integer B&B."""
    Q = 10 ** 6
    p_num, p_den = p.numerator, p.denominator
    target = p / 3 + Fraction(5, 12) * p * p
    target_q = (target.numerator * Q + target.denominator - 1) // target.denominator

    u_lo = (u_iv.lo.numerator * Q) // u_iv.lo.denominator
    u_hi = (u_iv.hi.numerator * Q + u_iv.hi.denominator - 1) // u_iv.hi.denominator
    v_lo = -(((-v_iv.lo.numerator) * Q + v_iv.lo.denominator - 1) // v_iv.lo.denominator)
    v_hi = -(((-v_iv.hi.numerator) * Q) // v_iv.hi.denominator)
    assert Fraction(u_lo, Q) <= u_iv.lo and u_iv.hi <= Fraction(u_hi, Q)
    assert Fraction(v_lo, Q) <= v_iv.lo and v_iv.hi <= Fraction(v_hi, Q)

    w0 = 5 * (1 - p) ** 4
    B_hi = Fraction(4, 5)
    assert w0 * (1 - p) * B_hi * B_hi > target
    assert 5 * (1 - p) ** 2 * p * Fraction(1, 3) > target
    A_hi = Fraction(4, 1)
    assert 5 * p * (A_hi - 1) ** 2 / (3 * (A_hi + 1) ** 2) > target

    def make_bins_int(m_val: int):
        W_tot = 2 * p_den * p_den * m_val * m_val
        bins_i = [(0, 0, (p_den - p_num) ** 2 * 2 * m_val * m_val)]
        for k in range(2 * m_val):
            lp_q = (k * Q) // m_val
            rp_q = ((k + 1) * Q + m_val - 1) // m_val
            w_u = (4 * p_num * (p_den - p_num) * m_val) if k < m_val else 0
            if k < m_val:
                w_t = p_num * p_num * ((k + 1) ** 2 - k * k)
            else:
                w_t = p_num * p_num * ((2 * m_val - k) ** 2 - (2 * m_val - k - 1) ** 2)
            bins_i.append((lp_q, rp_q, w_u + w_t))
        assert sum(w for _, _, w in bins_i) == W_tot
        return bins_i, W_tot

    levels = [m_val for m_val in (2, 4, 8, 16, 24) if m_val <= M]
    if levels[-1] != M:
        levels.append(M)
    bins_by_m = {m_val: make_bins_int(m_val) for m_val in levels}

    stack = [(0, int(A_hi * Q), -int(A_hi * Q), int(B_hi * Q))]
    certified = 0
    min_lb_q = 10 * Q
    while stack:
        a0, a1, b0, b1 = stack.pop()
        if b1 <= -a0:
            continue
        mw = max(a1 - a0, b1 - b0)
        passed = False
        for m_val in levels:
            if m_val > 4 and mw > Q // 4:
                break
            if m_val > 8 and mw > Q // 16:
                break
            bins_i, W_tot = bins_by_m[m_val]
            lb = cert_pent_box_int(p_num, p_den, a0, a1, b0, b1, u_lo, u_hi, v_lo, v_hi, bins_i, Q, W_tot)
            if lb > target_q:
                certified += 1
                if lb < min_lb_q:
                    min_lb_q = lb
                passed = True
                break
        if passed:
            continue
        if (a1 - a0) >= (b1 - b0):
            mid = (a0 + a1) // 2
            stack.append((a0, mid, b0, b1))
            stack.append((mid, a1, b0, b1))
        else:
            mid = (b0 + b1) // 2
            stack.append((a0, a1, b0, mid))
            stack.append((a0, a1, mid, b1))
        assert len(stack) < 40000, f"Too many B&B boxes for p={p}"
    print(f"  [PASS] Obstruction p={p}: inf L_p(pent) >= {min_lb_q/Q:.6f} > {float(target):.6f} = L_p(sq4+1) ({certified} exact int boxes, max M={M})")
    return certified, Fraction(min_lb_q, Q)


def main():
    print("=== 1. Exact rational enclosures of pentagon constants ===")
    sqrt5 = iv_sqrt(IV(5), 44)
    u_iv = (sqrt5 - 1) / 4
    v_iv = -(sqrt5 + 1) / 4
    s_iv = iv_sqrt(IV(1) - u_iv ** 2, 44)
    c2_iv = v_iv
    s2_iv = iv_sqrt(IV(1) - c2_iv ** 2, 44)

    def P_poly(t, u):
        return (
            t ** 4 * u + 2 * t ** 4 - 11 * t ** 3 * u + 2 * t ** 3
            + 10 * t ** 2 * u ** 2 - 5 * t ** 2 * u + 4 * t ** 2
            - 4 * t * u ** 3 + 10 * t * u ** 2 - 9 * t * u - 4 * u ** 3 + 4 * u ** 2
        )

    t_lo, t_hi = Fraction(206, 1000), Fraction(207, 1000)
    assert P_poly(IV(t_lo), u_iv).lo > 0 and P_poly(IV(t_hi), u_iv).hi < 0
    for _ in range(40):
        mid = (t_lo + t_hi) / 2
        val = P_poly(IV(mid), u_iv)
        if val.lo > 0:
            t_lo = mid
        elif val.hi < 0:
            t_hi = mid
        else:
            break
    t_iv = IV(t_lo, t_hi)
    D_iv = (IV(1) - t_iv) ** 3 + 2 * (u_iv - t_iv) ** 3 / u_iv
    a_iv = (IV(1) - t_iv) ** 2 * (IV(2) + t_iv) / (2 * D_iv)
    r_iv = iv_sqrt(a_iv, 44)
    b_iv = -(a_iv * t_iv)
    g_iv = a_iv * u_iv
    Phi_iv = (t_iv ** 2 * (IV(3) + t_iv) * (IV(1) - t_iv) ** 3 + 8 * (u_iv - t_iv) ** 3 / u_iv) / (12 * D_iv)
    dPhi_iv = (IV(1) - t_iv) ** 4 * (IV(2) + t_iv) ** 2 * (u_iv - t_iv) ** 2 * (2 * u_iv + t_iv) / (6 * u_iv ** 2 * D_iv ** 2)
    lam_abs_iv = s_iv * dPhi_iv

    pi_iv = iv_pi()
    log2_iv = iv_log_ratio(2, 1)
    log5_iv = iv_log_ratio(5, 1)

    phi0_iv = Phi_iv + lam_abs_iv * (2 * pi_iv / 5)
    phihalf_iv = Phi_iv + lam_abs_iv * (pi_iv / 15)
    alpha_iv = (phi0_iv - phihalf_iv) / log2_iv
    psi_5half_iv = phihalf_iv + alpha_iv * log5_iv

    print(f"  u*     = {u_iv}")
    print(f"  t*     = {t_iv}")
    print(f"  a*     = {a_iv}")
    print(f"  r*     = {r_iv}")
    print(f"  b*     = {b_iv}")
    print(f"  Phi*   = {Phi_iv}")
    print(f"  5*Phi* = {5 * Phi_iv}")
    print(f"  |lam|  = {lam_abs_iv}")
    print(f"  phi(0) = {phi0_iv}")

    # Endpoint inequalities for the 1D two-piece convex minorant
    assert (5 * Phi_iv).hi < Fraction(1, 9)
    assert lam_abs_iv.hi * Fraction(2, 5) < Fraction(1, 20)  # (1/2)*|lam|*(4/5) < 1/20!
    assert phi0_iv.hi < Fraction(25, 162)  # (1/2)*Phi(5/2) > phi(0)
    assert phi0_iv.hi < Fraction(2, 9)     # Phi(1) > phi(0)
    assert psi_5half_iv.hi < Fraction(50, 162)  # Phi(5/2) > psi(log(5/2))
    # Linear upper bound on [1/2, 1]: phi(-log 2) + alpha*(2u - 1) < (33/100)*u - 1/8
    assert phihalf_iv.hi < Fraction(33, 200) - Fraction(1, 8)  # at u = 1/2: 0.038625 < 0.04
    assert (phihalf_iv + alpha_iv).hi < Fraction(33, 100) - Fraction(1, 8)  # at u = 1: 0.20309 < 0.205
    # Margin at delta = pi/2: Phi* - |lam|*(pi/10) < -1/60 < 0
    assert (Phi_iv - lam_abs_iv * (pi_iv / 10)).hi < -Fraction(1, 60)
    print("  [PASS] All scalar endpoint & quadratic-curvature inequalities certified!")

    print("\n=== 2. Exact integer Bernstein certificates (all 8 boxes) ===")
    D_hat, P_su, H_tt_shift, Q_det5, Q_lin = poly2d_diff_t_u()
    certify_bernstein_pos("Box 1: P_su on [0,1/2]x[0,1/2]", P_su, 0, 1, 2, 0, 1, 2)
    certify_bernstein_pos("Box 2: -P_su on [4/5,1]x[0,1/2]", poly2d_scale(-1, P_su), 4, 5, 5, 0, 1, 2)
    certify_bernstein_pos("Box 3: 5*C_tt-12*D^3 on T", H_tt_shift, 5, 8, 10, 0, 1, 2)
    certify_bernstein_pos("Box 4: Q_det5 on T", Q_det5, 5, 8, 10, 0, 1, 2)
    certify_bernstein_pos("Box 5: Q_lin [0,9/20]x[1/2,1]", Q_lin, 0, 9, 20, 1, 2, 2)
    certify_bernstein_pos("Box 6: Q_lin [9/20,27/40]x[1/2,3/4]", Q_lin, 18, 27, 40, 2, 3, 4)
    certify_bernstein_pos("Box 7: Q_lin [27/40,9/10]x[1/2,3/4]", Q_lin, 27, 36, 40, 2, 3, 4)
    certify_bernstein_pos("Box 8: Q_lin [9/20,9/10]x[3/4,1]", Q_lin, 9, 18, 20, 3, 4, 4)

    print("\n=== 3. Exact rational C_5 Fourier Hessian Sylvester minors (lambda_min > 1/3) ===")
    D_a = 2 * a_iv / 3 + b_iv - Fraction(2, 3) - b_iv ** 3 / (3 * a_iv ** 2) - 2 * b_iv ** 3 / (3 * a_iv ** 3)
    D_aa = Fraction(2, 3) + 2 * b_iv ** 3 / (3 * a_iv ** 3) + 2 * b_iv ** 3 / (a_iv ** 4)
    D_ab = 1 - b_iv ** 2 / (a_iv ** 2) - 2 * b_iv ** 2 / (a_iv ** 3)
    D_bb = 2 + 2 * b_iv / a_iv + 2 * b_iv / (a_iv ** 2)
    C_g = (-b_iv + 2 * g_iv) * (b_iv + g_iv) ** 2 / (3 * g_iv ** 2)
    C_gg = Fraction(2, 3) + 2 * b_iv ** 3 / (3 * g_iv ** 3)
    C_gb = 1 - b_iv ** 2 / (g_iv ** 2)
    C_bb = 2 + 2 * b_iv / g_iv

    def build_Hk(ck, sk):
        h00 = 2 * D_a + 4 * a_iv * D_aa + 4 * C_g * u_iv * ck + 4 * C_gg * a_iv * (u_iv ** 2) * (1 + ck)
        h11 = 2 * D_a + 4 * C_g * u_iv * ck + 4 * C_gg * a_iv * (s_iv ** 2) * (1 - ck)
        h22 = D_bb + 2 * C_bb
        h01 = 4 * C_g * s_iv * sk + 4 * C_gg * a_iv * u_iv * s_iv * sk
        h02 = 2 * r_iv * D_ab + 2 * C_gb * r_iv * u_iv * (1 + ck)
        h12 = 2 * C_gb * r_iv * s_iv * sk
        return [[h00, h01, h02], [h01, h11, h12], [h02, h12, h22]]

    mu = Fraction(1, 3)
    H0 = build_Hk(IV(1), IV(0))
    m01 = H0[0][0] - mu
    m02 = (H0[0][0] - mu) * (H0[2][2] - mu) - H0[0][2] ** 2
    assert m01.lo > 0 and m02.lo > 0
    print(f"  [PASS] H0_red - (1/3)I: d1={m01}, d2={m02}")
    for name, ck, sk in [("H1", u_iv, s_iv), ("H2", c2_iv, s2_iv)]:
        H = build_Hk(ck, sk)
        a00, a01, a02 = H[0][0] - mu, H[0][1], H[0][2]
        a11, a12, a22 = H[1][1] - mu, H[1][2], H[2][2] - mu
        d1 = a00
        d2 = a00 * a11 - a01 ** 2
        d3 = a00 * (a11 * a22 - a12 ** 2) - a01 * (a01 * a22 - a12 * a02) + a02 * (a01 * a12 - a11 * a02)
        assert d1.lo > 0 and d2.lo > 0 and d3.lo > 0
        print(f"  [PASS] {name}     - (1/3)I: d1={d1}, d2={d2}, d3={d3}")

    print("\n=== 4. Explicit quantitative p_0 = 10^-9 certificate ===")
    eta0 = Fraction(1, 500)
    p0 = Fraction(1, 10 ** 9)

    r_hi = r_iv.hi + eta0
    r_lo = r_iv.lo - eta0
    a_lo = r_lo ** 2
    a_hi = r_hi ** 2
    da_max = 2 * r_iv.hi * eta0 + eta0 ** 2
    b_lo = b_iv.lo - eta0
    b_hi = b_iv.hi + eta0
    abs_b_hi = -b_lo
    sqrt2_hi = iv_sqrt(IV(2), 30).hi
    dg_max = sqrt2_hi * r_iv.hi * eta0 + eta0 ** 2 / 2
    g_lo = g_iv.lo - dg_max
    g_hi = g_iv.hi + dg_max
    g_nonadj_hi = a_iv.hi * v_iv.hi + dg_max
    assert b_hi < 0 and a_lo + b_lo > 0 and g_lo + b_lo > 0 and g_nonadj_hi < 0

    D_aaa_hi = 2 * abs_b_hi ** 3 / a_lo ** 4 + 8 * abs_b_hi ** 3 / a_lo ** 5
    D_aab_hi = 2 * abs_b_hi ** 2 / a_lo ** 3 + 6 * abs_b_hi ** 2 / a_lo ** 4
    D_abb_hi = 2 * abs_b_hi / a_lo ** 2 + 4 * abs_b_hi / a_lo ** 3
    D_bbb_hi = 2 / a_lo + 2 / a_lo ** 2
    C_ggg_hi = 2 * abs_b_hi ** 3 / g_lo ** 4
    C_ggb_hi = 2 * abs_b_hi ** 2 / g_lo ** 3
    C_gbb_hi = 2 * abs_b_hi / g_lo ** 2
    C_bbb_hi = 2 / g_lo
    D_aa_hi = Fraction(2, 3) + 2 * abs_b_hi ** 3 / (3 * a_lo ** 3) + 2 * abs_b_hi ** 3 / a_lo ** 4
    D_ab_hi = 1 + abs_b_hi ** 2 / a_lo ** 2 + 2 * abs_b_hi ** 2 / a_lo ** 3
    C_gg_hi = Fraction(2, 3) + 2 * abs_b_hi ** 3 / (3 * g_lo ** 3)
    C_gb_hi = 1 + abs_b_hi ** 2 / g_lo ** 2

    dDa = D_aa_hi * da_max + D_ab_hi * eta0
    dDaa = D_aaa_hi * da_max + D_aab_hi * eta0
    dDab = D_aab_hi * da_max + D_abb_hi * eta0
    dDbb = D_abb_hi * da_max + D_bbb_hi * eta0
    dCg = C_gg_hi * dg_max + C_gb_hi * eta0
    dCgg = C_ggg_hi * dg_max + C_ggb_hi * eta0
    dCgb = C_ggb_hi * dg_max + C_gbb_hi * eta0
    dCbb = C_gbb_hi * dg_max + C_bbb_hi * eta0

    c_w = (2 * dDa + 4 * r_hi ** 2 * dDaa + 4 * D_aa_hi * (r_hi + r_iv.hi) * eta0
           + 4 * dCg + 8 * r_hi ** 2 * dCgg + 8 * C_gg_hi * (r_hi + r_iv.hi) * eta0)
    c_b = dDbb + 2 * dCbb
    c_mix = 2 * (r_hi * dDab + D_ab_hi * eta0) + 4 * (r_hi * dCgb + C_gb_hi * eta0)
    dH_bound = max(c_w, c_b) + c_mix
    mu1 = Fraction(1, 3) - dH_bound
    assert mu1 > Fraction(1, 20)

    # Exact Fubini C^2 upper bounds on ||Hess(C(5,k)*L_k)||_op on B_{eta0}(x0)
    # Separately bounds Case A (i not in S, integrand ReLU(z_i)^2) and
    # Case B (i in S, integrated over x_i first -> C^{1,1} function D(a_i, s_i)),
    # including all (W, W), (W, b), and (b, b) Hessian blocks.
    M_Da = max(Fraction(2, 3), Fraction(2, 3) * a_hi + 2 * g_hi)
    M_Ds = max(a_hi, Fraction(1), a_hi + 4 * g_hi)
    M_Daa = max(Fraction(2, 3), 2 / a_lo)
    M_Das = max(Fraction(1), 2 / a_lo)
    M_Dss = max(Fraction(2), 2 / a_lo)
    Mks = {}
    for k in (2, 3, 4, 5):
        cA_u = (4 * g_hi + 4 * (k + 1) * r_hi ** 2) * (k * comb(4, k) + (5 - k) * comb(4, k - 1))
        cA_b = 2 * (k + 1) * comb(4, k)
        cB_u = (comb(4, k - 1) * (2 * M_Da + (M_Daa + M_Das) * 4 * r_hi ** 2)
                + (M_Ds + (M_Das + M_Dss) * 2 * k * r_hi ** 2) * (2 * (k - 1) * comb(4, k - 1)))
        cB_b = (M_Das + M_Dss) * k * comb(4, k - 1)
        Mks[k] = max(cA_u + cB_u, cA_b + cB_b)

    rp0 = p0 / (1 - p0)
    pert_p0 = sum(Mks[k] * (rp0 ** (k - 1)) for k in (2, 3, 4, 5))
    assert pert_p0 < mu1

    # Exact elementary upper bound on R_p(W*, b*) / (p * (1-p)^4):
    # At (W*, b*):
    #   L_2(W*, b*) <= (E_adj_ub + E_nonadj_ub)/2 < 0.615 (convexity of D(a*, s) on [b*, g*+b*])
    #   L_k(W*, b*) <= k * err_in^2 + (5 - k) * err_out^2 <= 5 for k = 3, 4, 5
    assert 2 + 2 * b_iv.lo / a_iv.lo + 2 * b_iv.lo / (a_iv.lo ** 2) > 0  # D_ss > 0 on [b*, 0]
    D_at_b = IV(Fraction(1, 3)) + (a_iv + b_iv) ** 2 * (a_iv ** 2 + a_iv * b_iv - 2 * a_iv + b_iv) / (3 * a_iv ** 2)
    s_adj_iv = g_iv + b_iv
    assert s_adj_iv.lo > 0
    D_at_gb = ((1 - a_iv) ** 2 - 3 * (1 - a_iv) * s_adj_iv + 3 * s_adj_iv ** 2) / 3
    C_gb_iv = (g_iv + b_iv) ** 3 / (3 * g_iv)
    E_adj_ub = 2 * max(D_at_b.hi, D_at_gb.hi) + 2 * C_gb_iv.hi
    E_nonadj_ub = Fraction(2, 3) + (2 * g_iv.hi + b_iv.hi) ** 2 + 2 * C_gb_iv.hi
    L2_ub = (E_adj_ub + E_nonadj_ub) / 2
    err_in = max(Fraction(1), a_iv.hi - 1 + 2 * g_iv.hi + b_iv.hi)
    err_out = max(Fraction(0), 2 * g_iv.hi + b_iv.hi)
    L3_ub = 3 * err_in ** 2 + 2 * err_out ** 2
    L4_ub = 4 * err_in ** 2 + err_out ** 2
    L5_ub = 5 * err_in ** 2
    eps_bound = (10 * L2_ub * p0 + 10 * L3_ub * p0 ** 2 + 5 * L4_ub * p0 ** 3 + L5_ub * p0 ** 4) / ((1 - p0) ** 4)
    assert eps_bound < Fraction(1, 10 ** 7)

    # Escape-margin verification: eps_cap = 10^-7 is strictly below every non-interior escape margin
    eps_cap = Fraction(1, 10 ** 7)
    m_zero = Fraction(1, 12) - (5 * Phi_iv).hi
    m_angle = (lam_abs_iv * (pi_iv / 10) - Phi_iv).lo
    m_posb_ge1 = Fraction(1, 9) - (5 * Phi_iv).hi
    m_posb_lehalf = Fraction(1, 50) * (t_iv.lo - u_iv.hi / 2) ** 2
    m_ge5half = Fraction(25, 162) - phi0_iv.hi
    m_1_to_5half = Fraction(1, 2) * min(Fraction(2, 9) - phi0_iv.hi, Fraction(25, 81) - psi_5half_iv.hi)
    m_half_to_1 = Fraction(1, 2) * min(Fraction(33, 200) - Fraction(1, 8) - phihalf_iv.hi,
                                       Fraction(33, 100) - Fraction(1, 8) - (phihalf_iv + alpha_iv).hi)
    min_escape = min(m_zero, m_angle, m_posb_ge1, m_posb_lehalf, m_ge5half, m_1_to_5half, m_half_to_1)
    assert eps_cap < min_escape

    # Rigorous global stability bound for eps <= eps_bound < 10^-7:
    gamma = Fraction(35, 10000)
    assert gamma ** 2 > 120 * eps_cap
    u_lo_s, u_hi_s = u_iv.lo - gamma, u_iv.hi + gamma
    assert Fraction(1, 20) * (t_iv.lo - u_hi_s / 2) ** 2 > eps_cap
    assert Fraction(1, 20) * (4 * u_lo_s / 5 - t_iv.hi) ** 2 > eps_cap
    dt_max = Fraction(1, 1000)
    assert dt_max ** 2 >= 10 * eps_cap
    t_lo_s, t_hi_s = t_iv.lo - dt_max, t_iv.hi + dt_max

    c_cos = (u_iv.hi + gamma / 2) / (u_lo_s + u_iv.lo)
    sin_lo = iv_sqrt(IV(1) - IV(u_hi_s) ** 2, 30).lo
    lam_C5_lo = (5 - sqrt5.hi) / 2
    K_theta = 240 * (c_cos / sin_lo) ** 2 / lam_C5_lo

    T_box, U_box = IV(t_lo_s, t_hi_s), IV(u_lo_s, u_hi_s)
    A_box = (1 - T_box) ** 2 * (2 + T_box)
    At_box = -3 * (1 - T_box) * (1 + T_box)
    B_box = (1 - T_box) ** 3 + 2 * (U_box - T_box) ** 3 / U_box
    Bt_box = -3 * (1 - T_box) ** 2 - 6 * (U_box - T_box) ** 2 / U_box
    Bu_box = 2 * (U_box - T_box) ** 2 * (2 * U_box + T_box) / (U_box ** 2)
    da_dt_box = (At_box * B_box - A_box * Bt_box) / (2 * B_box ** 2)
    da_du_box = (-A_box * Bu_box) / (2 * B_box ** 2)
    Lt = max(abs(da_dt_box.lo), abs(da_dt_box.hi))
    Lu = max(abs(da_du_box.lo), abs(da_du_box.hi))

    Ka_root = (iv_sqrt(IV(3 / B_box.lo), 30).hi
               + Lt * iv_sqrt(IV(10), 30).hi
               + Lu * iv_sqrt(IV(60), 30).hi)
    da_max_s = Ka_root * iv_sqrt(IV(eps_cap), 30).hi
    r_lo_s = iv_sqrt(IV(a_iv.lo - da_max_s), 30).lo
    r_hi_s = iv_sqrt(IV(a_iv.hi + da_max_s), 30).hi
    Kr_root = Ka_root / (r_lo_s + r_iv.lo)
    K_w_sq = Kr_root ** 2 + r_hi_s * r_iv.hi * K_theta
    Kb_root = t_iv.hi * Ka_root + (a_iv.hi + da_max_s) * iv_sqrt(IV(10), 30).hi
    C_stab_sq = K_w_sq + Kb_root ** 2
    assert C_stab_sq < 196  # C_stab < 14
    assert C_stab_sq * eps_bound < eta0 ** 2
    print(f"  [PASS] eta_0 = {eta0}, mu_1 >= {float(mu1):.6f} > 1/20, pert(p_0) = {float(pert_p0):.4e} < mu_1")
    print(f"  [PASS] min_escape = {float(min_escape):.4e} > eps_cap = {float(eps_cap):.1e}, L2_ub = {float(L2_ub):.4f}")
    print(f"  [PASS] C_stab^2 = {float(C_stab_sq):.4f} < 196 (C_stab < 14), C_stab*sqrt(eps(p_0)) = {math.sqrt(float(C_stab_sq * eps_bound)):.6e} < {float(eta0):.6e} = eta_0")
    print(f"  [PASS] EXPLICIT INTERVAL I = (0, 10^-9] CERTIFIED!")

    print("\n=== 5. Exact rational proper-subinterval obstruction ===")
    certify_obstruction(Fraction(2, 5), u_iv, v_iv, M=24)
    certify_obstruction(Fraction(3, 10), u_iv, v_iv, M=24)

    print("\nALL EXACT RATIONAL CERTIFICATES PASSED!")


if __name__ == "__main__":
    main()
