#!/usr/bin/env python3
"""Checks for the analytic formulas and examples in the MAIS-O4 note.
The exact rational four-line certificate runs first. The Decimal examples
check evaluations on specified inputs, not a global search over frames.
"""
from four_line_certificate import certify
import math
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 70

FACT = [Decimal(math.factorial(k)) for k in range(12)]


def D(x) -> Decimal:
    return Decimal(str(x))


def Fk(a: Decimal, z: Decimal, S: Decimal, k: int) -> Decimal:
    """Formula for the k-th antiderivative of f(z) = S * z_+^2 + (1 - S) * phi(a, z) for a > 0."""
    q = Decimal(1) - S
    res = (q / 3) * (Decimal(1) if k == 0 else (z ** k)) / FACT[k]
    if z > 0:
        res += S * (Decimal(2) / FACT[2 + k]) * (z ** (2 + k))
    u = z + a
    c3 = q * (a + 1) / (3 * a * a)
    if u > 0:
        res += -(q / a) * (Decimal(2) / FACT[2 + k]) * (u ** (2 + k))
        res += c3 * (Decimal(6) / FACT[3 + k]) * (u ** (3 + k))
    if z > 0:
        res -= c3 * (Decimal(6) / FACT[3 + k]) * (z ** (3 + k))
    return res


def row_loss(a: Decimal, gs: list[Decimal], b: Decimal, S: Decimal) -> Decimal:
    """Decimal evaluation for one row with own squared norm a, nuisance gs, bias b."""
    q = Decimal(1) - S
    mn = len(gs)
    tot = Decimal(0)
    for mask in range(1 << mn):
        act = [gs[j] for j in range(mn) if (mask >> j) & 1]
        k = len(act)
        prob = (q ** k) * (S ** (mn - k))
        nz = [g for g in act if g != 0]
        kb = len(nz)
        if kb == 0:
            tot += prob * Fk(a, b, S, 0)
        else:
            denom = Decimal(1)
            for g in nz:
                denom *= g
            acc = Decimal(0)
            for sm in range(1 << kb):
                z = b
                bits = 0
                for j in range(kb):
                    if (sm >> j) & 1:
                        z += nz[j]
                        bits += 1
                sgn = Decimal(-1) if ((kb - bits) & 1) else Decimal(1)
                acc += sgn * Fk(a, z, S, kb)
            tot += prob * (acc / denom)
    return tot


def check_radical_c0():
    sq2 = Decimal(2).sqrt()
    r = (2 * sq2 - 1).sqrt()
    s0 = (-1 + sq2 + r) / 4
    c0 = (3 - (sq2 - 1) * r) / 4
    assert abs(c0 - (1 - 2 * s0 * s0)) < Decimal("1e-60")
    p_iso = (
        Decimal(1) / 3
        + Decimal(2) / 3 * s0 ** 2
        - Decimal(2) / 3 * s0 ** 3
        - Decimal(4) / 3 * s0 ** 4
        + Decimal(8) / 3 * s0 ** 6
    )
    assert abs(p_iso - Decimal(3) / 8) < Decimal("1e-60")
    print(f"[PASS] Radical switching point: s0 = {str(s0)[:22]}, c0 = {str(c0)[:22]}")


def check_bernstein_identity():
    """Exact rational check of the 11-term nonnegative Bernstein identity for Q(t, w) - 1/8."""
    for si in range(0, 6):
        for wi in range(0, 6):
            s = Fraction(si, 5)
            w = Fraction(wi, 5)
            t = s / 2
            lhs = 8 * (
                4 * t**3 * w**2 + 4 * t**3 * w + t**3
                - 4 * t**2 * w - 4 * t**2 - 3 * t * w**2 - 3 * t * w + 2 * w + 2
                - Fraction(1, 8)
            )
            rhs = (
                15 * (1 - s)**3 * (1 - w)**2 + 46 * (1 - s)**3 * w * (1 - w) + 31 * (1 - s)**3 * w**2
                + 45 * s * (1 - s)**2 * (1 - w)**2 + 126 * s * (1 - s)**2 * w * (1 - w) + 69 * s * (1 - s)**2 * w**2
                + 37 * s**2 * (1 - s) * (1 - w)**2 + 90 * s**2 * (1 - s) * w * (1 - w) + 29 * s**2 * (1 - s) * w**2
                + 8 * s**3 * (1 - w)**2 + 16 * s**3 * w * (1 - w)
            )
            assert lhs == rhs and rhs >= 0
    print("[PASS] Exact rational Bernstein identity verified on 6x6 grid (all 11 terms >= 0).")


def check_macroscopic_jumps():
    sq2 = Decimal(2).sqrt()
    sq5 = Decimal(5).sqrt()
    # 4-line witness: a = 3/2, b = -1/2 on pair (0, 315 deg); a = 1, b = 0 on (90, 225 deg)
    # Columns: W0 = r1*(1,0), W1 = (0,1), W2 = (-1/sqrt2, -1/sqrt2), W3 = r1*(1/sqrt2, -1/sqrt2)
    # G01 = 0, G02 = -r1/sqrt2, G03 = r1^2/sqrt2; G12 = -1/sqrt2, G13 = -r1/sqrt2; G23 = 0
    a4 = Decimal(3) / 2
    r4 = a4.sqrt()
    g02 = -r4 / sq2
    g03 = a4 / sq2
    g12 = -Decimal(1) / sq2
    # 5-line witness: regular pentagon with a = 4/3, b = -1/4
    a5 = Decimal(4) / 3
    gp5 = a5 * (sq5 - 1) / 4
    gm5 = -a5 * (sq5 + 1) / 4
    for q_frac in [Fraction(1, 200), Fraction(1, 175), Fraction(1, 10)]:
        q = Decimal(q_frac.numerator) / Decimal(q_frac.denominator)
        S = Decimal(1) - q
        vS = q * (1 + 3 * S) / 12
        L4 = (
            2 * row_loss(a4, [Decimal(0), g02, g03], Decimal(-1) / 2, S)
            + 2 * row_loss(Decimal(1), [Decimal(0), g12, g02], Decimal(0), S)
        )
        L5 = 5 * row_loss(a5, [gp5, gm5, gm5, gp5], Decimal(-1) / 4, S)
        assert L4 < vS, f"L4 failed at q={q_frac}"
        assert L5 < vS, f"L5 failed at q={q_frac}"
    print("[PASS] Macroscopic planar jump witnesses strictly beat v(S) at q = 1/200, 1/175, and 1/10 (S = 0.90).")


def check_endpoint_three_halves():
    """Finite-difference check on the trial path from §5 at q=0.01."""
    q = D("0.01")
    S = Decimal(1) - q
    mu = q / 2

    def pair_L(a, b):
        return 2 * row_loss(a, [-a], b, S)

    # Newton polish for exact antipodal pair optimizer (A, b*)
    a0, b0 = D("1.00124353791"), D("1.059639106e-5")
    eps = D("1e-22")
    for _ in range(5):
        f0 = pair_L(a0, b0)
        ga = (pair_L(a0 + eps, b0) - pair_L(a0 - eps, b0)) / (2 * eps)
        gb = (pair_L(a0, b0 + eps) - pair_L(a0, b0 - eps)) / (2 * eps)
        haa = (pair_L(a0 + eps, b0) - 2 * f0 + pair_L(a0 - eps, b0)) / (eps * eps)
        hbb = (pair_L(a0, b0 + eps) - 2 * f0 + pair_L(a0, b0 - eps)) / (eps * eps)
        hab = (
            pair_L(a0 + eps, b0 + eps) - pair_L(a0 + eps, b0 - eps)
            - pair_L(a0 - eps, b0 + eps) + pair_L(a0 - eps, b0 - eps)
        ) / (4 * eps * eps)
        det = haa * hbb - hab * hab
        a0 -= (hbb * ga - hab * gb) / det
        b0 -= (-hab * ga + haa * gb) / det
    L_pair = pair_L(a0, b0)
    sA = a0.sqrt()

    pred = D("0.0625")
    m_nuis = 2
    # Solve 2 S E[(bs - (sA/2) sum X_j)_+] + (q/2)(bs - sA mu) = 0
    def dQ(bs):
        tot = Decimal(0)
        ag = sA / 2
        for j in range(m_nuis + 1):
            prob = Decimal(math.comb(m_nuis, j)) * (q ** j) * (S ** (m_nuis - j))
            if j == 0:
                tot += prob * (bs if bs > 0 else Decimal(0))
            else:
                tot += prob * (bs ** (j + 1)) / ((ag ** j) * FACT[j + 1])
        return 2 * S * tot + (q / 2) * (bs - sA * mu)

    bs = q * q / 8
    for _ in range(15):
        e = D("1e-25")
        bs -= dQ(bs) / ((dQ(bs + e) - dQ(bs - e)) / (2 * e))
    u_opt = -Decimal(3) / 2 * (bs - sA * mu)
    L1 = L_pair
    vals = []
    for d in [D("1e-5"), D("2e-5")]:
        # Taylor cos(d) and sin(d/2) to full precision
        sd = (d / 2) - ((d / 2) ** 3) / 6 + ((d / 2) ** 5) / 120
        cd_full = 1 - d * d / 2 + (d ** 4) / 24 - (d ** 6) / 720
        asg = 1 + d * u_opt
        g_part = -a0 * cd_full
        g_sing = -(a0 * asg).sqrt() * sd
        b1 = b0 - mu * g_sing
        gs_pair = [g_part, g_sing]
        gs_sing = [g_sing] * 2
        val = 2 * row_loss(a0, gs_pair, b1, S) + row_loss(asg, gs_sing, d * bs, S) - L1
        vals.append((d, val))
    C_est = (vals[1][1] / (vals[1][0] ** 2) - vals[0][1] / (vals[0][0] ** 2)) / (vals[1][0] - vals[0][0])
    ratio = C_est / (q * q)
    assert abs(ratio - pred) / pred < D("0.04"), f"Mismatch: {ratio} vs {pred}"
    print(f"[PASS] Endpoint (1-c)^(3/2) check for (m=3, n=2) at q=0.01: "
          f"trial cubic / q^2 = {str(ratio)[:10]} (exact limit {pred})")



def check_quadrature():
    # Condition on the nuisance x. Integrate in the target coordinate
    # by Simpson's rule on either side of its kink. The result on each
    # nuisance piece is cubic, so the outer Simpson rule is exact too.
    def piecewise(fn, cuts):
        pts = sorted({D(0), D(1)} | {y for y in cuts if 0 < y < 1})
        return sum((b-a)*(fn(a)+4*fn((a+b)/2)+fn(b))/6 for a, b in zip(pts, pts[1:]))

    S = D('.60')
    a = D('1.15')
    for g, b in [(D('-1.75'), D('.2')), (D('1.85'), D('-1.4')), (D(0), D('-.72'))]:
        def inner(x):
            z = b + g*x
            def err(y):
                return (y - max(D(0), a*y+z))**2
            return S*err(0)+(1-S)*piecewise(err, [-z/a])
        cuts = [-b/g, -(a+b)/g] if g else []
        ref = S*inner(0)+(1-S)*piecewise(inner, cuts)
        assert abs(ref-row_loss(a, [g], b, S)) < D('1e-65')
    print('[PASS] Independent split quadrature for negative, positive and zero nuisance coefficients.')


if __name__ == '__main__':
    certify()
    check_quadrature()
    check_radical_c0()
    check_bernstein_identity()
    check_macroscopic_jumps()
    check_endpoint_three_halves()
