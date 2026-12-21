#!/usr/bin/env python3
"""Zero-dependency exact rational-interval verification for MAIS-O90 (Problem 7.3)."""
from fractions import Fraction
import math


def sqrt_interval(q: Fraction, bits: int = 80):
    if q == 0:
        return Fraction(0), Fraction(0)
    scale = 1 << bits
    num = q.numerator * q.denominator * (scale * scale)
    s = math.isqrt(num)
    den = q.denominator * scale
    lo = Fraction(s, den)
    hi = Fraction(s + 1, den)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def atan_interval(q_lo: Fraction, q_hi: Fraction, N: int = 16):
    assert Fraction(0) <= q_lo <= q_hi <= Fraction(1, 2)
    lo = sum(((-1) ** k) * (q_lo ** (2 * k + 1)) / (2 * k + 1) for k in range(2 * N))
    hi = sum(((-1) ** k) * (q_hi ** (2 * k + 1)) / (2 * k + 1) for k in range(2 * N + 1))
    return lo, hi


def certify_pi():
    a5_lo, a5_hi = atan_interval(Fraction(1, 5), Fraction(1, 5), N=15)
    a239_lo, a239_hi = atan_interval(Fraction(1, 239), Fraction(1, 239), N=6)
    return 4 * (4 * a5_lo - a239_hi), 4 * (4 * a5_hi - a239_lo)


def K_interval(x, y, pi_lo, pi_hi):
    d = Fraction(sum(a * b for a, b in zip(x, y)))
    nx2 = Fraction(sum(a * a for a in x))
    ny2 = Fraction(sum(b * b for b in y))
    s2 = nx2 * ny2 - d * d
    if s2 == 0:
        return (d, d) if d >= 0 else (Fraction(0), Fraction(0))
    s_lo, s_hi = sqrt_interval(s2)
    nxy_lo, nxy_hi = sqrt_interval(nx2 * ny2)
    if d == 0:
        return s_lo / (2 * pi_hi), s_hi / (2 * pi_lo)
    assert d > 0
    t_lo = s_lo / (nxy_hi + d)
    t_hi = s_hi / (nxy_lo + d)
    sq_lo, sq_hi = sqrt_interval(1 + t_lo * t_lo)
    sq2_lo, sq2_hi = sqrt_interval(1 + t_hi * t_hi)
    q_lo = t_lo / (1 + sq2_hi)
    q_hi = t_hi / (1 + sq_lo)
    th_lo, th_hi = atan_interval(q_lo, q_hi, N=12)
    th_lo, th_hi = 4 * th_lo, 4 * th_hi
    num_lo = s_lo - 2 * d * th_hi
    num_hi = s_hi - 2 * d * th_lo
    cands = [num_lo / (2 * pi_lo), num_lo / (2 * pi_hi), num_hi / (2 * pi_lo), num_hi / (2 * pi_hi)]
    return d + min(cands), d + max(cands)


def decimal_bound(x, upper=False):
    """Print an outward decimal bound on a nonnegative Fraction."""
    scaled = x * 10**12
    n = math.ceil(scaled) if upper else math.floor(scaled)
    whole, part = divmod(n, 10**12)
    return f"{whole}.{part:012d}"


def main():
    pi_lo, pi_hi = certify_pi()
    print(f"Certified pi width: {float(pi_hi - pi_lo):.2e}")

    # 1. Certify separator norm bound R^2 < 23/10
    s3_lo, s3_hi = sqrt_interval(Fraction(3))
    delta_lo = Fraction(5, 6) - (4 * s3_hi + 9) / (8 * pi_lo)
    delta_hi = Fraction(5, 6) - (4 * s3_lo + 9) / (8 * pi_hi)
    R2_hi = Fraction(36, 25) + 6 * pi_hi / 25 + Fraction(1, 50) / delta_lo
    assert delta_lo > Fraction(19, 100)
    assert R2_hi < Fraction(23, 10)
    print(f"delta in [{decimal_bound(delta_lo)}, {decimal_bound(delta_hi, True)}] > 0.19")
    print(f"R^2 <= {decimal_bound(R2_hi, True)} < 2.3 (CERTIFIED)")

    # 2. Certify exact NTK Gram forms D(0) < 6, D(1/2) < 6, J < 85
    A, B, C, E, F = (1, 0, 1), (1, 1, 2), (1, 2, 1), (1, 1, 0), (1, 3, 4)
    for name, X, a, bound, lo_exp, hi_exp in [
        ("D(0)", [A, B, C, (0, 1, 0)], [1, 1, -2, 2], Fraction(6), 5.99381, 5.99382),
        ("D(1/2)", [A, B, C, (1, 2, 0)], [1, 1, -2, 1], Fraction(6), 5.77970, 5.77971),
        ("J", [A, B, C, F, E], [2, 1, -9, 2, 7], Fraction(85), 84.79380, 84.79381),
    ]:
        lo, hi = Fraction(0), Fraction(0)
        for i, x in zip(a, X):
            for j, y in zip(a, X):
                k_lo, k_hi = K_interval(x, y, pi_lo, pi_hi)
                c = i * j
                if c >= 0:
                    lo += c * k_lo
                    hi += c * k_hi
                else:
                    lo += c * k_hi
                    hi += c * k_lo
        assert Fraction(str(lo_exp)) < lo <= hi < Fraction(str(hi_exp))
        assert hi < bound
        print(f"{name} in [{decimal_bound(lo)}, {decimal_bound(hi, True)}] < {bound} (CERTIFIED)")

    # 3. Verify final rational margin inequalities
    assert Fraction(23, 10) * 6 < Fraction(15, 4) ** 2
    assert Fraction(23, 10) * 85 < Fraction(14, 1) ** 2
    print("Rational margin certificates: (23/10)*6 < (15/4)^2 and (23/10)*85 < 14^2 (CERTIFIED)")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: these certificates use assertions.")
    main()
