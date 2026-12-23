#!/usr/bin/env python3
"""Exact examples for the projection list in §3 and the scalar transfer in §4."""
from fractions import Fraction
from itertools import combinations


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def gain(h,D,tau):
    for size in range(3):
        for cols in combinations(D,size):
            rhs = [dot(v,h)-tau for v in cols]
            a = []
            if size == 1:
                n = dot(cols[0],cols[0])
                if not n:
                    continue
                a = [Fraction(rhs[0], n)]
            if size == 2:
                x,y = cols
                A,B,C = dot(x,x),dot(x,y),dot(y,y)
                det = A*C-B*B
                if not det:
                    continue
                u,v = rhs
                a = [Fraction(C*u-B*v,det),Fraction(A*v-B*u,det)]
            if any(t < 0 for t in a):
                continue
            dz = [sum(t*v[i] for t,v in zip(a,cols)) for i in range(2)]
            z = [x-y for x,y in zip(h,dz)]
            if all(dot(v,z) <= tau for v in D):
                return dot(dz,dz)
    raise AssertionError("projection list exhausted")


def check_projections():
    half = Fraction(1,2)
    D = [(0,0),(1,0),(1,0),(-1,0),(0,half)]
    for i in range(-4,5):
        for j in range(-4,5):
            x,y = Fraction(i,4),Fraction(j,4)
            for tau in (half/2,half,2):
                assert gain((x,y),D,tau) == max(0,abs(x)-tau)**2 + max(0,y-2*tau)**2
    print("[PASS] 243 exact projection cases")


def verify_part2_theorem_2a():
    S = Fraction(1, 20)
    lam = Fraction(1, 1)
    tau = Fraction(19, 20)
    vS = (1 - S) * (1 + 3 * S) / 12
    mu = (1 - S) / 2
    CS = 2 * (1 - S) * (Fraction(1, 3) - mu / 2 + mu ** 3 / 6)
    assert vS == Fraction(437, 4800)
    assert CS == Fraction(276507, 1280000)
    assert 2 * vS - 2 * Fraction(1, 6) * CS > vS
    assert 2 * lam * Fraction(1, 6) > CS

    # Nuisance-slope lower bound for c >= tau^2
    c0 = tau * tau
    nuis_lb = 2 * (1 - S) ** 2 * (c0 * c0 * (4 - c0) / 48)
    assert nuis_lb > vS

    # Exact rational witness: w1 = 15/16, w2 = -3/8, b1 = 9/40, b2 = 23/40
    w1, w2 = Fraction(15, 16), Fraction(-3, 8)
    b1, b2 = Fraction(9, 40), Fraction(23, 40)
    a11, c, a22 = w1 * w1, -w1 * w2, w2 * w2
    assert b2 >= c and 0 <= b1 < c <= a11 + b1
    L2 = (c * c + (1 - a22) ** 2) * vS + (c * mu + (1 - a22) * mu - b2) ** 2
    L1_lin = ((1 - a11) ** 2 + c * c) * vS + ((1 - a11) * mu + c * mu - b1) ** 2
    corr01 = S * (1 - S) * (-(c - b1) ** 3 / (3 * c))
    corr11 = (1 - S) ** 2 * (-(1 + a11) * (c - b1) ** 4 / (12 * c * a11 * a11))
    L_wit = L1_lin + corr01 + corr11 + L2
    assert L_wit < vS

    # Coercivity bound for |w_i| >= 4 (a >= 16)
    t = Fraction(4, 5)
    coerc = (1 - S) * min(t ** 3 / 3, (16 - 1) ** 2 * (1 - t) ** 3 / 12)
    assert coerc > vS
    print(f"[PASS] Part 2 Theorem 2A (2,1,1/20,1,19/10): L_wit={float(L_wit):.7f} < v(S)={float(vS):.7f} < nuis_lb={float(nuis_lb):.7f}")


if __name__ == "__main__":
    check_projections()
    verify_part2_theorem_2a()
