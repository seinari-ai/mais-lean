"""Exact arithmetic for MAIS-O44. See PROOF_NOTE.md §3 for the map.

The default run checks two global comparison witnesses, the support formula
and the determinant rule on small systems. It does not expand the 15-variable
determinants. No sampling, real-root tolerances or floating-point operations.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial, prod

import sympy as sp

q = Q(1, 1000)
S = 1 - q
v = q/3 - q*q/4


def subsets(seq):
    for r in range(len(seq)+1):
        yield from combinations(seq, r)


def moment(b, coeffs, p, positive=lambda t: max(0, t)):
    """Cube integral of a positive part to power p. Omit exact zero slopes."""
    c = [a for a in coeffs if a != 0]
    d = len(c)
    num = sum((-1)**(d-len(J)) * positive(b + sum(J))**(p+d)
              for J in subsets(c))
    return Q(factorial(p), factorial(p+d))*num/prod(c)


def mixed(b, a, c, positive=lambda t: max(0, t)):
    if a == 0:
        return moment(b, c, 1, positive)/2
    return (moment(b+a, c, 2, positive)-moment(b, [a, *c], 2, positive))/(2*a)


def score(G, bias, positive=lambda t: max(0, t)):
    """Task and ordered interference; input entries are exact scalars."""
    indices = range(len(G))
    R = sum(G[i][j]**2 for i in indices for j in indices if i != j)
    L = 0
    for I in subsets(indices):
        w = q**len(I) * S**(len(G)-len(I))
        for i, (row, b) in enumerate(zip(G, bias, strict=True)):
            e = moment(b, [row[j] for j in I], 2, positive)
            if i in I:
                c = [row[j] for j in I if i != j]
                e += Q(1, 3) - 2*mixed(b, row[i], c, positive)
            L += w*e
    return L, R


def gram(W):
    return [[sum(x*y for x, y in zip(u, w, strict=True)) for w in W] for u in W]


def witnesses():
    assert mixed(0, Q(1, 20000000), []) == Q(1, 60000000)
    assert mixed(Q(1), 0, [-2]) == Q(1, 8)
    assert moment(0, [1, -1], 2) == Q(1, 12)
    z = (0, 0)
    ex, ey = (1, 0), (0, 1)
    assert score(gram([ex, ey, z, z, z]), [0, 0, q/2, q/2, q/2]) == (3*v, 0)
    data = [(81731, 0), (25256, 77731), (-66122, 48040),
            (-66122, -48040), (25256, -77731)]
    G = gram([(Q(a, 10**5), Q(b, 10**5)) for a, b in data])
    L, R = score(G, [-Q(138, 10000)]*5)
    for lam, bound in [(0, Q("0.00916")), (79*q/1000, Q("0.000202"))]:
        margin = (v+4*v*lam/(v+lam)-L-lam*R)/q
        assert margin > bound
        print('five-column margin / q at lambda/q =', lam/q, '>',
              Q(margin*10**8//1, 10**8))
    W = [(Q(139547715, 10**9), 0), (-Q(990277116, 10**9), 0), ey, z, z]
    b = [Q(49031049, 10**11), Q(974801, 10**11), 0, q/2, q/2]
    L, R = score(gram(W), b)
    price = (3*v-L)/(q*R)
    assert Q('0.33256958156') < price < Q('0.33256958158')
    assert v/q-q/1024 < Q('0.333082357')
    print('rational lower bound for T/q:', price)


# A reference implementation of the sign transform. All matrix dimensions
# come from the input polynomials. The formal parameters are NOT sampled.
delta, eps = sp.symbols('delta eps')


def leading_sign(p):
    """Sign for eps positive small after delta positive small."""
    num, den = sp.fraction(sp.cancel(p))
    def low(f):
        if f == 0:
            return 0
        return sp.sign(sp.Poly(f, eps, delta).terms()[-1][1])
    return low(num)*low(den)


def variations(signs):
    nz = [s for s in signs if s]
    return sum(1 for a, b in zip(nz, nz[1:]) if a != b)


def signature(H):
    signs = list(map(leading_sign, H.charpoly().all_coeffs()))
    return variations(signs)-variations([(-1)**j*s for j, s in enumerate(signs)])


def trace_query(variables, P, weights):
    """Return the weighted count of sign patterns at stationary points.

    weights = [(polynomial, (c0,c1,c2)), ...] encodes a product of factors
    c0 + c1 sign(polynomial) + c2 sign(polynomial)^2.
    """
    d = max(1, sp.Poly(P, *variables).total_degree()//2 + 1)
    h = 2*d - 1
    F = P + eps*sum(x**(h+1) for x in variables)
    gb = sp.groebner([F.diff(x) for x in variables], *variables,
                     order='grlex', domain=sp.QQ.frac_field(delta, eps))
    B = [prod(x**j for x, j in zip(variables, js, strict=True))
         for js in product(range(h), repeat=len(variables))]
    def mul(a):
        cols = [sp.Poly(gb.reduce(sp.expand(a*b))[1], *variables) for b in B]
        return sp.Matrix([[col.coeff_monomial(t) for col in cols] for t in B])
    M = [mul(t) for t in B]
    weights = [*weights, (eps-delta*F, (0, Q(1, 2), Q(1, 2)))]
    result = 0
    for js in product(range(3), repeat=len(weights)):
        scale = prod(c[j] for j, (_, c) in zip(js, weights, strict=True))
        if not scale:
            continue
        A = mul(prod(g**j for j, (g, _) in zip(js, weights, strict=True)))
        H = sp.Matrix([[(A*u*w).trace() for w in M] for u in M])
        result += scale*signature(H)
    return result


def face_test(variables, equal, weak=(), strict=()):
    """Test equalities, weak >= 0 and strict > 0 inequalities (rational data)."""
    g = [*weak, *(a-delta for a in strict)]
    for mask in product([False, True], repeat=len(g)):
        P = sum(f**2 for f in equal) + sum(a**2 for a, neg in zip(g, mask) if neg)
        weights = [(a, (0, -Q(1, 2), Q(1, 2)) if neg else (1, Q(1, 2), -Q(1, 2)))
                   for a, neg in zip(g, mask)]
        if trace_query(variables, P, weights) > 0:
            return True
    return False


def tests():
    x, y = sp.symbols('x y')
    # One 5-feature face. The third bias q/2+x can touch zero but is
    # constrained to be nonnegative, so every cube vertex uses its value.
    z = (0, 0)
    G = gram([(1, 0), (0, 1), z, z, z])
    L, R = score(G, [0, 0, x+q/2, q/2, q/2], positive=lambda t: t)
    residual = sp.expand(L-3*v)
    assert R == 0 and residual == x**2
    assert face_test([x], [residual], weak=[x+q/2])
    assert face_test([x], [x], weak=[x])
    assert not face_test([x], [x], strict=[x])
    assert face_test([x], [x-1], strict=[x])
    assert not face_test([x], [x*x+1])
    assert face_test([x], [x*x-2])
    assert face_test([x, y], [x+y, x-y-1])
    assert not face_test([x, y], [x+y, x+y-1])
    assert leading_sign(eps - delta**100) == -1
    assert signature(sp.diag(-1, 0, 1, 1)) == 1
    print('determinant checks: 8 faces, ordered coefficient signs, repeated and zero eigenvalues')


if __name__ == '__main__':
    witnesses()
    tests()
