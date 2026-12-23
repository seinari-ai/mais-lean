"""Exact rational Bernstein proof for the one-active four-line bound in §6."""
from fractions import Fraction as F
from math import comb, lcm


class I:
    """Closed intervals. All endpoints are rational."""
    def __init__(self, a, b=None):
        self.l, self.h = F(a), F(a if b is None else b)
        assert self.l <= self.h

    def __add__(self, other):
        if not isinstance(other, I):
            other = I(other)
        return I(self.l + other.l, self.h + other.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, I):
            other = I(other)
        a = [x*y for x in (self.l, self.h) for y in (other.l, other.h)]
        return I(min(a), max(a))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, I):
            other = I(other)
        assert other.l > 0
        return self * I(1/other.h, 1/other.l)

    def __pow__(self, n):
        r = I(1)
        for _ in range(n):
            r *= self
        return r


class Poly(dict):
    """Polynomials in u,v with interval coefficients."""
    def __add__(self, b):
        if not isinstance(b, Poly):
            b = Poly({(0, 0): b})
        r = Poly(self)
        for i, x in b.items():
            r[i] = r.get(i, I(0)) + x
        return r

    __radd__ = __add__

    def __neg__(self):
        return Poly({i: -x for i, x in self.items()})

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Poly):
            b = Poly({(0, 0): b})
        r = Poly()
        for (i, j), x in self.items():
            for (k, l), y in b.items():
                r[i+k, j+l] = r.get((i+k, j+l), I(0)) + x*y
        return r

    __rmul__ = __mul__

    def __pow__(self, n):
        r = Poly({(0, 0): I(1)})
        for _ in range(n):
            r *= self
        return r

    def diff(self, axis):
        return Poly({(i-(axis == 0), j-(axis == 1)): x*(i, j)[axis]
                     for (i, j), x in self.items() if (i, j)[axis]})


def bern(p, a, b, c, d):
    """Range enclosures of the Bernstein coefficients on [a,b] x [c,d]."""
    def basis(i, n, lo, hi):
        return [sum(comb(i, k) * lo**(i-k) * (hi-lo)**k * F(comb(r, k), comb(n, k))
                    for k in range(min(i, r)+1)) for r in range(n+1)]
    n, m = (max(i[j] for i in p) for j in (0, 1))
    x = [basis(i, n, a, b) for i in range(n+1)]
    y = [basis(j, m, c, d) for j in range(m+1)]
    # The basis coefficients are nonnegative here. Use the two endpoints.
    assert 0 <= a <= b and 0 <= c <= d
    def table(key):
        t = [[sum(getattr(p.get((i, j), I(0)), key)*x[i][r] for i in range(n+1))
              for j in range(m+1)] for r in range(n+1)]
        return [[sum(row[j]*y[j][s] for j in range(m+1)) for s in range(m+1)] for row in t]
    return table('l'), table('h')


def split(rows):
    """Midpoint subdivision, multiplying all coefficients by 2^degree."""
    left, right = [], []
    for row in rows:
        x, y = [], []
        while row:
            x.append(row[0] << (len(row)-1))
            y.append(row[-1] << (len(row)-1))
            row = [a+b for a, b in zip(row, row[1:])]
        left.append(x)
        right.append(y[::-1])
    return left, right


def constants():
    k0 = F('0.707106781186547524400844362104849039')
    k = I(k0, k0 + F(1, 10**36))
    assert 2*k.l**2 < 1 < 2*k.h**2
    t0 = F('0.366698600112388472030231168946')
    t = I(t0, t0 + F(1, 10**30))
    def deriv(z):
        d = (1-z)**3 + (k-z)**3/k
        return (4*(2+z)-2*(1-z))*d - 3*(1-z)*(2+z)*((1-z)**2 + (k-z)**2/k)
    assert deriv(t.l).h < 0 < deriv(t.h).l
    d = (1-t)**3 + (k-t)**3/k
    w = (1-t)**4*(2+t)**2/(12*d)
    g = I(F(1, 3)) - w
    slope = 2*k*w*(k-t)**2*(2*k+t)/(k**2*d)
    assert F('0.09095797770991') < g.l <= g.h < F('0.09095797770992')
    assert F('.456') < slope.l <= slope.h < F('.457')
    return k, t/k, g, slope


def certify():
    k, ratio, g, slope = constants()
    u, v = Poly({(1, 0): I(1)}), Poly({(0, 1): I(1)})
    t = u*v
    b = (u+k)**3
    support = b*g + (u+k)**2*(u-k)*slope - (u-k)**3
    p = (4*b-12*support)*((1-t)**3 + u**2*(1-v)**3) - (1-t)**4*(2+t)**2*b
    p1 = u**2*b - 3*(1+u**2)*support
    assert min(map(min, bern(p1, F(1), F(6, 5), F(0), F(1))[0])) > 0
    # Strict convexity in a rational box containing the stationary zero.
    box = tuple(map(F, ['.705', '.709', '.517', '.520']))
    assert box[0] < k.l <= k.h < box[1] and box[2] < ratio.l <= ratio.h < box[3]
    xx, xy, yy = (bern(p.diff(i).diff(j), *box) for i, j in [(0, 0), (0, 1), (1, 1)])
    A, C = min(map(min, xx[0])), min(map(min, yy[0]))
    B = max(-min(map(min, xy[0])), max(map(max, xy[1])))
    assert A > 0 and A*C > B**2
    # Strict positivity on all remaining boxes with t < 4/5.
    rect = F(5, 12), F(1), F(0), F(1)
    grid = bern(p, *rect)[0]
    scale = lcm(*(x.denominator for row in grid for x in row))
    work = [(rect, [[int(x*scale) for x in row] for row in grid], 0)]
    leaves = depth = 0
    while work:
        (a, b, c, d), tab, level = work.pop()
        if (a*c >= F(4, 5) or min(map(min, tab)) > 0 or
                (box[0] <= a and b <= box[1] and box[2] <= c and d <= box[3])):
            leaves += 1
            depth = max(depth, level)
            continue
        assert level < 24, (a, b, c, d)
        mid, half = (a+b)/2, (c+d)/2
        for (lo, hi), rows in zip([(c, half), (half, d)], split(tab)):
            for (l, r), cols in zip([(a, mid), (mid, b)], split(list(zip(*rows)))):
                work.append(((l, r, lo, hi), list(zip(*cols)), level+1))
    print(f'PASS: global four-line support, {leaves} rectangles, depth {depth}; 2g = {float(2*g.l):.13f}')


if __name__ == '__main__':
    certify()
