#!/usr/bin/env python3
"""Reproducible verification script for MAIS-O84 (Problem 5.7 & Problem 7.2).

Checks sample linear trajectories and training-dead probabilities.
The last three sections reproduce auxiliary numerical calculations for
specified finite arrays and functions. Their outputs are independent of
the proof: the connection of such models to network limits is open.
"""
import math
import time
from fractions import Fraction
from math import gcd, atan2


def dot(x, y):
    return sum(i * j for i, j in zip(x, y))


def cross(x, y):
    return tuple(x[i - 2] * y[i - 1] - x[i - 1] * y[i - 2] for i in range(3))


def residual(z):
    t = math.exp(-abs(z))
    return (t if z >= 0 else 1.0) / (1.0 + t)


def linear_constants_exact(L: int):
    p_star = (L + 1) // 2
    c_lin = Fraction(
        12 * L * (L * L - L + 1),
        (L - 1) * (1 + L * L) * ((3 * L * L - 7 * L + 5) + p_star * (L**3 + 2 * L * L + 5)),
    )
    c_2 = Fraction(3 * L, L * L - 1) - Fraction(L * (2 * L - 1), 2 * (L + 1)) * c_lin
    return c_lin, c_2


def discrete_gd_linear_kstar(L: int, eps: float, eta: float) -> int:
    """Floating-point discrete GD on L_eps from w_0 = 0 returning k*(eps)."""
    p_star = (L + 1) // 2
    w0 = w1 = w2 = 0.0
    wC = (1.0 - eps) / L + eps / (L * L)
    wR = eps / (L * L)
    k = 0
    while True:
        if k > 0 and w0 + p_star * w1 < 0.0:
            return k
        g0 = g1 = g2 = 0.0
        for p in range(L):
            z = w0 + p * w1 + L * w2
            q = residual(z)
            c_q = wC * q
            g0 += c_q
            g1 += p * c_q
            g2 += L * c_q
        for c in range(1, L):
            for p in range(L + 1):
                if p == c:
                    continue
                y = 1.0 if c > p else -1.0
                z = y * (w0 + p * w1 + c * w2)
                q = residual(z)
                coef = wR * y * q
                g0 += coef
                g1 += p * coef
                g2 += c * coef
        w0 += eta * g0
        w1 += eta * g1
        w2 += eta * g2
        k += 1


def sim_rescaled_linear(L: int, T: float) -> float:
    p_star = (L + 1) // 2
    u, w1 = 0.0, 0.0
    u_target = T - 15.0
    steps = max(200, int(u_target / 0.02))
    du = u_target / steps

    def dw1_du(u_val, w1_val):
        num = den = 0.0
        for p in range(L):
            q = math.exp(-p * w1_val) if u_val > 40 else 1.0 / (1.0 + math.exp(u_val + p * w1_val))
            num += p * q
            den += q
        return (num / den) / (1 + L * L)

    for _ in range(steps):
        k1 = dw1_du(u, w1)
        k2 = dw1_du(u + 0.5 * du, w1 + 0.5 * du * k1)
        k3 = dw1_du(u + 0.5 * du, w1 + 0.5 * du * k2)
        k4 = dw1_du(u + du, w1 + du * k3)
        w1 += du * (k1 + 2 * k2 + 2 * k3 + k4) / 6.0
        u += du

    w = [u / (1 + L * L), w1, L * u / (1 + L * L)]
    s = 0.0
    invL2 = 1.0 / (L * L)

    def grad_s(wv):
        g0 = g1 = g2 = 0.0
        for p in range(L):
            diff = T - (wv[0] + p * wv[1] + L * wv[2])
            term = 0.0 if diff < -500 else math.exp(diff) / L
            g0 += term
            g1 += p * term
            g2 += L * term
        for c in range(1, L):
            for p in range(L + 1):
                if p == c:
                    continue
                y = 1.0 if c > p else -1.0
                z = y * (wv[0] + p * wv[1] + c * wv[2])
                q = residual(z)
                coef = invL2 * y * q
                g0 += coef
                g1 += p * coef
                g2 += c * coef
        return (g0, g1, g2)

    while True:
        k1 = grad_s(w)
        gn = math.sqrt(k1[0] ** 2 + k1[1] ** 2 + k1[2] ** 2)
        ds = min(0.01 / max(gn, 1e-300), 0.005)
        k2 = grad_s([w[i] + 0.5 * ds * k1[i] for i in range(3)])
        k3 = grad_s([w[i] + 0.5 * ds * k2[i] for i in range(3)])
        k4 = grad_s([w[i] + ds * k3[i] for i in range(3)])
        wn = [w[i] + ds * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) / 6.0 for i in range(3)]
        p_old = w[0] + p_star * w[1]
        p_new = wn[0] + p_star * wn[1]
        if s > 0 and p_new < 0.0:
            frac = p_old / (p_old - p_new) if p_old > 0 else 0.0
            return s + frac * ds
        w = wn
        s += ds


def check_dead_cone_solid_angles():
    from flint import arb as R, ctx
    ctx.prec = 100

    def unit(a):
        n = R(dot(a, a)).sqrt()
        return tuple(R(x) / n for x in a)

    def sph_area(verts):
        U = [unit(v) for v in verts]
        a = U[0]
        area = R(0)
        for b, c in zip(U[1:-1], U[2:]):
            num = abs(dot(a, cross(b, c)))
            den = R(1) + dot(a, b) + dot(b, c) + dot(c, a)
            area += R(2) * R.atan2(num, den)
        return area / (R(4) * R.pi())

    def clip_poly(verts, normal):
        out = []
        n = len(verts)
        for i in range(n):
            a, b = verts[i], verts[(i + 1) % n]
            da, db = dot(a, normal), dot(b, normal)
            if da <= 0:
                out.append(a)
            if (da < 0 and db > 0) or (da > 0 and db < 0):
                wa, wb = abs(db), abs(da)
                out.append(tuple(wa * x + wb * y for x, y in zip(a, b)))
        return out

    for L in [4, 5, 6, 8]:
        pstar = (L + 1) // 2
        planes = [(1, 0, 1), (1, L, 1), (1, L, L - 1), (1, L - 1, L), (1, 0, L)]
        verts = []
        for i in range(5):
            v = cross(planes[i], planes[(i + 1) % 5])
            if dot(v, planes[(i + 2) % 5]) > 0:
                v = tuple(-x for x in v)
            assert all(dot(v, pl) <= 0 for pl in planes)
            verts.append(v)
        om_dead = sph_area(verts)
        om_dead0 = sph_area(clip_poly(verts, (1, pstar, 0)))
        assert om_dead > R(3) / R(16) and om_dead0 > R(3) / R(16)
        print(f"  L={L}: Omega_dead={float(om_dead):.10f}, Omega_dead0={float(om_dead0):.10f}, training-dead contribution(m=1)={float((om_dead+om_dead0)/2):.10f}")


def check_kernel_arrays():
    from flint import arb as A, arb_mat, ctx
    ctx.prec = 128
    pi = A.pi()

    # 1. Test the displayed scalar inequalities on a finite grid
    def K_kap(x):
        s = (1 - x * x).sqrt()
        a = pi - x.acos()
        return (s / 2 + x * a) / pi, (a + x / (2 * s)) / pi, (3 - 2 * x * x) / (2 * pi * s**3)

    def H_fn(x):
        s = (1 - x * x).sqrt()
        a = pi - x.acos()
        return (s * a + x / 2) / (s / 2 + x * a)

    def G_fn(x):
        v = K_kap(x)
        return x * v[1] / v[0]

    assert G_fn(A(1) / 2) > A(4) / 5
    assert G_fn(1 / A("4.125").sqrt()) > A(".79")
    assert H_fn(1 / A("1.0625").sqrt()) < A(".45")
    for i in range(760):
        x, y = A(i) / 1000, A(i + 1) / 1000
        assert K_kap(y)[2] * K_kap(y)[0] < K_kap(x)[1] ** 2
    for j in range(4):
        s = A(12 + j) / 20
        t = s + A(1) / 20
        z = (A(2) / 3).sqrt() * (2 - s) / (1 + s * s + (1 - s) ** 2).sqrt()
        assert G_fn(z) * t / (2 - t) < A(".74")
    for i in range(128):
        x, y = A(i) / 128, A(i + 1) / 128
        for j in range(32):
            a, b = A(j) / 128, A(j + 1) / 128
            n = (1 + b * b + y * y).sqrt()
            D = H_fn((b * b + y * y).sqrt() / n) * (1 + a * a - y * b) / (2 * (1 + b * b)).sqrt()
            assert D > H_fn(((1 + x * x) / 2).sqrt())
            assert D > H_fn((x + 1 - b + a * a) / (n * (1 + b * b + (1 - a) ** 2).sqrt()))
    print("  Kernel grid inequalities passed (4096 rectangle cells + 760 log-concavity steps).")

    # 2. L = 4 six-segment calculation
    ctx.prec = 160
    X = [(1, p, c) for c in (1, 2, 3, 4, 0) for p in range(5) if p != c]

    def K(x, y):
        def sgn(u):
            return -1 if 0 < u[2] < u[1] else 1
        d = dot(x, y)
        q = A(dot(x, x) * dot(y, y) - d * d).sqrt()
        return sgn(x) * sgn(y) * (d + (q - 2 * d * A.atan2(q, d)) / (2 * A.pi()))

    G = arb_mat([[K(x, y) for y in X] for x in X])
    C = range(12, 16)
    a_vec = arb_mat([[G[i, j] for j in C] for i in C]).solve(arb_mat([[1]] * 4))
    assert all(a_vec[j, 0] > 0 for j in range(4))
    h = [sum(G[i, j] * a_vec[j - 12, 0] for j in C) for i in range(20)]
    for i in C:
        h[i] = A(1)
    V = [1, 2, 3, 6, 7, 11]
    assert all(h[i] < 0 if i in V else h[i] > 0 for i in range(20))
    expected_c4 = [0.16933206815, 0.12814464117, 0.11731381006, 0.11301659076]
    c4 = None
    for r in [3, 2, 7, 1, 6, 11]:
        b = -sum(G[15, j] for j in V) / G[15, 15]
        assert b > 0
        d = [sum(G[i, j] for j in V) + b * G[i, 15] for i in range(20)]
        d[15] = A(0)
        assert d[r] > 0 and all(d[i] > 0 for i in range(12, 15)) and all(d[i] < 0 for i in range(16, 20))
        if r == 3:
            c4 = [-16 * h[i] / d[i] for i in range(16, 20)]
            for val, exp in zip(c4, expected_c4):
                assert abs(val - A(str(exp))) < A("1e-10")
        dt = -h[r] / d[r]
        assert dt > 0
        h = [x + dt * v for x, v in zip(h, d)]
        h[r] = A(0)
        V.remove(r)
        assert all(h[i] < 0 if i in V or i >= 16 else h[i] > 0 for i in range(20) if i != r)
    print("  L=4 array calculation:", [round(float(v), 11) for v in c4])

    # 3. L = 6 multi-face calculation
    L = 6
    C6 = [(p, L) for p in range(L)]
    R6 = [(p, c) for p in range(2, L + 1) for c in range(1, p)]
    P6 = [(p, 0) for p in range(1, L + 1)]
    X6 = C6 + R6 + P6

    def k6(x, y):
        m = 1 + x[0] * y[0] + x[1] * y[1]
        s = A((1 + x[0] ** 2 + x[1] ** 2) * (1 + y[0] ** 2 + y[1] ** 2) - m * m).sqrt()
        return m + (s - 2 * m * A.atan2(s, m)) / (2 * A.pi())

    a6 = arb_mat([[k6(x, y) for y in C6[:-1]] for x in C6[:-1]]).solve(arb_mat([[1]] * (L - 1)))
    assert all(a6[j, 0] > 0 for j in range(L - 1))
    f6 = {x: sum(k6(x, y) * a6[j, 0] for j, y in enumerate(C6[:-1])) for x in X6}
    assert f6[C6[-1]] > 1
    for x in C6[:-1]:
        f6[x] = A(1)
    t6 = A(0)
    Q6 = R6.copy()
    T6 = {}
    for e, r in [(C6[-2], C6[-1]), (C6[-1], (6, 1)), (C6[-1], (5, 1))]:
        g6 = {x: sum(k6(x, y) for y in Q6) for x in X6}
        v6 = {x: k6(x, e) * g6[e] / k6(e, e) - g6[x] for x in X6}
        v6[e] = A(0)
        assert all(v6[x] > 0 for x in C6 if x not in (e, r)) and all(v6[x] < 0 for x in P6 + R6)
        dt = ((1 if r in C6 else 0) - f6[r]) / v6[r]
        assert dt > 0
        for p in P6:
            if p not in T6 and f6[p] + dt * v6[p] < 0:
                T6[p] = L**2 * (t6 - f6[p] / v6[p])
        f6 = {x: f6[x] + dt * v6[x] for x in X6}
        t6 += dt
        if r in C6:
            f6[r] = A(1)
        else:
            f6[r] = A(0)
            Q6.remove(r)
        assert all(f6[x] > 0 for x in Q6)
    expected_c6 = [0.07643836474, 0.05887693766, 0.05431986470, 0.05256542289, 0.05173099877, 0.05127510642]
    for p, exp in zip(P6, expected_c6):
        assert abs(T6[p] - A(str(exp))) < A("1e-10")
    print("  L=6 array calculation:", [round(float(T6[p]), 11) for p in P6])


def check_transport_L4():
    from flint import arb as A, arb_mat, ctx
    ctx.prec = 128

    X = [(1, p, 4) for p in range(4)] + [(1, p, c) for p in range(2, 5) for c in range(1, p)] + [(1, p, 0) for p in range(1, 5)]
    D = [[dot(x, y) for y in X] for x in X]
    J = range(len(X))

    def K(i, j):
        d = D[i][j]
        s = A(D[i][i] * D[j][j] - d * d).sqrt()
        return d + (s - 2 * d * A.atan2(s, d)) / (2 * A.pi())

    G = [[K(i, j) for j in J] for i in J]
    H = arb_mat([row[:4] for row in G[:4]])
    b = H.solve(arb_mat([[1]] * 4))
    B = [b[i, 0] if i < 4 else A(0) for i in J]
    V = [sum(G[3][4:10]) / G[3][3] if i == 3 else A(-int(4 <= i < 10)) for i in J]

    def mul(i, w):
        return sum(a * b for a, b in zip(G[i], w))

    def sectors(x):
        rays = set()
        for y in X:
            v = cross(x, y)
            d = gcd(*v)
            if d:
                rays.update(tuple(s * t // d for t in v) for s in [-1, 1])
        e = next(iter(rays))
        r = sorted(rays, key=lambda y: atan2(dot(cross(e, y), x), dot(e, y)))
        total = A(0)
        for lo, hi in zip(r, r[1:] + r[:1]):
            d = dot(cross(lo, hi), x)
            assert d > 0
            prob = A.atan2(A(d) / A(dot(x, x)).sqrt(), A(dot(lo, hi))) / (2 * A.pi())
            total += prob
            yield [j for j in J if dot(lo, X[j]) + dot(hi, X[j]) > 0], prob
        assert total.contains(1) and total < 2

    def cut(w, lo, hi, z):
        if (hi - lo).contains(0):
            yield w, lo, hi
            return
        t = ((z - lo) / (hi - lo)).max(0).min(1)
        q = z.max(lo).min(hi)
        if not t.is_zero():
            yield w * t, lo, q
        if not (1 - t).is_zero():
            yield w * (1 - t), q, hi

    def move(segs, a, b, jump):
        for w, lo, hi in segs:
            for u, r, t in cut(w, lo, hi, A(0)):
                if u.contains(0):
                    z = abs(r) + abs(t) + abs(a) + abs(b)
                    q = z.union(-z)
                    yield u, q, q
                    continue
                if (t - r).contains(0) and not (r + t > 0 or r + t < 0):
                    assert jump <= 0
                    q = a.min(0) + b.max(0)
                    e = abs(r) + abs(t)
                    q = (q - e).union(q + e)
                    yield u, q, q
                    continue
                if r + t < 0:
                    assert a <= 0 or a > 0
                    def F(z):
                        return z + a if a <= 0 else (z + a).min(0) + (z + a).max(0) * b.max(0) / a
                    z = -a
                else:
                    assert r + t > 0 and (b >= 0 or b < 0)
                    def F(z):
                        return z + b if b >= 0 else (z + b).max(0) + (z + b).min(0) * a.min(0) / b
                    z = -b
                if (t - r).contains(0):
                    assert jump <= 0
                    q = F((r + t) / 2)
                    e = abs(t - r)
                    q = (q - e).union(q + e)
                    yield u, q, q
                    continue
                for v, x, y in cut(u, r, t, z):
                    yield v, F(x), F(y)

    def corrections(T):
        out = [A(0) for _ in J]
        for i, x in enumerate(X):
            for mask, prob in sectors(x):
                for sign in [-1, 1]:
                    def speeds(w):
                        a = sum((D[i][j] * w[j] for j in mask), A(0)) * sign
                        return a, a + sign * D[i][i] * w[i]
                    a, b_sp = speeds(B)
                    c_sp, d_sp = speeds([T * v for v in V])
                    M = 1 + abs(a) + abs(b_sp) + abs(c_sp) + abs(d_sp)
                    fac = sign * prob / (A.pi() * A(D[i][i]).sqrt())
                    for side in [-1, 1]:
                        lo, hi = (A(0), M) if side > 0 else (-M, A(0))
                        pieces = list(move(move([(M, lo, hi)], a, b_sp, sign * B[i]), c_sp, d_sp, sign * V[i] * T))
                        assert (sum(w for w, _, _ in pieces) - M).contains(0)
                        base = M * ((lo + hi) / 2 + (b_sp + d_sp if side > 0 else a + c_sp))
                        dx = sum(w * (r + t) / 2 for w, r, t in pieces) - base
                        dq = sum(w * (r.max(0) + t.max(0)) / 2 for w, r, t in pieces) - (base if side > 0 else 0)
                        out[i] += fac * dq
                        for j in mask:
                            out[j] += fac * dx * D[i][j] / D[i][i]
        return out

    Z = corrections(A(0))
    h_sol = H.solve(arb_mat([[-z] for z in Z[:4]]))
    db = [h_sol[i, 0] if i < 4 else A(0) for i in J]
    expected_D = [0.00734084099, 0.00381054852, 0.00313523891, 0.00282873858]
    got = []
    for idx, p in enumerate(range(10, 14)):
        t = -mul(p, B) / mul(p, V)
        Y = corrections(t)
        def res(i):
            return Y[i] + mul(i, db)
        Dp = -16 * (res(p) - G[p][3] * res(3) / G[3][3]) / mul(p, V)
        assert abs(Dp - A(str(expected_D[idx]))) < A("1e-10")
        got.append(round(float(Dp), 11))
    print("  L=4 transport calculation:", got)


def check_rotating_ray():
    """Bracket a zero by opposite signs and integrate to both bracket ends."""
    from flint import arb as A, acb, ctx
    ctx.prec = 120
    for L, refs in [
        (4, "0.30860473089898 0.17667608784107 0.12375480774341 0.09522712558356"),
        (6, "0.15550308459 0.08746627274 0.06084849096 0.04665208835 0.03782698151 0.03180966687"),
    ]:
        r = A(1 + L * L).sqrt()
        E = (1, L - 1, L)
        S = (L * (L - 1) // 2, (L**3 - L) // 3, (L**3 - L) // 6)
        D, d = dot(E, E), dot(E, S)
        offset = [x / r - r * e / D for x, e in zip((1, 0, L), E)]
        slope = [A(d * e) / D - z for e, z in zip(E, S)]

        def inv_a(b, analytic):
            # Propagate the integrator's holomorphy test through both roots.
            Q = sum((b * v + x)**2 for v, x in zip(slope, offset))
            disc = (Q * Q + 4 * r * r / D).sqrt(analytic=analytic)
            return 1 / ((Q + disc) / 2).sqrt(analytic=analytic)

        def integral(end):
            val = acb.integral(inv_a, 0, end) * (L * L)
            assert val.imag.contains(0)
            return val.real

        got = []
        assert len(refs.split()) == L
        for p, ref in enumerate(refs.split(), 1):
            def score(b):
                n = [x + b * v for x, v in zip(offset, slope)]
                correction = (r / D) * inv_a(acb(b), False).real
                return n[0] + p * n[1] + (1 + p * (L - 1)) * correction

            lo, hi = A(0), A(1) / 16
            assert score(lo) > 0 and score(hi) < 0
            for _ in range(80):
                mid = (lo + hi) / 2
                z = score(mid)
                if z > 0:
                    lo = mid
                else:
                    assert z < 0
                    hi = mid
            # The integrand is positive on the real segment.
            sv = integral(lo).union(integral(hi))
            assert abs(sv - A(ref)) < A("1e-11")
            got.append(round(float(sv), 11))
        print(f"  L={L} integrals:", got)


if __name__ == "__main__":
    t0 = time.time()
    print("=== Linear samples: discrete steps and rescaled flow ===")
    for L in [4, 5, 6, 8]:
        cl, c2 = linear_constants_exact(L)
        s1000 = sim_rescaled_linear(L, 1000.0)
        s4000 = sim_rescaled_linear(L, 4000.0)
        rem1000 = s1000 - float(cl) * 1000.0 - float(c2) * math.log(1000.0)
        rem4000 = s4000 - float(cl) * 4000.0 - float(c2) * math.log(4000.0)
        assert abs(rem4000 - rem1000) < 0.1
        print(f"  L={L}: c_lin={cl} ({float(cl):.10f}), c_2={float(c2):.10f}, residual(1000->4000)={rem1000:.4f} -> {rem4000:.4f}")
    cl4, c24 = linear_constants_exact(4)
    for eps, expected in [(1e-2, 136), (1e-3, 1671), (1e-4, 19696)]:
        k = discrete_gd_linear_kstar(4, eps, 0.5)
        assert k == expected
        T = math.log(1.0 / eps)
        rem = 0.5 * eps * k - float(cl4) * T - float(c24) * math.log(T)
        print(f"  Discrete GD L=4, eta=0.5, eps={eps}: k*={k}, eta*eps*k*={0.5*eps*k:.4f}, residual={rem:.4f}")

    print("\n=== Training-dead solid angles ===")
    check_dead_cone_solid_angles()

    print("\n=== Auxiliary 1: finite kernel inequalities and array updates ===")
    check_kernel_arrays()

    print("\n=== Auxiliary 2: piecewise transport ===")
    check_transport_L4()

    print("\n=== Auxiliary 3: scalar roots and integrals ===")
    check_rotating_ray()

    print(f"\nALL CHECKS PASSED in {time.time() - t0:.2f}s.")
