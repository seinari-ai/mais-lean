#!/usr/bin/env python3
"""
Standalone certified numerical and interval-arithmetic verifier for MAIS-O47.

Checks the numerical inequalities used in the companion proof of:
  Part (1): (m, n) = (5, 2), lambda = 0, high sparsity S in (S_0, 1) with explicit
            quantitative S_0 = 1 - 10^(-10) < 1 (single G-orbit of regular pentagons).
  Part (2): (m, n) = (2, 1), strict interior phase transition S_* in (0.29359630, 0.29359631)
            subset (0, 1) where argmin L consists of exactly two G-orbits (unequal-norm and
            equal-norm antipodal, both with L < v(S_*)), while at lambda = 1/1000 the
            regularized objective L + lambda R is identifiable (unique G-orbit) and preserves
            strict superposition L(W_lambda, b_lambda) < v(S_*).

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
"""

import time
import numpy as np
import mpmath as mp

mp.mp.dps = 35
mp.iv.dps = 35


I = mp.iv.mpf


def certify_pd(H, floor, Q=None):
    """Check the requested Rayleigh bound on the row space of Q.

    Bound the error relative to a point matrix B by a nonnegative majorant
    R. Any positive vector w certifies ||H-B|| <= max_i (Rw)_i/w_i.
    The final test is interval elimination, without floating-point pivots.
    """
    n = len(H)
    B = [[H[min(i,j)][max(i,j)].mid for j in range(n)] for i in range(n)]
    R = [[max(abs(H[i][j] - B[i][j]).b, abs(H[j][i] - B[i][j]).b)
          for j in range(n)] for i in range(n)]
    _, V = np.linalg.eigh(np.array(R, dtype=float))
    w = [I(float(abs(v) + 1e-12)) for v in V[:, -1]]
    assert all(x.a > 0 for x in w)
    err = max((sum(r*x for r,x in zip(row,w))/wi).b for row,wi in zip(R,w))
    for i in range(n): B[i][i] -= I(floor) + err
    if Q is not None:
        QB = [[sum(x*row[j] for x,row in zip(q,B)) for j in range(n)] for q in Q]
        B = [[sum(x*y for x,y in zip(row,q)) for q in Q] for row in QB]
    while B:
        assert B[0][0].a > 0, (floor, B[0][0])
        B = [[x - row[0]*y/B[0][0] for x,y in zip(row[1:],B[0][1:])] for row in B[1:]]


def Q_poly(u, al):
    c0 = 4*al**2 - 9*al + 4
    c1 = 2*al**3 - 5*al**2 + 10*al - 4
    c2 = al*(2*al**3 - 11*al**2 + 10*al - 4)
    c3 = al**4
    return c0 + u*(c1 + u*(c2 + u*c3))

def dQ_du(u, al):
    c1 = 2*al**3 - 5*al**2 + 10*al - 4
    c2 = al*(2*al**3 - 11*al**2 + 10*al - 4)
    c3 = al**4
    return c1 + u*(2*c2 + 3*u*c3)

def dQ_dal(u, al):
    c0 = 8*al - 9
    c1 = 6*al**2 - 10*al + 10
    c2 = 8*al**3 - 33*al**2 + 20*al - 4
    c3 = 4*al**3
    return c0 + u*(c1 + u*(c2 + u*c3))

def Q_mv(u_iv, al_pt):
    u_m = mp.mpf(u_iv.mid)
    return Q_poly(mp.iv.mpf(u_m), al_pt) + dQ_du(u_iv, al_pt) * (u_iv - u_m)

def find_al(uv):
    uf = float(uv)
    lo, hi = 0.01, 0.99
    for _ in range(52):
        mid = 0.5*(lo + hi)
        if Q_poly(uf, mid) > 0: lo = mid
        else: hi = mid
    al = mp.mpf(0.5*(lo + hi))
    for _ in range(3):
        al = al - Q_poly(uv, al) / dQ_dal(uv, al)
    return al

def bracket_al_iv(u_lo, u_hi):
    u_iv = mp.iv.mpf([u_lo, u_hi])
    a1, a2 = find_al(u_lo), find_al(u_hi)
    al_min = min(a1, a2) - mp.mpf('1e-12')
    al_max = max(a1, a2) + mp.mpf('1e-12')
    step = max((u_hi - u_lo) * mp.mpf('0.05'), mp.mpf('1e-12'))
    for _ in range(15):
        if Q_mv(u_iv, mp.iv.mpf(al_min)).a > 0: break
        al_min -= step; step *= 2
    if Q_mv(u_iv, mp.iv.mpf(al_min)).a <= 0 or al_min <= 0: return u_iv, None
    step = max((u_hi - u_lo) * mp.mpf('0.05'), mp.mpf('1e-12'))
    for _ in range(15):
        if Q_mv(u_iv, mp.iv.mpf(al_max)).b < 0: break
        al_max += step; step *= 2
    if Q_mv(u_iv, mp.iv.mpf(al_max)).b >= 0 or al_max >= 1: return u_iv, None
    al_iv = mp.iv.mpf([al_min, al_max])
    return u_iv, al_iv

def eval_phi_derivs(u, al):
    t = al * u; A = 1 - t; q = 1 - al
    N   = A**2 * (2 + t)
    Nt  = -3 * A * (1 + t)
    Ntt = 6 * t
    D    = A**3 + 2 * (u**2) * (q**3)
    Du_u = 2 * (q**2) * (2 + al)
    Du   = u * Du_u
    Duu  = 4 * (1 - al**3)
    Dut  = -6 * (1 - al**2)
    Dt   = -3 * (A**2) - 6 * u * (q**2)
    Dtt  = 6 * A + 12 * q
    invD = 1 / D; invD2 = invD**2; invD3 = invD2 * invD; N2 = N**2
    fu_u = (N2 * Du_u) * invD2 / 12
    fuu  = (N2 / 12) * (Duu * invD2 - 2 * (Du**2) * invD3)
    fut  = (2 * N * Nt * Du * invD2 + N2 * Dut * invD2 - 2 * N2 * Du * Dt * invD3) / 12
    # Perfect-square factorization of ftt to eliminate interval cancellation:
    W = 3*(A**4) + 6*A*u*(q**2)*(A*(2+t) - (1+t)*u*q)
    ftt  = (N*(N*Dtt - 2*Ntt*D) - 2*(W**2)*invD) * invD2 / 12
    fval = (u * 0 + 1)/3 - N2 * invD / 12
    return fval, fu_u, fuu, fut, ftt

def mesh(lo, hi, n):
    a, b = mp.mpf(I(lo).a), mp.mpf(I(hi).b)
    pts = [a] + [a+(b-a)*j/n for j in range(1,n)] + [b]
    return list(zip(pts,pts[1:]))


def bracket(u):
    return bracket_al_iv(mp.mpf(u.a), mp.mpf(u.b))


def certify_part1():
    # The Q signs enclose the unique scalar root (Descartes in the proof).
    # All subdivisions share endpoints. Failed tests split a box into two.
    def cover(stack, test):
        count = 0
        while stack:
            l,h = stack.pop()
            if test(I([l,h])):
                count += 1
            else:
                m = (l+h)/2
                assert l < m < h and h-l > mp.mpf('1e-12'), (l,h)
                stack.extend([(l,m),(m,h)])
        return count

    def log_test(x):
        u,al = bracket(x)
        if al is None: return False
        _,du,uu,ut,tt = eval_phi_derivs(u,al)
        return tt.a > 0 and (du+uu-ut**2/tt).a > I('.4')

    n = cover(mesh(0,'.8',200),log_test)
    phi08 = eval_phi_derivs(*bracket(I('.8')))[0]/2
    assert phi08.a > I('.08075')
    print(f"[P1.1] PASS: {n} intervals, logarithmic curvature / u^2 > 0.4, phi(.8) > .08075")

    u_star_iv, al_star_iv = bracket((mp.iv.sqrt(5)-1)/4)
    g,du,_,_,_ = eval_phi_derivs(u_star_iv, al_star_iv)
    d = 2*mp.iv.pi/5
    gp = -mp.iv.sin(d)*u_star_iv*du
    assert I('.07912813536') < 5*g < I('.07912813539')
    def angle_test(x,direct):
        cos = mp.iv.cos(x)
        u,al = bracket(I([max(I(0),cos.a),max(I(0),cos.b)]))
        if al is None: return False
        val,du,uu,ut,tt = eval_phi_derivs(u,al)
        if direct:
            return (val-g-gp*(x-d)-I('.10')*(x-d)**2).a > 0
        return tt.a > 0 and (-u**2*du + mp.iv.sin(x)**2*(uu-ut**2/tt)).a > I('.18')

    assert mp.iv.cos(I('.6435')).a > I('.8')
    assert mp.iv.pi/2 < I('1.571')
    # Direct comparison up to .72, curvature from .72.
    n1 = cover(mesh('.6435','.72',40),lambda x: angle_test(x,True))
    n2 = cover(mesh('.72','1.571',80),lambda x: angle_test(x,False))
    for x in (mp.iv.pi/2-d,2*mp.iv.pi-d):
        assert (g+gp*x+I('.021')*x**2).b < 0
    print(f"[P1.2] PASS: {n1}+{n2} intervals, angle support .021; 5 L1* in {5*g}")

    for u in mesh('.28','.34',20):
        for s in mesh(0,1,80):
            assert eval_phi_derivs(I(u),I(s))[-1].a > I('.10')
    for u in mesh('.28','.34',80):
        _,_,_,ut,tt = eval_phi_derivs(*bracket_al_iv(*u))
        assert tt.a > 0 and abs(ut/tt).b < I('.80')
    for u in mesh('.28','.34',12):
        for t in mesh('.15','.27',24):
            v,x = I(u),I(t)
            A,B = 1-x,v-x
            N = A**2*(2+x); Nt = -3*A*(1+x)
            M = A**3+2*B**3/v
            Mt = -3*A**2-6*B**2/v
            Mu = 2*B**2*(2*v+x)/v**2
            assert abs((Nt*M-N*Mt)/(2*M**2)).b < I('3.38')
            assert abs(N*Mu/(2*M**2)).b < I('1.03')
    assert 1/I('.021') + I('1.002')**2/I('.20') < 53
    assert (4+I('3.38')*mp.iv.sqrt(40))**2+(I('3.38')*I('.8')+I('1.03'))**2*53 < 38**2
    assert 40+I('.8')**2*53 < 9**2 and I('.207')*38+I('1.37')*9 < 21
    assert 17**2+21**2+I('1.18')**2/I('.021') < 800
    print("[P1.3] PASS: E_tt > .10, derivative bounds .8/3.38/1.03, sublevel factor 800")

    # P1.4: the tangent has a nonzero coordinate at index 5. Eliminate it
    # directly, so the interval rows enclose an exact basis of the slice.
    t_star = al_star_iv * u_star_iv
    a_star = ((1 - t_star)**2 * (2 + t_star)) / (2 * ((1 - t_star)**3 + 2 * (u_star_iv - t_star)**3 / u_star_iv))
    r_star = mp.iv.sqrt(a_star); b_star = -a_star * t_star
    assert I('.2060') < t_star < I('.2061') and I('1.369') < a_star < I('1.37')
    assert I('1.17045963') < r_star < I('1.17045965')
    assert I('-.28229729') < b_star < I('-.28229727')
    angles = [2*mp.iv.pi*k/5 for k in range(5)]
    W = [[r_star * trig(d) for d in angles] for trig in (mp.iv.cos, mp.iv.sin)]
    xi = [-x for x in W[1]] + W[0] + [I(0)]*5
    assert xi[5].a > 0
    Q_iv = [[-xi[i]/xi[5] if j == 5 else I(int(i == j)) for j in range(15)]
            for i in range(15) if i != 5]
    box = I(['-0.0007','0.0007'])
    W_iv = [[x + box for x in row] for row in W]
    b_iv = [b_star + box]*5
    for i in range(5):
        ai = W_iv[0][i]**2 + W_iv[1][i]**2
        assert b_iv[i].b < 0 and (-b_iv[i]).b < ai.a
        for off in [1, -1]:
            j = (i + off) % 5
            assert (W_iv[0][i]*W_iv[0][j] + W_iv[1][i]*W_iv[1][j] + b_iv[i]).a > 0
        for off in [2, -2]:
            j = (i + off) % 5
            assert (W_iv[0][i]*W_iv[0][j] + W_iv[1][i]*W_iv[1][j]).b < 0

    H = [[mp.iv.mpf(0) for _ in range(15)] for _ in range(15)]
    def add_outer(u_v, v_v, coeff):
        for p in range(15):
            if u_v[p] == 0: continue
            for q in range(15):
                if v_v[q] == 0: continue
                H[p][q] += coeff * u_v[p] * v_v[q]
    for i in range(5):
        ai = W_iv[0][i]**2 + W_iv[1][i]**2; bi = b_iv[i]
        Da  = (2*(ai - 1))/3 + bi + (bi**3 * (-ai - 2)) / (3 * ai**3)
        Daa = mp.iv.mpf(2)/3 + (2 * bi**3 * (ai + 3)) / (3 * ai**4)
        Dab = 1 - (bi**2 * (ai + 2)) / (ai**3)
        Dbb = 2 + (2 * bi * (ai + 1)) / (ai**2)
        ga = [mp.iv.mpf(0)]*15; ga[i] = 2*W_iv[0][i]; ga[5+i] = 2*W_iv[1][i]
        gb = [mp.iv.mpf(0)]*15; gb[10+i] = mp.iv.mpf(1)
        add_outer(ga, ga, Daa); add_outer(ga, gb, Dab); add_outer(gb, ga, Dab); add_outer(gb, gb, Dbb)
        H[i][i] += 2*Da; H[5+i][5+i] += 2*Da
        for off in [1, -1]:
            j = (i + off) % 5
            gij = W_iv[0][i]*W_iv[0][j] + W_iv[1][i]*W_iv[1][j]
            Cg  = (gij + bi)**2 * (2*gij - bi) / (3 * gij**2)
            Cgg = 2 * (gij**3 + bi**3) / (3 * gij**3)
            Cgb = (gij**2 - bi**2) / (gij**2)
            Cbb = 2 * (gij + bi) / gij
            gg = [mp.iv.mpf(0)]*15
            gg[i] = W_iv[0][j]; gg[5+i] = W_iv[1][j]; gg[j] = W_iv[0][i]; gg[5+j] = W_iv[1][i]
            add_outer(gg, gg, Cgg); add_outer(gg, gb, Cgb); add_outer(gb, gg, Cgb); add_outer(gb, gb, Cbb)
            H[i][j] += Cg; H[j][i] += Cg; H[5+i][5+j] += Cg; H[5+j][5+i] += Cg

    certify_pd(H, '0.10', Q_iv)
    print("[P1.4] PASS: slice Hessian > 0.10 on radius 0.0007")

    # P1.5: evaluate each pair by the same divided differences used below.
    a_iv, b_iv0 = a_star, b_star
    g1_iv = a_iv * mp.iv.cos(2*mp.iv.pi/5)
    g2_iv = a_iv * mp.iv.cos(4*mp.iv.pi/5)
    def row(a,c,b,active):
        def T(x,k): return I([max(x.a,I(0)), max(x.b,I(0))])**k
        P = (T(b+a+c,4)-T(b+a,4)-T(b+c,4)+T(b,4))/(12*a*c)
        if not active: return P
        return I(1)/3 + P - ((T(b+a+c,3)-T(b+a,3))/(3*c)-P)/a
    def pair(h):
        coeff = [a_iv, g1_iv, g2_iv, g2_iv, g1_iv]
        return sum(row(coeff[(i-j)%5],coeff[(k-j)%5],b_iv0,j in (i,k))
                   for j in range(5) for i,k in [(0,h) if j != h else (h,0)])
    ten_L2 = 5*(pair(1) + pair(2))
    q = I(1)/(10**10-1)
    C = ten_L2 + 5*8**2*(10*q+5*q**2+q**3)
    assert C.b < 5 and q*5 < I('6e-10')
    assert I('2.4511904352') < ten_L2 < I('2.4511904366')
    assert 800*q*5 < I('4.01e-7') < I('.0007')**2 and q*42000 < I('.1')
    print(f"[P1.5] PASS: 10 L2 in {ten_L2}; remainder < 5; 800 q * 5 < (0.0007)^2")


# ==============================================================================
# PART (2): (m, n) = (2, 1), STRICT INTERIOR S_* in (0.29359630, 0.29359631)
#           AND STRICT SUPERPOSITION AT lambda = 1/1000
# ==============================================================================

class IV:
    __array_priority__ = 1000
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=float)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=float)
    def __add__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(np.nextafter(self.lo + o.lo, -np.inf), np.nextafter(self.hi + o.hi, np.inf))
    def __radd__(self, o): return self.__add__(o)
    def __sub__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(np.nextafter(self.lo - o.hi, -np.inf), np.nextafter(self.hi - o.lo, np.inf))
    def __rsub__(self, o): return IV(o).__sub__(self)
    def __neg__(self): return IV(-self.hi, -self.lo)
    def __mul__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        p1, p2, p3, p4 = self.lo*o.lo, self.lo*o.hi, self.hi*o.lo, self.hi*o.hi
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return IV(np.nextafter(lo, -np.inf), np.nextafter(hi, np.inf))
    def __rmul__(self, o): return self.__mul__(o)
    def __truediv__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        assert np.all((o.lo > 0) | (o.hi < 0))
        return self * IV(np.nextafter(1.0/o.hi, -np.inf), np.nextafter(1.0/o.lo, np.inf))
    def __rtruediv__(self, o): return IV(o).__truediv__(self)
    def __pow__(self, n):
        if n == 2:
            lo = np.where((self.lo <= 0) & (self.hi >= 0), 0.0, np.minimum(self.lo*self.lo, self.hi*self.hi))
            hi = np.maximum(self.lo*self.lo, self.hi*self.hi)
            return IV(np.nextafter(lo, -np.inf), np.nextafter(hi, np.inf))
        res = IV(np.ones_like(self.lo))
        for _ in range(n): res = res * self
        return res

def row_c2(a, c, b, S):
    # Active-chamber row, extended through b+c=0. The first and second
    # derivatives of min(x,0)^k for k=3,4 agree at the seam.
    bc = b + c
    if isinstance(bc, IV):
        m = IV(np.minimum(bc.lo, 0.0), np.minimum(bc.hi, 0.0))
        third = IV(1)/3
    else:
        assert bc.b < 0
        m = bc
        third = I(1)/3
    m2 = m**2; m3 = m2*m; m4 = m2**2
    omS = 1.0 - S; S2 = S**2; S1 = S*omS; S0 = omS**2; oma = 1.0 - a
    dS1 = 1.0 - 2.0*S; dS0 = -2.0*omS; dS2 = 2.0*S
    a2 = a**2; a3 = a2*a; a4 = a2**2; c2 = c**2; c3 = c2*c
    da_1 = (-2*third)*oma + b
    da_0 = (-2*third)*oma + 0.5*c + b - (a + 2.0)*m4/(12.0*a3*c)
    da   = S1*da_1 + S0*da_0
    dc_1 = (2*third)*c + b - (3.0*c*m2 - m3)/(3.0*c2)
    dc_0 = (2*third)*c - 0.5*oma + b + (a + 1.0)*(4.0*c*m3 - m4)/(12.0*a2*c2)
    dc   = S1*dc_1 + S0*dc_0
    db_2 = 2.0*b
    db_1 = -oma + 4.0*b + c - m2/c
    db_0 = 2.0*b - oma + c + (a + 1.0)*m3/(3.0*a2*c)
    db   = S2*db_2 + S1*db_1 + S0*db_0
    daa = S1*(2*third) + S0*(2*third + (a + 3.0)*m4/(6.0*a4*c))
    dac = S0*(0.5 - (a + 2.0)*(4.0*c*m3 - m4)/(12.0*a3*c2))
    dab = S1 + S0*(1.0 - (a + 2.0)*m3/(3.0*a3*c))
    dcc = (S1*(2*third - 2.0*(3.0*c2*m - 3.0*c*m2 + m3)/(3.0*c3))
           + S0*(2*third + (a + 1.0)*(6.0*c2*m2 - 4.0*c*m3 + m4)/(6.0*a2*c3)))
    dcb = S1*(1.0 - 2.0*m/c + m2/c2) + S0*(1.0 + (a + 1.0)*(3.0*c*m2 - m3)/(3.0*a2*c2))
    dbb = S2*2.0 + S1*(4.0 - 2.0*m/c) + S0*(2.0 + (a + 1.0)*m2/(a2*c))
    I0 = b**2
    I1 = oma**2*third - oma*b + 2.0*(b**2) + c2*third + c*b - m3/(3.0*c)
    I2 = oma**2*third + c2*third + b**2 - 0.5*oma*c - oma*b + c*b + (a+1.0)*m4/(12.0*a2*c)
    return (S2*I0 + S1*I1 + S0*I2, da, dc, db, daa, dac, dab, dcc, dcb, dbb,
            dS2*I0 + dS1*I1 + dS0*I2, dS1*da_1 + dS0*da_0, dS1*dc_1 + dS0*dc_0, dS2*db_2 + dS1*db_1 + dS0*db_0)

def jet(u, w, b1, b2, S, lam):
    a1 = u**2; a2 = w**2; c = u*w
    v1, da1, dc1, db1, daa1, dac1, dab1, dcc1, dcb1, dbb1, dSv1, dSa1, dSc1, dSb1 = row_c2(a1, c, b1, S)
    v2, da2, dc2, db2, daa2, dac2, dab2, dcc2, dcb2, dbb2, dSv2, dSa2, dSc2, dSb2 = row_c2(a2, c, b2, S)
    dc = dc1 + dc2; dcc = dcc1 + dcc2
    H00 = 2.0*da1 + 4.0*(u**2)*daa1 + 4.0*u*w*dac1 + (w**2)*dcc + 4.0*lam*(w**2)
    H11 = 2.0*da2 + 4.0*(w**2)*daa2 + 4.0*u*w*dac2 + (u**2)*dcc + 4.0*lam*(u**2)
    H01 = dc + 2.0*(u**2)*dac1 + 2.0*(w**2)*dac2 + u*w*dcc + 8.0*lam*u*w
    H02 = 2.0*u*dab1 + w*dcb1; H03 = w*dcb2; H12 = u*dcb1; H13 = 2.0*w*dab2 + u*dcb2
    H23 = 0*u
    H = [[H00, H01, H02, H03], [H01, H11, H12, H13], [H02, H12, dbb1, H23], [H03, H13, H23, dbb2]]
    F = v1 + v2 + lam*2*c**2
    grad = [2*u*da1 + w*dc + 4*lam*u*w**2, 2*w*da2 + u*dc + 4*lam*u**2*w, db1, db2]
    return F, grad, H, dSv1 + dSv2, [2.0*u*dSa1 + w*(dSc1+dSc2), 2.0*w*dSa2 + u*(dSc1+dSc2), dSb1, dSb2]

def certify_part2():
    Slo, Shi = I('.29359630'), I('.29359631')
    S = I([Slo.a,Shi.b]); lam = I('.001')

    def solve(seed, s, penalty, radius, floor=None, balanced=False):
        # Newton supplies a proposal. Only the interval tests below matter.
        x = mp.matrix(seed)
        for _ in range(10):
            _,g,H,_,_ = jet(*map(I,x),s.mid,penalty.mid)
            B = mp.matrix([[mp.mpf(h.mid) for h in row] for row in H])
            x -= mp.lu_solve(B,mp.matrix([mp.mpf(v.mid) for v in g]))
        if balanced: x[1],x[3] = -x[0],x[2]
        center = list(map(I,x))
        box = [v+I([-I(radius).b,I(radius).b]) for v in center]
        u,w,b1,b2 = box
        assert u.a > 0 and w.b < 0
        for y,b in ((u,b1),(w,b2)):
            assert b.a > 0 and (b+u*w).b < 0 and (y**2+b+u*w).a > 0
        if not balanced: assert u.b < -w.b
        value,g,_,_,_ = jet(*center,s,penalty)
        lower,_,H,_,_ = jet(*box,s,penalty)
        if floor: certify_pd(H,floor)
        Y = B**-1
        for i in range(4):
            val = center[i] - sum(I(Y[i,j])*g[j] for j in range(4))
            for l in range(4):
                M = I(int(i == l)) - sum(I(Y[i,j])*H[j][l] for j in range(4))
                val += M*(box[l]-center[l])
            assert box[i].a < val.a and val.b < box[i].b, (i,val,box[i])
        return box, I([lower.a,value.b])

    seed1 = [.516,-.916,.425,.198]
    seed2 = [.755,-.755,.334,.334]
    B1,L1 = solve(seed1,S,I(0),'4e-5','.001')
    B2,L2 = solve(seed2,S,I(0),'2e-5','.001',True)
    B3,L3 = solve([.476,-.933,.430,.177],S,lam,'4e-5','.001')
    R1,R2 = [2*(b[0]*b[1])**2 for b in (B1,B2)]
    assert I('.4466') < R1 < I('.447') and I('.649') < R2 < I('.651')
    assert (2*(B3[0]*B3[1])**2).b < R1.a
    assert L3.b < I('.108666') and ((1-S)*(1+3*S)/12).a > I('.1107163')
    assert max(L1.b,L2.b) < I('.108666')
    for k,b in enumerate((B1,B2,B3)):
        print(f"[P2.1] B{k+1}: center {[float(v.mid) for v in b]}, Hessian > .001; inclusion passed")
    print(f"[P2.1] R1 in {R1}; R2 in {R2}; regularized upper bound {L3.b}")
    for s,sign in [(Slo,1),(Shi,-1)]:
        values = []
        for seed,outer in [(seed1,B1),(seed2,B2)]:
            b,v = solve(seed,s,I(0),'1e-12',balanced=outer is B2)
            assert all(x.a < y.a and y.b < x.b for x,y in zip(outer,b))
            values.append(v)
        gap = values[1]-values[0]
        assert (sign*gap).a > I('1.32e-10' if sign == 1 else '4.51e-11')
        print(f"[P2.2] S={s}, L_eq - L_un in {gap}")
    slope = jet(*B2,S,I(0))[3]-jet(*B1,S,I(0))[3]
    assert slope.b < I('-.018')
    print(f"[P2.2] Crossing derivative in {slope}")
    exclude(S,lam,B1,B2,B3,max(L1.b,L2.b),L3.b)


def outside(x):
    lo = np.nextafter(float(x.a),-np.inf)
    hi = np.nextafter(float(x.b),np.inf)
    assert I(float(lo)) < x.a and x.b < I(float(hi))
    return IV(lo,hi)


def select(cond,x,y):
    return IV(np.where(cond,x.lo,y.lo),np.where(cond,x.hi,y.hi))


def dc_terms(a,c,b,weights,gradient):
    """At point arguments evaluate P and its tangent, or Q = P_a.
    P is the mean squared rectifier. Exact zero slopes use the continuous
    limits; 1 in a masked denominator keeps unused branches finite.
    """
    za,zc = a == 0,c == 0
    ia,ic = 1/IV(np.where(za,1,a)),1/IV(np.where(zc,1,c))
    def pos(x): return IV(np.maximum(x.lo,0),np.maximum(x.hi,0))
    z = IV(np.maximum(b,0))
    u,v,t = pos(IV(b)+a),pos(IV(b)+c),pos(IV(b)+a+c)
    zz,uu,vv,tt = z**2,u**2,v**2,t**2
    A = select(za,zz,(uu*u-zz*z)*ia/3)
    C = select(zc,zz,(vv*v-zz*z)*ic/3)
    B = select(za,C,select(zc,A,(tt**2-uu**2-vv**2+zz**2)*ia*ic/12))
    edge = select(zc,uu,(tt*t-uu*u)*ic/3)
    Ca = select(zc,z,(vv-zz)*ic*.5)
    s0,s1,s2 = weights
    Pa = s1*select(za,z,(uu-A)*ia) + s2*select(za,Ca,(edge-B)*ia)
    if not gradient: return Pa
    P = s0*zz+s1*(A+C)+s2*B
    Aa = select(za,z,(uu-zz)*ia*.5)
    other = select(za,vv,(tt*t-vv*v)*ia/3)
    Pc = s1*select(zc,z,(vv-C)*ic) + s2*select(zc,Aa,(other-B)*ic)
    Pb = 2*s0*z+2*s1*(Aa+Ca)+s2*select(za,2*Ca,(edge-C)*ia)
    return P,Pa,Pc,Pb


def exclude(s,penalty,B1,B2,B3,L0,Lp):
    S,lam = outside(s),outside(penalty)
    t0,tp = outside(L0).hi,outside(Lp).hi
    weights = S**2,S*(1-S),(1-S)**2
    var = (1-S)*(1+3*S)/12
    U = 37/16
    assert ((1-S)*(U**2-1)**2/(3*(U**2+1)**2)).lo > max(t0,tp)
    assert (S**2*1.25**2).lo > max(t0,tp)
    V = [27/64,13/16,-63/64,-45/64]
    assert V[1]**2 < 1 and V[2]**2 < 1

    def psi(a):
        x = np.maximum(1,a.lo)
        return (var*(1-IV(np.minimum(1,a.hi)))**2 + (1-S)*((IV(x)-1)/(IV(x)+1))**2/3).lo

    def row(a,c,b):
        m = [(v.lo+v.hi)/2 for v in (a,c,b)]
        P,Pa,Pc,Pb = dc_terms(*m,weights,True)
        const = (1-S)/3 + P
        lb = np.inf
        for x in (a.lo,a.hi):
            px = const + Pa*(IV(x)-m[0])
            for y in (c.lo,c.hi):
                py = px + Pc*(IV(y)-m[1])
                for z in (b.lo,b.hi):
                    Q = dc_terms(x,y,z,weights,False)
                    lb = np.minimum(lb,(py + Pb*(IV(z)-m[2]) - Q).lo)
        assert np.isfinite(lb).all()
        return lb

    def optimize_bias(a,c):
        lo = -(IV(a.hi)+np.maximum(0,c.hi)).hi
        hi = np.full_like(lo,1.25)
        best,cut = psi(a),np.inf
        aa = IV(a.lo[:,None],a.hi[:,None]); cc = IV(c.lo[:,None],c.hi[:,None])
        for margin in (.015,.002,0):
            g = np.linspace(lo,hi,17,axis=1)
            assert (g[:,0]==lo).all() and (g[:,-1]==hi).all() and (np.diff(g)>=0).all()
            bounds = row(aa,cc,IV(g[:,:-1],g[:,1:]))
            lowest = bounds.min(axis=1)
            best = np.maximum(best,np.minimum(cut,lowest))
            if not margin: break
            cut = np.minimum(cut,lowest+margin)
            cand = bounds <= cut[:,None]
            # If all cells exceed cut, best already accounts for the whole range.
            cand[~np.any(cand,axis=1)] = True
            idx = np.arange(len(g))
            lo = g[idx,cand.argmax(axis=1)]
            hi = g[idx,16-cand[:,::-1].argmax(axis=1)]
        return best

    def coords(arr):
        u,w = IV(*arr[:,:2].T),IV(*arr[:,2:4].T)
        # A zero endpoint of these products is exact: all nonzero inputs
        # are ordinary binary64 numbers whose products are normal here.
        assert np.all((arr[:,:4] == 0) | (np.abs(arr[:,:4]) > 2.**-200))
        def shrink_zero(x):
            return IV(np.where(abs(x.lo)<2.**-500,0,x.lo),np.where(abs(x.hi)<2.**-500,0,x.hi))
        return shrink_zero(u**2),shrink_zero(w**2),shrink_zero(u*w)

    def split(arr):
        if not len(arr): return arr
        dim = 2*np.argmax(arr[:,1::2]-arr[:,::2],axis=1)
        i = np.arange(len(arr)); l,h = arr[i,dim],arr[i,dim+1]
        m = (l+h)/2
        assert ((l<m)&(m<h)).all()
        left,right = arr.copy(),arr.copy()
        left[i,dim+1] = right[i,dim] = m
        out = np.vstack((left,right))
        return out[np.maximum(abs(out[:,2]),abs(out[:,3])) >= out[:,0]]

    def surv(lower,c):
        return (lower.lo<=t0) | ((lower+lam*2*c**2).lo<=tp)

    us,ws = np.linspace(0,U,17),np.linspace(-U,U,33)
    arr = np.array([[x,y,v,w] for x,y in zip(us,us[1:]) for v,w in zip(ws,ws[1:])
                    if max(abs(v),abs(w))>=x])
    pruned = 0
    while len(arr):
        l,r,v,w = arr.T
        arr = arr[~((l>=V[0])&(r<=V[1])&(v>=V[2])&(w<=V[3]))]
        a,d,c = coords(arr)
        mask = surv(IV(psi(a))+psi(d),c)
        pruned += (~mask).sum(); arr = arr[mask]
        if not len(arr): break
        a,d,c = coords(arr)
        mask = surv(IV(optimize_bias(a,c))+optimize_bias(d,c),c)
        pruned += (~mask).sum(); arr = split(arr[mask])
    print(f"[P2.3] PASS: {pruned} boxes excluded jointly for both penalties")

    def stage2(reg,target,boxes):
        def inner(x):
            l,h = np.nextafter(float(x.a),np.inf),np.nextafter(float(x.b),-np.inf)
            assert x.a < I(float(l)) < I(float(h)) < x.b
            return l,h
        inside = [np.array([inner(x) for x in box]) for box in boxes]
        cuts = [-1,-.1,.02,.25,.45,.70,1.25]
        edges = list(zip(cuts,cuts[1:]))
        arr = np.array([V+list(b)+list(d) for b in edges for d in edges])
        sm = IV((S.lo+S.hi)/2); ds = S-sm
        nr = nc = nd = 0
        while len(arr):
            ok = np.zeros(len(arr),dtype=bool)
            for box in inside:
                ok |= ((arr[:,::2]>=box[:,0]) & (arr[:,1::2]<=box[:,1])).all(axis=1)
            nr += ok.sum(); arr = arr[~ok]
            if not len(arr): break
            a,d,c = coords(arr)
            mask = (arr[:,4]>0)&(arr[:,6]>0)&((a+c+arr[:,4]).lo>0)&((d+c+arr[:,6]).lo>0)
            kill = np.zeros(len(arr),dtype=bool)
            if mask.any():
                z = [IV(*arr[mask,i:i+2].T) for i in range(0,8,2)]
                m = [IV((v.lo+v.hi)/2) for v in z]
                dz = [v-x for v,x in zip(z,m)]
                F,g,_,_,_ = jet(*m,sm,reg)
                _,_,H,Fs,gs = jet(*z,S,reg)
                value = F+Fs*ds
                bad = np.zeros(mask.sum(),dtype=bool)
                for i in range(4):
                    curv = sum(H[i][j]*dz[j] for j in range(4))
                    grad = g[i]+curv+gs[i]*ds
                    bad |= (grad.lo>0)|(grad.hi<0)
                    value += (g[i]+.5*curv)*dz[i]
                kill[mask] = bad | (value.lo>target)
                nc += kill.sum(); arr = arr[~kill]
            if not len(arr): break
            a,d,c = coords(arr)
            bound = IV(row(a,c,IV(*arr[:,4:6].T)))+row(d,c,IV(*arr[:,6:8].T))+reg*2*c**2
            nd += (bound.lo>target).sum()
            arr = split(arr[bound.lo<=target])
        assert nr > 0
        print(f"[P2.4] PASS: lambda={reg.lo:g}, inside={nr}, derivative/Taylor={nc}, tangent={nd}")
    stage2(lam,tp,[B3])
    stage2(IV(0),t0,[B1,B2])


if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Run Python with assertions enabled')
    np.seterr(over='raise', invalid='raise', divide='raise')
    assert 0 < np.finfo(float).tiny * .5 < np.finfo(float).tiny
    start = time.time()
    certify_part1()
    certify_part2()
    print(f"All interval checks passed in {time.time()-start:.2f}s")
