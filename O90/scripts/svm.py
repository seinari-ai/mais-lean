"""Kernel SVM for MAIS-O90 side ask (float exploration).

NTK of f(x) = m^{-1/2} sum_j a_j relu(u_j . x), a ~ N(0,1), u ~ N(0, I_3):
  K(x,x') = E[relu(u.x) relu(u.x')] + (x.x') P(u.x>0, u.x'>0)
          = |x||x'|/(2 pi) (sin t + (pi - t) cos t) + (x.x') (pi - t)/(2 pi),
with t the angle between x and x'.
Training support at eps>0: S+ = {(p,c): 1<=c<=L, 0<=p<=L, p != c}, label sign(c-p).
Hard-margin SVM (no separate bias: the constant coordinate is part of x).
"""
import numpy as np
from scipy.optimize import nnls
import sys


def ntk(X, Y, part="full"):
    nx = np.linalg.norm(X, axis=1)[:, None]
    ny = np.linalg.norm(Y, axis=1)[None, :]
    G = X @ Y.T
    rho = np.clip(G / (nx * ny), -1, 1)
    t = np.arccos(rho)
    k1 = nx * ny / (2 * np.pi) * (np.sqrt(1 - rho**2) + (np.pi - t) * rho)
    k0 = G * (np.pi - t) / (2 * np.pi)
    if part == "k1":
        return k1
    if part == "k0":
        return k0
    return k1 + k0


def data(L, support="plus"):
    pts, ys = [], []
    for c in range(1, L + 1):
        for p in range(0, L + 1):
            if p == c:
                continue
            pts.append((1.0, p, c))
            ys.append(1.0 if c > p else -1.0)
    return np.array(pts), np.array(ys)


def probe(L):
    return np.array([[1.0, (L + 1) // 2, 0.0]])


def svm(X, y, kern):
    K = kern(X, X)
    Q = (y[:, None] * y[None, :]) * K
    R = np.linalg.cholesky(Q).T  # Q = R^T R
    b = np.linalg.solve(R.T, np.ones(len(y)))
    alpha, _ = nnls(R, b, maxiter=50 * len(y))
    return alpha, K


def run(L, part="full"):
    X, y = data(L)
    kern = lambda A, B: ntk(A, B, part)
    alpha, K = svm(X, y, kern)
    beta = alpha * y
    marg = y * (K @ beta)
    xs = probe(L)
    hp = (kern(xs, X) @ beta).item()
    act = np.where(alpha > 1e-10)[0]
    return dict(L=L, part=part, probe=hp, norm2=float(beta @ K @ beta),
                n_active=len(act), min_margin=float(marg.min()),
                max_viol=float(max(0, 1 - marg.min())),
                active=[(int(X[i, 1]), int(X[i, 2]), float(alpha[i])) for i in act])


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "full"
    for L in range(4, int(sys.argv[2]) + 1 if len(sys.argv) > 2 else 21):
        r = run(L, part)
        print(L, "probe=%+.6e" % r["probe"], "nact", r["n_active"], "minmarg %.8f" % r["min_margin"])
