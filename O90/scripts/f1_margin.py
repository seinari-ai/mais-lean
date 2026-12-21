"""Variation-norm (F1, mean-field) max-margin predictor at eps>0, probe sign.

Discretize hidden directions u on a fine grid of the unit sphere S^2, write
f(x) = sum_k c_k relu(u_k . x), and solve the LP
    min sum_k |c_k|  s.t.  y_i f(x_i) >= 1 on the eps>0 support S+.
Use multistart local search to add promising directions. The largest dual
value seen is a diagnostic, not a certified upper bound over the sphere.
"""
import argparse
import json
import numpy as np
from scipy.optimize import linprog
import svm


def sphere(n):
    # Fibonacci sphere plus all "rational" directions with small integer coords
    i = np.arange(n) + 0.5
    phi = np.arccos(1 - 2 * i / n)
    th = np.pi * (1 + 5 ** 0.5) * i
    U = np.stack([np.cos(th) * np.sin(phi), np.sin(th) * np.sin(phi), np.cos(phi)], 1)
    R = []
    K = 6
    for a in range(-K, K + 1):
        for b in range(-K, K + 1):
            for c in range(-K, K + 1):
                if (a, b, c) != (0, 0, 0) and np.gcd.reduce([abs(a), abs(b), abs(c)]) == 1:
                    R.append((a, b, c))
    R = np.array(R, float)
    R /= np.linalg.norm(R, axis=1)[:, None]
    return np.vstack([U, R])


def colgen(L, iters=60, seed=0, verbose=False):
    """Column generation with continuous search over hidden directions.
    dual_max records the search in the last iteration, before any final
    restricted LP re-solve. iters is the zero-based iteration index."""
    from scipy.optimize import minimize
    rng = np.random.default_rng(seed)
    X, y = svm.data(L)
    U = sphere(2000)
    z = svm.probe(L)[0]
    for it in range(iters):
        F = np.maximum(X @ U.T, 0)
        K = U.shape[0]
        A = -(y[:, None] * np.hstack([F, -F]))
        res = linprog(np.ones(2 * K), A_ub=A, b_ub=-np.ones(len(y)), bounds=(0, None), method="highs")
        if not res.success:
            raise RuntimeError(res.message)
        lam = -res.ineqlin.marginals  # dual >= 0
        g = lam * y

        def neg(u, s):
            u = u / np.linalg.norm(u)
            return -s * (g @ np.maximum(X @ u, 0))
        best = 0; newu = []
        starts = np.vstack([U[np.argsort(-np.abs(g @ F))[:10]], rng.normal(size=(15, 3))])
        for u0 in starts:
            for s in (1, -1):
                r = minimize(neg, u0, args=(s,), method="Nelder-Mead", options=dict(xatol=1e-12, fatol=1e-14, maxiter=4000))
                v = -r.fun
                if v > 1 + 1e-10:
                    newu.append(r.x / np.linalg.norm(r.x))
                best = max(best, v)
        if verbose:
            print(it, res.fun, best, len(newu))
        if best <= 1 + 1e-9 or not newu:
            break
        U = np.vstack([U, np.array(newu)])
    K = U.shape[0]
    if len(res.x) != 2 * K:  # did not converge within iters: re-solve on all columns
        F = np.maximum(X @ U.T, 0)
        A = -(y[:, None] * np.hstack([F, -F]))
        res = linprog(np.ones(2 * K), A_ub=A, b_ub=-np.ones(len(y)), bounds=(0, None), method="highs")
    if not res.success:
        raise RuntimeError(res.message)
    c = res.x[:K] - res.x[K:]
    fz = np.maximum(U @ z, 0)
    sup = np.where(np.abs(c) > 1e-8)[0]
    return dict(L=L, opt=res.fun, probe=float(fz @ c), dual_max=best, iters=it,
                atoms=[(list(np.round(U[k], 6)), float(c[k])) for k in sup])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("end", type=int, nargs="?", default=8)
    parser.add_argument("--iters", type=int, default=200)
    parser.add_argument("--output")
    args = parser.parse_args()
    if args.end < 4 or args.iters < 1:
        parser.error("expected end >= 4 and iters >= 1")
    rows = []
    for L in range(4, args.end + 1):
        rows.append(colgen(L, iters=args.iters))
        print(json.dumps(rows[-1]), flush=True)
    if args.output:
        with open(args.output, "w") as stream:
            json.dump(rows, stream, indent=1)
