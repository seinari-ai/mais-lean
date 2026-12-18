"""Wide-limit (m -> infinity) initial-competence probabilities of Theorem W.
Z ~ N(0, Sigma) on training states X = {(p,c): 1<=c<=L, 0<=p<=L, p!=c} and the probe z=((L+1)//2, 0),
Sigma(x,y) = E[relu(g.x) relu(g.y)], g ~ N(0,I3), x=(1,p,c)  (arc-cosine kernel of degree 1).
For each sample record a = # failing starts with coin L, b = # failing starts over all coins c>=1
for the deterministic policy 'right iff Z_x>0', and the probe sign.  Then
F_inf = ((1-e) a + e b / L) / (L+1), and
P_U(e,d) = P(F_inf < d), P_V(e,d) = P(F_inf < d, Z_z > 0).
"""
import numpy as np, sys, json, itertools
L = int(sys.argv[1]) if len(sys.argv) > 1 else 4
N = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10**6
H = 2 * L
X = [(p, c) for c in range(1, L + 1) for p in range(L + 1) if p != c]
z = ((L + 1) // 2, 0)
pts = np.array([(1, p, c) for (p, c) in X + [z]], float)
nrm = np.linalg.norm(pts, axis=1)
cos = np.clip(pts @ pts.T / np.outer(nrm, nrm), -1, 1); th = np.arccos(cos)
Sig = np.outer(nrm, nrm) / (2 * np.pi) * (np.sin(th) + (np.pi - th) * cos)
ev = np.linalg.eigvalsh(Sig)
Lc = np.linalg.cholesky(Sig)
idx = {x: i for i, x in enumerate(X)}

def fails(S):
    """S: [n, |X|] bool (True = move right). Returns per-sample (#fail coin L, #fail all)."""
    n = S.shape[0]; a = np.zeros(n, int); b = np.zeros(n, int)
    for c in range(1, L + 1):
        for p0 in range(L + 1):
            if p0 == c: continue
            pos = np.full(n, p0); done = np.zeros(n, bool)
            for _ in range(H):
                live = ~done
                # gather action at (pos, c)
                act = np.zeros(n, bool)
                for p in range(L + 1):
                    if p == c: continue
                    sel = live & (pos == p)
                    act[sel] = S[sel, idx[(p, c)]]
                pos = np.where(live, np.where(act, np.minimum(pos + 1, L), np.maximum(pos - 1, 0)), pos)
                done |= (pos == c)
            f = ~done
            b += f
            if c == L: a += f
    return a, b

rng = np.random.default_rng(12345)
counts = {}
chunk = 200000; done_n = 0
while done_n < N:
    n = min(chunk, N - done_n)
    Z = rng.standard_normal((n, len(pts))) @ Lc.T
    a, b = fails(Z[:, :-1] > 0)
    pr = Z[:, -1] > 0
    for key in zip(a, b, pr):
        counts[key] = counts.get(key, 0) + 1
    done_n += n
out = dict(L=L, N=N, min_eig=float(ev.min()), counts=[[int(k[0]), int(k[1]), bool(k[2]), v] for k, v in counts.items()])
json.dump(out, open(f"O88/data/gp_limit_L{L}.json", "w"))
print("min eigenvalue of Sigma:", ev.min(), " N =", N)
def P(e, d):
    U = V = 0
    for (a, b, pr), v in counts.items():
        F = ((1 - e) * a + e * b / L) / (L + 1)
        if F < d: U += v; V += v * pr
    return U / N, V / N
for d in [0.001, 0.01, 0.05, 0.1, 0.2, 0.3]:
    row = []
    for e in [0, 0.01, 0.02, 0.05, 0.1, 0.2, 0.3, 0.5, 1.0]:
        row.append("%.4f/%.4f" % P(e, d))
    print("delta=%.3f" % d, " ".join(row))
