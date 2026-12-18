"""Numerical check of the certified-permanent-miss rule of atlas.py (see PROOF_NOTE.md, section
'Certified permanent misses').  For every configuration of the committed width-1..8 atlases this
re-runs atlas.py's simulation (same seeds), checks that the certified-miss fractions reproduce the
committed ones, continues every certified run for EXTRA further steps and records whether it ever
reaches J >= 1 - delta for a tolerance at which it was certified.  For a sample of the runs certified
with exactly one live unit it also traces LONG further steps and checks that no unit that was not live
at the end of the atlas run is ever live again.
Usage (from the repository root): python O88/scripts/cert_check.py EXTRA LONG NLONG"""
import numpy as np, json, sys, time
from cwrap import simulate, trace
from coin import Coin
L = 4; sigma = 1.0; eta = 1.0; deltas = [0.005, 0.02, 0.05, 0.1]
EXTRA = int(sys.argv[1]); LONG = int(sys.argv[2]); NLONG = int(sys.argv[3])
P = np.arange(L + 1)
def live_units(W, e):
    pre = W[:, :, 1, None, None] + W[:, :, 2, None, None] * P[:, None] + W[:, :, 3, None, None] * P[None, :]
    wmask = np.array([[(p != c) and (c >= 1) and (c == L or e > 0) for c in P] for p in P])
    return ((pre > 0) & wmask).any((2, 3))
def floors(e):
    C = Coin(L, e); big = 80.
    Dp = 1 - C.ret_grad(np.where(C.cc > C.pp, big, 0.)[None], False)[0][0]
    return Dp, C.fair_failure()
configs = [(T, N, m, e, f"O88/data/atlas_s1.0_eta1.0_T{T}{tag}.json")
           for (T, N, ms, es, tag) in [(20000, 1000, [m], [0, .01, .02, .05, .1, .15, .2, .3, .5, 1.0], f"_N1000_m{m}") for m in (1, 2, 4, 8)]
           + [(10000, 300, [1, 2, 4, 8], [0, .02, .05, .1, .3, 1.0], "_N300")]
           for m in ms for e in es]
out = []; lrng = np.random.default_rng(0); t0 = time.time()
for (T, N, m, e, fn) in configs:
    committed = {(r['m'], r['e'], r['delta']): r['cert_miss'] for r in json.load(open(fn))}
    rng = np.random.default_rng(1000 * m + int(e * 1000))
    o = simulate(L, e, m, eta, sigma * rng.standard_normal((N, m, 4)), T, deltas)
    Dp, Ff = floors(e); W = o['W']; lv = live_units(W, e); nl = lv.sum(1)
    r = np.array([2 if d <= Dp else (1 if d < Ff else 0) for d in deltas])
    cert = (o['tau'] < 0) & (nl[:, None] < r[None, :])           # [N, nd]
    rep = all(abs(cert[:, k].mean() - committed[(m, e, d)]) < 1e-12 for k, d in enumerate(deltas))
    idx = np.where(cert.any(1))[0]
    row = dict(T=T, N=N, m=m, e=e, Dplus=Dp, fair=Ff, reproduced=bool(rep), n_cert=cert.sum(0).tolist(),
               n_cert_dead=int((nl[idx] == 0).sum()), n_cert_one=int((nl[idx] == 1).sum()), extra=EXTRA)
    if len(idx):
        c = simulate(L, e, m, eta, W[idx], EXTRA, deltas)
        hit = (c['tau'] >= 0) & cert[idx]
        row['n_hit_continuation'] = int(hit.sum())
        row['min_F_continuation'] = float(np.minimum(c['minF'], o['minF'][idx]).min())
        row['margin'] = float(min((np.minimum(c['minF'], o['minF'][idx]) - d)[cert[idx, k]].min()
                                  for k, d in enumerate(deltas) if cert[idx, k].any()))
        one = idx[nl[idx] == 1]
        rows_long = []
        for i in lrng.permutation(one)[:NLONG]:
            tr = trace(L, e, m, eta, W[i], LONG, [0, LONG])
            revived = bool(((tr['lastlive'] >= 0) & ~lv[i]).any())
            rows_long.append(dict(run=int(i), F_end=float(tr['F'][-1]), revived=revived))
        row['long'] = dict(steps=LONG, n=len(rows_long), n_revived=sum(x['revived'] for x in rows_long),
                           min_F_end=min([x['F_end'] for x in rows_long], default=None))
    out.append(row)
    print(f"T={T} N={N} m={m} e={e}: reproduced={rep} cert={row['n_cert']} (dead {row['n_cert_dead']}, one {row['n_cert_one']})"
          f" hits={row.get('n_hit_continuation')} margin={row.get('margin')} long={row.get('long')} [{time.time()-t0:.0f}s]", flush=True)
json.dump(out, open("O88/data/cert_check.json", "w"), indent=1)
