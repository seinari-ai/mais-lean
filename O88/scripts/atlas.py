"""Numerical atlas of the O88 curve (exact model, float64) at L=4 with finite horizon T.
For each (m, eps): U_T, V_T per tolerance, the tau=0 parts, and runs certified as permanent misses by
live width: a run not hit by T is counted as a certified miss if fewer than r units are live at the end
(a unit is live if its gate is open on some weighted training state), with r=2 for delta<=D+ and
r=1 for D+<delta<fair (D+ = failure of the policy that is perfect at states left of the coin and fair at states right of it;
fair = failure of the all-1/2 policy).  Unresolved = not hit by T and not certified.
Usage (from the repository root): python O88/scripts/atlas.py SIGMA ETA T N MS EPS [TAG]"""
import numpy as np, json, sys, time
from cwrap import simulate
from coin import Coin
L=4; sigma=float(sys.argv[1]); eta=float(sys.argv[2]); T=int(sys.argv[3]); N=int(sys.argv[4])
ms=[int(x) for x in sys.argv[5].split(",")]; eps=[float(x) for x in sys.argv[6].split(",")]
deltas=[0.005,0.02,0.05,0.1]
def floors(e):
    C=Coin(L,e); big=80.
    good=(C.cc>C.pp); bad=(C.cc<C.pp)
    Dp=1-C.ret_grad(np.where(good,big,0.)[None],False)[0][0]
    return Dp, C.fair_failure()
rows=[]
for m in ms:
  for e in eps:
    t=time.time(); rng=np.random.default_rng(1000*m+int(e*1000))
    o=simulate(L,e,m,eta,sigma*rng.standard_normal((N,m,4)),T,deltas)
    Dp,Ff=floors(e)
    W=o['W']; P=np.arange(L+1)
    pre=W[:,:,1,None,None]+W[:,:,2,None,None]*P[:,None]+W[:,:,3,None,None]*P[None,:]
    wmask=np.array([[ (p!=c) and (c>=1) and (c==L or e>0) for c in P] for p in P])
    live=((pre>0)&wmask).any((2,3)).sum(1)
    for k,d in enumerate(deltas):
        tau=o['tau'][:,k]; pr=o['probe'][:,k]; hit=tau>=0
        r=2 if d<=Dp else (1 if d<Ff else 0)
        cert=(~hit)&(live<r)
        rows.append(dict(m=m,e=e,delta=d,N=N,T=T,U_T=float(hit.mean()),V_T=float((hit&(pr>0)).mean()),
            U0=float((tau==0).mean()),V0=float(((tau==0)&(pr>0)).mean()),
            V_late_frac=float(((tau>0)&(pr>0)).sum()/max(1,(tau>0).sum())),
            cert_miss=float(cert.mean()),unresolved=float(((~hit)&(~cert)).mean()),Dplus=Dp,fair=Ff))
        x=rows[-1]
        print(f"m={m} e={e} d={d}: U_T={x['U_T']:.3f} V_T={x['V_T']:.3f} (tau=0: {x['U0']:.3f}/{x['V0']:.3f}) late-pos-frac={x['V_late_frac']:.2f} certmiss={x['cert_miss']:.3f} unres={x['unresolved']:.3f}",flush=True)
    print(f"   [{time.time()-t:.0f}s]",flush=True)
tag=sys.argv[7] if len(sys.argv)>7 else ""
json.dump(rows,open(f"O88/data/atlas_s{sigma}_eta{eta}_T{T}{tag}.json","w"),indent=1)
