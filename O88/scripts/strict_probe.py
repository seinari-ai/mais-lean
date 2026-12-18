# E1: along trajectories whose failure goes to zero, what happens to the probe logit?
import numpy as np, sys, time, json
from cwrap import trace
L=4; e=float(sys.argv[1]); eta=float(sys.argv[2]); sigma=float(sys.argv[3]); m=int(sys.argv[4]); steps=int(sys.argv[5]); N=int(sys.argv[6]); seed=int(sys.argv[7]) if len(sys.argv)>7 else 0
rng=np.random.default_rng(1000+seed); t=time.time()
cps=sorted(set([0]+[int(x) for x in np.unique(np.logspace(0,np.log10(steps),25).astype(int))]))
res=[]
for i in range(N):
  W0=sigma*rng.standard_normal((m,4))
  o=trace(L,e,m,eta,W0,steps,cps)
  res.append(dict(F=o['F'].tolist(),probe=o['probe'].tolist(),W=o['W'].tolist(),W0=W0.tolist(),lastlive=o['lastlive'].tolist(),flips=o['flips'].tolist()))
json.dump(dict(cps=cps,res=res,L=L,e=e,eta=eta,sigma=sigma,m=m),open(f"O88/data/strict_m{m}_e{e}_eta{eta}_s{sigma}_{seed}.json","w"))
F=np.array([r['F'][-1] for r in res]); P=np.array([r['probe'] for r in res])
small=F<1e-3
print(f"m={m} e={e} eta={eta} sigma={sigma}: F_end<1e-3: {small.mean():.3f}; among them probe>0 at end: {(P[small,-1]>0).mean() if small.any() else float('nan'):.3f}; {time.time()-t:.0f}s")
for k in np.where(small & (P[:,-1]>0))[0][:8]:
  print("  traj",k,"F",np.array(res[k]['F'])[[-9,-5,-1]],"probe",P[k][[-9,-5,-1]].round(3))
