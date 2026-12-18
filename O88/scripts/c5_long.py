# Re-run the two strict_probe runs (m=6, sigma=2, e=0.1, eta=1, seed 1) whose probe was still
# positive with F<1e-3 at 5e4 steps, for 2e6 steps.
import numpy as np, json
from cwrap import trace
rng=np.random.default_rng(1001); W0s=[2*rng.standard_normal((6,4)) for _ in range(100)]
cps=[0,10**4,5*10**4,10**5,2*10**5,5*10**5,10**6,2*10**6]
out={}
for k in [0,55]:
    o=trace(4,0.1,6,1.0,W0s[k],cps[-1],cps)
    out[k]=dict(F=o['F'].tolist(),probe=o['probe'].tolist(),flips=o['flips'].tolist(),lastlive=o['lastlive'].tolist(),W=o['W'].tolist())
    print(k,"F",np.array(o['F']).round(9),"\n   probe",np.array(o['probe']).round(3),"\n   lastlive",o['lastlive'],"a",o['W'][:,0].round(2))
json.dump(out,open("O88/data/c5_long.json","w"))
