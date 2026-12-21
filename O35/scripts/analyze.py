"""Slopes -d log R / dn of the simulated Bayes risk, against the exponents of the note.
Run from the repository root:  python3 O35/scripts/analyze.py [DATADIR]   (default O35/data)
Needs only the standard library."""
import glob, math, sys
D = sys.argv[1] if len(sys.argv) > 1 else "O35/data"
z = 0.1
def E0(r): a = 1/(1+r); return r*math.log(2) - (1+r)*math.log(z**a + (1-z)**a)

def load(files):  # pool runs: average the means, combine standard errors
    acc = {}
    for f in files:
        for l in open(f):
            n, m, se = l.split(); a = acc.setdefault(int(n), [0, 0, 0])
            a[0] += float(m); a[1] += float(se)**2; a[2] += 1
    return {n: (a[0]/a[2], math.sqrt(a[1])/a[2]) for n, a in acc.items()}

def slope(R, lo, hi): return math.log(R[lo][0]/R[hi][0])/(hi-lo)

print(f"z = {z}   data: {D}")
print("Adaptive pins, pooled slope over the whole window (note: 0.139 at d=2, 0.100 at d=3):")
for d, nmax, w in [(2, 400, 100), (3, 450, 112)]:
    fs = sorted(glob.glob(f"{D}/seed_d{d}_adapt_*.txt")) + glob.glob(f"{D}/long_d{d}_adapt_*.txt")
    R = load(fs)
    print(f"  d={d}: slope[{w},{4*w}] = {slope(R, w, 4*w):.4f}   (E0(1/{d}) = {E0(1/d):.4f})   "
          f"relative SE at n={4*w}: {R[4*w][1]/R[4*w][0]:.3f}   runs pooled: {len(fs)}")
print("Fixed (round-robin) schedule (note: 0.112 at d=2, 0.074 at d=3):")
for d, nmax, w in [(2, 400, 100), (3, 450, 112)]:
    R = load(glob.glob(f"{D}/long_d{d}_rr_*.txt"))
    print(f"  d={d}: simulated slope[{w},{4*w}] = {slope(R, w, 4*w):.4f}   exact E0(1)/{d} = {E0(1)/d:.4f}")
