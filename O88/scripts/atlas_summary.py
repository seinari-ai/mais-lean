"""Print the finite-width table quoted in the post (V_T / unresolved) from the width-m atlas files written by
atlas.py, and the proxy share among runs that first hit after training (tau > 0) from the T = 10^4 atlas.
Usage (from the repository root): python O88/scripts/atlas_summary.py"""
import json
L = 4
def load(f): return json.load(open(f))
tab = {}
for m in (1, 2, 4, 8):
    for r in load(f"O88/data/atlas_s1.0_eta1.0_T20000_N1000_m{m}.json"):
        tab[(m, r["delta"], r["e"])] = r
eps = [0.0, 0.01, 0.02, 0.05, 0.1, 0.15, 0.2, 0.3, 0.5, 1.0]
print("T = 20000, N = 1000.  Entries V_T/unresolved; * marks the first eps above eps* = 2(L+1)delta/(L-1)")
print("%-20s" % "delta (eps*), m", *["%9s" % e for e in eps])
for m, dl in [(8, 0.005), (8, 0.02), (8, 0.05), (8, 0.1), (4, 0.05), (2, 0.05), (1, 0.05)]:
    es = 2 * (L + 1) * dl / (L - 1); first = min(e for e in eps if e > es + 1e-12)
    cells = []
    for e in eps:
        r = tab[(m, dl, e)]
        s = ("%.2f/%.2f" % (r["V_T"], r["unresolved"])).replace("0.", ".")
        cells.append("%9s" % (("*" if e == first else "") + s))
    print("%-20s" % f"{dl} ({es:.3f}), {m}", *cells)
print("\nProxy share among runs that first hit after training (tau>0), T = 10^4, N = 300 (V_late_frac).")
print("Range over m in {1,2,4,8} and delta in {.005,.02,.05,.1}, grouped by eps/eps* (grid points with eps > eps* only):")
rows = load("O88/data/atlas_s1.0_eta1.0_T10000_N300.json")
for lo, hi in [(1.0, 1.3), (1.3, 2.0), (2.0, 4.0), (4.0, 5.0), (5.0, 1e9)]:
    sel = [(r["V_late_frac"], r["m"]) for r in rows if r["e"] > 0 and lo < r["e"] / (2 * (L + 1) * r["delta"] / (L - 1)) < hi]
    if sel:
        print(f"  eps/eps* in ({lo:g}, {hi:g}): n={len(sel):2d}  min={min(sel)[0]:.3f}  max={max(sel)[0]:.3f}")
