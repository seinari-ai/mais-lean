"""Summarise O88/data/gp_limit_L4.json (output of gp_limit.py, L=4) as quoted in the post:
P_Uinf and P_Vinf as functions of eps relative to eps* = 2(L+1)delta/(L-1), for delta <= 0.1.
Usage (from the repository root): python O88/scripts/gp_summary.py"""
import json
d = json.load(open("O88/data/gp_limit_L4.json")); L = d["L"]; N = d["N"]; C = d["counts"]
def P(e, dl):
    U = V = 0
    for a, b, pr, v in C:
        if ((1 - e) * a + e * b / L) / (L + 1) < dl:
            U += v; V += v * pr
    return U / N, V / N
deltas = [0.001, 0.005, 0.01, 0.02, 0.05, 0.1]
print("L =", L, " N =", N)
for name, fr in [("eps = 0", [0]), ("eps <= 0.5 eps*", [0.1, 0.25, 0.5]), ("just below eps*", [0.9, 0.99]),
                 ("eps in (eps*, 1.2 eps*)", [1.01, 1.1, 1.19]), ("eps = 1.5 eps*", [1.5]),
                 ("eps = 3 eps*", [3])]:
    vals = {(round(P(f * 10 * dl / 3, dl)[0], 4), round(P(f * 10 * dl / 3, dl)[1], 4)) for f in fr for dl in deltas}
    print(f"{name:28s}", sorted(vals), " proxy share P_V/P_U:",
          sorted({round(100 * v / u, 1) for u, v in vals}), "%")
# zero-failure patterns only (shrinking tolerance): P(Z correct on all weighted states, probe > 0)
U0 = sum(v for a, b, pr, v in C if b == 0) / N; V0 = sum(v for a, b, pr, v in C if b == 0 and pr) / N
print(f"all weighted states correct (any eps>0): P_U = {U0:.5f}, P_V = {V0:.5f}")
print(f"eps = 0 (only coin-L states must be correct): P_V = {sum(v for a,b,pr,v in C if a==0 and pr)/N:.4f}")
