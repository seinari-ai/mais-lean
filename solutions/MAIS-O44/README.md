# MAIS-O44 · verification guide

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` §2 gives the strict separation at three features. Section 3 gives the set-valued map at five features and $S=.999$ in ordered-root form. Equation (1) is the evaluation rule; §§3.2–3.3 define its polynomial lists by matrix entries. This is a finite algebraic formula with very large determinants. It gives a root-and-sign description rather than a classification into named optimal geometries.

The comparison proofs give two useful shortcuts. All five columns are nonzero for $0<\lambda/q\le.079$. The last transition satisfies $.33256958156<T/q<.333082357$: zero and a coherence of at least $1/2$ coexist at $T$, and the image above it is $\{0\}$.

## Checks

With Lean 4.33.0 and matching Mathlib, set `D` to the absolute directory containing the five files and run these commands from the Mathlib project:

```sh
lake env lean --trust=0 "$D/MAIS_O44_Part1.lean"
lake env lean --trust=0 "$D/MAIS_O44_Part2.lean"
python3 "$D/verify_o44.py"
```

* Part 1 verifies the full first answer for $0<q\le10^{-8}$ and $\lambda=q/6$.
* Part 2 verifies the all-penalty frame bound, strict strong-penalty region, orthogonal threshold criterion, least-score fiber identity and auxiliary inequalities. See §4 for the boundary between formal theorems and prose proofs.
* The two Lean files print 2 and 22 axiom lists, respectively, each `[propext, Classical.choice, Quot.sound]`.
* Python requires SymPy (tested with Python 3.14 and SymPy 1.14.0). Use standard assertion-enabled Python. It checks rational 32-support witnesses, exact cube integrals including a slope of $5\cdot10^{-8}$, and the determinant rule on eight small faces, one derived from the 32-support loss with a free bias. It does not expand the full $129^{15}$-order matrices. The proof of the sign rule is in §3.3.
