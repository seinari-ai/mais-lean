# MAIS-O66 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Complete, machine-checked resolution of Open Problem **MAIS-O66** (`MAIS-A6`, Conjecture 5.3: generic constancy of the local learning coefficient and multiplicity for one-head softmax attention teachers).

## Contents

- `PROOF_NOTE.md`: Full mathematical proof of:
  1. **Theorem 1** — Generic constancy for all $(v, T, e, e_0)$ with $v \ge 2$, $T \ge 2$, $1 \le e_0 < e$, via a simplified 3-term comparison normal form $K \asymp \|u\|_2^2 + \|LW\|_F^2 + \|X\bar L^\top\|_F^2 + \|LZ\bar L^\top\|_F^2$ ($\dim u = e_0(2v-1)$) for $e_0 \le v - 1$ and submersion $(v(v-1), 1)$ for $e_0 \ge v$, on the explicit polynomial locus $\{h_2 \neq 0\}$ for $T = 2$ and the locus $\{h_{\ge 3} \neq 0\} \supseteq \{h_2 \neq 0\}$ for $T \ge 3$ (dropping $\mathrm{Sep}(\theta)$ from the polynomial for $e_0 \le v - 1$ and weakening it to $\|P E^0 U^0 P\|_F^2 \neq 0$ for $e_0 \ge v$; equality holds at $v = 2$ or $e_0 = v - 1$, and inclusion is strict whenever $v \ge 3$ and $e_0 \neq v - 1$).
  2. **Theorem 2** — Exact $T = 2$ vs. $T \ge 3$ collision dichotomy on the wide-teacher stratum ($\det(E^0 (E^0)^\top) \neq 0$): $(\lambda, m) = (v(v-1) - c(\theta), 1)$ at $T = 2$ vs. $(v(v-1), 1)$ at $T \ge 3$ whenever $1 \le c(\theta) < \binom{v}{2}$.
  3. **Theorem 3** — Exact closed-form generic pair for the entire codimension-1 family $e_0 = v - 1$ (all $v \ge 2$, $T \ge 2$, $r = e - (v - 1) \ge 1$), universal ceiling $\Lambda(v, T, e, e_0) \le v(v-1)$, and conditional spectral Matrix Determinant Lemma reduction.
  4. **Theorem 4** — Complete stratification of the entire teacher space $\mathbb{R}^5$ in the minimal open instance $(v, T, e, e_0) = (2, T, 2, 1)$, showing $\{h_T \neq 0\}$ is the exact maximal open set attaining $(2, 2)$.
- `MAIS_O66.lean`: Lean 4.33.0 formalization (`--trust=0`, zero proof holes, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only) of the identities, integrals and comparison implications in the verification map. The note proves local analytic inversion, volume comparison and existence of the pair.
- `verify.py`: Standalone Python numerical cross-check of the score-difference equivalence, three-token explicit inversion, $T = 2$ vs. $T \ge 3$ collision Jacobian rank drop across multiple $(v, c)$, non-vanishing witnesses, Matrix Determinant Lemma, and codimension-1 sublevel volume scaling.

## Verification

```bash
# Lean 4.33.0 verification (from a Mathlib v4.33.0 Lake project):
lake env lean --trust=0 MAIS_O66.lean

# Numerical cross-check:
python3 verify.py
```
