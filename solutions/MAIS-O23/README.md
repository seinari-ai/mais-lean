# MAIS-O23 — exact characterization of behavioral identifiability on margin classes

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` resolves [MAIS-O23](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O23.md) (MAIS-A2 Question 4.1) in full generality across all finite binary causal influence diagram skeletons $\mathsf{s}=(\mathbf{C},\mathbf{O},\mathbf{Z},u)$ and all margin parameters $\lambda\in(0,\tfrac12)$.

## Contents

- `PROOF_NOTE.md`: complete proof note covering nonemptiness, full stochastic/rational policy-transform equivalence, the exact 5-regime identifiability characterization and 0–1 graph-collision dichotomy, the parametric 3-DAG collision for all $\lambda\in(0,\tfrac13]$, the super-exponential multi-DAG collision family of size $\prod_{i=0}^{s-1}(1+2^{r+i})$ in Regime IIb, and the exact universal-quantifier repair (`(M4*NZ)` + `(NVD)`) with individual tightness proofs.
- `Identifiability.lean`: complete Lean 4.33.0 + mathlib v4.33.0 formalization of all definitions and all 10 main theorems, verified with zero `sorry`, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- `verify_identifiability.py`: independent exact-rational (`fractions.Fraction`) verification script checking the parametric 3-DAG collision, Regime IIb super-exponential collision families ($m=3,4,5$), the strong-`(M4*)` Hamming-parity continuum, and an executable implementation of the chordless shortest-path inversion algorithm.

## Verification

From a Lean 4.33.0 project with mathlib v4.33.0:

```sh
lake env lean --trust=0 /path/to/Identifiability.lean
```

And for the independent Python check:

```sh
python3 /path/to/verify_identifiability.py
```

All 10 `#print axioms` checks in `Identifiability.lean` (`transform_policy_equiv`, `marginClass_nonempty_iff`, `identifiable_iff_five_regimes`, `not_identifiable_implies_diff_graph_collision`, `three_dag_collision_all_lambda`, `superexp_dag_collision_regime_IIb`, `repair_M4Star_NVD_identifiable`, `single_hidden_implies_IIIa`, `parity_M4Star_needs_NVD`, `regime_IIb_NVD_needs_M4Star`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
