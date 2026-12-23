# MAIS-O22 — Bounded Provability Logic and Solovay Completeness

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Read [the proof note](PROOF_NOTE.md) for the complete mathematical resolution of [MAIS-O22](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O22.md) (`MAIS-A1`, Question 8.2).

## Verification boundary

The arithmetic counterexample uses the letterless formula $\Box\neg\Box\bot$ with exponents $(2,1)$. Section 2 of the proof note constructs the PA proof generator and proves its internal correctness and length. In Lean, `BoundedArith.localRefl` is a hypothesis and `refute_Q82_phi1` specializes it at bottom. `BTerm.evalBound` constructs a budget expression. The audit lists the axioms used to prove the stated implications.

## Files

- `PROOF_NOTE.md`: §§1–2 solve Question 8.2. §§3–7 give further modal consequences and their hypotheses, including the polynomial notice premise for Modus Ponens non-closure and the checker assumption for the complexity reduction.
- `BoundedSolovay.lean`: Lean 4.33.0 with Mathlib v4.33.0. The file prints the dependencies of 37 named results. The transitive union uses `propext`, `Classical.choice`, `Quot.sound`.
  1. `SkeletonCollapse`: syntax, substitution, a structural envelope for fixed arithmetic axioms, inductive derivations and `enderton_skeleton_collapse`. `SignedLayer.signed_step` and `signed_total` check the one-layer semantics and unique output bit.
  2. `KripkeGL`: finite soundness, Axiom 4, modal countermodels and two-scale forcing.
  3. `RefutationAndDichotomy`: implications from the reflection and proof-budget rules, including `letterless_bounded_lob`, `mp_nonclosure_under_notice` and `harmonization_disjoint`.
  4. `QuantifierRepairs`: budget syntax, a dominance estimate and diagonal arguments given witnesses at the specified budgets.
  5. `PositiveSolovay`: nonstandard threshold and structural transfer arguments under the specified model and machine rules.
  6. `GL3LinearityAndTournament`: a logical case split given the two costed branches, a sink-dominating set of size at most $n+1$ and the resulting advice lemma given soundness and coverage of the pair tests.
- `verify_solovay.py`: Independent Python 3 computational verification checking concrete depth-513 Enderton collapse, 96 finite-model evaluations of the single-occurrence truth operator $\mathrm{Step}[\Phi]$, exhaustive finite Kripke & two-scale checks across all 19 3-world and 219 4-world $\mathsf{GL}$-frames, 144 general-alphabet dominance triples, and 27 tournaments up to $N = 256$.

## Replay Commands

In any Lake project with Lean 4.33.0 and Mathlib v4.33.0:

```sh
lake env lean --trust=0 BoundedSolovay.lean
python3 verify_solovay.py
```
