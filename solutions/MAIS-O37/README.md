# MAIS-O37 — phase diagram for two smeared features

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` gives the exact live count, several explicit phase regions, the sharp large-width excess exponent and formulas for the set of count triples and their phase boundaries on the entire parameter domain. The general formulas are eventually correct sequences of finite tests. The theorem gives no effective stopping index.

Run `lake env lean /path/to/CapGeometry.lean` in a Lean 4.33.0 project with mathlib v4.33.0. The ten axiom reports use a subset of `propext`, `Classical.choice`, `Quot.sound`.

- `CapGeometry.touch`, `residual_large`, `add_atom`: the residual and strict one-column improvement.
- `active_dot`, `active_inside`, `heavier`: high-penalty localization and the strict allocation inequality.
- `excess`, `angular`: the ideal-cost identity and lower bound underlying the exponent.
- `six_steps`, `eventual_test`: the rank argument for iterated deletion and the numerical separation test, given their rank and barrier hypotheses.

Surface measure, existence and continuity, sphere packing, definability, dimension drop and the tower-scale argument are proved mathematically in the note. The Lean file checks the stated geometric and abstract comparison steps.
