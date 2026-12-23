# MAIS-O26 — query cost by dimension after the margin tests

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

The note proves the rate on every fixed compact semialgebraic input with a small-regret Lipschitz inverse. It explains the global-list obstruction in #31 and gives shape-specific polynomial tests illustrating why ambient and retained dimension differ.

Run `lake env lean /path/to/Address.lean` from a Lean 4.33.0 project with mathlib v4.33.0. `Address.block` and `Address.ordered` verify the dyadic interval construction in integer arithmetic. `Address.telescope` and `Address.query_bound` prove the path cost. `Address.pinned` and `Address.dimension_gap` verify the row restriction and the lack of a uniform dimension ratio. All six axiom reports use a subset of `propext`, `Classical.choice`, `Quot.sound`.

The score interpretation, grid and packing arguments, and causal-model constructions are mathematical proofs in `PROOF_NOTE.md`. The Lean path certificate represents the count inequalities, rather than an executable policy oracle.
