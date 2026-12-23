# MAIS-O29 — Boltzmann agents

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` gives the collision criterion, the sharp adaptive crossover and a minimax-rate fixed design for every nonempty margin class. The constants can depend on skeleton and margin. The proof accounts for rational mixtures and the endpoint constraints at margin 1/3.

Run `lake env lean /path/to/EntropyBudget.lean` from a Lean 4.33.0 project with mathlib v4.33.0. All 11 axiom reports use a subset of `propext`, `Classical.choice`, `Quot.sound`.

- `secant`, `ratio_bound`: calibrated gap variation and conditional-probability bound.
- `branch_square`, `entropy_cost`, `Experiment.charge`, `Experiment.fisher_le_entropy`: the adaptive score–entropy inequality for every finite binary experiment tree with bounded log-odds derivative, in natural logarithms.
- `fixed_charge`, `two_scales`: the variation inequality and the concentration exponent comparison for fixed design.
- `tournament`, `omitted`, `debit`: accumulation of comparison error, omitted-row accuracy and the entropy inequality at fine accuracy.

The causal reductions, distributional interpretation of the tree, concentration, integration and statistical lower bounds are mathematical proofs in the note.
