# MAIS-O30 — changing minimal intervention sets

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` contains the counterexample, its robustness to perturbations, and a finite criterion for arbitrary skeletons. `Chambers.lean` checks the two-variable argument in Lean 4.33.0 with mathlib v4.33.0:

```sh
lake env lean /path/to/Chambers.lean
```

- `Chambers.det` handles endpoint ties and all mixture weights.
- `Chambers.identify_X` and `Chambers.identify_Y` prove uniqueness against all three DAGs from the indicated necessary segment tests.
- `Chambers.ambiguity_X` checks the competing arrow, margins and constant policy for every resulting slice mass.
- `Chambers.masking` checks indistinguishable signs when changing the root probability without intervening.

All five axiom reports list `propext`, `Classical.choice`, `Quot.sound`. The note derives the normalized query scores from the intervention semantics and gives the general elimination algorithm. The Lean definitions start at the score level; `valid` checks the table and edge margins and the other margins are fixed by the skeleton in §1.
