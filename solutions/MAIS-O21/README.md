# MAIS-O21 — exact budget agreement

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Read `PROOF_NOTE.md` for the counterexample and the quantifiers. `Alignment.lean` uses Lean 4.33.0 with mathlib v4.33.0. From a project with those versions, run:

```sh
lake env lean /path/to/Alignment.lean
```

`BudgetAlignment.simulate` proves both length bounds for padding. `fresh` derives a new conclusion at every geometric scale from a file-count inequality. `forced_growth` and `no_alignment` preclude a polynomial budget map, even for arbitrary translations. `no_alignment_with_simulation` precludes every budget map when the translation simulates proofs at polynomial cost.

The file treats proof existence as a relation and proves the argument from finite counting data. The choice of the arithmetic calculus, its encoding, the verification of the counting data for binary reflexivity, and the final observation about unbounded provability are in the note. All six printed axiom lists use `propext`, `Classical.choice` and `Quot.sound`.
