# MAIS-O28 — exceptional tasks

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` gives the pair criterion, exact optimization for the graph threshold and radius, and the global rate dichotomy. It cites the prior local question and the zero-regret collision constructions.

`Conflict.lean` checks the algebraic core in Lean 4.33.0 and mathlib v4.33.0. From a project using those versions run:

```sh
lake env lean /path/to/Conflict.lean
```

- `Conflict.split_iff`: optimal division of equal atoms and divisible mass, including equality at the threshold.
- `Conflict.opposite`, `Conflict.window`, `Conflict.orient`, `Conflict.gap_bound`: strict conflict, the witness interval, endpoint orientation, and the quantitative inequality used in (3).

All five declarations print `propext`, `Classical.choice` and `Quot.sound`. The task-space decomposition, measurable policies, algebraic elimination, graph constructions, inverse maps and lower-bound argument are proved in the note.
