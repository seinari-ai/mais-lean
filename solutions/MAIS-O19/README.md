# MAIS-O19 — two polynomial budgets

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Read [the proof](PROOF_NOTE.md). `TwoBudgets.lean` uses Lean 4.33.0 and mathlib v4.33.0. In a project with those dependencies, run:

```sh
lake env lean --trust=0 TwoBudgets.lean
```

The endpoints are `TwoBudgets.Calculus.internalLob` (equation 1), `TwoBudgets.Calculus.closeFacts` (equation 4), and `TwoBudgets.Calculus.twoBudgets` (the schedule for all GL derivations). Their printed axioms are `propext`, `Classical.choice`, `Quot.sound`. The `Calculus` structure specifies the arithmetic interface justified in §1 of the note.
