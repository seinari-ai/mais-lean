# MAIS-O14 — Bounded Löb at logarithmic proof budgets

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof, grammar and scope](PROOF_NOTE.md). For the stated schema-and-arguments records, the numeral budget and its half both pass. The strict test for all rational scalings depends on the file alphabet: the examples at 1/100 give opposite answers. The canonical budget algebra uses a growth classifier.

With Lean 4.33.0 and Mathlib v4.33.0:

```sh
lake env lean --trust=0 BoundedLobWindow.lean
python3 -B verify_bounds.py
```

`runChunks_ok` checks the UI/MP loop, `block_mass` checks its counting identity and `graph_split` gives the arithmetic dichotomy on canonical graphs. The proof note gives the PA metatheory and distinguishes the fields chosen here from the constraints in the question.
