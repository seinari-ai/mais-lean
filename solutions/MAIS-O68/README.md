# MAIS-O68: Learning pairs for linear attention

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md) gives the zero-truth formula and the generic padded-teacher pair for the agenda domain $T\ge2$. It derives the zero-truth angular bounds, integrates teacher and frame variables jointly, and counts the minimizing face of a convex piecewise-linear objective.

[Lean certificates](MAIS_O68.lean) cover the conditional slice bounds, block identities, pivot dual and selected arithmetic inequalities and optima. The analytic proof is in the note. [Python checks](verify_o68.py) use exact arithmetic for 95 table entries, 100 pivot certificates, 46,550 unperturbed angular gap states and 5,280 auxiliary integer inequalities, and floating point for three singular-value examples. They do not measure angular volumes.

From a Lean 4.33.0 Mathlib environment, with NumPy and SymPy available:

```bash
lake env lean --trust=0 MAIS_O68.lean
python3 verify_o68.py
```

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#42](https://github.com/Math-for-AI-Safety/MAIS/issues/42) (`@berczig`, 2026-10-04): MAIS-O68: Learning coefficient and multiplicity for single attention layer (candidate-solution).
