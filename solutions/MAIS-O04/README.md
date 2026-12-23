# MAIS-O4: A real-root formula for the coherence frontier

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` answers the three questions in Agenda A4, Problem 5.1.

1. The opening table gives both planar frontiers for all sparsities and caps. Equation (5) selects an ordered real root by a finite sum of sign tests. Section 3 gives an independent series with a global error bound of $C/N^2$.
2. Every frontier jumps at $1/n$ and has finitely many open analytic pieces. For three features in two dimensions at sufficiently high sparsity, the optimized endpoint expansion has a nonzero $(1-c)^{3/2}$ term. This disproves analytic extension to neighborhoods of the closed pieces.
3. Two applications of the root formula give the first free budget for any $m>n\ge2$. The determinants can be very large. The note gives a symbolic formula, including the index of the winning root and tests for tied active counts, rather than a numerical phase plot.

Section 6 classifies both orientations of four equally spaced projective lines. Its sparse-limit lower bound uses `four_line_certificate.py`, a rational Bernstein certificate with 55 terminal rectangles. `verify_frontier.py` runs this proof check plus numerical formula and trial-path checks. It does not assemble the large matrices of §2.

## Reproduction

Run in a Lean 4.33.0 Lake workspace with Mathlib, using the path to the file if needed:

```sh
lake env lean --trust=0 CoherenceFrontier.lean
```

The file prints the axioms of all 62 theorems and lemmas. One uses zero axioms; 61 use `propext`, `Classical.choice` and `Quot.sound`. Lean covers the supporting identities and inequalities listed at the end of the note. The global minimization and endpoint arguments are in the note.

With Python 3.10 or later and its standard library, from the bundle directory:

```sh
python3 -B verify_frontier.py
```
