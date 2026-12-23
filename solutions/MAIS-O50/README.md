# MAIS-O50: Selection laws for two ReLU models

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Question](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O50.md) · [Proof](PROOF_NOTE.md)

- Equations (1)–(6) compute the four probabilities and the full alignment law, including divergence, as ordered limits of finite sums for any Borel choice rule. Section 4 proves that the choice can change a CDF value through an interval even with all numerical parameters fixed.
- Sections 2–3 disprove monotonicity via a rising atom accessible from zero biases at three features and two hidden dimensions.
- `PathLaw.lean` proves 19 results on finite decisions, indicators, path resolution and ordered integral limits. `Dynamics.lean` proves 10 on the trapping box, branch coefficients and escape estimates. `O50.lean` contains 45 algebraic and calculus results including the staircase inequality, the critical quadratic and the chamber count. The construction of the feasible arrays, analytic continuation, flow estimates and basin proof are in the note.

With Lean and Mathlib v4.33.0, each file runs independently and prints the axioms for every named theorem:

```sh
lake env lean --trust=0 PathLaw.lean
lake env lean --trust=0 Dynamics.lean
lake env lean --trust=0 O50.lean
```

`verify_o50.cpp` illustrates finite-time behavior for two selected examples with numerical quadrature. The proof uses the analytic arguments in the note.

```sh
g++ -std=c++17 -O3 -fopenmp verify_o50.cpp -o verify_o50
./verify_o50
```

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#61](https://github.com/Math-for-AI-Safety/MAIS/issues/61) (`@nuodeng33`, 2026-12-10): MAIS-O50: an explicit component of the limiting alignment law (progress).
