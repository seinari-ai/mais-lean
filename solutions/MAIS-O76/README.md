# MAIS-O76 — Label-noise limits at singular minima

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof](PROOF_NOTE.md) addresses all three parts: zero finite hitting probability in the matrix model, a unique global limit including singular starts, and a polynomial counterexample to a point-state Markov continuation in general. The proof specifies the noise model. The stochastic limit and geometry are paper proofs. The finite and algebraic checks are in [Disclosure.lean](Disclosure.lean); [probe.cpp](probe.cpp) is an independent numerical check.

Use a Lean 4.33.0 project with Mathlib for the first command. The probe uses standard C++17.

```sh
lake env lean /path/to/Disclosure.lean
g++ -std=c++17 -O3 -ffp-contract=off probe.cpp -o probe
./probe
```
