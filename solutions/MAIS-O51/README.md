# MAIS-O51: The regularized phase diagram of the smallest model

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Problem statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md) · [Solution](PROOF_NOTE.md)

The solution distinguishes sharing in opposite directions from the equation $w_2=-w_1$. It gives exact sign tests for every phase and tie, ordered real roots for both cutoffs, and all minimizing weights, biases, task losses and interference values.

- `PROOF_NOTE.md`: the phase rule in Sections 1–3, proof in Sections 4–6, and exact examples in Section 7.
- `O51.lean`: 32 named algebraic lemmas. The global reduction and sign argument are in the note.
- `verify_o51.cpp`: exact rational certificates for $I=1,S=1/2$, verifying a balanced winner, an interval of unequal sharing, and the radical cutoff. It checks 98 strictly positive boxes and four boxes meeting the local quadratic test, plus a jump witness at $I=1,S=3/4$.

## Replay

With Lean and Mathlib v4.33.0:

```sh
lake env lean --trust=0 O51.lean
```

The file prints the transitive axioms of all 32 named theorems: `propext`, `Classical.choice`, `Quot.sound`.

With a C++17 compiler and GMP development headers and libraries:

```sh
g++ -std=c++17 -O2 verify_o51.cpp -lgmpxx -lgmp -o verify_o51
./verify_o51
```

The program reports each certificate's box counts and ends with `All exact slice certificates passed.`

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#65](https://github.com/Math-for-AI-Safety/MAIS/issues/65) (`@nuodeng33`, 2026-12-10): MAIS-O51: a pure-storage region strictly below the weighted variance bound (candidate-solution).
