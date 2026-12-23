# MAIS-O62 · Exact width for quadratic modular addition

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Question](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md) · [Proof and certificate references](PROOF_NOTE.md)

For every odd modulus $p\ge3$, formulas (1) and (7) give the minimum width by finite integer arithmetic. Formula (1) takes $\exp(O(p^2))$ bit operations. It uses two trace forms per width to distinguish exact fits from limits of fits. Formula (7) trades size for a proof using a finite rational grid. Neither formula requires a search over real weights.

Section 5 gives a direct lower bound of $2p-1-\lfloor(p-1+2[3\mid p])/4\rfloor$ and an upper bound of $2p-1-[3\mid p]-[5\mid p]-[7\mid p]$. They agree for $3,5,7$. At $15$ the upper bound is $27$, below $2p-2$.

`Width.lean` contains 65 named lemmas and theorems. Run in a Lean 4.33.0 project with Mathlib 4.33.0:

```sh
lake env lean --trust=0 Width.lean
```

`Width.Hmin_eq` proves (7). `Width.exact_width` states that a fit exists at any proposed width if and only if it reaches the integer given by that formula. The file prints the axioms for both theorems. The determinant variant, complexity estimate and stronger structural bounds are proved in the note.
