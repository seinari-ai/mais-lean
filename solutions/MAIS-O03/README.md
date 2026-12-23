# MAIS-O3: The geometry and identifiability of superposition

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md) · MAIS-A3, Problem 4.3

- **Recovery and merging:** Theorem 5.3 gives equal-summary examples with different decisions for both questions, even at fixed signed Gram matrix. Proposition 6.3 gives full-law criteria retaining equality cases. Theorem 4.1 gives quantitative sufficient conditions for correlated supports, including overcomplete models, with positive solo mass, coherence at most $1/(800 k^2)$ and the balance inequalities (4.1). Theorems 6.1 and 6.2 treat nesting and pair-specific live merges.
- **Samples:** A positive risk gap gives (7.1), with an explicit gap in the strict tolerance range of Theorem 4.1. The cutoff includes the signal and the Gaussian noise. Inverse-linear marginal probabilities permit an exponential requirement even for exact population identification. At equality with the population tolerance, there are models with no finite guarantee at high confidence (Proposition 7.3).
- **Verification:** Lean checks the geometric, counting, cutoff and witness inequalities in §8. The optimization, full-law and probability arguments are in the note. The Python script exercises examples, rational comparisons and cutoff bounds.

Run with Lean 4.33.0 and Mathlib v4.33.0, and Python 3:

```sh
lake env lean --trust=0 SuperpositionIdentifiability.lean
python3 -B verify_o3.py
```
