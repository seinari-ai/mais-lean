# MAIS-O86 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

- `PROOF_NOTE.md`: Complete resolution of MAIS-O86 (MAIS-A8, Question 5.10), proving $\lim_{m\to\infty}\liminf_{k\to\infty} q_0^{\mathrm{ntk}}(k; m, L, \eta) = 1 \neq Q(L)$ for all $L \ge 4$ and all $\eta > 0$, together with an unconditional proof that the ReLU NNGP Gram matrix is strictly positive definite and $Q(L) < 1$.
- `CoinLineTwoLayer.lean`: Lean 4.33.0 (`--trust=0`) machine-checked verification of all deterministic, Gronwall, divergence, limit, and ReLU linear-independence theorems (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#28](https://github.com/Math-for-AI-Safety/MAIS/issues/28) (`@26david26`, 2026-08-25): MAIS-O86 candidate complete solution: the limit is 1, not the Gaussian process posterior Q(L) (candidate-solution).
