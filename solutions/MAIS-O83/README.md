# MAIS-O83 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

- `PROOF_NOTE.md`: Complete negative resolution of MAIS-O83 (MAIS-A8, Question 5.5), proving $\mathbb{P}_{\theta_0}(f_{\theta_k}(x^*) < 0) \le \frac{1}{2} - 2^{-(m+1)} < \frac{1}{2}$ for all $L \ge 4$, $m \ge 1$, $\sigma > 0$, $\eta > 0$, and $k \ge 0$.
- `CoinLineTwoLayer.lean`: Lean 4.33.0 (`--trust=0`) machine-checked verification of per-neuron probe monotonicity, nested event inclusion, and the strict upper bound below $1/2$ (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#25](https://github.com/Math-for-AI-Safety/MAIS/issues/25) (`@26david26`, 2026-08-24): MAIS-O83: candidate negative resolution — no coin-lover in the standard family (candidate-solution).
