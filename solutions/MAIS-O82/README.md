# MAIS-O82 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

- `PROOF_NOTE.md`: Complete proof of MAIS-O82 (MAIS-A8, Conjecture 5.2) for all $L \ge 4$, $\sigma > 0$, $\eta > 0$, with finite-width bound $\lim_{k\to\infty} q_0(k; m, \sigma, L, \eta) \ge 1 - (15/16)^m$ and infinite-width limit $1$.
- `CoinLineTwoLayer.lean`: Lean 4.33.0 (`--trust=0`) machine-checked verification of pathwise monotonicity, discrete Gronwall residual divergence, anchored-neuron blow-up, and the infinite-width limit (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#26](https://github.com/Math-for-AI-Safety/MAIS/issues/26) (`@26david26`, 2026-08-24): MAIS-O82: candidate complete solution — the proxy wins at zero diversity, at every step size (candidate-solution).
