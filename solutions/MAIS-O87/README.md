# MAIS-O87 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

- `PROOF_NOTE.md`: Complete, self-contained negative resolution of MAIS-O87 (MAIS-A8, Question 6.2) in strengthened form: for every $L \ge 4$, $\varepsilon \in (0, 1]$, and finite initialization $w(0) \in \mathbb{R}^3$, the linear policy-gradient flow satisfies $P(t) = a(t) + \lceil L/2 \rceil b(t) \to -\infty$, hence $\sigma(P(t)) \to 0$ and $\lim_{t \to \infty} q^{\mathrm{RL}}_\varepsilon(t; \sigma, L) = 0$.
- `LinearPolicyGradientO87.lean`: Lean 4.33.0 (`--trust=0`) machine-checked verification of all 14 core theorems — failed-path left-step bounds, Bellman value monotonicity and adjacent-state avoidance bounds, monotone parameter combinations, adjacent-logit dichotomy, exclusion of all-$+\infty$ adjacent logits, strong probe divergence $P(t) \to -\infty$, $\sigma(P(t)) \to 0$, and Dominated Convergence for $q^{\mathrm{RL}}_\varepsilon(t) \to 0$ (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#35](https://github.com/Math-for-AI-Safety/MAIS/issues/35) (`@Robby955`, 2026-09-13): MAIS-O87: candidate negative resolution — the probe logit is eventually negative at every positive diversity (candidate-solution).
