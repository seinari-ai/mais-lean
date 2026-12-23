# MAIS-O69 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

- `PROOF_NOTE.md`: Complete proof of MAIS-O69 (MAIS-A6, Problem 6.1), establishing the sharp localization window $\hat\lambda_n((1,0);\gamma_n) \xrightarrow{\mathbb{P}} \frac{1}{2} \iff D_n \to +\infty$ and $\gamma_n / t_n \to 0$ (with $t_n = n / \log n$, $D_n = \gamma_n - \frac{1}{2}\log t_n - \log\log t_n$), the exact transitional limit $\frac{2 + R_s}{4(1 + R_s)}$ with $R_s = 2^{-13/4}\Gamma(1/4)e^{-s/2}$, and both sub-critical ($1/4$) and over-pinned ($1/(2(1+c))$, $0$) limits.
- `GaussianLocalization.lean`: Lean 4.33.0 (`--trust=0`) machine-checked verification of all 10 core structural, moment-ratio, and asymptotic-ratio theorems (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#10](https://github.com/Math-for-AI-Safety/MAIS/issues/10) (`@kumino`, 2026-08-04): MAIS-O69: candidate complete solution — sharp Gaussian-localization window for the idealized estimator (candidate-solution).
