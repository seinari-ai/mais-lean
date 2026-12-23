# MAIS-O85 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

- `PROOF_NOTE.md`: Complete structural criterion resolving MAIS-O85 (MAIS-A8, Problem 5.9): separability $\iff 0 \notin C = \mathrm{conv}\{z_p\}$, unique hard-margin vector $\widehat w = c_0 / \|c_0\|_2^2$ with $c_0 = P_C(0)$, exact sign criterion $\mathrm{sign}(\widehat w \cdot z^*) = \mathrm{sign}(c_0 \cdot z^*)$, Gram-sign corollaries, and worked applications to absolute, relative, one-hot, and monomial encodings. The one-hot score is zero at $L=1$ and $1/L$ for $L\ge2$.
- `MaxMarginFeatureCriterion.lean`: Lean 4.33.0 (`--trust=0`) machine-checked verification of the general criteria plus the absolute and relative applications (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#13](https://github.com/Math-for-AI-Safety/MAIS/issues/13) (`@kumino`, 2026-08-04): MAIS-O85: candidate complete solution — convex-hull projection criterion (candidate-solution).
