# MAIS-O40: Regular Pentagon as Global Minimizer of a ReLU Autoencoder

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Result Summary

This bundle resolves **MAIS-O40** (*Conjecture 4.10* of MAIS-A3) in full strength, together with its two coupled corollaries **MAIS-O42** (the one-active-feature limit $L_1$) and **MAIS-O47(1)** (uniqueness of the regular-pentagon global minimizer up to $O(2) \times S_5$):

1. **Exact $L_1$ Global Optimality and Quadratic Stability (MAIS-O42).**
   For the one-active-feature loss $L_1(W, b)$ with $m = 5$ features in $n = 2$ dimensions, the regular pentagon $(W^*, b^*)$ with squared radius $a^* = \|w_i^*\|^2 \approx 1.36997577$, uniform bias $b^* = -a^* t^* \approx -0.28229728$ ($t^* \approx 0.20606006$), and adjacent cosine $u^* = \cos(2\pi/5) = (\sqrt{5}-1)/4$ is the **unique** global minimizer up to $O(2) \times S_5$, achieving $L_1(W^*, b^*) = 5\Phi^* \approx 0.07912814$. Moreover, $L_1$ obeys an explicit global quadratic stability inequality: whenever $L_1(W, b) - 5\Phi^* \le 10^{-7}$,
   $$\operatorname{dist}_{O(2)\times S_5}\bigl((W, b), (W^*, b^*)\bigr) \le C_{\mathrm{stab}}\sqrt{L_1(W, b) - 5\Phi^*}, \qquad C_{\mathrm{stab}} < 14.$$
2. **Transverse Hessian Positivity at $(W^*, b^*)$.**
   Using the $C_5$ discrete Fourier decomposition of the $15 \times 15$ Hessian $\nabla^2 L_1(W^*, b^*)$ into modes $k = 0, \pm 1, \pm 2$, the 1-dimensional rotational kernel $\operatorname{span}(J w_i^*, 0)$ is the sole null direction, and all 14 transverse eigenvalues satisfy
   $$\lambda_{\min}\!\left(\nabla^2 L_1(W^*, b^*)\big|_{\mathcal{S}_{\mathrm{rot}}}\right) > \frac{1}{3}.$$
3. **Explicit Interval with Open Interior for Full $L_p$ Global Optimality and Uniqueness (MAIS-O40 and MAIS-O47(1)).**
   Combining global quadratic stability with explicit $C^2$ perturbation bounds on the higher-multiplicity terms $L_2, L_3, L_4, L_5$ and strict convexity on the $D_5$-invariant rotation-normal slice $\mathcal{S}_{\mathrm{rot}} \cap B_{\eta_0}(W^*, b^*)$ ($\eta_0 = 1/500$), we certify an **explicit** non-empty interval
   $$I = (0, 10^{-9}]$$
   on which every global minimizer $(W_p, b_p)$ of $L_p(W, b)$ is a non-degenerate regular pentagon with uniform radius $r_p > 0$ and uniform negative bias $b_p < 0$, and is **unique up to $O(2) \times S_5$**.
4. **Certified Proper-Subinterval Obstruction ($I \subsetneq (0, 1)$).**
   The 4-square-plus-zero configuration ($w_{1..4} = \pm e_1, \pm e_2$, $b_{1..4} = 0$, $w_5 = 0$, $b_5 = p/2$) achieves exact loss $L_p(\mathrm{sq}_{4+1}) = p/3 + \frac{5}{12}p^2$ for all $p \in (0, 1)$. Exact scaled-integer branch-and-bound certifies that **every** regular pentagon $(a, b) \in [0, \infty) \times \mathbb{R}$ is strictly outperformed by $\mathrm{sq}_{4+1}$ at both $p = 2/5$ ($\inf L_{2/5}(\mathrm{pent}) \ge 0.200005 > 0.200000$, 2,194 exact boxes) and $p = 3/10$ ($\inf L_{3/10}(\mathrm{pent}) \ge 0.137502 > 0.137500$, 5,074 exact boxes). Thus the connected component of pentagon-optimal parameters containing $(0,10^{-9}]$ has upper endpoint at most $3/10$.

## Files in This Bundle

- `PROOF_NOTE.md`: Complete self-contained mathematical proof of all four results, including exact closed-form integrals, the log-coordinate two-piece convex minorant, 2D Hessian positivity, $C_5$ Fourier Hessian block diagonalization, explicit quantitative $p_0 = 10^{-9}$ perturbation bounds, and the proper-subinterval obstruction.
- `MAIS_O40.lean`: Lean 4.33.0 formalization verified under `lake env lean --trust=0` with zero proof gaps, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only. Includes a kernel-checked reflective 1D/2D integer Bernstein polynomial prover certifying all 8 bivariate polynomial inequalities, closed-form ReLU autoencoder integrals, Sum-of-Squares positive-bias bounds, global convexity of the two-piece log-coordinate minorant $\psi$, 2D quadratic stability of $\Psi(t, u)$ on $(0, 1/2]$, the reduced five-feature $L_1$ lower bound, $C_5$ Fourier Hessian Sylvester minors ($\lambda_{\min} > 1/3$), and the exact $\mathrm{sq}_{4+1}$ loss formula.
  The trial-sublevel compactness argument, finite-$p$ perturbation and normal-slice proof are in the note.
- `verify_o40.py`: Standalone exact rational (`fractions.Fraction`) and integer-arithmetic verification script (zero floating-point decisions) checking all enclosures, all 8 Bernstein boxes, all Fourier Hessian Sylvester minors, all quantitative constants for $I = (0, 10^{-9}]$, and the exact integer branch-and-bound obstructions at $p = 2/5$ and $p = 3/10$.

## Reproducing Verification

```bash
# 1. Exact rational & integer certificate suite (~26 s, zero external dependencies beyond Python 3 stdlib)
python3 verify_o40.py

# 2. Lean 4.33.0 kernel check (inside any Mathlib project on Lean 4.33.0)
lake env lean --trust=0 MAIS_O40.lean
```

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#33](https://github.com/Math-for-AI-Safety/MAIS/issues/33) (`@26david26`, 2026-09-08): MAIS-O40: candidate complete solution — every global minimizer is a regular pentagon for all sufficiently small activation probability (candidate-solution; also see comment by @tdupu, 2026-12-21).
