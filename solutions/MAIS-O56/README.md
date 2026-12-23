# MAIS-O56 Solution Bundle: Unconditional Refutation for All Widths $m \ge 6$

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Result

**Conjecture 5.6 (MAIS-O56) is FALSE** for **every width $m \ge 6$** (in particular every $m \ge 100$), **every initialization scale $\tau > 0$**, and **every threshold $\varepsilon \in (0, 1/\sqrt{2})$**.

We construct an explicit **6-neuron equilateral-triangle manifold** $\Phi_\triangle(\mathbb{T}^4) \subset \Theta_6 \hookrightarrow \Theta_m$ (padded with $m - 6$ zero neurons) with:
- Identically zero sign spectral weight $b_{\mathrm{sgn}} \equiv 0$ and standard spectral weight $b_{\mathrm{std}} \equiv 1/\sqrt{2}$,
- Exact normalized margin $\bar\gamma_\triangle = \frac{1}{108\sqrt{6}} \approx 0.0037801$ ($2.15\times$ higher than the width-$10$ pentagon trap in GitHub Issue #53),
- Exact uniform KKT multiplier $\mu_0 = \kappa^2/2$ on all 72 active constraints and exact closed-form critical manifold $\nabla L_{\lambda(c)}(c\Phi_\triangle) = 0$ for every $c > 0$,
- **Zero-external-oracle** uniform 4-torus second-order normal coercivity ($\ge 1/10$ across all $(\alpha, t_0, t_1, t_2) \in \mathbb{R}^4$), via an exact isometric enlarged-pair embedding $E(t) : \mathbb{R}^{108} \hookrightarrow \mathbb{R}^{126}$ that eliminates all three hidden-basis angles while preserving the certified $1/10$ lower bound, certified inside the Lean 4.33.0 kernel via `by decide` (`--trust=0`, `[propext]` only) on $(17, 22, 17, 22)$ blocks over $\mathbb{Z}[\sqrt{3}, i]$,
- Exact regularized Lyu–Li surrogate monotonicity (during radial growth for every $\lambda \ge 0$) and a global regularized energy barrier, giving a fixed open capture set $W_{\mathrm{cap}}$ with uniform positive Gaussian mass $p_0(m, \tau, \varepsilon) > 0$ independent of $\lambda \in (0, \lambda_0)$.

## Files

- `PROOF_NOTE.md`: Complete, self-contained mathematical proof and comparison against prior work.
- `MAIS_O56_Triangle.lean`: Lean 4.33.0 verification of $S_3$, $\rho$, $\Phi_\triangle(\alpha, t)$, exact logits, spectral weights, 72 active margins, $\|\Phi_\triangle\|^2 = 54\kappa^2$, uniform KKT equation, exact critical manifold $\nabla L_{\lambda(c)}(c\Phi_\triangle) = 0$, and hidden-basis orthogonal equivariance.
- `MAIS_O56_SOS.lean`: Lean 4.33.0 zero-external-oracle verification of `checkBlock_sound`, `enlarged_pair_trig_identities`, and pure-kernel `by decide` certification of all 4 enlarged-pair blocks (`cert_k0_c0`, `cert_k0_c1`, `cert_k1_c0`, `cert_k1_c1`, dimensions $17, 22, 17, 22$) + three $1\times 1$ blocks (`38/5`), yielding `full_126_coercivity` uniformly over all $(\alpha, t) \in \mathbb{R}^4$.
- `MAIS_O56_Capture.lean`: Lean 4.33.0 verification of the variance-penalized min-margin lemma, zero-neuron padding cubic bound for all $m \ge 6$, exact product inequality, cross-entropy surrogate bounds, regularized Lyu–Li surrogate monotonicity, global regularized energy barrier, the finite-switch capture implication, Gaussian box positivity and the final probability implication. The note derives the uniform radial sign, treats both finite switching and all-time growth, and proves the event inclusion.
- `verify_o56.py`: Independent exact $\mathbb{Q}(\sqrt{3}, i)$ and numerical verifier checking bit-for-bit matrix equality against `MAIS_O56_SOS.lean`, raw $\mathbb{R}^{108}$ spectrum agreement across $(\alpha, t_0, t_1, t_2)$, and direct ODE gradient-flow integration in widths $m = 6$ and $m = 100$.

## Reproduction

```bash
# Lean 4.33.0 verification (zero proof gaps, zero warnings, standard axioms only):
lake env lean --trust=0 MAIS_O56_Triangle.lean
lake env lean --trust=0 MAIS_O56_SOS.lean
lake env lean --trust=0 MAIS_O56_Capture.lean

# Independent exact rational + numerical + ODE verification:
python3 verify_o56.py
```
