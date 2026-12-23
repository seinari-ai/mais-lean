# MAIS-O36 — Global $\ell^1$ dictionary recovery under independent supports

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of results

`PROOF_NOTE.md` resolves MAIS-O36 (Conjecture 4.4 of MAIS-A3) on both sides of the usage-rate / penalty boundary:

1. **Theorem 1 (CLT-free refutation with certified finite witnesses):** For every pair of constants $c, C > 0$, we construct an explicit finite dictionary $\Phi \in U_{n, n+1}$, activation probability $p = 1/(5m)$, and penalty $\lambda = e^{-2L/3} \in (0, c)$ satisfying both displayed hypotheses of Conjecture 4.4, for which no global minimizer of $F_\lambda$ over $U_{n, n+1}$ $(C\lambda)$-recovers $\Phi$. The proof uses fixed expected core sparsity $K = 1/5$, a single binomial event $\{s = s_0\}$, an exact rescaled barrier transformation, and a four-line cross-block lower bound — eliminating the central limit theorem and yielding explicit certified finite dimensions (e.g. $L = 3{,}850{,}000$ at $c = 0.1, C = 1$).
2. **Theorem 2 (Sharp scaling refutations):** Conjecture 4.4 remains false under substantially stronger usage-rate floors:
   - **(a) Near-linear penalty-usage barrier:** $p = \Theta_c(\lambda / (\log m)^2)$ (in particular $p \gg \lambda^{1+\varepsilon}$ for every $\varepsilon > 0$), approaching the column-budget trading ceiling $p/\lambda \lesssim c/\log m$.
   - **(b) Polynomial usage-rate floors:** $p = m^{-\theta}$ for every $\theta \in (12/13, 1)$, refuting any power-law floor $p \ge m^{-\theta}$ in this range.
3. **Theorem 3 (Positive global recovery in the ultra-sparse regime):** For arbitrary $m > n$, $\Phi \in U_{n,m}$ with coherence $\mu < 1$, and $\lambda \in (0, 1/4]$:
   - **(a) Global radial localization:** whenever $p m^2 < (1 - \mu)/12$, every global minimizer admits a unique bijection $\tau : [m] \to [m]$ with $\sum_{i=1}^m (1 - \langle u_{\tau(i)}, v_i \rangle) \le 6 p m(m-1)$ (giving global $(C\lambda)$-recovery whenever $6 p m(m-1) \le C\lambda$).
   - **(b) Bregman-dual bootstrap to $O(\lambda^2)$-recovery:** under $\mu \le 1/9$ and $p m^2 \le c_0$, an exact Bregman-dual perturbation identity and two-branch singleton lower bound sharpen the global recovery error to $\max_i \|u_{\tau(i)} - v_i\| \le C_1((p m^2)\lambda + m (pm)^{s_*})$, yielding $O(\lambda^2)$ alignment error for every $\lambda \ge m (pm)^{s_*}$.
4. **Open frontier:** Whether global $(C\lambda)$-recovery holds in the intermediate regime $p \ge C_0 \lambda$ with $pm \in [1, c\sqrt{n/\log m}]$ (where column-budget trading is obstructed by the $p \lambda / \mu$ auxiliary cost) remains open; Section 6 isolates the exact open analytical step.

## Verification

### Lean 4.33.0 (`GlobalRecovery.lean`)

Run with Lean 4.33.0 and mathlib `v4.33.0`:

```sh
lake env lean --trust=0 GlobalRecovery.lean
```

The 15 `#print axioms` reports verify zero `sorry`, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

- `gram_coercivity_and_margin`, `core_sum_weight`: equiangular Gram coercivity, inactive KKT margin, and core-sum weight identity.
- `rescaled_column_barrier`, `exact_rescaled_objective_identity`: exact rescaled column transformation and rational barrier bound $c_j^{-1} - 1 \ge \frac{3}{7}\|\tilde h_j\|^2 \ge \frac{1}{3}\|\tilde h_j\|^2$.
- `one_atom_gain_identity`, `additive_cross_block_lower_bound`: exact one-column residual improvement and four-line cross-block lower bound.
- `common_tilt_minimum`, `clt_free_tilt_and_single_event_margin`, `polynomial_rate_exponent_window`: optimal common tilt, explicit $K = 1/5$ single-event residual margin $Z_K \ge 9/5$, and exponent feasibility for $\theta \in (12/13, 1)$.
- `exact_bregman_dual_identity`, `polyhedral_dual_residual_bound`: exact Bregman-dual perturbation identity and polyhedral dual residual bound $\|r_\Phi(y)\| \le \lambda \|\tilde r_0\|$.
- `universal_radial_lower_bound`, `singleton_radial_excess`, `sphere_separation_bijection`, `two_branch_singleton_bound`: universal radial bound, singleton alignment gap, sphere separation bijection, and two-branch singleton lower bound $\frac{1}{32}\min(\lambda \sin\theta, \sin^2\theta)$.

### Numerical and constant checks (`verify_o36.py`)

```sh
python3 verify_o36.py
```

Verifies the certified finite witnesses of Theorem 1 across five $(c, C)$ pairs, tests all exact algebraic and convex-duality identities against direct nonnegative lasso solves, checks the equiangular core residual formula and one-atom gain, and checks the two-branch singleton lower bound.
