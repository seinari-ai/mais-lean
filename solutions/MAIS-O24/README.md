# MAIS-O24 — Explicit polynomial margins replacing generic causal identifiability

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md). Resolves [MAIS-O24](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O24.md) (Problem 4.2 of MAIS-A2) at full strength across all diagram shapes $(\mathbf{C}, \mathbf{O}, \mathbf{Z})$:

1. **Exact shape dichotomy for literal Problem 4.2 (Theorem 1):**
   - **Impossibility ($|\mathbf{Z} \setminus \mathbf{O}| \ge 2$):** No finite family of continuous functions in $(\theta, u)$ (in particular, no polynomials of any degree or size) can satisfy clauses (a) and (c) simultaneously for any vanishing bound $\psi(\mu) \to 0$ and any margin $\lambda \in (0, 1/3)$, even for same-graph identifiability on a single compatible DAG $G_0$. This strictly generalizes the two-variable refutation in issues [#7](https://github.com/Math-for-AI-Safety/MAIS/issues/7) and [#31](https://github.com/Math-for-AI-Safety/MAIS/issues/31) to every shape with at least two hidden utility parents and repairs the quantifier order ($\mu$ before $u$). The threshold $\lambda < 1/3$ is sharp: for $\lambda \in (1/3, 1/2)$, every model in $\mathcal{M}(\mathsf{s}, \lambda)$ is edgeless and unconditionally identifiable.
   - **Solvability ($|\mathbf{Z} \setminus \mathbf{O}| \le 1$):** Literal Problem 4.2 has an explicit positive solution for every diagram shape with at most one hidden utility parent, using only the degree-$1$ edge-context difference polynomials $\mathcal{E}^G$ (at most $\frac{m}{2} K(G) \le S^2$ linear polynomials with $\pm 1$ coefficients), with $a = m + 1$, $b = 1$, explicit recovery modulus $\frac{24}{\lambda^2 \mu^{d_G}}\,\delta$ for $\delta < \frac{\lambda^3 \mu^{d_G}}{48}$, and uniform $\theta$-slice excluded measure $\le m K(G)\,\mu \le S^2 \mu$ for every $u$.
2. **Full-strength positive resolution of the repaired problem for all diagram shapes (Theorem 2):** Adding the degree-$1$ hidden utility-parent difference polynomials $\mathcal{D}^{\mathbf{O}, \mathbf{Z}}$ yields an explicit linear list $\mathcal{Q}^G = \mathcal{E}^G \cup \mathcal{D}^{\mathbf{O}, \mathbf{Z}}$ of size $\le \frac{m}{2} S \le S^2$, degree $1$, at most $4$ monomials and $1$-bit $\pm 1$ coefficients, construction time $O(S \log S)$, satisfying (a) and (b) with modulus $\frac{24}{\lambda \min(\lambda, \mu) \mu^{d_G}}\,\delta \le (K / (\lambda\mu))^{m+1}\,\delta$ against arbitrary ambient rivals $M' \in \mathcal{M}(\mathsf{s}, \lambda)$, and satisfying all three natural repairs of (c): joint $(\theta, u)$ excluded measure $\le m S \mu \le S^2 \mu$, split $(\mu_u, \mu_\theta)$ margins, and utility-dependent slice bounds.
3. **Unavoidable depth dependence of $(a, b)$ (Theorem 3):** On the directed $m$-chain (inside the literal solvable regime $|\mathbf{Z} \setminus \mathbf{O}| = 1$), any valid solution with exponents $(a, b)$ must satisfy $(m - 1)\ln 3 - \ln 24 \le a \ln(24 m^2) + \frac{a}{b}\ln 48 + \frac{a^2}{b}\ln(2m + 1)$, proving $\max(a, a^2 / b) = \Omega(m / \log m)$ and ruling out $m$-independent exponents.

## Reproduce the checks

Run in a Lean 4.33.0 project with mathlib v4.33.0:

```sh
lake env lean --trust=0 EffectiveGenericity.lean
```

Run the exact rational and numerical verification suite (Python 3 standard library only):

```sh
python3 verify_effective_genericity.py
```

## Verified Lean 4.33.0 endpoints (`EffectiveGenericity.lean`)

All 18 audited theorems compile under `lake env lean --trust=0` with zero `sorry`, zero warnings, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Core model:** `sum_prob_eq_one` (exact normalization of factorized interventional distributions on arbitrary DAGs).
- **Theorem 1, Part I (Impossibility for $|\mathbf{Z} \setminus \mathbf{O}| \ge 2$):** `same_graph_collision`, `continuous_o24_impossibility`, `power_rate_vanishes`.
- **Theorem 1, Part II & Theorem 2 (Positive resolution & measure bounds):** `regret_to_delta_bound`, `global_ident_and_modulus`, `repaired_o24_ident_and_modulus`, `literal_o24_single_hidden`, `modulus_le_power`, `edgeless_above_one_third`, `edge_poly_count_le`, `volume_linear_strip_le`, `volume_union_linear_strips_le`.
- **Theorem 3 (Unavoidable depth dependence on the $m$-chain):** `chain_volume_lower_bound`, `share_policy_of_delta_close`, `chain_delta_sensitivity`, `chain_exponent_log_bound`, `no_m_independent_exponents`.
