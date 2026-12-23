# MAIS-O88: Complete Multi-Regime Characterization of the Reinforcement-Learning Misgeneralization Curve

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Contents

- [`PROOF_NOTE.md`](PROOF_NOTE.md) — Complete analytical, formal, and numerical resolution of [MAIS-A8, Problem 6.3](https://github.com/Math-for-AI-Safety/MAIS) (`MAIS-O88`), characterizing the first-competence hitting probability $U(\varepsilon) = \mathbb{P}(\tau_\delta < \infty)$ and proxy-misgeneralization curve $V(\varepsilon) = \mathbb{P}(\tau_\delta < \infty,\, f_{\theta_{\tau_\delta}}(x_{\mathrm a}(s^*)) > 0)$ (plus budget-truncated curves $U_K, V_K$) across the full parameter space $(\varepsilon, m, \sigma, L, \delta, \eta)$:
  1. **Zero-diversity exact classification & computability (Theorem 1):** Pathwise probe monotonicity, exact fair-walk failure barrier $F_0(L)$, dead-unit quotient invariance, fixed-point spectral-gap exclusion of nonrecruited forever-live orbits, and sharp finite-width envelopes.
  2. **Inverse-diversity upward jump at $\varepsilon = 0^+$ (Theorem 2):** Explicit open onset box at fixed $z_* = b_*/(4L)$ for all $L \ge 4$, proving $\liminf_{\varepsilon \downarrow 0} V(\varepsilon) > V(0)$ and $\liminf_{\varepsilon \downarrow 0} U(\varepsilon) > U(0)$ on the exact $1/\varepsilon$ reopening clock.
  3. **Exact width-1 / width-2 / width-3 support cutoffs (Theorem 3):** Exact linear-in-$\varepsilon$ cutoff $D(L, \varepsilon)$ and concave $\Theta_L(\varepsilon)$ semialgebraic positive-probe cutoffs $D_2(L, \varepsilon) \le D(L, \varepsilon) < D_1(L, \varepsilon)$: at width $m = 1$, no hits at or below $\delta \le D$ ($U(\varepsilon) > 0 \iff \delta > D$) and no proxy hits at or below $\delta \le D_1$ ($V(\varepsilon) > 0 \iff \delta > D_1$); at width $m = 2$, convexity obstruction $D_2(L, \varepsilon)$ gives $V(\varepsilon) > 0 \iff \delta > D_2$ while $U(\varepsilon) > 0$ for all $\delta \in (0, \tfrac12)$; and at every width $m \ge 3$, both $U(\varepsilon) > 0$ and $V(\varepsilon) > 0$ for every $\delta \in (0, \tfrac12)$ and $\varepsilon \in (0, 1]$ (with trained proxy floor $\ge c'\delta^{C'}$ for small $\delta$).
  4. **Path-margin learning basin and polynomial first-hit scaling (Theorem 4):** Persistent separating-basin hitting mass at fixed $\varepsilon > 0$ with $\tau_\delta = \delta^{-1 + o(1)}$, $\|\theta_{\tau_\delta}\|^2 = \Theta(\log(1/\delta))$, and negative probe drift.
  5. **Wide-network exact limit & joint $(m, \delta)$ phase transition (Theorems 5–6):** Deterministic sub-$\exp(\sqrt{m})$ training freeze via exact Bellman Lipschitz coupling, convergence of $(U_{T_m}, V_{T_m})$ to the exact arc-cosine Gaussian step function $(P_{U\infty}, P_{V\infty})$ with primary cliff at $\varepsilon^*(\delta, L) = \frac{2(L+1)}{L-1}\delta$, and sharp non-commutativity between $\log(1/\delta) \ll \sqrt{m}$ and $\log(1/\delta) \gg \sqrt{m}$.
- [`MAIS_O88.lean`](MAIS_O88.lean) — Machine-checked Lean 4.33.0 formalization (**275 theorems, 330 declarations**, zero `sorry`, zero errors/warnings, standard axioms `{propext, Classical.choice, Quot.sound}` only) covering the exact DP policy-gradient theorem (`hasDerivAt_retCoin_logit`), strict logit-gradient sign and exponential decay (`logitGradCoin_pos_below`, `logitGradCoin_neg_above`, `sum_abs_logitGradCoin_le`), failed-path avoidance bounds and exact always-right cliff (`always_right_fail_exact`, `always_right_cliff_iff`), coin-minus-player drift and zero-diversity probe monotonicity (`step_coin_minus_player`, `zero_div_probe_mono`, `zero_div_no_recruitment_le_fair`), dead-unit invariance and spectral-gap cone exclusion (`dead_units_invariance`, `jacobian_block_spectral_gap`, `unstable_cone_trapped_unique`), the all-$L \ge 4$ onset box (`onset_box_initial_gates`, `onset_box_precrossing_step`, `onset_box_postcrossing_recruitment`), the width-1/2/3 support cutoffs (`cutoffD_pos`, `nonneg_above_fail_ge_D`, `width1_positive_probe_witness`, `width2_convexity_obstruction`, `width3_arbitrary_precision_positive_probe`), and the deterministic wide-network coupling and freeze theorem (`single_policy_coupling_bound`, `wide_step_norm_and_logit_bound`, `wide_freeze_theorem`).
- [`verify_o88.cpp`](verify_o88.cpp) — Self-contained C++20/OpenMP verification suite reproducing all exact DP self-tests (against the $2^8$-path exhaustive tree at $L = 4$ and finite differences at $L = 8$) and generating the six data tables in this directory:
  - [`o88_constants.tsv`](o88_constants.tsv) — Exact structural constants $F_0(L)$, $F_{\mathrm{fair}}(L, 1)$, $D/\varepsilon$, $\frac{L-1}{2(L+1)}$, and $\varepsilon^*(\delta, L)$ for $L \in \{4, 5, 6, 8, 12, 16\}$.
  - [`o88_onset_witness.tsv`](o88_onset_witness.tsv) — Exact $1/\varepsilon$ gate-reopening and hitting clock for the onset witness at $L = 4, 8$.
  - [`o88_panel_widths.tsv`](o88_panel_widths.tsv) — Paired Gaussian trajectories across $m \in \{1, 2, 3, 8\}$ ($N = 2048$, $K \le 8192$).
  - [`o88_panel_deltas.tsv`](o88_panel_deltas.tsv) — Tolerance-cliff scaling across $\delta \in \{0.005, 0.02, 0.05, 0.10\}$ ($L = 4, m = 8, N = 1024$).
  - [`o88_wide_limit.tsv`](o88_wide_limit.tsv) — Exact $m \to \infty$ Gaussian step curves $(P_{U\infty}, P_{V\infty})$ via 80-bit `long double` Cholesky of the arc-cosine Gram matrix ($2\times 10^6$ draws at $L = 4$; $10^6$ draws at $L = 8$).
  - [`o88_basin_scaling.tsv`](o88_basin_scaling.tsv) — Path-margin basin scaling ($\tau_\delta$, $\|\theta_{\tau_\delta}\|^2$, and probe logit vs. $\delta \in [10^{-5}, 10^{-1}]$).

## Verification

From a Lean 4.33.0 Mathlib workspace:

```bash
lake env lean --trust=0 /absolute/path/to/MAIS_O88.lean
```

And to rebuild and run the numerical verification suite:

```bash
g++ -std=c++20 -O3 -march=native -fopenmp verify_o88.cpp -o verify_o88
./verify_o88 .
```

Expected result: Lean exits with code `0`, zero errors and zero warnings, using only standard axioms `{propext, Classical.choice, Quot.sound}`; `verify_o88` passes all tree and finite-difference self-tests (errors $< 10^{-14}$ and $< 10^{-10}$) and regenerates all six `.tsv` files.
