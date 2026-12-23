# MAIS-O61: Complete Pilot Measurement, Audit, and Structural Theory of Representation Selection

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## Executive Summary

We deliver a complete, self-contained resolution of **MAIS-O61** (`MAIS-A5`, Problem 6.3) across four layers:

1. **Prescribed 24-configuration $\times$ 100-seed float64 pilot (2,400 runs, independent seeds across configurations):** All configurations ($G \in \{C_5, S_3\}$, $\sigma \in \{x^2, \mathrm{ReLU}\}$ with $\mathrm{ReLU}'(0)=0$, $m \in \{2, 8\}$, $\tau = |G|^{-1/2}$, $\lambda \in \{0, 10^{-4}, 10^{-2}\}$, full multiplication table, full-batch Adam with $\eta = 10^{-3}, \beta_1 = 0.9, \beta_2 = 0.999, \epsilon = 10^{-8}$, up to $2 \cdot 10^4$ updates) were executed in IEEE-754 `float64` with full checkpoints, seed manifest, per-seed observables ($K_{0.005}$, $N_{0.05}$, $\nu_{[\rho],0.05}$), both strict and clamped relative stopping conventions, and pointwise 95% Wilson, exact Clopper–Pearson, and simultaneous 95% Goodman multinomial confidence intervals.
2. **High-precision extensions (29,400 additional float64 runs):**
   - **1,000-seed calibration** across all 24 configurations (24,000 runs), shrinking confidence interval half-widths by $\sqrt{10} \approx 3.16\times$ and testing exact $\mathrm{Out}(C_5)$ frequency-swap invariance.
   - **$10\times$ extended-horizon study** ($2 \cdot 10^5$ updates on all 2,400 prescribed seeds), exposing a sharp separation between strict and clamped relative stopping at $\lambda = 0$ and proving persistence of ReLU nonconvergence at $\lambda > 0$.
   - **Continuous-time RK4 gradient-flow benchmark** on the $C_5$ width-2 quadratic foothold (3,000 runs across $\lambda \in \{0, 10^{-4}, 10^{-2}\}$ and $\tau \in \{5^{-1/2}, 1\}$), bridging MAIS-O61 directly to MAIS-O59.
3. **Independent audit of GitHub Issue #46:** We replayed the upstream unscreened pilot's reference trajectories from scratch in pure C `float64` (parameter agreement $9.3 \times 10^{-15}$ to $2.9 \times 10^{-7}$), confirmed its core observables, and identified three concrete methodological gaps that our bundle resolves: (i) zero-logit `argmax` tie-breaking inflated reported width-2 ReLU mean accuracy by $+8$ to $+11$ percentage points on all-inactive table entries; (ii) pairing initializations across activations/decays induced 78/100 cross-activation key-set correlation at $(S_3, m=2, \lambda=10^{-2})$; and (iii) clamping relative stopping denominators at $1$ hides $\lambda = 0$ ray divergence at longer horizons.
4. **Formal mathematical theory verified in Lean 4.33.0 (`MAIS_O61.lean`, 43 theorems, `--trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only):** We prove four exact theorem families explaining the observed phenomena:
   - **Theorem 1 (Finite-Step Full-Batch Adam Automorphism Equivariance):** Extends `MAIS-A5` Proposition 4.4 from continuous quadratic gradient flow to discrete full-batch Adam (with arbitrary $\sigma$, including $\mathrm{ReLU}$ with $\mathrm{ReLU}'(0)=0$) and both relative stopping rules.
   - **Theorem 2 (Universal Width-2 ReLU Ferrers Ceiling):** For every finite group $G$ of order $n \ge 2$, no width-2 ReLU network can classify more than $n^2 - \lfloor n/2 \rfloor \lceil n/2 \rceil$ entries strictly ($19/25 = 76\%$ on $C_5$, $27/36 = 75\%$ on $S_3$; $100\%$ accuracy is impossible for every $|G| \ge 2$).
   - **Theorem 3 (Exact $C_5$ & $S_3$ Representation Algebra & Observable Bounds):** Exact character orthogonality in $L^2(G^3)$, $S_3$ isotypic projector Pythagoras decomposition, shift invariance, Bessel bound $\sum b_{[\rho]}^2 \le 1$, $|K_\varepsilon| \le \varepsilon^{-2}$, and purity mutual exclusivity for $\delta < 1/2$.
   - **Theorem 4 (Pilot Dynamical & Spectral Obstructions):** Unattained $\lambda = 0$ infimum and negative quadratic radial derivative at every strict classifier; exact $\lambda > 0$ stationary-point conservation laws ($\sum_c w_i(c) = 0$, $\sum_a u_i(a) = \sum_b v_i(b)$, $\|u_i\|^2 + \|v_i\|^2 = 2\|w_i\|^2$ for $x^2$ and $\|w_i\|^2$ for ReLU); zero character correlation of everywhere-active ReLU neurons; exact $b_{[\rho_k]}^2 \le 1/9$ ceiling for single pure quadratic neurons on $C_5$; exact 1D fixed-step Adam kink-chattering obstruction; and diverging-ray relative-step lower bound ($t > 10^7$ required for $\mathrm{tol}=10^{-7}$).

---

## 1. Exact Protocol, Conventions, and Observables

All definitions match `MAIS-A5` (Definitions 3.1, 3.2, 4.1, 4.2, 4.3, and Problem 6.3) and are recorded in `experiment_config.json`:

- **Groups and multiplication tables:**
  - $C_5 = \mathbb{Z}/5\mathbb{Z}$ with $(a, b) \mapsto (a + b) \bmod 5$. Conjugation classes of nontrivial irreducibles: $\mathcal{R}(C_5) = \{\text{frequency\_1}, \text{frequency\_2}\}$ where $\text{frequency\_1} = \{\rho_1, \rho_4\}$ and $\text{frequency\_2} = \{\rho_2, \rho_3\}$, each with rank-2 real isotypic projector $P_k(g,h) = \frac{2}{5}\cos(2\pi k(g-h)/5)$.
  - $S_3$ indexed by the 6 permutations of $(0,1,2)$ in lexicographic order with composition $(p \cdot q)(k) = p(q(k))$. Conjugation classes: $\mathcal{R}(S_3) = \{\text{sign}, \text{standard}\}$ with characters $\chi_{\mathrm{sgn}}(p) = (-1)^{\mathrm{inv}(p)}$ and $\chi_{\mathrm{std}}(p) = \mathrm{fix}(p) - 1$, and real isotypic projectors $P_{\mathrm{sgn}}(g,h) = \frac{1}{6}\chi_{\mathrm{sgn}}(g)\chi_{\mathrm{sgn}}(h)$ (rank 1) and $P_{\mathrm{std}} = I - \frac{1}{6}\mathbf{1}\mathbf{1}^\top - P_{\mathrm{sgn}}$ (rank 4).
- **Architecture & objective:** $f_\theta(a,b)(c) = \sum_{i=1}^m \sigma(u_i(a) + v_i(b)) w_i(c)$ with $\sigma \in \{x^2, \mathrm{ReLU}\}$ ($\mathrm{ReLU}'(0)=0$), widths $m \in \{2, 8\}$, and penalized loss
  $$L_\lambda(\theta) = \frac{1}{|G|^2}\sum_{(a,b)\in G^2}\Bigl(\log\sum_{c\in G} e^{f_\theta(a,b)(c)} - f_\theta(a,b)(ab)\Bigr) + \lambda\|\theta\|_2^2, \qquad \lambda \in \{0, 10^{-4}, 10^{-2}\}.$$
- **Initialization & seeds:** Independent $\mathcal{N}(0, |G|^{-1})$ coordinates ($\tau = |G|^{-1/2}$) generated via NumPy `PCG64` `SeedSequence([20261221, group_idx, act_idx, width, wd_idx, seed])` for `seed = 0..99`. Every configuration receives an independent 100-seed sample (`results/seeds.csv`).
- **Optimizer & stopping conventions:** Full-batch Adam in IEEE-754 `float64` ($\eta = 10^{-3}, \beta_1 = 0.9, \beta_2 = 0.999, \epsilon = 10^{-8}$) for at most $2 \cdot 10^4$ updates. We track both relative-change conventions simultaneously on every trajectory:
  - **Strict relative:** $|L_t - L_{t-1}|/|L_{t-1}| < 10^{-7}$ and $\|\theta_t - \theta_{t-1}\|_2/\|\theta_{t-1}\|_2 < 10^{-7}$ for 500 consecutive updates.
  - **Clamped relative (as in Issue #46):** denominators $\max(1, |L_{t-1}|)$ and $\max(1, \|\theta_{t-1}\|_2)$ for 500 consecutive updates.
- **Observables & accuracy convention:** Exact `MAIS-A5` $K_{0.005}$ (threshold $0.005$ on $b_{[\rho]} = \sqrt{\sum_{\rho'\in[\rho]} |\beta_{\rho'}|^2}$), $N_{0.05}$ (least cardinality capturing $95\%$ of total character mass $\sum_{[\rho]} b_{[\rho]}^2$; $0$ if total mass is $0$), and $\nu_{[\rho],0.05}$ (fraction of neurons with $E_i > 0$ and $\ge 95\%$ centered weight energy in $\Pi_{[\rho]}$). Accuracy uses **strict unique argmax** (ties among maximum logits, such as all-zero logits from inactive ReLU entries, count as incorrect).
- **Confidence intervals:** For every key-set probability and same-frequency probability we publish three 95% intervals in `results/key_set_probabilities.csv` and `results/summary.csv`: pointwise Wilson, exact Clopper–Pearson, and simultaneous 95% Goodman multinomial intervals (Bonferroni-adjusted across the 4 subsets of $\mathcal{R}(G)$).

---

## 2. Prescribed Pilot Results (24 Configurations $\times$ 100 Independent Seeds)

At the prescribed $2 \cdot 10^4$-update horizon, strict and clamped relative stopping produce **identical** convergence counts on all 24 configurations (**475/2,400 converged, 1,925/2,400 nonconvergent**, and **0/2,400** key-set differences between stopping conventions). Every ReLU run (1,200/1,200) and every $\lambda = 0$ run (800/800) reaches $2 \cdot 10^4$ updates without triggering either stopping rule.

### Table 1: Prescribed 100-seed summary across all 24 configurations

| Group | Act | $m$ | $\lambda$ | Conv / Nonconv | Acc $=1$ | Mean Acc | Max Acc | Mean Char Mass | Mean $N_{0.05}$ | Mean $\nu_1$ | Mean $\nu_2$ | Same-Class Pure |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $C_5$ | $x^2$ | 2 | 0 | 0 / 100 | 58 | 0.897 | 1.000 | 0.190 | 1.31 | 0.175 | 0.140 | 22 |
| $C_5$ | $x^2$ | 2 | $10^{-4}$ | 8 / 92 | 49 | 0.836 | 1.000 | 0.166 | 1.48 | 0.050 | 0.075 | 8 |
| $C_5$ | $x^2$ | 2 | $10^{-2}$ | 95 / 5 | 2 | 0.733 | 1.000 | 0.199 | 1.49 | 0.250 | 0.220 | 43 |
| $C_5$ | $x^2$ | 8 | 0 | 0 / 100 | 100 | 1.000 | 1.000 | 0.611 | 1.97 | 0.106 | 0.124 | 0 |
| $C_5$ | $x^2$ | 8 | $10^{-4}$ | 55 / 45 | 100 | 1.000 | 1.000 | 0.792 | 2.00 | 0.287 | 0.301 | 0 |
| $C_5$ | $x^2$ | 8 | $10^{-2}$ | 77 / 23 | 100 | 1.000 | 1.000 | 0.758 | 2.00 | 0.316 | 0.307 | 0 |
| $C_5$ | ReLU | 2 | 0 | 0 / 100 | 0 | 0.308 | 0.600 | 0.109 | 1.42 | 0.015 | 0.010 | 1 |
| $C_5$ | ReLU | 2 | $10^{-4}$ | 0 / 100 | 0 | 0.308 | 0.600 | 0.107 | 1.50 | 0.000 | 0.005 | 0 |
| $C_5$ | ReLU | 2 | $10^{-2}$ | 0 / 100 | 0 | 0.218 | 0.320 | 0.110 | 1.48 | 0.125 | 0.060 | 3 |
| $C_5$ | ReLU | 8 | 0 | 0 / 100 | 55 | 0.977 | 1.000 | 0.452 | 1.95 | 0.043 | 0.056 | 0 |
| $C_5$ | ReLU | 8 | $10^{-4}$ | 0 / 100 | 84 | 0.990 | 1.000 | 0.591 | 1.85 | 0.104 | 0.089 | 0 |
| $C_5$ | ReLU | 8 | $10^{-2}$ | 0 / 100 | 16 | 0.902 | 1.000 | 0.569 | 1.86 | 0.203 | 0.177 | 0 |
| $S_3$ | $x^2$ | 2 | 0 | 0 / 100 | 28 | 0.874 | 1.000 | 0.106 | 1.25 | 0.000 | 0.645 | 55 |
| $S_3$ | $x^2$ | 2 | $10^{-4}$ | 0 / 100 | 30 | 0.883 | 1.000 | 0.122 | 1.29 | 0.000 | 0.645 | 49 |
| $S_3$ | $x^2$ | 2 | $10^{-2}$ | 90 / 10 | 0 | 0.615 | 0.778 | 0.244 | 1.35 | 0.095 | 0.580 | 63 |
| $S_3$ | $x^2$ | 8 | 0 | 0 / 100 | 100 | 1.000 | 1.000 | 0.590 | 1.86 | 0.084 | 0.599 | 2 |
| $S_3$ | $x^2$ | 8 | $10^{-4}$ | 76 / 24 | 100 | 1.000 | 1.000 | 0.733 | 1.85 | 0.139 | 0.689 | 8 |
| $S_3$ | $x^2$ | 8 | $10^{-2}$ | 74 / 26 | 100 | 1.000 | 1.000 | 0.718 | 1.94 | 0.154 | 0.610 | 2 |
| $S_3$ | ReLU | 2 | 0 | 0 / 100 | 0 | 0.244 | 0.389 | 0.069 | 1.28 | 0.105 | 0.555 | 42 |
| $S_3$ | ReLU | 2 | $10^{-4}$ | 0 / 100 | 0 | 0.241 | 0.417 | 0.094 | 1.26 | 0.000 | 0.565 | 39 |
| $S_3$ | ReLU | 2 | $10^{-2}$ | 0 / 100 | 0 | 0.197 | 0.278 | 0.138 | 1.28 | 0.195 | 0.790 | 67 |
| $S_3$ | ReLU | 8 | 0 | 0 / 100 | 47 | 0.976 | 1.000 | 0.372 | 1.81 | 0.033 | 0.421 | 0 |
| $S_3$ | ReLU | 8 | $10^{-4}$ | 0 / 100 | 75 | 0.991 | 1.000 | 0.451 | 1.75 | 0.091 | 0.555 | 6 |
| $S_3$ | ReLU | 8 | $10^{-2}$ | 0 / 100 | 2 | 0.823 | 1.000 | 0.448 | 1.89 | 0.211 | 0.736 | 11 |

Here $(\nu_1, \nu_2) = (\nu_{\mathrm{freq}_1, 0.05}, \nu_{\mathrm{freq}_2, 0.05})$ on $C_5$ and $(\nu_{\mathrm{sgn}, 0.05}, \nu_{\mathrm{std}, 0.05})$ on $S_3$.

### Table 2: Prescribed 100-seed key-set probabilities with pointwise 95% Wilson and simultaneous 95% Goodman intervals

Empty key sets occurred in `0/100` runs across all 24 configurations (pointwise 95% Wilson `[0.000, 0.037]`, exact Clopper–Pearson `[0.000, 0.036]`, simultaneous 95% Goodman `[0.000, 0.059]`). Full exact Clopper–Pearson intervals for all 96 cells are stored in `results/key_set_probabilities.csv`.

| Group | Act | $m$ | $\lambda$ | Class 1 only (`freq_1` / `sign`) | Class 2 only (`freq_2` / `std`) | Both classes |
|---|---|---:|---:|---|---|---|
| $C_5$ | $x^2$ | 2 | 0 | 28/100 `[0.201,0.375]` (G:`[0.183,0.402]`) | 19/100 `[0.125,0.278]` (G:`[0.111,0.305]`) | 53/100 `[0.433,0.625]` (G:`[0.407,0.649]`) |
| $C_5$ | $x^2$ | 2 | $10^{-4}$ | 18/100 `[0.117,0.267]` (G:`[0.104,0.294]`) | 20/100 `[0.133,0.289]` (G:`[0.119,0.316]`) | 62/100 `[0.522,0.709]` (G:`[0.495,0.731]`) |
| $C_5$ | $x^2$ | 2 | $10^{-2}$ | 28/100 `[0.201,0.375]` (G:`[0.183,0.402]`) | 23/100 `[0.158,0.322]` (G:`[0.143,0.349]`) | 49/100 `[0.394,0.587]` (G:`[0.369,0.612]`) |
| $C_5$ | $x^2$ | 8 | $0, 10^{-4}, 10^{-2}$ | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 100/100 `[0.963,1.000]` (G:`[0.941,1.000]`) |
| $C_5$ | ReLU | 2 | 0 | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 100/100 `[0.963,1.000]` (G:`[0.941,1.000]`) |
| $C_5$ | ReLU | 2 | $10^{-4}$ | 1/100 `[0.002,0.054]` (G:`[0.001,0.076]`) | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 99/100 `[0.946,0.998]` (G:`[0.924,0.999]`) |
| $C_5$ | ReLU | 2 | $10^{-2}$ | 4/100 `[0.016,0.098]` (G:`[0.012,0.122]`) | 2/100 `[0.006,0.070]` (G:`[0.004,0.092]`) | 94/100 `[0.875,0.972]` (G:`[0.851,0.977]`) |
| $C_5$ | ReLU | 8 | $0, 10^{-4}, 10^{-2}$ | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 100/100 `[0.963,1.000]` (G:`[0.941,1.000]`) |
| $S_3$ | $x^2$ | 2 | 0 | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 60/100 `[0.502,0.691]` (G:`[0.475,0.713]`) | 40/100 `[0.309,0.498]` (G:`[0.287,0.525]`) |
| $S_3$ | $x^2$ | 2 | $10^{-4}$ | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 50/100 `[0.404,0.596]` (G:`[0.379,0.621]`) | 50/100 `[0.404,0.596]` (G:`[0.379,0.621]`) |
| $S_3$ | $x^2$ | 2 | $10^{-2}$ | 7/100 `[0.034,0.137]` (G:`[0.028,0.162]`) | 58/100 `[0.482,0.672]` (G:`[0.456,0.695]`) | 35/100 `[0.264,0.447]` (G:`[0.243,0.475]`) |
| $S_3$ | $x^2$ | 8 | 0 | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 3/100 `[0.010,0.085]` (G:`[0.008,0.107]`) | 97/100 `[0.915,0.990]` (G:`[0.893,0.992]`) |
| $S_3$ | $x^2$ | 8 | $10^{-4}$ | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 9/100 `[0.048,0.162]` (G:`[0.041,0.187]`) | 91/100 `[0.838,0.952]` (G:`[0.813,0.959]`) |
| $S_3$ | $x^2$ | 8 | $10^{-2}$ | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 3/100 `[0.010,0.085]` (G:`[0.008,0.107]`) | 97/100 `[0.915,0.990]` (G:`[0.893,0.992]`) |
| $S_3$ | ReLU | 2 | 0 | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 41/100 `[0.319,0.508]` (G:`[0.296,0.535]`) | 59/100 `[0.492,0.681]` (G:`[0.465,0.704]`) |
| $S_3$ | ReLU | 2 | $10^{-4}$ | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 32/100 `[0.237,0.417]` (G:`[0.217,0.444]`) | 68/100 `[0.583,0.763]` (G:`[0.556,0.783]`) |
| $S_3$ | ReLU | 2 | $10^{-2}$ | 3/100 `[0.010,0.085]` (G:`[0.008,0.107]`) | 64/100 `[0.542,0.727]` (G:`[0.515,0.748]`) | 33/100 `[0.246,0.427]` (G:`[0.226,0.454]`) |
| $S_3$ | ReLU | 8 | 0 | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 1/100 `[0.002,0.054]` (G:`[0.001,0.076]`) | 99/100 `[0.946,0.998]` (G:`[0.924,0.999]`) |
| $S_3$ | ReLU | 8 | $10^{-4}$ | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 2/100 `[0.006,0.070]` (G:`[0.004,0.092]`) | 98/100 `[0.930,0.994]` (G:`[0.908,0.996]`) |
| $S_3$ | ReLU | 8 | $10^{-2}$ | 0/100 `[0.000,0.037]` (G:`[0.000,0.059]`) | 11/100 `[0.063,0.186]` (G:`[0.054,0.212]`) | 89/100 `[0.814,0.937]` (G:`[0.788,0.946]`) |

---

## 3. High-Precision Calibration (1,000 Seeds), Extended Horizon ($2 \cdot 10^5$), Gradient Flow, and Audit of Issue #46

### 3.1 High-precision 1,000-seed calibration (`results/summary_1000seeds.csv`, 24,000 runs)

Running 1,000 independent seeds per configuration sharpens every confidence interval by $3.16\times$ and uncovers fine structure invisible at $n = 100$:

- **$C_5$ width-2 quadratic same-frequency purity & exact $\mathrm{Out}(C_5)$ balance:**
  - $\lambda = 0$: same-frequency purity $= \mathbf{0.156}$ (`[0.135, 0.180]`), key sets `{freq_1}` $= 0.196$, `{freq_2}` $= 0.215$ (exact binomial $p = 0.37$, matching Theorem 1's exact invariance), `{both}` $= 0.589$.
  - $\lambda = 10^{-4}$: same-frequency purity $= \mathbf{0.112}$ (`[0.094, 0.133]`), key sets `0.208 / 0.219 / 0.573`.
  - $\lambda = 10^{-2}$: same-frequency purity $= \mathbf{0.435}$ (`[0.405, 0.466]`), key sets `0.289 / 0.283 / 0.428`, while only `17/1000` (`1.7%`) reach perfect classification.
- **$C_5$ width-8 quadratic rare single-frequency tail:** At $\lambda = 10^{-4}$ and $\lambda = 10^{-2}$, `1/1000` seeds each drop one frequency below $\varepsilon = 0.005$ (`{both} = 0.999`), showing that single-frequency output key sets remain positive-probability even at width 8.
- **$S_3$ width-8 monotone decay shift toward `{standard}`-only key sets:** Across $\lambda \in \{0, 10^{-4}, 10^{-2}\}$, $\mathbb{P}(K_{0.005} = \{\mathrm{std}\})$ rises monotonically for quadratic (`0.035 -> 0.061 -> 0.086`) and jumps sharply at $\lambda = 10^{-2}$ for ReLU (`0.021 -> 0.020 -> 0.146`), while `sign` never appears alone at width 8 (`0/6000`).

### 3.2 Extended horizon ($2 \cdot 10^5$ updates, `results/extended_200k_summary.csv`)

Extending the 2,400 prescribed runs $10\times$ to $2 \cdot 10^5$ updates reveals two fundamental effects:

1. **Sharp strict-vs-clamped stopping divergence at $\lambda = 0$:** At $T = 2 \cdot 10^5$, clamped stopping (`|ΔL|/max(1,|L|)`) declares **100/100** convergence on $(C_5, x^2, m=8, \lambda=0)$ and $(S_3, x^2, m=8, \lambda=0)$ (and `59/100` on $C_5, x^2, m=2$; `30/100` on $S_3, x^2, m=2$), whereas strict relative stopping (`|ΔL|/|L|`) declares **0/100** on width 8 (`1/100` and `2/100` on width 2). Because $L_0(\theta_t) \to 0$ exponentially along diverging rays (Theorem 4a–4b), clamping at $1$ converts relative loss change into absolute loss change and falsely triggers once $L_0 < 10^{-7}$.
2. **Permanent ReLU kink chattering at $\lambda > 0$:** Even after $2 \cdot 10^5$ updates, **0/800** ReLU runs with $\lambda \in \{10^{-4}, 10^{-2}\}$ converge under either stopping rule, with median $\|\nabla L_\lambda\|_2$ stuck at `3.8e-3` to `1.33e-1` and `100%` of trajectories having $\min_{i,a,b} |u_i(a)+v_i(b)| < 10^{-2}$ (explained by Theorems 4d and 4f).

### 3.3 Continuous-time RK4 gradient flow vs. Adam on $C_5$, $x^2$, $m=2$ (`results/gradient_flow_c5_w2_comparison.csv`)

Integrating $\dot\theta = -\nabla L_\lambda(\theta)$ to $t = 5000$ across 500 independent seeds per cell reveals a statistically significant **optimizer gap** at $\lambda = 0$ and strong **initialization-scale dependence** between MAIS-O61 ($\tau = 5^{-1/2}$) and MAIS-O59 ($\tau = 1$):

| Regime | $\lambda$ | Perfect Acc | Mean Char Mass | Mean Pure Frac | Same-Freq Prob (95% Wilson) | Key Sets (`f1` / `f2` / `both`) |
|---|---:|---:|---:|---:|---|---|
| GF $\tau = 5^{-1/2}$ | 0 | 267/500 | 0.177 | 0.253 | **0.228** `[0.193, 0.267]` | 114 / 115 / 271 |
| GF $\tau = 5^{-1/2}$ | $10^{-4}$ | 257/500 | 0.173 | 0.226 | **0.208** `[0.175, 0.246]` | 106 / 120 / 274 |
| GF $\tau = 5^{-1/2}$ | $10^{-2}$ | 6/500 | 0.209 | 0.492 | **0.418** `[0.376, 0.462]` | 147 / 136 / 217 |
| GF $\tau = 1$ (O59) | 0 | 247/500 | 0.177 | 0.160 | **0.124** `[0.098, 0.156]` | 83 / 98 / 319 |
| GF $\tau = 1$ (O59) | $10^{-4}$ | 276/500 | 0.183 | 0.175 | **0.152** `[0.123, 0.186]` | 103 / 113 / 284 |
| GF $\tau = 1$ (O59) | $10^{-2}$ | 15/500 | 0.222 | 0.530 | **0.454** `[0.411, 0.498]` | 161 / 153 / 186 |

At $\lambda = 0, \tau = 5^{-1/2}$, gradient flow yields same-frequency purity `0.228` vs. Adam's `0.156` ($z = 3.4, p < 7\times 10^{-4}$), and raising $\tau$ from $5^{-1/2}$ to $1$ cuts gradient-flow same-frequency purity from `0.228` to `0.124` ($z = 4.3, p < 2\times 10^{-5}$). At $\lambda = 10^{-2}$, Adam (`0.435`) and gradient flow (`0.418`–`0.454`) align closely because weight decay anchors finite critical points.

### 3.4 Independent Audit of GitHub Issue #46

Replaying the four reference seed-17 width-8 $\lambda = 10^{-4}$ trajectories of Issue #46 from its documented initializations in our standalone C `float64` engine reproduces its saved GPU checkpoints to relative parameter difference `9.31e-15` ($S_3, x^2$), `1.88e-13` ($C_5, \mathrm{ReLU}$), `6.04e-10` ($S_3, \mathrm{ReLU}$), and `2.86e-7` ($C_5, x^2$). Our audit identifies three concrete methodological corrections addressed by the present bundle:

1. **Zero-logit `argmax` tie-breaking inflation on width-2 ReLU:** In Issue #46's width-2 ReLU checkpoints, `36.1%–51.0%` of multiplication-table entries have both neurons inactive (`u_i(a)+v_i(b) <= 0`), yielding identically zero logits `(0,...,0)`. Raw `argmax` breaks every all-zero tie to class index `0`, inflating reported mean accuracy by `+0.078` to `+0.107` (e.g., $C_5, \mathrm{ReLU}, m=2, \lambda=0$: Issue #46 reported `0.394` vs. strict unique-argmax `0.291`; $S_3, \mathrm{ReLU}, m=2, \lambda=0$: `0.336` vs. `0.258`).
2. **Paired cross-configuration initializations:** Reusing the same 100 draws across activations and decays produced `78/100` identical key-set outcomes between quadratic and ReLU at $(S_3, m=2, \lambda=10^{-2})$ (exact identical marginal counts `57/38/5`). Our prescribed pilot uses independent seeds per configuration.
3. **Clamped stopping denominator & zero-endpoint Wilson rounding:** Clamped stopping agrees at $2\cdot 10^4$ updates but misclassifies diverging $\lambda=0$ trajectories as converged by $2\cdot 10^5$ updates; and zero-count Wilson lower bounds should clamp to exact `0.0` rather than `3.47e-18`.

---

## 4. Formal Mathematical Theory (Lean 4.33.0 Verified in `MAIS_O61.lean`)

Every theorem below is formally proved in `MAIS_O61.lean` and verified by `lake env lean --trust=0` (43 theorems, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

### Theorem 1: Exact Finite-Step Full-Batch Adam Automorphism Equivariance
*(Lean: `logits_aut_equiv`, `ceLoss_aut_inv`, `totalLoss_aut_inv`, `lossGrad_aut_equiv`, `adamStep_aut_equiv`, `adamIter_aut_equiv`, `stopping_metrics_aut_inv`, `c5Aut2`.)*

Let $G$ be any finite group, $\alpha \in \mathrm{Aut}(G)$, $m \ge 1$, $\lambda \ge 0$, and $(\sigma, \sigma')$ any activation-derivative pair (in particular $x^2$ with $2x$, and $\mathrm{ReLU}$ with $\mathrm{ReLU}'(0)=0$). Define the coordinate permutation $\theta^\alpha = (u_i \circ \alpha^{-1}, v_i \circ \alpha^{-1}, w_i \circ \alpha^{-1})_{i=1}^m$, extended componentwise to the Adam state $\mathrm{st}^\alpha = (\theta^\alpha, m_1^\alpha, m_2^\alpha)$. Then:
1. $L_\lambda(\theta^\alpha) = L_\lambda(\theta)$ and $\nabla L_\lambda(\theta^\alpha) = (\nabla L_\lambda(\theta))^\alpha$.
2. For every step $T \ge 0$ and all Adam hyperparameters $(\eta, \beta_1, \beta_2, \epsilon)$, $\mathrm{Adam}^T(\mathrm{st}^\alpha) = (\mathrm{Adam}^T(\mathrm{st}))^\alpha$.
3. At every step $t \ge 0$, the loss, parameter norm $\|\theta_t\|_2$, and step displacement $\|\theta_{t+1} - \theta_t\|_2$ are identically invariant under $\alpha$, so both strict and clamped stopping times are $\alpha$-invariant.
4. **Corollary for $C_5$:** Applying $\alpha_2(x) = 2x \pmod 5$ (`c5Aut2`), the exact finite-horizon Adam pilot distributions of $(K_{0.005}, N_{0.05}, \nu_{[\rho],0.05})$ and stopping time are invariant under swapping `frequency_1` and `frequency_2`.

### Theorem 2: Universal Width-2 ReLU Ferrers Accuracy Ceiling
*(Lean: `width2_relu_ray_intervals_disjoint`, `rayParam_cut_to_additive`, `ferrers_mismatch_lower_bound`, `width2_relu_accuracy_ceiling`, `width2_relu_c5_ceiling`, `width2_relu_s3_ceiling`, `width2_relu_no_perfect_classifier`.)*

**Theorem.** For every finite group $G$ of order $n \ge 2$ and every width-2 ReLU parameter $\theta \in ((\mathbb{R}^G)^3)^2$, the number of entries $(a, b) \in G^2$ strictly classified as $ab$ satisfies
$$\#\{(a,b) \in G^2 : \forall c \neq ab,\; f_\theta(a,b)(c) < f_\theta(a,b)(ab)\} \;\le\; n^2 - \lfloor n/2 \rfloor \lceil n/2 \rceil.$$
In particular:
- On $C_5$ ($n = 5$): strict accuracy is at most **$19/25 = 76\%$** (`width2_relu_c5_ceiling`).
- On $S_3$ ($n = 6$): strict accuracy is at most **$27/36 = 75\%$** (`width2_relu_s3_ceiling`).
- For every finite group $G$ with $|G| \ge 2$, **$100\%$ strict accuracy is impossible** for any width-2 ReLU network (`width2_relu_no_perfect_classifier`), directly explaining the `0/6000` perfect-accuracy count across all width-2 ReLU runs.

*Proof sketch.* Every strictly classified entry $(a,b)$ has $h_0(a,b) + h_1(a,b) > 0$, defining a normalized ray angle $t(a,b) = h_1/(h_0 + h_1) \in [0, 1]$. For distinct winning elements $c_1 \neq c_2$, the affine function $g(t) = (1-t)(w_0(c_1)-w_0(c_2)) + t(w_1(c_1)-w_1(c_2))$ is strictly positive on $c_1$'s winning rays and strictly negative on $c_2$'s, so winning intervals are strictly disjoint. Ordering the $W$ winning classes by ray angle: if $W \le k := \lfloor n/2 \rfloor$, total correct entries are $\le k n \le n^2 - k(n-k)$. If $W > k$, let $L$ be the first $k$ classes, $R = G \setminus L$ ($|R| = n - k$), and pick $\tau \in (0, 1)$ strictly between $\max_L t$ and $\min_R t$. Setting $A(a) = (1-\tau)u_1(a) - \tau u_0(a)$ and $B(b) = (1-\tau)v_1(b) - \tau v_0(b)$, every correctly classified entry in $L$ satisfies $A(a)+B(b) < 0$ and every one in $R$ satisfies $A(a)+B(b) > 0$. Sort $G$ by $A$ and $B$ to form $a_0,\dots,a_{n-1}$ and $b_0,\dots,b_{n-1}$, and let $p = \#\{i : A(a_i) + B(b_i) \le 0\}$. Then $A(a)+B(b) \le 0$ on the entire $p \times p$ block $P \times Q$ and $> 0$ on the entire $(n-p) \times (n-p)$ block $P^c \times Q^c$. Letting $b_{\mathrm{blk}}, c_{\mathrm{blk}}, d_{\mathrm{blk}}$ count $ab \in R$ in $P\times Q$, $P^c\times Q^c$, $P\times Q^c$, the Latin-square row/column sums give $b_{\mathrm{blk}} + d_{\mathrm{blk}} = p(n-k)$ and $c_{\mathrm{blk}} + d_{\mathrm{blk}} = (n-p)(n-k)$, so threshold mismatches are at least
$$b_{\mathrm{blk}} + (n-p)^2 - c_{\mathrm{blk}} = (n-p)^2 + (2p - n)(n-k) = (p-k)^2 + k(n-k) \ge k(n-k). \qquad\square$$

### Theorem 3: Exact $S_3$ & $C_5$ Representation Algebra and Observable Bounds
*(Lean: `s3_char_orthogonality`, `s3_psi_orthogonality`, `s3_projectors_complete`, `s3_projectors_orthogonal_pythagoras`, `char_corr_shift_invariant`, `bessel_finite`, `key_set_card_le_inv_sq`, `purity_mutually_exclusive`.)*

1. On $S_3$, $\langle \psi_{\mathrm{sgn}}, \psi_{\mathrm{sgn}}\rangle = \langle \psi_{\mathrm{std}}, \psi_{\mathrm{std}}\rangle = 216 = |S_3|^3$, $\langle \psi_{\mathrm{sgn}}, \psi_{\mathrm{std}}\rangle = 0$, and the centered weight energy decomposes orthogonally as $\|x^\circ\|^2 = \|P_{\mathrm{sgn}} x^\circ\|^2 + \|P_{\mathrm{std}} x^\circ\|^2$.
2. For any finite group $G$ and zero-sum character $\chi$, adding any per-input shift $s(a,b)$ leaves $\langle \ell, \psi_\chi \rangle$ unchanged.
3. By finite Bessel's inequality, $\sum_{[\rho]} b_{[\rho]}^2 \le 1$ and $|K_\varepsilon| \le \varepsilon^{-2}$.
4. For any $\delta < 1/2$, no neuron can be simultaneously $(\delta, [\rho])$-pure for two distinct classes, so $\sum_{[\rho]} \nu_{[\rho],\delta}(\theta) \le 1$.

### Theorem 4: Dynamical & Spectral Theory Explaining the Pilot Behavior
*(Lean: `ceLoss_pos`, `quad_radial_deriv_neg`, `stationary_w_sum_zero`, `stationary_uv_sum_eq`, `stationary_norm_balance_quad`, `stationary_norm_balance_relu`, `relu_everywhere_active_zero_char_corr`, `pure_single_neuron_char_mass_le_one_ninth`, `pure_single_neuron_char_mass_attains_one_ninth`, `adam_1d_kink_no_fixed_point`, `adam_ray_rel_step_lower_bound`.)*

1. **Unattained $\lambda = 0$ infimum & radial escape:** For every $|G| \ge 2$ and every $\theta$, $L_0(\theta) > 0$. For quadratic activation, every strict classifier satisfies $\langle \theta, \nabla L_0(\theta)\rangle = 3 \sum_{a,b,c} r_{abc} f_\theta(a,b)(c) < 0$, so $\nabla L_0(\theta) \neq 0$ and separable trajectories diverge in norm. Along any ray with step norm $\ge c$ and $\|\theta_t\| \le R_0 + C t$, achieving $\|\Delta\theta_t\|/\|\theta_t\| < \mathrm{tol}$ requires $t > (c/\mathrm{tol} - R_0)/C$ ($t > 10^7$ for $c = C = 10^{-3}, \mathrm{tol} = 10^{-7}$, explaining why 0/800 $\lambda=0$ runs satisfy strict stopping within $2\cdot 10^4$ steps).
2. **Exact $\lambda > 0$ stationary-point conservation laws:** Every stationary point $\nabla L_\lambda(\theta) = 0$ ($\lambda \neq 0$) satisfies $\sum_c w_i(c) = 0$, $\sum_a u_i(a) = \sum_b v_i(b)$, and exact norm balance $\|u_i\|^2 + \|v_i\|^2 = 2\|w_i\|^2$ (quadratic) or $\|u_i\|^2 + \|v_i\|^2 = \|w_i\|^2$ (ReLU, valid everywhere under $\mathrm{ReLU}'(0)=0$ via $x \cdot \mathrm{ReLU}'(x) = \mathrm{ReLU}(x)$). On our 475 converged $\lambda > 0$ quadratic runs, `verify_o61.py` verifies all three invariants to $\le 7.2 \times 10^{-4}$.
3. **Everywhere-active ReLU zero-signal theorem & fixed-step Adam kink chattering:** Any ReLU neuron with $u(a)+v(b) \ge 0$ everywhere on $G^2$ is purely additive in $(a,b)$ and has identically zero inner product with every nontrivial character $\psi_\chi$. Thus every signal-bearing ReLU neuron must cross the kink hyperplanes $u_i(a)+v_i(b)=0$. On any kink with opposite-sign one-sided slopes $a > 0 > b$ and $\mathrm{ReLU}'(0)=0$, the selected subgradient is bounded away from $0$ everywhere, so fixed-step Adam admits **no fixed point** (`adam_1d_kink_no_fixed_point`), explaining the `0/1200` (and `0/800` at $2\cdot 10^5$ updates) convergence rate of ReLU at $\lambda > 0$.
4. **Exact $1/9$ single-neuron pure character-mass ceiling on $C_5$:** Any single pure frequency-$k$ quadratic neuron with bias sum $s = u_0 + v_0$ and Fourier amplitudes $A, B$ satisfies
   $$b_{[\rho_k]}^2 = \frac{\frac{25}{4}A^2 B^2}{25(s^2 + \frac{A^2+B^2}{2})^2 + 25 s^2(A^2+B^2) + \frac{25}{8}(A^4+B^4) + 25 A^2 B^2} \le \frac{1}{9},$$
   with exact equality iff $s = 0$ and $A^2 = B^2 > 0$ (since $\mathrm{den} - 9\cdot\mathrm{num} = 25 s^4 + 50 s^2(A^2+B^2) + \frac{75}{8}(A^2-B^2)^2 \ge 0$), explaining the low character mass (`0.166–0.211`) observed on width-2 $C_5$ quadratic networks even when neurons are pure.



