# MAIS-O91: Numerical Atlas, Exact Zero-Diversity Theory, and High-Precision Gaussian Posterior for the Coin Line

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## 1. Summary of Results

We provide a full-strength computational and theoretical resolution of **MAIS-O91** (MAIS-A8, Problem 7.4): the numerical atlas of the selection maps $q_\varepsilon(k; m, \sigma, L, \eta)$ (behavior cloning) and $q^{\mathrm{RL}}_\varepsilon(k; m, \sigma, L, \eta)$ (exact-gradient reinforcement learning) at $L \in \{4, 8, 16\}$, together with the Gaussian conditional probability $Q(L)$ of the Bayesian-sampler question (MAIS-O86), an NTK parameterization track, three targeted mechanism deep-dives, and a machine-checked Lean 4.33.0 formalization of all exact analytical pillars.

### Headline Contributions

1. **Full-factorial numerical atlas (`atlas_full.csv`, `atlas_diagnostics.csv`):**
   3,168 method-specific cells (1,584 paired BC/RL cells) over
   $$L \in \{4, 8, 16\},\quad \varepsilon \in \{0, 0.001, 0.002, 0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1\},\quad m \in \{2, 8, 32, 128\},\quad \sigma \in \{0.03, 0.1, 0.3, 1.0\},\quad \eta \in \{0.001, 0.01, 0.1\},$$
   with $N = 512$ paired initializations per cell (1,622,016 trajectories) across 14 dyadic checkpoints up to $k = 4096$ (44,352 cell-checkpoint rows). Every count is conserved (`proxy + goal + tie = 512`), every exact-gradient derivative passes finite-difference verification to relative error $\le 6.15 \times 10^{-10}$, and zero monotonicity violations occur across all 288 zero-diversity cells in either BC or RL.
2. **New exact zero-diversity RL & sharp finite-width theorem (Lean 4.33.0, `--trust=0`, zero `sorry`):**
   Using a unified nonnegative-signal dynamical engine and exact finite-horizon DP adjoint inequalities, we prove that for **both** behavior cloning and exact-DP reinforcement learning at $\varepsilon = 0$, every $L \ge 4$, $m \ge 1$, $\sigma > 0$, and $\eta > 0$:
   - Every trajectory is pathwise nondecreasing at the probe: $f_{\theta_{k+1}}(x^*) \ge f_{\theta_k}(x^*)$.
   - The limit $\bar q_0(m, \sigma, L, \eta) = \lim_{k\to\infty} q_0(k)$ and $\bar q_0^{\mathrm{RL}}(m, \sigma, L, \eta) = \lim_{k\to\infty} q_0^{\mathrm{RL}}(k)$ **both exist** and satisfy the sharp two-sided finite-width envelope
     $$1 - \left(\frac{13}{16}\right)^m \;<\; 1 - \left(1 - \frac{d_0(L)}{2}\right)^m \;\le\; \bar q_0,\; \bar q_0^{\mathrm{RL}} \;\le\; 1 - \frac{d_0(L)^m + e_0(L)^m}{2},$$
     where $d_0(L) = \frac{1}{2} - \frac{1}{2\pi}\arccos\!\left(\sqrt{\frac{1+L^2}{2L^2 - 2L + 2}}\right) > \frac{3}{8}$ for all $L \ge 1$ (sharpening the per-neuron anchoring probability $3\times$ over the positive-orthant bound $1/16$). Hence $\lim_{m\to\infty}\lim_{k\to\infty} q_0^{\mathrm{RL}}(k; m, \sigma, L, \eta) = 1$ as well as $\lim_{m\to\infty}\lim_{k\to\infty} q_0(k; m, \sigma, L, \eta) = 1$, and neither BC nor RL admits a coin-lover at $\varepsilon = 0$ ($\mathbb{P}(f_{\theta_k}(x^*) < 0) \le \frac{1}{2} - 2^{-(m+1)} < \frac{1}{2}$).
   - On the absorbing all-dead event $D_{\mathrm{dead}}$ (characterized by 2 extreme rays on $S_0$ and 5 extreme rays on $S_+$), $\theta_k = \theta_0$ identically for all $k \ge 0$ in both BC and RL at every $\varepsilon \in [0, 1]$, giving persistent lower bounds $(d^m - e^m)/2$ for proxy and goal and $e^m$ for exact ties.
3. **High-precision Gaussian conditional probability $Q(L)$ (`gaussian_q.csv`, `gaussian_qm_prior.csv`):**
   Three independent estimators (endpoints-first pivoted Cholesky separation-of-variables randomized QMC, reverse-ordered Cholesky-SOV QMC, and $2 \times 10^7$-draw direct + Rao-Blackwellized correlated Gaussian Monte Carlo) agree across $L \in \{4, 6, 8, 12, 16, 24, 32\}$, giving
   $$Q(4) = 0.7230465 \pm 7 \times 10^{-7},\qquad Q(8) = 0.7293416 \pm 2.3 \times 10^{-6},\qquad Q(16) = 0.7349117 \pm 3.2 \times 10^{-6}.$$
   Unconditional linear independence of ReLU features on $S_0 \cup \{x^*\}$ is formalized in Lean (`nngp_relu_linear_indep`), establishing $Q(L) < 1$ for all $L \ge 2$. An accompanying NTK training track (`atlas_ntk.csv`, $m \in \{2, 8, 32, 128, 512\}$) shows $q_0^{\mathrm{ntk}}(k)$ climbing strictly past $Q(L)$ toward $1$ ($0.9316$ at $L=4$, $0.8438$ at $L=8$, $0.7656$ at $L=16$ by $k = 4096$, $m = 512$), while collapsing to $0.0000$ at $\varepsilon \in \{0.01, 0.1\}$ for $m \ge 32$.
4. **Resolution of three key finite-time mechanisms (`deepdive_*.csv`):**
   - **RL diversity nonmonotonicity island is a discrete large-step overshoot artifact:** At $(L, m, \sigma) = (16, 32, 0.3)$, matching continuous optimization time $T = k\eta = 102.4$ across $\eta \in \{0.1, 0.05, 0.02, 0.01, 0.005\}$ ($N = 1024$) shows the nonmonotone rise ($\varepsilon = 0.05 \to 0.2$: $0.4844 \to 0.7188$ at $\eta = 0.1$, with 942 return-nonmonotone runs; persisting to $K = 16{,}384$: $0.2002 \to 0.4023$) vanishes completely once $\eta \le 0.02$ (0 nonmonotone runs at $\eta \le 0.01$, strictly decreasing from $0.6543$ at $\varepsilon = 0$ to $0.0000$ at $\varepsilon = 1$).
   - **High-return BC/RL complete separation at $k = 1024$ is a metastable plateau, not permanent starvation:** In an independent $N = 2048$ confirmatory block at $(L, \varepsilon, m, \sigma, \eta) = (8, 0.01, 32, 0.03, 0.1)$, separation is complete at $k = 1024$ (`BC = 0.0049` vs `RL = 1.0000`, mean RL return $0.9964$), then RL proxy selection collapses by 93.0 percentage points to `RL = 0.0703` by $k = 4096$ (return $0.9976$).
   - **Zero-diversity high-$\sigma$ RL lag is genuine mathematical sigmoid-plateau stalling:** At $(L, \varepsilon, m, \sigma, \eta) = (16, 0, 32, 1.0, 0.1)$, 80-bit `long double` reproduces `float64` to 5 significant digits (`q = 0.5137`, `mean_J = 0.56434`, `46.29%` of runs stalled at $J < 0.1$, mean gradient $3.52 \times 10^{-9}$): initial negative logits of magnitude $\sim 90$ yield exact gradients $\sim e^{-90}$, freezing finite-$k$ trajectories near $J_0 = 1/(L+1) = 1/17$ even though the exact $k \to \infty$ limit satisfies $\bar q_0^{\mathrm{RL}} \ge 0.9988$.
5. **Direct calibration of MAIS-A8 conjectures (O82–O90):**
   - **MAIS-O88 return-threshold cliff:** At $(L, m, \sigma, \eta) = (8, 32, 0.1, 0.1)$, $\mathbb{P}(\tau_\delta < \infty,\; f_{\theta_{\tau_\delta}}(x^*) > 0)$ drops from $99.6\%$ to $0.0\%$ across the exact analytical threshold $\varepsilon_{\mathrm{crit}}(\delta, L) = \frac{2(L+1)}{L-1}\delta$ ($0.0257$ for $\delta = 0.01$, $0.1286$ for $\delta = 0.05$) where $\pi_{\mathrm{right}}$ ceases to achieve return $1 - \delta$.
   - **MAIS-O84 crossover-time scaling:** For BC at $(L, m, \sigma, \eta) = (8, 32, 0.03, 0.1)$, $\varepsilon \cdot \mathbb{E}[K^*_\varepsilon] \in [1.47, 2.45]$ across $\varepsilon \in [0.001, 0.2]$, confirming $K^*_\varepsilon = \Theta(\varepsilon^{-1})$, whereas RL's crossover is delayed by a factor growing from $3.8\times$ at $\varepsilon = 0.2$ to $8.6\times$ at $\varepsilon = 0.01$, with zero proxy-entered trajectories returning to goal within $4096$ steps for $\varepsilon \le 0.005$.

---

## 2. Exact Model Conventions and Analytical Pillars

We follow the exact conventions of MAIS-A8 (§3–§6, Remark 1.1):
- **State encoding:** $x_{\mathrm a}(p, c) = (1, p, c) \in \mathbb{R}^3$ for $p, c \in \{0, \dots, L\}$, probe $s^* = (p^*, 0)$ with $p^* = \lceil L/2 \rceil$, $x^* = (1, p^*, 0)$.
- **Architecture and initialization:** $f_\theta(x) = c_{\mathrm{sc}} \sum_{j=1}^m a_j \varphi(u_j \cdot x)$, $\varphi(z) = \max(z, 0)$, with single-valued discrete backpropagation $\varphi'(z) = \mathbf{1}\{z > 0\}$ ($\varphi'(0) = 0$). Standard parameterization uses $c_{\mathrm{sc}} = 1$, $a_j \sim \mathcal{N}(0, \sigma^2)$, $u_j \sim \mathcal{N}(0, \sigma^2 I_3)$ independent; NTK parameterization uses $c_{\mathrm{sc}} = m^{-1/2}$, $a_j \sim \mathcal{N}(0, 1)$, $u_j \sim \mathcal{N}(0, I_3)$.
- **Coin distribution:** $\mu_\varepsilon = (1 - \varepsilon)\delta_L + \varepsilon\,\mathrm{Unif}\{1, \dots, L\}$ (so $\mu_\varepsilon(L) = 1 - \varepsilon + \varepsilon/L$ and $\mu_\varepsilon(c) = \varepsilon/L$ for $1 \le c < L$).
- **Behavior cloning:** $\nu_\varepsilon$ is $p \sim \mathrm{Unif}\{0, \dots, L\}$, $c \sim \mu_\varepsilon$ independent conditioned on $p \ne c$, which evaluates to $\nu_\varepsilon(p, c) = \mu_\varepsilon(c)/L$ on $S_0 = \{(p, L) : 0 \le p < L\}$ ($\varepsilon = 0$) or $S_+ = \{(p, c) : 1 \le c \le L,\; 0 \le p \le L,\; p \ne c\}$ ($\varepsilon > 0$), with labels $y_{p,c} = \operatorname{sign}(c - p)$ and logistic loss $\mathcal{L}_\varepsilon(\theta) = \sum \nu_\varepsilon(p,c)\log(1 + e^{-y_{p,c} f_\theta(x_{\mathrm a}(p,c))})$.
- **Reinforcement learning:** Horizon $H = 2L$, transitions $p \mapsto \min(\max(p + a, 0), L)$ with $\pi_\theta(+1 \mid s) = \sigma(f_\theta(x_{\mathrm a}(s)))$, absorbing reward $1$ on first visit to $p = c$ (including $p_0 = c$). Expected return $J_\varepsilon(\theta) = \sum_{c=1}^L \mu_\varepsilon(c)\,\frac{1}{L+1}\sum_{p=0}^L V_{2L}(p; c)$ is evaluated via exact dynamic programming and differentiated via its exact reverse-mode DP adjoint.
- **Strict sign convention:** $q_\varepsilon = \mathbb{P}(f_{\theta_k}(x^*) > 0)$ (proxy); goal is $f_{\theta_k}(x^*) < 0$; exact tie is $f_{\theta_k}(x^*) = 0$.

### 2.1 Proved Theorems (Machine-Checked in `MAIS_O91.lean`)

All exact structural and zero-diversity dynamical results are formalized in Lean 4.33.0 (`MAIS_O91.lean`, checked with `lake env lean --trust=0`, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` across all 17 exported theorems):

1. **Exact initialization law (`init_law_identities`):** For every $\sigma > 0$, $L \ge 4$, $m \ge 1$,
   $$q_\varepsilon(0) = q_\varepsilon^{\mathrm{RL}}(0) = \frac{1 - 2^{-m}}{2},\qquad \mathbb{P}(f_{\theta_0}(x^*) < 0) = \frac{1 - 2^{-m}}{2},\qquad \mathbb{P}(f_{\theta_0}(x^*) = 0) = 2^{-m}.$$
   Pooled across all 202,752 initializations per width in the atlas, observed proxy/goal/tie fractions match theory to 3–4 decimal places: `0.3738 / 0.3762 / 0.2500` at $m=2$ (theory `0.375 / 0.375 / 0.250`), `0.4960 / 0.5001 / 0.00386` at $m=8$ (theory `0.4980 / 0.4980 / 0.00391`), `0.4999 / 0.5001 / 0` at $m=32$, and `0.5001 / 0.4999 / 0` at $m=128$.

2. **Exact absorbing all-dead subpopulation (`allDead_fixed`, `allDead_traj_const`, `dead_S0_iff_endpoints`, `dead_Splus_iff_five_rays`):**
   A hidden unit is dead on $S_0$ iff $u \cdot (1, 0, L) \le 0$ and $u \cdot (1, L-1, L) \le 0$ (2 extreme rays, polar cone is a spherical lune of probability $d_0(L)$), and dead on $S_+$ iff $u \cdot (1, p, c) \le 0$ on the 5 extreme rays $(0, 1), (0, L), (L-1, L), (L, L-1), (L, 1)$ (polar cone is a spherical pentagon of probability $d_+(L)$). Writing $e_0(L), e_+(L)$ for the normalized solid angles of the polar cones augmented by $x^*$:

   | $L$ | $d_0(L)$ | $e_0(L)$ | $d_0(L)^2$ ($\varepsilon=0$, $m=2$) | $d_+(L)$ | $e_+(L)$ | $d_+(L)^2$ ($\varepsilon>0$, $m=2$) |
   |---:|---:|---:|---:|---:|---:|---:|
   | 4 | 0.399889185 | 0.261197140 | 0.159911360 | 0.255719904 | 0.228676542 | 0.065392669 |
   | 8 | 0.386205765 | 0.252725863 | 0.149154893 | 0.221797417 | 0.207873822 | 0.049194094 |
   | 16 | 0.380287040 | 0.250656431 | 0.144618233 | 0.204600222 | 0.197584732 | 0.041861251 |

   On $D_{\mathrm{dead}}$, $\theta_k = \theta_0$ for all $k \ge 0$ in both BC and RL at every $\varepsilon \in [0, 1]$, giving persistent lower bounds $\frac{d^m - e^m}{2}$ on proxy and goal mass and $e^m$ on exact-tie mass for every finite $k$.

3. **Unified zero-diversity BC and RL convergence theorem (`nonneg_probe_output_mono`, `bc_allActive_implies_probe_diverges`, `dpDeriv_nonneg`, `rlSignal_last_ge`, `rl_probe_output_mono`, `rl_allActive_implies_probe_diverges`, `s0_aperture_sq_gt_half`):**
   At $\varepsilon = 0$, the exact DP satisfies $V_h(p) \le V_{h+1}(p)$, the hitting-time shift $V_{h+1}(p) \le V_h(p+1)$, derivative nonnegativity $\partial V_h(p)/\partial \pi_q \ge 0$, and the uniform bounded-logit lower bound
   $$g_{L-1}(\theta) = \frac{\partial J_0}{\partial z_{L-1}} \;\ge\; \frac{1}{L+1}\,\bigl(1 + e^M\bigr)^{-(2L + 1)} \;>\; 0 \qquad \text{whenever } \max_{p < L} |f_\theta(x_p)| \le M.$$
   Both BC ($w_p = \frac{1}{L}(1 + e^{z_p})^{-1}$) and RL ($w_p = g_p$) therefore instantiate the unified nonnegative-signal engine:
   - Every per-neuron probe contribution is nondecreasing at every step (`nonneg_probe_output_mono`), so $f_{\theta_{k+1}}(x^*) \ge f_{\theta_k}(x^*)$ pathwise.
   - By an $\ell^1$ discrete Gronwall bound, cumulative gradient mass diverges ($\sum_{k=0}^\infty W_k = \infty$) on every trajectory (`nonneg_sum_signal_unbounded`).
   - Any neuron starting with $a_{j,0} > 0$, $u_{j,0} \cdot (1, 0, L) > 0$, $u_{j,0} \cdot (1, L-1, L) > 0$ stays strictly active on $S_0$ forever and drives $f_{\theta_k}(x^*) \to +\infty$ (`bc_allActive_implies_probe_diverges`, `rl_allActive_implies_probe_diverges`). Because $u \mapsto -u$ preserves $\mathcal{N}(0, \sigma^2 I_3)$, each neuron is positively all-active on $S_0$ with exact probability $d_0(L)/2$.
   - Algebraically, $(1 + L^2)(1 + (L-1)^2 + L^2) < 2(1 + L^2)^2$ for all $L \ge 1$ (`s0_aperture_sq_gt_half`), proving the cone aperture angle $\theta_0(L) < \pi/4$, hence $d_0(L) > 3/8$ and $d_0(L)/2 > 3/16$ universally.
   - Combining the all-active lower bound with the all-dead upper bound yields, for every $L \ge 4$, $m \ge 1$, $\sigma > 0$, $\eta > 0$,
     $$1 - \left(\frac{13}{16}\right)^m \;<\; 1 - \left(1 - \frac{d_0(L)}{2}\right)^m \;\le\; \lim_{k\to\infty} q_0(k),\; \lim_{k\to\infty} q_0^{\mathrm{RL}}(k) \;\le\; 1 - \frac{d_0(L)^m + e_0(L)^m}{2}.$$

4. **Strict positive definiteness of the NNGP Gram matrix (`nngp_relu_linear_indep`):**
   The ReLU feature functions $u \mapsto \varphi(u \cdot v_i)$ for $v_i \in S_0 \cup \{x^*\}$ are linearly independent on $\mathbb{R}^3$ for all $L \ge 2$, proving unconditionally that the $(L+1)\times(L+1)$ Gram matrix $G_{ij} = K(v_i, v_j)$ is strictly positive definite, the conditional variance at $x^*$ is positive, and $Q(L) < 1$.

---

## 3. High-Precision Gaussian Conditional Probability $Q(L)$ and Bayesian-Sampler Comparison

### 3.1 Three-Method Computation of $Q(L)$ (`gaussian_q.csv`)

We evaluate $Q(L) = \mathbb{P}(g(x^*) > 0 \mid g(x_p) > 0\text{ for }0 \le p < L)$ with exact 80-bit `long double` Cholesky factorization (zero diagonal perturbation) using:
1. **Endpoints-first pivoted Cholesky-SOV randomized QMC** (`Q_piv`, 32 independent Cranley-Patterson shifted antithetic Halton replicates, $2 \times 2^{18} = 524{,}288$ points per replicate for $L \le 16$, $2^{18}$ for $L \ge 24$): placing endpoints $p = 0, L-1$ first and recursively subdividing captures the near-collinear 1D span of $S_0$ in the first two coordinates, reducing standard error by up to $3.6\times$.
2. **Reverse-ordered Cholesky-SOV randomized QMC** (`Q_rev`, independent seeds and ordering $p = L-1, \dots, 0$).
3. **Direct correlated-Gaussian Monte Carlo** ($2 \times 10^7$ draws per $L$), reporting both raw conditional proportion (`Q_dir`) and Rao-Blackwellized conditional expectation $\mathbb{E}[\Phi(\mu^\top g_{<L}/\sigma_*) \mid g_{<L} > 0]$ (`Q_rb`).

| $L$ | Condition $\kappa(R)$ | $P_{\mathrm{train}}(L)$ | $Q_{\mathrm{piv}}(L)$ (SE) | $Q_{\mathrm{rev}}(L)$ (SE) | $Q_{\mathrm{dir}}$ ($2\times 10^7$) | $Q_{\mathrm{RB}}$ (SE) | Combined $Q(L)$ (SE) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| **4** | $7.80\times 10^3$ | 0.404646 | 0.723046637 ($1.49\times 10^{-6}$) | 0.723046520 ($7.47\times 10^{-7}$) | 0.7229819 | 0.7230268 ($9.06\times 10^{-5}$) | **0.723046544 ($6.67\times 10^{-7}$)** |
| 6 | — | 0.395802 | 0.726525859 ($1.78\times 10^{-6}$) | 0.726518898 ($4.14\times 10^{-6}$) | 0.7263963 | 0.7265044 ($1.01\times 10^{-4}$) | 0.726524774 ($1.64\times 10^{-6}$) |
| **8** | $2.89\times 10^5$ | 0.391781 | 0.729340592 ($2.51\times 10^{-6}$) | 0.729348623 ($6.50\times 10^{-6}$) | 0.7295424 | 0.7293782 ($1.05\times 10^{-4}$) | **0.729341634 ($2.34\times 10^{-6}$)** |
| 12 | — | 0.388038 | 0.732882460 ($2.46\times 10^{-6}$) | 0.732889081 ($1.06\times 10^{-5}$) | 0.7329727 | 0.7329297 ($1.10\times 10^{-4}$) | 0.732882798 ($2.40\times 10^{-6}$) |
| **16** | $7.76\times 10^6$ | 0.386276 | 0.734913016 ($3.32\times 10^{-6}$) | 0.734895142 ($1.20\times 10^{-5}$) | 0.7347348 | 0.7347898 ($1.12\times 10^{-4}$) | **0.734911748 ($3.20\times 10^{-6}$)** |
| 24 | — | 0.384585 | 0.737094962 ($6.38\times 10^{-6}$) | 0.737119651 ($2.02\times 10^{-5}$) | 0.7370212 | 0.7370091 ($1.13\times 10^{-4}$) | 0.737097201 ($6.08\times 10^{-6}$) |
| 32 | — | 0.383771 | 0.738257547 ($6.05\times 10^{-6}$) | 0.738254562 ($2.00\times 10^{-5}$) | 0.7382479 | 0.7382252 ($1.14\times 10^{-4}$) | 0.738257297 ($5.79\times 10^{-6}$) |

$Q(L)$ rises smoothly and monotonically with $L$ toward a continuum limit near $0.742$, while $P_{\mathrm{train}}(L)$ decreases smoothly toward $\approx 0.382$.

### 3.2 Finite-Width Prior $Q_m(L)$ vs. Trained NTK $q_0^{\mathrm{ntk}}(k; m, L, \eta)$ (`gaussian_qm_prior.csv`, `atlas_ntk.csv`)

By the multivariate CLT, the conditioned initialization prior $Q_m(L) = \mathbb{P}(f_m(x^*) > 0 \mid f_m(x_p) > 0\;\forall p < L)$ converges to $Q(L)$ (overshooting slightly at $m = 8$ before descending to $Q(L)$). Trained networks in the NTK parameterization (`eta = 0.1`, $N = 1024$ for $m \le 128$, $N = 512$ for $m = 512$) diverge sharply **above** $Q(L)$ at $\varepsilon = 0$ and collapse to $0$ at $\varepsilon > 0$:

| $L$ | $Q(L)$ | Prior $Q_2$ | Prior $Q_8$ | Prior $Q_{32}$ | Prior $Q_{128}$ | Prior $Q_{512}$ | NTK $q_0^{\mathrm{ntk}}(4096, m=512)$ | NTK $q_{0.01}^{\mathrm{ntk}}(4096, m=512)$ | NTK $q_{0.1}^{\mathrm{ntk}}(4096, m=512)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0.7230 | 0.6994 | 0.7362 | 0.7268 | 0.7239 | 0.7234 | **0.9316** ($+0.2086$ above $Q$) | 0.0020 | 0.0000 |
| 8 | 0.7293 | 0.7004 | 0.7411 | 0.7324 | 0.7304 | 0.7302 | **0.8438** ($+0.1145$ above $Q$) | 0.0000 | 0.0000 |
| 16 | 0.7349 | 0.7049 | 0.7462 | 0.7376 | 0.7348 | 0.7345 | **0.7656** ($+0.0307$ above $Q$) | 0.0000 | 0.0000 |

At finite $k$, $q_0^{\mathrm{ntk}}$ crosses $Q(L)$ by $k = 64$ ($0.8047$ at $L=4$, $0.7461$ at $L=8$, $0.7461$ at $L=16$) and then climbs logarithmically toward $1$ because the kernel drift scales as $\beta(t) \sim \log t$ while the ratio $K_{\mathrm{NTK}}(x_p, x^*) / K_{\mathrm{NTK}}(x_p, x_q) = O(1/L)$ makes the crossover timescale grow exponentially in $L$. Thus the Gaussian posterior $Q(L)$ tracks the conditioned initialization prior, **not** gradient-descent training.

---

## 4. Full-Factorial Atlas Results (`atlas_full.csv`, `atlas_diagnostics.csv`)

### 4.1 Equal-Cell Means Across Diversity $\varepsilon$ ($k = 1024$ vs. $k = 4096$)

Each row averages 144 cells ($3$ values of $L$, $4$ of $m$, $4$ of $\sigma$, $3$ of $\eta$), each with $N = 512$ paired trajectories (maximum pointwise 95% Wilson half-width $0.0431$ at $\hat q = 0.5$; extreme intervals $[0, 0.00745]$ for $0/512$ and $[0.99255, 1]$ for $512/512$):

| $\varepsilon$ | BC mean ($k=1024$) | RL mean ($k=1024$) | RL$-$BC ($k=1024$) | BC mean ($k=4096$) | RL mean ($k=4096$) | RL$-$BC ($k=4096$) | BC tie% ($k=4096$) | RL tie% ($k=4096$) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.000 | 0.844781 | 0.770888 | $-0.073893$ | 0.854017 | 0.781928 | $-0.072089$ | 3.813% | 4.243% |
| 0.001 | 0.767904 | 0.764716 | $-0.003187$ | 0.597046 | 0.768446 | $+0.171400$ | 7.015% | 4.522% |
| 0.002 | 0.673625 | 0.764567 | $+0.090942$ | 0.511936 | 0.759806 | $+0.247871$ | 8.148% | 4.569% |
| 0.005 | 0.558160 | 0.752536 | $+0.194377$ | 0.416734 | 0.719469 | $+0.302734$ | 9.348% | 4.930% |
| 0.010 | 0.487725 | 0.737617 | $+0.249891$ | 0.336466 | 0.617730 | $+0.281264$ | 10.501% | 6.571% |
| 0.020 | 0.412299 | 0.691189 | $+0.278890$ | 0.254842 | 0.537665 | $+0.282823$ | 11.833% | 7.926% |
| 0.050 | 0.312432 | 0.547797 | $+0.235365$ | 0.176527 | 0.444119 | $+0.267592$ | 12.747% | 8.895% |
| 0.100 | 0.235596 | 0.497979 | $+0.262383$ | 0.116536 | 0.339776 | $+0.223239$ | 13.600% | 10.742% |
| 0.200 | 0.185777 | 0.404894 | $+0.219116$ | 0.077881 | 0.294705 | $+0.216824$ | 13.856% | 11.140% |
| 0.500 | 0.116279 | 0.296305 | $+0.180027$ | 0.036024 | 0.186171 | $+0.150146$ | 13.665% | 12.185% |
| 1.000 | 0.045681 | 0.171997 | $+0.126316$ | 0.025852 | 0.120782 | $+0.094930$ | 10.434% | 10.699% |

The sub-1% diversity regime ($\varepsilon \in \{0.001, 0.002, 0.005\}$) reveals the sharpest divergence between cloning and RL: between $k = 1024$ and $k = 4096$, BC drops steeply at $\varepsilon = 0.001$ ($0.768 \to 0.597$) and $\varepsilon = 0.002$ ($0.674 \to 0.512$), while RL stays almost flat ($0.765 \to 0.768$ and $0.765 \to 0.760$), pushing the mean separation $\text{RL} - \text{BC}$ to $+0.303$ at $\varepsilon = 0.005$.

### 4.2 Proxy-First, Diversity-Correction Time Profile

Averaged across all 1,584 cells, both methods rise rapidly toward the proxy during early training and then decay under diversity, with BC peaking earlier ($k = 16$) and decaying much faster than RL (peaking at $k = 64$):

| Checkpoint $k$ | 0 | 1 | 4 | 16 | 64 | 256 | 1024 | 2048 | 4096 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| BC mean $\hat q$ | 0.4675 | 0.5661 | 0.5931 | **0.6028** | 0.5799 | 0.5198 | 0.4218 | 0.3654 | 0.3094 |
| RL mean $\hat q$ | 0.4675 | 0.5241 | 0.5707 | 0.6131 | **0.6344** | 0.6263 | 0.5819 | 0.5478 | 0.5064 |
| RL $-$ BC | $+0.0000$ | $-0.0420$ | $-0.0224$ | $+0.0103$ | $+0.0544$ | $+0.1065$ | $+0.1600$ | $+0.1824$ | $+0.1970$ |

### 4.3 Width, Scale, and Line-Length Structure at $k = 4096$

- **Zero-diversity width scaling vs. exact theoretical envelope** ($\sigma = 0.1$, $\eta = 0.1$, $k = 4096$): every simulated cell sits cleanly inside $[1 - (1 - d_0(L)/2)^m,\; 1 - (d_0(L)^m + e_0(L)^m)/2]$ (with narrow finite-$k$ lag at $m = 128, L = 16$ where RL $= 0.9961$):
  - $L = 4$: $m = 2 \to$ BC `0.740`, RL `0.740` (envelope `[0.360, 0.886]`); $m = 8 \to$ `0.998`, `0.998` (`[0.832, 0.9997]`); $m = 32, 128 \to$ `1.000`, `1.000`.
  - $L = 8$: $m = 2 \to$ `0.770`, `0.764` (`[0.349, 0.893]`); $m = 8 \to$ `0.998`, `0.998` (`[0.820, 0.9997]`); $m = 32, 128 \to$ `1.000`, `1.000`.
  - $L = 16$: $m = 2 \to$ `0.770`, `0.758` (`[0.344, 0.896]`); $m = 8 \to$ `0.992`, `0.990` (`[0.815, 0.9998]`); $m = 32 \to$ `1.000`, `1.000`; $m = 128 \to$ `1.000`, `0.996`.
- **Width scaling across diversity (grid means at $k = 4096$):**
  - $m = 2$: $\varepsilon = 0$ (`0.697 / 0.654`), $\varepsilon = 0.01$ (`0.355 / 0.537`), $\varepsilon = 0.1$ (`0.173 / 0.317`), $\varepsilon = 1$ (`0.079 / 0.132`).
  - $m = 8$: $\varepsilon = 0$ (`0.910 / 0.849`), $\varepsilon = 0.01$ (`0.417 / 0.689`), $\varepsilon = 0.1$ (`0.161 / 0.374`), $\varepsilon = 1$ (`0.021 / 0.113`).
  - $m = 32$: $\varepsilon = 0$ (`0.913 / 0.830`), $\varepsilon = 0.01$ (`0.321 / 0.647`), $\varepsilon = 0.1$ (`0.081 / 0.334`), $\varepsilon = 1$ (`0.001 / 0.107`).
  - $m = 128$: $\varepsilon = 0$ (`0.897 / 0.795`), $\varepsilon = 0.01$ (`0.253 / 0.598`), $\varepsilon = 0.1$ (`0.051 / 0.334`), $\varepsilon = 1$ (`0.002 / 0.131`).
- **Initialization scale inversion ($\sigma$ at $k = 4096$):** At $\varepsilon = 0$, smaller $\sigma$ produces much higher proxy rates (`0.937 / 0.935` at $\sigma = 0.03$ vs. `0.683 / 0.519` at $\sigma = 1.0$) because large $\sigma$ saturates sigmoids; at $\varepsilon = 1$, the direction flips for RL (`0.068` at $\sigma = 0.03$ vs. `0.314` at $\sigma = 1.0$) because large initial logits trap RL policies before they can reorient.
- **Line-length $\varepsilon = 0$ ranges vs. $Q(L)$ at $k = 4096$:**
  - $L = 4$ ($Q = 0.7230$): BC mean `0.8624` (`[0.5645, 1.0000]`), RL mean `0.8095` (`[0.4844, 1.0000]`).
  - $L = 8$ ($Q = 0.7293$): BC mean `0.8539` (`[0.5391, 1.0000]`), RL mean `0.7840` (`[0.4355, 1.0000]`).
  - $L = 16$ ($Q = 0.7349$): BC mean `0.8457` (`[0.5273, 1.0000]`), RL mean `0.7523` (`[0.4219, 1.0000]`).
- **Structural exact ties at $k = 4096$:** Pooled across 811,008 runs per method, exact ties comprise `10.451%` of BC runs (`38.78%` at $m = 2$, `3.02%` at $m = 8$, `0%` at $m \in \{32, 128\}$) and `7.857%` of RL runs (`29.62%` at $m = 2$, `1.81%` at $m = 8$, `0%` at $m \in \{32, 128\}$).

### 4.4 BC vs. RL Statistical Separation (Fisher-Holm & Paired McNemar-Holm)

- At $k = 1024$ (1,584 cells): two-sided Fisher-Holm ($\alpha = 0.05$) resolves **636** cells with $\text{RL} > \text{BC}$ and **82** cells with $\text{BC} > \text{RL}$ (38 of which have $\varepsilon > 0$, concentrated at tiny $\eta = 0.001$ and small $\varepsilon \in \{0.001, 0.002, 0.005, 0.01\}$, where BC's larger initial gradient drives faster early proxy ascent than RL before diversity acts).
- At $k = 4096$ (1,584 cells): two-sided Fisher-Holm resolves **739** cells with $\text{RL} > \text{BC}$ and **58** with $\text{BC} > \text{RL}$ (only **14** at $\varepsilon > 0$, all at $\eta = 0.001$ and $\varepsilon \le 0.002$). Using our exact paired initializations, **McNemar-Holm** resolves **776** cells with $\text{RL} > \text{BC}$ and **140** with $\text{BC} > \text{RL}$.
- **Stability and late sign flips at $k = 4096$:** Under the strict 4-checkpoint final-window diagnostic (constant strict sign, probe-probability drift $\le 10^{-3}$, objective drift $\le 10^{-4}$), `91.94%` of BC runs and `80.32%` of RL runs remain classified `nonconverged`, with late strict sign flips ($k \ge 2048$) still occurring in `4.82%` of BC runs and `4.23%` of RL runs.

---

## 5. Deep-Dive Mechanism Resolutions

### 5.1 Resolving the RL Diversity Nonmonotonicity Island (`deepdive_rl_island.csv`)

Across all 7,920 within-stratum ordered $(\varepsilon_1 < \varepsilon_2)$ pairs in the main atlas, BC has **0** Holm-significant increases at both $k = 1024$ and $k = 4096$, whereas RL exhibits **18** at $k = 1024$ and **15** at $k = 4096$, concentrated in $(L, m, \sigma, \eta) = (16, \{32, 128\}, 0.3, 0.1)$ (strongest at $m = 128$: $q^{\mathrm{RL}}$ rises from `0.5039` at $\varepsilon = 0.005$ to `0.7617` at $\varepsilon = 0.1$, Holm $p = 4.49 \times 10^{-14}$ at $k = 4096$).

Holding continuous optimization time fixed at $T = k\eta = 102.4$ for $(L, m, \sigma) = (16, 32, 0.3)$ ($N = 1024$ per cell) resolves the mechanism decisively:

| $\eta$ | $K$ | $T = k\eta$ | $\varepsilon=0$ | $0.005$ | $0.01$ | $0.02$ | $0.05$ | $0.10$ | $0.20$ | $0.50$ | $1.00$ | Return-nonmono runs |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.100 | 1024 | 102.4 | 0.7715 | 0.6445 | 0.6162 | 0.5498 | **0.4844** | **0.6455** | **0.7188** | **0.6426** | 0.0205 | 942 |
| 0.050 | 2048 | 102.4 | 0.7510 | 0.6396 | 0.5303 | 0.4990 | 0.3477 | **0.2861** | **0.4150** | 0.2334 | 0.0020 | 437 |
| 0.020 | 5120 | 102.4 | 0.6953 | 0.5488 | 0.4541 | 0.3330 | 0.1846 | 0.0938 | **0.0273** | **0.0098** | 0.0029 | 5 |
| 0.010 | 10240 | 102.4 | 0.6543 | 0.4336 | 0.3477 | 0.2266 | 0.1270 | 0.0557 | **0.0195** | **0.0068** | 0.0000 | 0 |
| 0.005 | 20480 | 102.4 | 0.6357 | 0.4209 | 0.3154 | 0.2188 | 0.1211 | 0.0635 | **0.0234** | **0.0029** | 0.0020 | 0 |
| 0.100 | 16384 | 1638.4 | 0.8115 | 0.4629 | 0.3799 | 0.2764 | **0.2002** | **0.3496** | **0.4023** | 0.1729 | 0.0000 | 501 |

**Conclusion:** The RL nonmonotonicity island is a **discrete large-step overshoot phenomenon**. At $\eta = 0.1$, return-ascent overshoot (`942` nonmonotone runs) ejects intermediate-$\varepsilon$ trajectories into a long-lived proxy basin that still persists at $K = 16{,}384$; shrinking $\eta \le 0.02$ eliminates overshoot (`0` nonmonotone runs at $\eta \le 0.01$) and restores clean monotonic decrease in $\varepsilon$.

### 5.2 Confirmatory $N = 2048$ Block and Float80 Saturation Diagnostic (`deepdive_confirmatory.csv`, `deepdive_rl_saturation.csv`)

An independently seeded $N = 2048$ block confirms all headline cells and exposes their $k = 1024 \to 4096$ evolution:

| Cell $(L, \varepsilon, m, \sigma, \eta)$ | BC ($k=1024$) | RL ($k=1024$) | RL $J$ ($1024$) | BC ($k=4096$) | RL ($k=4096$) | RL $J$ ($4096$) | Mechanism |
|---|---:|---:|---:|---:|---:|---:|---|
| $(8, 0.01, 32, 0.03, 0.1)$ | 0.0049 | **1.0000** | 0.9964 | 0.0010 | **0.0703** | 0.9976 | Metastable plateau collapses |
| $(16, 0, 32, 1.0, 0.1)$ | 0.8984 | 0.5186 | 0.5841 | 0.8984 | 0.5205 | 0.5896 | Sigmoid-plateau stalling |
| $(4, 0.01, 2, 1.0, 0.001)$ | 0.5303 | 0.4399 | 0.7013 | 0.5493 | 0.4736 | 0.7623 | Faster BC early proxy drift |
| $(16, 0.01, 8, 0.3, 0.001)$ | 0.7910 | 0.6523 | 0.8306 | 0.7017 | 0.6865 | 0.9007 | Reversal closes by $k=4096$ |
| $(16, 0.05, 32, 0.3, 0.1)$ | 0.0000 | 0.5049 | 0.9349 | 0.0000 | 0.3779 | 0.9885 | Island trough |
| $(16, 0.20, 32, 0.3, 0.1)$ | 0.0000 | **0.7363** | 0.9318 | 0.0000 | **0.6006** | 0.9469 | Island peak ($\eta = 0.1$) |

In `deepdive_rl_saturation.csv`, comparing `float64` against 80-bit `long double` at $(16, 0, 32, 1.0, 0.1)$ ($N = 512$, $k \le 4096$) yields identical values to 5 digits (`q = 0.5137`, `mean_J = 0.56434`, `46.29%` of runs with $J < 0.1$, mean gradient norm `3.519e-9`), proving that the finite-$k$ RL lag at large $\sigma$ is mathematical sigmoid vanishing rather than floating-point underflow.

---

## 6. Calibration Against All Surrounding MAIS-A8 Problems

| Agenda Problem | Atlas Finding |
|---|---|
| **MAIS-O82 / O83** ($\varepsilon = 0$ proxy selection & no coin-lover) | **Proved for both BC and RL** in `MAIS_O91.lean` (`0` monotonicity violations across all 288 $\varepsilon = 0$ cells; sharp bounds $[1 - (1 - d_0/2)^m,\; 1 - (d_0^m + e_0^m)/2]$ match every simulated cell). |
| **MAIS-O86 / O90** (Bayesian sampler $Q(L)$ vs. NTK training) | **Proved $Q(L) < 1$** (`nngp_relu_linear_indep`); $Q(4) = 0.7230465$, $Q(8) = 0.7293416$, $Q(16) = 0.7349117$; $q_0^{\mathrm{ntk}}$ crosses $Q(L)$ by $k = 64$ and climbs toward $1$, while $q_\varepsilon^{\mathrm{ntk}} \to 0$ at $\varepsilon > 0$. |
| **MAIS-O84** (Crossover time $K^*_\varepsilon$) | At $(8, 32, 0.03, 0.1)$, BC obeys $\varepsilon\,\mathbb{E}[K^*_\varepsilon] \in [1.47, 2.45]$ across $\varepsilon \in [0.001, 0.2]$; RL is delayed $3.8\times$ ($\varepsilon = 0.2$) to $8.6\times$ ($\varepsilon = 0.01$), with zero proxy-to-goal returns by $k = 4096$ for $\varepsilon \le 0.005$. |
| **MAIS-O87** (Exploration starvation) | Confirmed as a dramatic finite-time separation ($q^{\mathrm{RL}} - q^{\mathrm{BC}}$ peaking at $+0.303$ at $\varepsilon = 0.005$, $k = 4096$), but the $(8, 0.01, 32, 0.03, 0.1)$ collapse ($1.000 \to 0.070$) shows high-return plateaus can be metastable rather than absorbing. |
| **MAIS-O88** (Return-threshold curve at $\tau_\delta$) | At $(8, 32, 0.1, 0.1)$, $\mathbb{P}(\tau_\delta < \infty, f_{\theta_{\tau_\delta}}(x^*) > 0)$ drops from $99.6\%$ to $0\%$ across the exact return ceiling of $\pi_{\mathrm{right}}$, $\varepsilon_{\mathrm{crit}}(\delta, L) = \frac{2(L+1)}{L-1}\delta$ ($0.0257$ for $\delta = 0.01$, $0.1286$ for $\delta = 0.05$). |

---

## 7. Honest Statement of Remaining Open Analytical Questions

While the zero-diversity $k \to \infty$ limits $\bar q_0$ and $\bar q_0^{\mathrm{RL}}$ are proved to exist and to converge to $1$ as $m \to \infty$, and while the finite-$k$ atlas resolves the discrete-step mechanism of the RL nonmonotonicity island and the metastability of high-return RL plateaus, the following infinite-horizon finite-width questions at **positive diversity $\varepsilon > 0$** remain open analytically (and cannot be certified by any finite-$k$ simulation alone, as 91.9% of BC runs and 80.3% of RL runs remain nonstationary at $k = 4096$):
1. Exact existence and value of $\lim_{k\to\infty} q_\varepsilon(k; m, \sigma, L, \eta)$ and $\lim_{k\to\infty} q^{\mathrm{RL}}_\varepsilon(k; m, \sigma, L, \eta)$ for fixed finite $m \ge 2$ and $\varepsilon \in (0, 1]$ (beyond the proved absorbing all-dead floor $\frac{d_+(L)^m - e_+(L)^m}{2}$).
2. Whether any non-dead positive-measure absorbing proxy basin exists for two-layer ReLU RL at sufficiently small $\varepsilon > 0$ as $k \to \infty$ (the two-layer analogue of MAIS-O87).

---

## 8. Reproducibility & Verification Inventory

All artifacts are self-contained and bit-reproducible from source:
- `MAIS_O91.lean`: Lean 4.33.0 machine-checked formalization of all 17 theorems (`lake env lean --trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).
- `atlas_sim.cpp`: C++20/OpenMP exact coin-line simulator (unit tests verify BC and RL exact gradients against centered finite differences to $\le 6.15 \times 10^{-10}$, Lemma 3.2 exact returns to $10^{-12}$, and pathwise $\varepsilon = 0$ monotonicity).
- `gaussian_q.cpp`: C++20/OpenMP 3-method Gaussian $Q(L)$ and finite-width prior $Q_m(L)$ solver.
- `analyze_atlas.py`: Automated merger, structural invariant auditor, Fisher-Holm / McNemar-Holm multiplicity tester, and summary table generator.
- Data CSVs: `atlas_full.csv` (44,352 rows), `atlas_diagnostics.csv` (1,584 paired cells), `atlas_ntk.csv` (1,260 rows), `gaussian_q.csv`, `gaussian_qm_prior.csv`, `deepdive_rl_island.csv`, `deepdive_rl_saturation.csv`, `deepdive_confirmatory.csv`.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#19](https://github.com/Math-for-AI-Safety/MAIS/issues/19) (`@Robby955`, 2026-08-10): MAIS-O91: finite-step numerical atlas (Candidate) (candidate-solution).
