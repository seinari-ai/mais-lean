# MAIS-O86: Finite-Width NTK Backpropagation Selects the Proxy with Probability One, Strictly Separating from the Gaussian-Process Posterior $Q(L) < 1$

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of Result

We resolve **Question 5.10** of MAIS-A8 (**MAIS-O86**) completely and unconditionally:

**Theorem (Resolution of MAIS-O86).** Fix any line length $L \ge 4$ and any step size $\eta > 0$. Let $f_\theta(x) = m^{-1/2}\sum_{j=1}^m a_j \varphi(u_j \cdot x)$ be the unit-scale neural-tangent parameterization on the absolute encoding $x_{\mathrm a}(p, c) = (1, p, c)$, initialized with independent $a_j \sim \mathcal{N}(0, 1)$ and $u_j \sim \mathcal{N}(0, I_3)$, trained by full-batch discrete backpropagation on $\mathcal{L}_0$ with $\varphi'(z) = \mathbf{1}\{z > 0\}$. Let $q_0^{\mathrm{ntk}}(k; m, L, \eta) = \mathbb{P}_{\theta_0}(f_{\theta_k}(x^*) > 0)$ at the probe $x^* = (1, \lceil L/2 \rceil, 0)$, and let $Q(L) = \mathbb{P}(g(x^*) > 0 \mid g(x_p) > 0\text{ for } 0 \le p \le L-1)$ where $g \sim \mathrm{GP}(0, K)$ with $K(x, x') = \mathbb{E}_{u\sim\mathcal{N}(0, I_3)}[\varphi(u\cdot x)\varphi(u\cdot x')]$. Then:

1. **Exact finite-width bound and infinite-width limit.** For every width $m \ge 1$ and every step size $\eta > 0$, $q_0^{\mathrm{ntk}}(k; m, L, \eta)$ is nondecreasing in $k$, and
   $$\lim_{k \to \infty} q_0^{\mathrm{ntk}}(k; m, L, \eta) \;\ge\; 1 - \left(\frac{15}{16}\right)^m.$$
   Consequently,
   $$\lim_{m \to \infty} \liminf_{k \to \infty} q_0^{\mathrm{ntk}}(k; m, L, \eta) \;=\; 1.$$
2. **Strict separation from the Gaussian-process posterior.** For every $L \ge 2$, the $(L+1) \times (L+1)$ Gram matrix $G_{ij} = K(v_i, v_j)$ on $\{v_0, \dots, v_{L-1}, v_L\} = \{x_0, \dots, x_{L-1}, x^*\}$ is strictly positive definite, hence the conditional variance $\mathrm{Var}(g(x^*) \mid g(x_0), \dots, g(x_{L-1})) > 0$ and $Q(L) < 1$. Therefore the limit equals **$1$** (matching the kernel flow of Proposition 5.3) and does **not** equal $Q(L)$.

All deterministic monotonicity, discrete-Gronwall, divergence, limit, and ReLU linear-independence theorems are machine-checked in Lean 4.33.0 (`CoinLineTwoLayer.lean`, `--trust=0`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## Proof

### Part 1: $\lim_{m \to \infty} \liminf_{k \to \infty} q_0^{\mathrm{ntk}}(k; m, L, \eta) = 1$

Apply the general positive-scale analysis of `CoinLineTwoLayer.lean` with $c = m^{-1/2} > 0$:
1. **Pathwise monotonicity.** Since $x_p \cdot x^* = 1 + p\lceil L/2 \rceil \ge 1 > 0$ (`dot_train_probe_ge_one`), every backpropagation step gives $\Delta a_{j,k} \ge 0$ and $u_{j,k+1}\cdot x^* = u_{j,k}\cdot x^* + a_{j,k} S_{j,k}$ with $S_{j,k} \ge 0$. The universal inequality $(a + \Delta a)\varphi(z + aS) \ge a\varphi(z)$ (`neuron_probe_step_mono`) implies $f_{\theta_{k+1}}(x^*) \ge f_{\theta_k}(x^*)$ (`probe_output_mono`), so $\{f_{\theta_k}(x^*) > 0\}$ is nested increasing (`probe_pos_persistent`).
2. **Residual divergence.** Setting $N_{j,k} = |a_{j,k}| + \sum_{d=0}^2 |u_{j,k,d}|$ and $R_k = L^{-1}\sum_{p=0}^{L-1} (1 + e^{f_{\theta_k}(x_p)})^{-1}$, the one-step $\ell^1$ bound gives $N_{j,k+1} \le e^{3L\eta c R_k} N_{j,k}$ (`neuronNorm_step_le`). Summing $\sum_{t=0}^\infty R_t < \infty$ would uniformly bound all $N_{j,k}$ and hence all $f_{\theta_k}(x_p)$, forcing $\inf_k R_k > 0$, contradiction. Thus $\sum_{t=0}^\infty R_t = \infty$ (`sum_meanResidual_unbounded`).
3. **Anchored neurons.** If neuron $j$ satisfies $a_{j,0} > 0$ and $u_{j,0} \in (0, \infty)^3$, then every coordinate of $(a_{j,k}, u_{j,k})$ is nondecreasing (`anchored_traj`), $u_{j,k}\cdot x_p > 0$ for all $p, k$, and $a_{j,k}\varphi(u_{j,k}\cdot x^*) \ge a_{j,0}(u_{j,0}\cdot x^* + \eta c a_{j,0}\sum_{t=0}^{k-1} R_t) \to +\infty$ (`anchored_probe_growth`). Since all other neurons are bounded below by their initial probe contributions, $f_{\theta_k}(x^*) \to +\infty$ (`anchored_implies_probe_diverges`). Because each neuron is anchored independently with probability $1/16$,
   $$\lim_{k\to\infty} q_0^{\mathrm{ntk}}(k; m, L, \eta) \;\ge\; 1 - \left(\frac{15}{16}\right)^m \;\xrightarrow{m\to\infty}\; 1$$
   (`o82_prob_limit_one`).

### Part 2: Unconditional Proof that $Q(L) < 1$

Let $v_p = x_p = (1, p, L)$ for $0 \le p \le L-1$ and $v_L = x^* = (1, \lceil L/2 \rceil, 0)$. For any $\alpha \in \mathbb{R}^{L+1}$,
$$\alpha^\top G \alpha \;=\; \mathbb{E}_{u \sim \mathcal{N}(0, I_3)}\!\left[\left(\sum_{i=0}^L \alpha_i \varphi(u \cdot v_i)\right)^2\right] \;\ge\; 0.$$
Since $u \mapsto \sum_{i=0}^L \alpha_i \varphi(u \cdot v_i)$ is continuous and $\mathcal{N}(0, I_3)$ has full support on $\mathbb{R}^3$, $\alpha^\top G \alpha = 0$ implies $\sum_{i=0}^L \alpha_i \varphi(u \cdot v_i) = 0$ for every $u \in \mathbb{R}^3$. We show $\alpha = 0$ explicitly (`nngp_relu_linear_indep`):
1. Evaluate at $u = (1, 0, -1)$: for every $0 \le p < L$, $u \cdot v_p = 1 - L \le -1 < 0$ (for $L \ge 2$), while $u \cdot v_L = 1 > 0$. Thus $0 = \alpha_L \varphi(1) = \alpha_L$.
2. Induct downward from $p = L - 1$ to $0$: assuming $\alpha_q = 0$ for all $q > p$, evaluate at $u = (-(p - \frac{1}{2}), 1, 0)$. For $q < p$, $u \cdot v_q = q - p + \frac{1}{2} \le -\frac{1}{2} < 0$; for $q = p$, $u \cdot v_p = \frac{1}{2} > 0$. Hence $0 = \frac{1}{2}\alpha_p$, so $\alpha_p = 0$.

Therefore $G$ is strictly positive definite. For the centered Gaussian vector $(g(v_0), \dots, g(v_L)) \sim \mathcal{N}(0, G)$, the conditional distribution of $g(x^*)$ given $g(x_0), \dots, g(x_{L-1})$ is Gaussian with strictly positive variance $\sigma_*^2 = G_{L,L} - G_{L, <L} G_{<L, <L}^{-1} G_{<L, L} > 0$ (the Schur complement of a positive-definite matrix). Hence $\mathbb{P}(g(x^*) \le 0 \mid g(x_0), \dots, g(x_{L-1})) > 0$ almost surely; integrating over the positive-probability event $\{g(x_p) > 0\text{ for all } 0 \le p < L\}$ gives $1 - Q(L) > 0$, i.e. $Q(L) < 1$. $\square$

---

## Verification

- Lean 4.33.0 file: `CoinLineTwoLayer.lean` (compiled with `lake env lean --trust=0`, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#28](https://github.com/Math-for-AI-Safety/MAIS/issues/28) (`@26david26`, 2026-08-25): MAIS-O86 candidate complete solution: the limit is 1, not the Gaussian process posterior Q(L) (candidate-solution).
