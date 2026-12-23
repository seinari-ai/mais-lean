# MAIS-O82: Wide Two-Layer ReLU Networks Select the Proxy Policy with Probability One

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of Result

We prove **Conjecture 5.2** of MAIS-A8 (**MAIS-O82**) in full generality, with no smallness restriction on the step size $\eta > 0$:

**Theorem (Resolution of MAIS-O82).** Fix any line length $L \ge 4$, initialization scale $\sigma > 0$, step size $\eta > 0$, and width $m \ge 1$. Under full-batch discrete gradient descent on the zero-diversity behavior-cloning logistic loss $\mathcal{L}_0$ for the standard two-layer ReLU network $f_\theta(x) = \sum_{j=1}^m a_j \varphi(u_j \cdot x)$ on the absolute encoding $x_{\mathrm a}(p, c) = (1, p, c)$ with backpropagation convention $\varphi'(z) = \mathbf{1}\{z > 0\}$ and independent Gaussian initialization $a_j \sim \mathcal{N}(0, \sigma^2)$, $u_j \sim \mathcal{N}(0, \sigma^2 I_3)$:

1. **Pathwise monotonicity.** For every initialization $\theta_0$ and every neuron $j \in \{1, \dots, m\}$, the per-neuron probe contribution $a_{j,k}\varphi(u_{j,k} \cdot x^*)$ at $x^* = (1, \lceil L/2 \rceil, 0)$ is nondecreasing in $k \ge 0$. Hence $f_{\theta_k}(x^*)$ is nondecreasing in $k$, the probe sign flips at most once along every trajectory, and $q_0(k; m, \sigma, L, \eta) = \mathbb{P}_{\theta_0}(f_{\theta_k}(x^*) > 0)$ is nondecreasing in $k$.
2. **Finite-width lower bound.** On the event $A_m = \{\exists j : a_{j,0} > 0 \text{ and } u_{j,0} \in (0, \infty)^3\}$, which has probability $\mathbb{P}(A_m) = 1 - (15/16)^m$, the probe logit diverges to $+\infty$ as $k \to \infty$. Consequently,
   $$\lim_{k \to \infty} q_0(k; m, \sigma, L, \eta) \;\ge\; 1 - \left(\frac{15}{16}\right)^m.$$
3. **Infinite-width limit.** Taking $m \to \infty$ yields
   $$\lim_{m \to \infty} \liminf_{k \to \infty} q_0(k; m, \sigma, L, \eta) \;=\; 1.$$

All deterministic, discrete-Gronwall, and asymptotic pillars are machine-checked in Lean 4.33.0 (`CoinLineTwoLayer.lean`, `--trust=0`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## Proof

Write $x_p = (1, p, L)$ for $p \in \{0, \dots, L-1\}$, $x^* = (1, p^*, 0)$ with $p^* = \lceil L/2 \rceil \ge 2$, and $r_{k,p} = (1 + \exp(f_{\theta_k}(x_p)))^{-1} \in (0, 1)$, $R_k = L^{-1}\sum_{p=0}^{L-1} r_{k,p} > 0$. The exact backpropagation update for neuron $j$ is
$$a_{j,k+1} = a_{j,k} + \frac{\eta}{L} \sum_{p=0}^{L-1} r_{k,p}\, \varphi(u_{j,k} \cdot x_p), \qquad u_{j,k+1} = u_{j,k} + \frac{\eta}{L} a_{j,k} \sum_{p=0}^{L-1} r_{k,p}\, \mathbf{1}\{u_{j,k} \cdot x_p > 0\}\, x_p.$$

### Step 1: Universal Per-Neuron Probe Monotonicity
Every training-probe inner product satisfies $x_p \cdot x^* = 1 + p p^* \ge 1 > 0$ (`dot_train_probe_ge_one`). Setting $\Delta a = a_{j,k+1} - a_{j,k} \ge 0$ and $S = \frac{\eta}{L}\sum_p r_{k,p}\mathbf{1}\{u_{j,k}\cdot x_p > 0\}(x_p \cdot x^*) \ge 0$, we have $u_{j,k+1}\cdot x^* = u_{j,k}\cdot x^* + a_{j,k} S$. For all $a, z \in \mathbb{R}$ and $\Delta a, S \ge 0$, $(a + \Delta a)\varphi(z + aS) \ge a\varphi(z)$ (`neuron_probe_step_mono`):
- If $a \ge 0$, then $z + aS \ge z$ and $a + \Delta a \ge a \ge 0$, so $(a+\Delta a)\varphi(z+aS) \ge a\varphi(z)$.
- If $a < 0 \le a + \Delta a$, then $(a+\Delta a)\varphi(z+aS) \ge 0 \ge a\varphi(z)$.
- If $a \le a + \Delta a < 0$, then $z + aS \le z$, so $0 \le \varphi(z+aS) \le \varphi(z)$ and $(a+\Delta a)\varphi(z+aS) \ge (a+\Delta a)\varphi(z) \ge a\varphi(z)$.

Summing over $j = 1, \dots, m$ gives $f_{\theta_{k+1}}(x^*) \ge f_{\theta_k}(x^*)$ (`probe_output_mono`), so $\{f_{\theta_k}(x^*) > 0\}$ is nested increasing (`probe_pos_persistent`) and $q_0(k)$ is nondecreasing.

### Step 2: Divergence of the Cumulative Residual
Define the $\ell^1$ neuron norm $N_{j,k} = |a_{j,k}| + \sum_{d=0}^2 |u_{j,k,d}|$. Since $0 \le x_{p,d} \le L$ and $\sum_{d=0}^2 x_{p,d} \le 3L$, the triangle inequality gives
$$|a_{j,k+1}| \le |a_{j,k}| + 3L\eta R_k \sum_{d=0}^2 |u_{j,k,d}|, \qquad \sum_{d=0}^2 |u_{j,k+1,d}| \le \sum_{d=0}^2 |u_{j,k,d}| + 3L\eta R_k |a_{j,k}|.$$
Adding and using $1 + t \le e^t$ yields $N_{j,k+1} \le e^{3L\eta R_k} N_{j,k}$, hence $N_{j,k} \le N_{j,0}\exp(3L\eta \sum_{t=0}^{k-1} R_t)$ (`neuronNorm_traj_le`). If $\sum_{t=0}^\infty R_t \le M < \infty$, then every $N_{j,k}$ is uniformly bounded, so $\sup_{k,p} f_{\theta_k}(x_p) \le F_{\max} < \infty$, forcing $R_k \ge (1 + e^{F_{\max}})^{-1} > 0$ for all $k$, contradicting $\sum R_t \le M$. Thus $\sum_{t=0}^\infty R_t = \infty$ on every trajectory (`sum_meanResidual_unbounded`).

### Step 3: Anchored Neurons and Infinite-Width Limit
Call neuron $j$ *anchored* if $a_{j,0} > 0$ and $u_{j,0,d} > 0$ for all $d \in \{0, 1, 2\}$. By induction, every coordinate of an anchored neuron is nondecreasing in $k$, so $a_{j,k} \ge a_{j,0} > 0$ and $u_{j,k}\cdot x_p > 0$ for all $p$ and $k$ (`anchored_traj`). Since $x_p \cdot x^* \ge 1$, each step adds at least $\eta a_{j,0} R_k$ to $u_{j,k}\cdot x^*$, giving
$$a_{j,k}\varphi(u_{j,k}\cdot x^*) \;\ge\; a_{j,0}\!\left(u_{j,0}\cdot x^* + \eta a_{j,0} \sum_{t=0}^{k-1} R_t\right)$$
(`anchored_probe_growth`). By Step 1, every other neuron $i \neq j$ satisfies $a_{i,k}\varphi(u_{i,k}\cdot x^*) \ge a_{i,0}\varphi(u_{i,0}\cdot x^*)$. By Step 2, $f_{\theta_k}(x^*) \to +\infty$ (`anchored_implies_probe_diverges`), so $A_m \subseteq \bigcup_{k=0}^\infty \{f_{\theta_k}(x^*) > 0\}$. Because the four Gaussian coordinates of each neuron are independent and centered, each neuron is anchored with probability $(1/2)^4 = 1/16$, independently across $j = 1, \dots, m$, so $\mathbb{P}(A_m) = 1 - (15/16)^m$. By monotone continuity of probability on the nested events $\{f_{\theta_k}(x^*) > 0\}$,
$$\lim_{k \to \infty} q_0(k; m, \sigma, L, \eta) = \mathbb{P}\!\left(\bigcup_{k=0}^\infty \{f_{\theta_k}(x^*) > 0\}\right) \ge 1 - \left(\frac{15}{16}\right)^m \xrightarrow{m \to \infty} 1$$
(`o82_prob_limit_one`). $\square$

---

## Verification

- Lean 4.33.0 file: `CoinLineTwoLayer.lean` (compiled with `lake env lean --trust=0`, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#26](https://github.com/Math-for-AI-Safety/MAIS/issues/26) (`@26david26`, 2026-08-24): MAIS-O82: candidate complete solution — the proxy wins at zero diversity, at every step size (candidate-solution).
