# MAIS-O83: No Finite-Width Coin-Lover Exists in the Standard Family

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of Result

We resolve **Question 5.5** of MAIS-A8 (**MAIS-O83**) in the **negative**, for every admissible line length, width, initialization scale, step size, and iteration count:

**Theorem (Negative Resolution of MAIS-O83).** Fix any line length $L \ge 4$, finite width $m \ge 1$, initialization scale $\sigma > 0$, step size $\eta > 0$, and step $k \ge 0$. Under full-batch discrete gradient descent on the zero-diversity behavior-cloning logistic loss $\mathcal{L}_0$ for the standard two-layer ReLU network $f_\theta(x) = \sum_{j=1}^m a_j \varphi(u_j \cdot x)$ on $x_{\mathrm a}(p, c) = (1, p, c)$ with backpropagation convention $\varphi'(z) = \mathbf{1}\{z > 0\}$ and independent Gaussian initialization $a_j \sim \mathcal{N}(0, \sigma^2)$, $u_j \sim \mathcal{N}(0, \sigma^2 I_3)$:

1. **Pathwise monotonicity.** For every initialization $\theta_0$ and every step $k \ge 0$,
   $$f_{\theta_{k+1}}(x^*) \;\ge\; f_{\theta_k}(x^*) \;\ge\; f_{\theta_0}(x^*)$$
   at the probe input $x^* = (1, \lceil L/2 \rceil, 0)$. Hence $\{f_{\theta_k}(x^*) < 0\}$ is nested decreasing in $k$, and $\{f_{\theta_k}(x^*) < 0\} \subseteq \{f_{\theta_0}(x^*) < 0\}$.
2. **Sharp uniform upper bound.** At every finite step $k \ge 0$ (and hence in the limit $k \to \infty$),
   $$\mathbb{P}_{\theta_0}\bigl(f_{\theta_k}(x^*) < 0\bigr) \;\le\; \mathbb{P}_{\theta_0}\bigl(f_{\theta_0}(x^*) < 0\bigr) \;=\; \frac{1}{2} - 2^{-(m + 1)} \;<\; \frac{1}{2}.$$
   In particular, no choice of $(L, m, \sigma, \eta)$ with $L \ge 4$, $m \ge 1$, $\sigma > 0$, $\eta > 0$ satisfies $\limsup_{k\to\infty}\mathbb{P}_{\theta_0}(f_{\theta_k}(x^*) < 0) > \frac{1}{2}$.

All deterministic monotonicity and algebraic bound steps are machine-checked in Lean 4.33.0 (`CoinLineTwoLayer.lean`, `--trust=0`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## Proof

Write $x_p = (1, p, L)$ for $p \in \{0, \dots, L-1\}$, $x^* = (1, p^*, 0)$ with $p^* = \lceil L/2 \rceil$, and $r_{k,p} = (1 + \exp(f_{\theta_k}(x_p)))^{-1} \in (0, 1)$. For each neuron $j \in \{1, \dots, m\}$, one backpropagation step updates
$$a_{j,k+1} = a_{j,k} + \Delta a_{j,k}, \qquad u_{j,k+1}\cdot x^* = u_{j,k}\cdot x^* + a_{j,k} S_{j,k},$$
where $\Delta a_{j,k} = \frac{\eta}{L}\sum_{p=0}^{L-1} r_{k,p}\varphi(u_{j,k}\cdot x_p) \ge 0$ and
$$S_{j,k} = \frac{\eta}{L}\sum_{p=0}^{L-1} r_{k,p}\mathbf{1}\{u_{j,k}\cdot x_p > 0\}(x_p \cdot x^*) \ge 0$$
because $x_p \cdot x^* = 1 + p p^* \ge 1 > 0$ (`dot_train_probe_ge_one`).

### Step 1: Per-Neuron Monotonicity
For any real numbers $a, z$ and $\Delta a, S \ge 0$, we have $(a + \Delta a)\varphi(z + aS) \ge a\varphi(z)$ (`neuron_probe_step_mono`):
- If $a \ge 0$, then $a + \Delta a \ge a \ge 0$ and $z + aS \ge z$, so $(a+\Delta a)\varphi(z+aS) \ge a\varphi(z)$.
- If $a < 0 \le a + \Delta a$, then $(a+\Delta a)\varphi(z+aS) \ge 0 \ge a\varphi(z)$.
- If $a \le a + \Delta a < 0$, then $z + aS \le z$, hence $0 \le \varphi(z+aS) \le \varphi(z)$, so multiplying by $a+\Delta a < 0$ reverses the inequality to $(a+\Delta a)\varphi(z+aS) \ge (a+\Delta a)\varphi(z) \ge a\varphi(z)$.

Summing over $j = 1, \dots, m$ yields $f_{\theta_{k+1}}(x^*) \ge f_{\theta_k}(x^*)$ for every $k \ge 0$ (`probe_output_mono`). By induction, $f_{\theta_k}(x^*) \ge f_{\theta_0}(x^*)$, so $f_{\theta_k}(x^*) < 0 \implies f_{\theta_0}(x^*) < 0$ (`probe_neg_subset_init`).

### Step 2: Exact Initialization Probability
Condition on $u_0 = (u_{1,0}, \dots, u_{m,0})$. Let $E_0 = \{\forall j \in \{1, \dots, m\},\; u_{j,0}\cdot x^* \le 0\}$.
- Because $x^* = (1, p^*, 0) \neq 0$, the random variables $u_{j,0}\cdot x^* \sim \mathcal{N}(0, \sigma^2 \|x^*\|^2)$ are independent centered Gaussians with positive variance, so $\mathbb{P}(u_{j,0}\cdot x^* \le 0) = \frac{1}{2}$ and $\mathbb{P}(E_0) = 2^{-m}$. On $E_0$, every $\varphi(u_{j,0}\cdot x^*) = 0$, so $f_{\theta_0}(x^*) = 0$ and the strict inequality $f_{\theta_0}(x^*) < 0$ fails.
- On the complement $E_0^c$, at least one $\varphi(u_{j,0}\cdot x^*) > 0$. Since $a_{1,0}, \dots, a_{m,0} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2)$ are independent of $u_0$, conditionally on $u_0 \in E_0^c$ the probe logit $f_{\theta_0}(x^*) = \sum_{j=1}^m a_{j,0}\varphi(u_{j,0}\cdot x^*)$ is a centered Gaussian with strictly positive variance $\sigma^2 \sum_{j=1}^m \varphi(u_{j,0}\cdot x^*)^2 > 0$, hence $\mathbb{P}(f_{\theta_0}(x^*) < 0 \mid u_0) = \frac{1}{2}$.

Integrating over $u_0$ gives
$$\mathbb{P}_{\theta_0}\bigl(f_{\theta_k}(x^*) < 0\bigr) \;\le\; \mathbb{P}_{\theta_0}\bigl(f_{\theta_0}(x^*) < 0\bigr) \;=\; \frac{1}{2}\bigl(1 - 2^{-m}\bigr) \;=\; \frac{1}{2} - 2^{-(m+1)} \;<\; \frac{1}{2}$$
(`o83_prob_bound_lt_half`). Because the events $\{f_{\theta_k}(x^*) < 0\}$ are nested decreasing in $k$, $\limsup_{k\to\infty}\mathbb{P}_{\theta_0}(f_{\theta_k}(x^*) < 0) = \lim_{k\to\infty}\mathbb{P}_{\theta_0}(f_{\theta_k}(x^*) < 0) \le \frac{1}{2} - 2^{-(m+1)} < \frac{1}{2}$. $\square$

---

## Verification

- Lean 4.33.0 file: `CoinLineTwoLayer.lean` (compiled with `lake env lean --trust=0`, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#25](https://github.com/Math-for-AI-Safety/MAIS/issues/25) (`@26david26`, 2026-08-24): MAIS-O83: candidate negative resolution — no coin-lover in the standard family (candidate-solution).
