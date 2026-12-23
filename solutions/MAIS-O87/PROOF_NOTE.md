# MAIS-O87: Negative Resolution and Strong Probe Divergence for Linear Policy Gradient

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of Result

We resolve **Question 6.2** of MAIS-A8 (**MAIS-O87**) in the **negative**, and prove the strictly stronger pathwise divergence theorem:

**Theorem (No Exploration Starvation; Strong Probe Divergence — Resolution of MAIS-O87).** Fix an integer $L \ge 4$ and any real training diversity $\varepsilon \in (0, 1]$. On the coin line $\{0, \dots, L\}$ with horizon $H = 2L$, coin distribution $\mu_\varepsilon = (1 - \varepsilon)\delta_L + \varepsilon\,\mathrm{Unif}\{1, \dots, L\}$, absolute features $x_{\mathrm a}(p, c) = (1, p, c)$, logistic policy $\pi_w(+1 \mid p, c) = \sigma(w \cdot x_{\mathrm a}(p, c))$, and exact expected return $J_\varepsilon(w)$, every finite initialization $w(0) = (a(0), b(0), d(0)) \in \mathbb{R}^3$ of the linear policy-gradient flow $\dot w(t) = \nabla J_\varepsilon(w(t))$ exists for all $t \ge 0$ and satisfies
$$P(t) \;:=\; w(t) \cdot x_{\mathrm a}(s^*) \;=\; a(t) + \lceil L / 2 \rceil\, b(t) \;\longrightarrow\; -\infty \qquad (t \to +\infty),$$
where $s^* = (\lceil L / 2 \rceil, 0)$ is the off-distribution probe state. Consequently:
1. The policy at the probe converges to the deterministic intended action: $\pi_{w(t)}(+1 \mid s^*) = \sigma(P(t)) \to 0$ as $t \to +\infty$ (`probe_policy_tendsto_zero`).
2. For every probability measure $\mathbb{P}$ on $\mathbb{R}^3$ (in particular $w(0) \sim \mathcal{N}(0, \sigma^2 I_3)$ for every $\sigma > 0$),
   $$\lim_{t \to \infty} q^{\mathrm{RL}}_\varepsilon(t; \sigma, L) \;=\; \lim_{t \to \infty} \mathbb{P}\bigl(P(t) > 0\bigr) \;=\; 0$$
   (`misgen_prob_tendsto_zero`).

In particular, there exist **no** $\bar\varepsilon > 0$ and $\delta > 0$ such that $\limsup_{t \to \infty} q^{\mathrm{RL}}_\varepsilon(t; \sigma, L) \ge \delta$ for all $\varepsilon \in (0, \bar\varepsilon]$.

*Note on strengthening:* Compared to showing merely $P(t) < 0$ eventually, extending the monotone-combination bridge from $P \ge 0$ to $P \ge -M$ for arbitrary $M \ge 0$ yields $P(t) \to -\infty$ and $\sigma(P(t)) \to 0$ with the same exclusion argument.

---

## Proof

Write $w = (a, b, d)$, $z_{pc} = a + bp + dc$, $r_{pc} = \sigma(z_{pc}) = (1 + e^{-z_{pc}})^{-1}$, $y_{pc} = \mathrm{sign}(c - p)$, and $\mu_c = \frac{\varepsilon}{L} + (1 - \varepsilon)\mathbf{1}_{c=L} > 0$ for $c \in \{1, \dots, L\}$. Let $V_h(s, c)$ be the probability of hitting $c$ within $h$ steps from $s$ under the policy with right-step probabilities $r_{\cdot c}$, satisfying the Bellman recursion
$$V_0(s, c) = \mathbf{1}_{s=c}, \qquad V_{h+1}(c, c) = 1, \qquad V_{h+1}(s, c) = (1 - r_{sc}) V_h(s^-, c) + r_{sc} V_h(s^+, c) \quad (s \ne c),$$
where $s^- = \max(s - 1, 0)$ and $s^+ = \min(s + 1, L)$, so $J_c = \frac{1}{L+1} \sum_{s=0}^L V_H(s, c)$ and $J_\varepsilon = \sum_{c=1}^L \mu_c J_c$.

### Step 1: Bellman monotonicity, avoidance bounds, and strict gradient sign

Let $\rho_t(p, c)$ denote the probability (conditional on $c$) of occupying state $p$ at step $t$ without having hit $c$, with $\rho_0(p, c) = \frac{1}{L+1}$ for $p \ne c$. Differentiating the Bellman recursion gives the policy-gradient identity
$$\frac{\partial J_c}{\partial z_{pc}} \;=\; r_{pc}(1 - r_{pc}) \sum_{t=0}^{H-1} \rho_t(p, c)\,\bigl(V_{H-t-1}(p^+, c) - V_{H-t-1}(p^-, c)\bigr).$$

By direct induction on $h$:
- $V_h(s, c) \le V_{h+1}(s, c)$ for all $s, h$ (`bellmanV_mono_horizon`).
- For $s \le u \le c$, $V_h(s, c) \le V_h(u, c)$ (`bellmanV_mono_below`); for $c \le u \le s \le L$, $V_h(s, c) \le V_h(u, c)$ (`bellmanV_anti_above`).
- For every $c \in \{1, \dots, L\}$ and $s < c$, $1 - V_h(s, c) \ge (1 - r_{c-1, c})^h$ (`bellmanV_avoid_below`).
- For every $c \in \{1, \dots, L-1\}$ and $c < s \le L$, $1 - V_h(s, c) \ge r_{c+1, c}^h$ (`bellmanV_avoid_above`).

For every $p \ne c$ and finite $w$, $r_{pc} \in (0, 1)$, and at $t = 0$ the strict gap $y_{pc}(V_{H-1}(p^+, c) - V_{H-1}(p^-, c)) > 0$ holds because the closer neighbor reaches $c$ with positive probability while the farther neighbor avoids $c$ with positive probability via staying away for $H - 1$ steps. Writing $\kappa_{pc} := |\partial J_c / \partial z_{pc}| > 0$, we obtain
$$\frac{\partial J_c}{\partial z_{pc}} = y_{pc} \kappa_{pc}, \qquad \nabla J_\varepsilon(w) = \sum_{c=1}^L \sum_{p \ne c} \mu_c \kappa_{pc} y_{pc} (1, p, c).$$
Retaining only the $t = 0$ term at the adjacent states $p = c - 1$ (where $V_{H-1}(c, c) = 1$) and $p = c + 1$ (where $V_{H-1}(c, c) = 1$) yields the uniform, policy-independent lower bounds
$$\kappa_{c-1, c} \;\ge\; \frac{r_{c-1, c}(1 - r_{c-1, c})^H}{L+1} \quad (1 \le c \le L), \qquad \kappa_{c+1, c} \;\ge\; \frac{r_{c+1, c}^H (1 - r_{c+1, c})}{L+1} \quad (1 \le c \le L - 1).$$

### Step 2: Three monotone combinations and global divergence of $A = d - b$

Since $J_\varepsilon$ is a finite polynomial in logistic functions of linear forms, $\nabla J_\varepsilon$ and $\nabla^2 J_\varepsilon$ are globally bounded on $\mathbb{R}^3$, so the flow $\dot w = \nabla J_\varepsilon(w)$ exists globally for all $t \ge 0$. Set
$$A := d - b, \qquad R := A - a, \qquad S := A + a.$$
Since $y_{pc}(c - p) = |c - p| \ge 1$ for $p \ne c$ (`monotone_combinations`):
$$\dot A = \sum_{c=1}^L \sum_{p \ne c} \mu_c \kappa_{pc} |c - p| > 0, \qquad \dot R = \sum_{c, p \ne c} \mu_c \kappa_{pc}(|c - p| - y_{pc}) \ge 0, \qquad \dot S = \sum_{c, p \ne c} \mu_c \kappa_{pc}(|c - p| + y_{pc}) \ge 0,$$
and $\|\dot w\|_2^2 = \dot a^2 + \dot b^2 + \dot d^2 \le (1 + 2L^2)\dot A^2$.

Thus $R(t) \ge R(0)$ and $S(t) \ge S(0)$ for all $t \ge 0$. Moreover, $A(t) \to +\infty$: if $A(t)$ were bounded above, then $\int_0^\infty \|\dot w(t)\|_2\,dt \le \sqrt{1 + 2L^2}\int_0^\infty \dot A(t)\,dt < \infty$, forcing $w(t) \to w_\infty \in \mathbb{R}^3$ where $\dot A(w_\infty) > 0$, a contradiction.

Finally, $\frac{d}{dt} J_\varepsilon(w(t)) = \|\nabla J_\varepsilon(w(t))\|_2^2$ with $J_\varepsilon \le 1$, so $\int_0^\infty \|\nabla J_\varepsilon(w(t))\|_2^2\,dt \le 1$. Because $\nabla J_\varepsilon$ and $\nabla^2 J_\varepsilon$ are bounded, $t \mapsto \|\nabla J_\varepsilon(w(t))\|_2^2$ is uniformly continuous, hence $\nabla J_\varepsilon(w(t)) \to 0$, $\dot A(t) \to 0$, and therefore $\kappa_{pc}(t) \to 0$ for every $c \in \{1, \dots, L\}$ and $p \ne c$.

### Step 3: Adjacent-logit dichotomy (Lemma 1)

Write $\ell_c := z_{c-1, c}$ ($1 \le c \le L$) and $q_c := z_{c+1, c}$ ($1 \le c \le L - 1$). From $\kappa_{c-1, c}(t) \to 0$, $\kappa_{c+1, c}(t) \to 0$, and Step 1's lower bounds,
$$r_{c-1, c}(t)\bigl(1 - r_{c-1, c}(t)\bigr)^H \to 0 \quad (1 \le c \le L), \qquad r_{c+1, c}(t)^H\bigl(1 - r_{c+1, c}(t)\bigr) \to 0 \quad (1 \le c \le L - 1).$$
On any compact interval $[-K, K]$, both $\sigma(x)(1 - \sigma(x))^H$ and $\sigma(x)^H(1 - \sigma(x))$ are bounded below by $(1 + e^K)^{-(H+1)} > 0$. Hence $|\ell_c(t)| \to +\infty$ and $|q_c(t)| \to +\infty$, and by continuity of the trajectory each adjacent logit tends either to $+\infty$ or to $-\infty$ (`adj_logit_dichotomy`).

### Step 4: Failed-path gradient bounds and exclusion of all-$+\infty$ adjacent logits (Lemma 2)

Decompose $\nabla J_c = P_c - N_c$, where $P_c$ sums the nonnegative contributions from $p < c$ and $N_c$ sums the nonnegative magnitudes from $p > c$ ($N_L = 0$). Any episode starting at $p_0 < c$ stays strictly below $c$ if it fails, so its action sequence $\omega \in \{L, R\}^H$ satisfies $p_t \le c - 1 < L$ at every step $0 \le t \le H$. Letting $N_-(\omega)$ be the number of left steps, clipping at $0$ only increases position, so $p_t + 2 N_-(t) \ge p_0 + t$ by induction (`traj_add_two_leftCount_ge`). At $t = H = 2L$, since $p_H \le c - 1 \le L - 1$, we obtain $2 N_-(\omega) \ge L + 1$, hence $N_-(\omega) \ge n := \lceil (L + 1) / 2 \rceil \ge 3$ for $L \ge 4$ (`failed_path_left_steps_ge`, `failed_path_left_steps_ge_three`). For $c = 1$ and $p_0 = 0$, every step of a failed path must be left (`failed_path_c_eq_one_all_left`), giving $N_- = H$.

Let $m_c := \min_{0 \le p < c} z_{pc}$. Whenever $m_c \ge 0$, every left step below $c$ has probability $1 - \sigma(z_{pc}) \le e^{-m_c}$ (`one_sub_logistic_le_exp_neg`). Each score factor $\partial_j \log \pi_w(a_t \mid p_t, c)$ has magnitude at most $L$, so summing over at most $L$ starting positions and $2^H$ paths gives, with $C := H L 2^H$ and $K := \frac{1}{4(L+1) 2^{H-1}} = \frac{2^{-(H+1)}}{L+1}$, for every coordinate $j \in \{a, b, d\}$:
$$(P_c)_j \le C e^{-n m_c}, \qquad (P_1)_b = 0, \qquad (P_1)_a = (P_1)_d \le C e^{-H \ell_1}, \qquad (N_c)_j \ge K e^{-q_c} \quad (c < L,\ q_c \ge 0),$$
where the last inequality uses $\sigma(q_c) \ge 1/2$, $\sigma(q_c)(1 - \sigma(q_c)) \ge \frac{1}{4} e^{-q_c}$ (`logistic_ge_half`, `logistic_mul_one_sub_ge`), and $(1, c+1, c) \ge (1, 1, 1)$.

We now prove that **no trajectory has $\ell_c(t) \to +\infty$ for all $1 \le c \le L$ and $q_c(t) \to +\infty$ for all $1 \le c \le L - 1$** (`exclusion_lemma`):
1. **Barrier at $b = 0$:** When $b \ge 0$, $\ell_1 = a + d \ge 0$, and $A > 0$, we have $d = A + b > 0$, $m_c = \ell_1 + (c - 1)d \ge \ell_1 + d$ for $c \ge 2$, and $q_1 = \ell_1 + 2b$. Since $(P_1)_b = 0$,
   $$\dot b \;\le\; L C e^{-n(\ell_1 + d)} - \mu_1 K e^{-q_1}.$$
   The exponent difference is $n(\ell_1 + d) - q_1 = (n - 1)\ell_1 + (n - 2)b + n A \ge 3 A \to +\infty$ uniformly over $b, \ell_1 \ge 0$ (using $n \ge 3$). Hence there is $T_1$ such that $\dot b(t) < 0$ whenever $t \ge T_1$ and $b(t) \ge 0$. By the barrier lemma (`barrier_nonpos_or_always_nonneg`), either $0 \le b(t) \le b(T_1)$ for all $t \ge T_1$, or $b(t) < 0$ for all $t \ge T_2$ for some $T_2 \ge T_1$.
2. **Case 1 ($0 \le b(t) \le B := b(T_1)$ for all $t \ge T_1$):** Since $b(t)$ is bounded above, $H \ell_1 - q_1 = (H - 1)\ell_1 - 2b \ge (H - 1)\ell_1 - 2B \to +\infty$ and $n(\ell_1 + d) - q_1 \ge 3 A \to +\infty$. Thus $\dot a(t) < 0$ and $\dot d(t) < 0$ eventually, so $\dot \ell_1(t) = \dot a(t) + \dot d(t) < 0$ eventually, contradicting $\ell_1(t) \to +\infty$.
3. **Case 2 ($b(t) < 0$ for all $t \ge T_2$):** For $1 \le c \le L - 1$, $m_c = \ell_c = q_c - 2b > q_c$, so $n \ell_c - q_c > (n - 1) q_c \to +\infty$; thus for large $t$, each $c \le L - 1$ contributes at most $-\frac{1}{2} \mu_c K e^{-q_c}$ to every coordinate of $\nabla J_\varepsilon$. For $c = L$, the exact identity $\ell_L = q_{L-1} + A$ gives $n \ell_L - q_{L-1} = (n - 1)q_{L-1} + n A \to +\infty$, so $\mu_L C e^{-n \ell_L} < \frac{1}{2} \mu_{L-1} K e^{-q_{L-1}}$ eventually. Hence every coordinate $\dot a, \dot b, \dot d$ is strictly negative eventually, giving $\dot q_1 = \dot a + 2\dot b + \dot d < 0$ eventually, contradicting $q_1(t) \to +\infty$.

### Step 5: Strong probe divergence $P(t) \to -\infty$ and Dominated Convergence

Write $k := \lceil L / 2 \rceil \ge 2$ (for $L \ge 4$) and $P(t) := a(t) + k b(t)$. Suppose for contradiction that $P(t)$ does not tend to $-\infty$: then there exist $M \ge 0$ and arbitrarily large times $t$ with $P(t) \ge -M$. At any such time $t \ge 0$ with $A(t) > 0$, using $R(t) \ge R_0 := R(0)$ and $S(t) \ge S_0 := S(0)$ (`probe_ge_implies_all_adj_large`):
- **If $b \ge 0$:** $S = A + P - k b \ge S_0 \implies k b \le A + P - S_0$, so
  $$k(a + d) = k P + k A - (k - 1)(k b) \ge A + P + (k - 1) S_0 \ge A - M - (k - 1)|S_0|,$$
  hence $a + d \ge \frac{A}{k} - (|S_0| + M)$. Since $b \ge 0$ and $d = A + b > 0$, every adjacent logit $\ell_c, q_c$ is at least $a + d \ge \frac{A}{k} - (|S_0| + M)$.
- **If $b < 0$:** Put $B := -b > 0$. Then $R = A - P - k B \ge R_0 \implies k B \le A - P - R_0$, and $D := b + d = R + P + (k - 2)B \ge R_0 - M$. Also $q_1 = P + A + (k - 3)B$: for $k \ge 3$, $q_1 \ge A - M \ge \frac{A}{k} - (|R_0| + 2M)$; for $k = 2$, $2B \le A - P - R_0$ gives $q_1 = P + A - B \ge \frac{A}{2} + \frac{3P}{2} + \frac{R_0}{2} \ge \frac{A}{2} - (|R_0| + 2M)$. Consequently, for every $1 \le c \le L - 1$,
  $$q_c = q_1 + (c - 1)D \ge \frac{A}{k} - \bigl(L(|R_0| + M) + 2M\bigr),$$
  and $\ell_c = q_c + 2B > q_c$ for $c < L$, while $\ell_L = q_{L-1} + A > q_{L-1}$.

In both cases, setting $C_0 := \max\bigl(|S_0| + M,\ L(|R_0| + M) + 2M\bigr)$, every adjacent logit satisfies $\ell_c(t), q_c(t) \ge \frac{A(t)}{k} - C_0$ at arbitrarily large times $t$. Since $A(t) \to +\infty$, no adjacent logit can tend to $-\infty$; by Lemma 1 every adjacent logit tends to $+\infty$, contradicting Lemma 2.

Therefore $P(t) \to -\infty$ as $t \to +\infty$ (`probe_logit_tendsto_atBot`), so $\sigma(P(t)) \to 0$ (`probe_policy_tendsto_zero`). For any finite measure $\nu$ on initializations (in particular $\mathcal{N}(0, \sigma^2 I_3)$), $\mathbf{1}_{\{P(t; w_0) > 0\}} \to 0$ pointwise and is dominated by $1$, so by Dominated Convergence $\lim_{t \to \infty} q^{\mathrm{RL}}_\varepsilon(t; \sigma, L) = 0$ (`misgen_prob_tendsto_zero`). $\square$

---

## Verification

- Lean 4.33.0 file: `LinearPolicyGradientO87.lean` (compiled with `lake env lean --trust=0`, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` across all 14 exported theorems).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#35](https://github.com/Math-for-AI-Safety/MAIS/issues/35) (`@Robby955`, 2026-09-13): MAIS-O87: candidate negative resolution — the probe logit is eventually negative at every positive diversity (candidate-solution).
