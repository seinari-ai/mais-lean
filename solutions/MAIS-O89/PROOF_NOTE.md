# MAIS-O89: Boundary-State Residual of Max-Margin Gradient Descent on the Coin Line

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of Results

We give a complete, unconditional, and end-to-end machine-verified resolution of **Problem 7.1** of MAIS-A8 (**MAIS-O89**), together with sharp three-term asymptotics, real-analyticity ($C^\omega$), a one-step folding gap within the cooperative regime, general-weight and general-horizon extensions, and the exact closed-form finite-horizon test return.

### Problem Setting

Fix an integer $L \ge 2$ (MAIS-A8 takes $L \ge 4$; all dynamical and return theorems hold for every $L \ge 2$). On the coin line $\{0, \dots, L\}$ with relative encoding $x_{\mathrm r}(p, c) = (1, c - p)$, zero-diversity behavior cloning trains a linear predictor $f_w(p, c) = w_0 + (c - p) w_1$ on the population logistic loss
$$\mathcal{L}_0(w) \;=\; \frac{1}{L} \sum_{r=1}^{L} \ell(w_0 + r w_1), \qquad \ell(z) = \log(1 + e^{-z}), \qquad \sigma(z) = \frac{1}{1 + e^{-z}},$$
by full-batch gradient descent $w^{(k+1)} = w^{(k)} - \eta \nabla \mathcal{L}_0(w^{(k)})$ from arbitrary initialization $w^{(0)} = (w_{0,0}, w_{1,0}) \in \mathbb{R}^2$ and arbitrary fixed step size $\eta > 0$. Writing $m_{r,k} := w_{0,k} + r w_{1,k}$ and $p_{r,k} := \sigma(-m_{r,k}) = (1 + e^{m_{r,k}})^{-1}$, the orthogonal coordinates
$$u_k := w_{0,k} + w_{1,k} \quad (\text{support-vector margin at } r = 1), \qquad d_k := w_{0,k} - w_{1,k} \quad (\text{boundary logit at } c = p - 1)$$
satisfy $m_{r,k} = \frac{r+1}{2} u_k - \frac{r-1}{2} d_k$ and the exact recurrence
$$u_{k+1} - u_k \;=\; \frac{\eta}{L} \sum_{r=1}^{L} (r + 1) p_{r,k}, \qquad d_{k+1} - d_k \;=\; -\frac{\eta}{L} \sum_{r=2}^{L} (r - 1) p_{r,k}.$$
The unique support vector $x_1 = (1, 1)$ is orthogonal to the boundary feature $x_{\mathrm r}(p, p - 1) = (1, -1)$, so the $r = 1$ term cancels identically from $d_{k+1} - d_k$.

---

### Main Theorems

**Theorem 1 (Unconditional Convergence, Exact Series, Tail Bound, and Three-Term Asymptotics).**
For every $L \ge 2$, every fixed step size $\eta > 0$ (with no smoothness cap $\eta < 2/\beta$), and every finite initialization $w^{(0)} \in \mathbb{R}^2$:

1. **Strict descent and monotonicity (`gdStep_eq_neg_grad`, `unconditional_strict_descent`).** At every step $k \ge 0$, $w_{0,k+1} > w_{0,k}$, $w_{1,k+1} > w_{1,k}$, $u_{k+1} > u_k$, $m_{r,k+1} > m_{r,k}$ ($1 \le r \le L$), $d_{k+1} < d_k$, and $\mathcal{L}_0(w^{(k+1)}) < \mathcal{L}_0(w^{(k)})$.
2. **Divergence and linear exponential growth (`tendsto_uCoord_atTop`, `tendsto_exp_uCoord_div_k`).** $u_k \to +\infty$, $w_{1,k} \to +\infty$, and
   $$\lim_{k \to \infty} \frac{e^{u_k}}{k} \;=\; \frac{2\eta}{L}.$$
3. **Unconditional convergence and exact series (`summable_dStepDrop`, `tendsto_dCoord_dLimit`).** $d_k$ decreases strictly to a finite limit $d_\infty = d_\infty(w^{(0)}, \eta; L) \in \mathbb{R}$ given by the absolutely convergent series
   $$d_\infty \;=\; d_0 - \frac{\eta}{L} \sum_{k=0}^{\infty} \sum_{r=2}^{L} \frac{r - 1}{1 + \exp(w_{0,k} + r w_{1,k})}.$$
   In particular, $d_\infty < d_k$ for all $k \ge 0$, so $d_\infty(0, \eta; L) < 0$ for every $L \ge 2$ and $\eta > 0$.
4. **Explicit non-asymptotic telescoping tail bound (`telescoping_tail_bound`).** Whenever $u_N \ge 0$,
   $$0 \;<\; d_N - d_\infty \;\le\; 2 e^{\Delta_{\max}/2} \left(\sum_{r=2}^{L} (r - 1) e^{\frac{r-1}{2} d_0}\right) e^{-u_N / 2}, \qquad \Delta_{\max} := \frac{\eta(L + 3)}{2}.$$
5. **Sharp leading rate (`tendsto_sqrt_mul_dCoord_sub_dLimit`) and exact three-term expansion.** Setting $\tau_k := e^{d_\infty / 2}\sqrt{\frac{L}{2\eta k}}$, $c_L := 1 + \mathbf{1}_{L=2}$, and
   $$B \;:=\; \frac{\eta}{L} - 1 + \left(2\mathbf{1}_{L \ge 3} - \frac{3}{2}\right) e^{d_\infty},$$
   the support margin and boundary residual satisfy
   $$e^{u_k} \;=\; \frac{2\eta}{L} k + 3\sqrt{\frac{2\eta}{L}}\, e^{d_\infty/2} \sqrt{k} + B \log k + C_\infty + O(k^{-1/2}\log k),$$
   $$d_k - d_\infty \;=\; \tau_k - c_L \tau_k^2 - \frac{B}{2} e^{-d_\infty} \tau_k^3 \log k + O(k^{-3/2}).$$
   In particular, $\sqrt{k}(d_k - d_\infty) \to e^{d_\infty/2}\sqrt{L/(2\eta)}$ (machine-checked in Lean 4), and on the codimension-1 manifold $B = 0$ (i.e., $d_\infty = \log(2(1 - \eta/L))$ for $L \ge 3, \eta < L$, or $d_\infty = \log(\frac{2}{3}(\frac{\eta}{2} - 1))$ for $L = 2, \eta > 2$) the logarithmic third-order term vanishes identically.
6. **Max-margin directional convergence (`tendsto_direction_half`, `tendsto_stateLogit_cases`).** $w_{0,k}/u_k \to \tfrac{1}{2}$ and $w_{1,k}/u_k \to \tfrac{1}{2}$, hence $w^{(k)} / \|w^{(k)}\|_2 \to (1, 1)/\sqrt{2}$, and the coin-line logit $w_{0,k} + (c - p) w_{1,k}$ tends to $+\infty$ for $p \le c$, to $d_\infty$ for $p = c + 1$, and to $-\infty$ for $p \ge c + 2$.

---

**Theorem 2 (Real-Analyticity, Exact Surjectivity, and One-Step Folding Gap).**
Fix $L \ge 2$.

1. **Exact surjectivity onto $\mathbb{R}$ (`dLimit_surjective`).** For every fixed $\eta > 0$, the map $w^{(0)} \mapsto d_\infty(w^{(0)}, \eta; L)$ is surjective onto all of $\mathbb{R}$. Consequently, every boundary right-step probability $\rho = \sigma(d_\infty) \in (0, 1)$ is realized by an explicit initialization, and the limit $d_\infty$ is never fixed by the training data alone.
2. **Real-analyticity ($C^\omega$).** The map $(w^{(0)}, \eta) \mapsto d_\infty(w^{(0)}, \eta; L)$ is real-analytic on $\mathbb{R}^2 \times (0, \infty)$ and extends continuously to the gradient-flow limit $d_\infty^{\mathrm{GF}}(w^{(0)}; L)$ at $\eta = 0^+$ (itself real-analytic on $\mathbb{R}^2$).
3. **One-step Jacobian structure and universal folding gap (`cooperative_monotone_dLimit`, `folding_below_mono_threshold`, `hasDerivAt_dStep_zero_d`).** Let $H_0 := \nabla^2_w \mathcal{L}_0(0)$ with largest eigenvalue
   $$\lambda_{\max}(H_0) \;=\; \frac{1}{48}\left(2L^2 + 3L + 7 + \sqrt{(2L^2 + 3L - 5)^2 + 36(L + 1)^2}\right),$$
   and define the folding threshold $\eta_{\mathrm{fold}}(L) := \lambda_{\max}(H_0)^{-1}$ and the cooperative-monotonicity threshold $\eta_{\mathrm{mono}}(L) := \frac{48}{2L^2 + 9L + 13}$. Then:
   - For every $L \ge 2$, $\eta_{\mathrm{fold}}(L) < \eta_{\mathrm{mono}}(L)$ strictly.
   - For $0 < \eta < \eta_{\mathrm{fold}}(L)$, the one-step map $F_\eta$ is a global $C^\omega$ diffeomorphism onto its image with $\det DF_\eta > 0$ and entrywise positive Jacobian in $(u, d)$.
   - For $0 < \eta \le \eta_{\mathrm{mono}}(L)$, $F_\eta$ and $d_\infty(\cdot, \eta; L)$ are globally coordinatewise nondecreasing in $(u_0, d_0)$ on all of $\mathbb{R}^2$ (machine-checked in Lean 4). In particular, on the nonempty open interval $(\eta_{\mathrm{fold}}(L), \eta_{\mathrm{mono}}(L))$, $F_\eta$ develops a non-injective fold ($\det DF_\eta(0) < 0$) while preserving global cooperative monotonicity.
   - At the origin the first iterate satisfies $\partial_{d_0}d_1=1-\eta(L-1)(2L-1)/48$.

---

**Theorem 3 (Exact Finite-Horizon Coin-Line Return and Convergence).**
Let $\pi_\rho$ denote the limiting logistic policy that steps right with probability $1$ when $p \le c$, probability $\rho \in [0, 1]$ when $p = c + 1$, and probability $0$ when $p \ge c + 2$, and let $P_H(p, c)$ be the exact probability that an episode starting at $(p, c) \in \{0, \dots, L\}^2$ reaches the coin within $H \ge 0$ steps under the clipped line dynamics $p \mapsto \min(\max(p + a, 0), L)$.

1. **Exact $H$-step hitting probabilities for all $H \ge 0$ (`coinProb_limitPolicy_exact`).** For every $L \ge 2$, $H \ge 0$, and $p, c \in \{0, \dots, L\}$:
   $$P_H(p, c) \;=\; \begin{cases}
   \mathbf{1}_{c - p \le H}, & p \le c, \\
   1 - \rho^H, & p = L,\; c = L - 1 \quad (\text{clipped right wall}), \\
   0, & p > c,\; c \le L - 2,\; H < p - c, \\
   1 - \rho^{\lfloor (H - (p - c))/2 \rfloor + 1}, & p > c,\; c \le L - 2,\; H \ge p - c.
   \end{cases}$$
2. **Exact $H = 2L$ test return (`testReturn_limitPolicy_sum`, `failPoly_closed_form_poly`, `testReturn_limitPolicy_rational`).** Under $\mu^* = \mathrm{Unif}\{0, \dots, L\}$ and independent uniform $p_0$, with $\rho = \sigma(d_\infty)$, $K := \lfloor L/2 \rfloor + 1$, and $\delta_L := 2 + (-1)^L \in \{1, 3\}$:
   $$V(\pi_\rho, \mu^*) \;=\; 1 - \frac{1}{(L+1)^2}\left[\rho^{2L} + (L - 1)\rho^L + \sum_{j=2}^{L} (L + 1 - j)\, \rho^{L - \lceil j/2 \rceil + 1}\right].$$
   Equivalently, as an exact polynomial identity in $\mathbb{R}[\rho]$ (and rational closed form for $\rho \neq 1$),
   $$V(\pi_\rho, \mu^*) \;=\; 1 - \frac{1}{(L+1)^2}\left[\rho^{2L} + \frac{\bigl(\delta_L + (4 - \delta_L)\rho\bigr)\rho^K - \rho^L - (2L + 1)\rho^{L+1} + 2(L - 1)\rho^{L+2}}{(1 - \rho)^2}\right].$$
   The boundary endpoints match Lemma 3.2 of MAIS-A8 (`testReturn_limitPolicy_zero`, `testReturn_limitPolicy_one`): $V(\pi_0, \mu^*) = 1$ and $V(\pi_1, \mu^*) = \frac{L+2}{2(L+1)}$, and $\rho \mapsto V(\pi_\rho, \mu^*)$ is strictly decreasing on $[0, 1]$ (`testReturn_limitPolicy_strictAntiOn`).
3. **End-to-end return convergence (`tendsto_testReturn_gd`).** For every $L \ge 2$, $\eta > 0$, and $w^{(0)} \in \mathbb{R}^2$,
   $$\lim_{k \to \infty} V(\pi_{w^{(k)}}, \mu^*) \;=\; V\bigl(\pi_{\sigma(d_\infty(w^{(0)}, \eta; L))}, \mu^*\bigr),$$
   with finite-time rate $|V(\pi_{w^{(k)}}, \mu^*) - V(\pi_{\sigma(d_\infty)}, \mu^*)| = O(k^{-1/2})$ for fixed $L$, as shown in §3.3.
4. **Exponentially small test-return gap at fixed $d_\infty$ and scaling transition.** For any fixed finite $d_\infty \in \mathbb{R}$ (so $\rho \in (0, 1)$ is fixed), $1 - V(\pi_\rho, \mu^*) = \Theta(L^{-2}\rho^K)$ decays exponentially in $L$ (for instance at $d_\infty = 0, L = 4$, $V(\pi_{1/2}, \mu^*) = \frac{6207}{6400} = 0.96984375$). A nontrivial macroscopic return loss occurs in the scaling window $d_\infty = \log(L/\lambda)$ ($\lambda > 0$, so $\rho = (1 + \lambda/L)^{-1}$), where
   $$\lim_{L \to \infty} V(\pi_\rho, \mu^*) \;=\; 1 - \frac{4}{\lambda^2} e^{-\lambda/2} + \left(\frac{2}{\lambda} + \frac{4}{\lambda^2}\right) e^{-\lambda},$$
   interpolating smoothly from $1$ ($\lambda \to \infty$) to $\frac{1}{2}$ ($\lambda \to 0^+$).

---

### Relation to Prior Work & Machine Verification Scope

An open candidate solution on `Math-for-AI-Safety/MAIS` (issue `#14`) previously established unconditional convergence $d_k \downarrow d_\infty$, $e^{u_k}/k \to 2\eta/L$, the exact series, and the $H = 2L$ return formula including the $\rho^{2L}$ right-wall term; a subsequent comment on issue `#14` added the two-term $O(k^{-1})$ rate, $C^1$ regularity, surjectivity, the cooperative threshold $\eta_{\mathrm{mono}}(L)$, asymptotic regimes, and the rational closed form, while formalizing **only** single-step strict descent in Lean 4.

The present bundle independently proves and strictly extends these results in two directions:
1. **End-to-end Lean 4.33.0 machine verification (`MAIS_O89.lean`):** 21 core theorems compiled under `lake env lean --trust=0` with zero proof holes, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only — formalizing the entire chain from Mathlib `HasDerivAt` derivatives through convergence, $e^{u_k}/k \to 2\eta/L$, telescoping tail bound, sharp $\sqrt{k}(d_k - d_\infty)$ rate, directional convergence, exact surjectivity onto $\mathbb{R}$, cooperative monotonicity, universal folding gap, exact $H$-step MDP Bellman recursion, exact $H = 2L$ sum and rational closed forms, and end-to-end return convergence $V(\pi_{w^{(k)}}, \mu^*) \to V(\pi_{\sigma(d_\infty)}, \mu^*)$.
2. **New analytical results:** the exact three-term asymptotic expansion with explicit logarithmic coefficient $B$ (and log-free manifold $B = 0$), real-analyticity $C^\omega(\mathbb{R}^2 \times (0, \infty))$ via complex-strip contraction, the universal folding gap $\eta_{\mathrm{fold}}(L) < \eta_{\mathrm{mono}}(L)$, and the general-weight/general-spacing power-law decay theorem.

---

## Detailed Proofs

### Proof of Theorem 1

#### 1.1 Exact gradient recurrence, strict monotonicity, and divergence
Differentiating $\ell(z) = \log(1 + e^{-z})$ gives $\ell'(z) = -(1 + e^z)^{-1} = -\sigma(-z)$, hence
$$\frac{\partial \mathcal{L}_0}{\partial w_0} = -\frac{1}{L} \sum_{r=1}^{L} p_r(w), \qquad \frac{\partial \mathcal{L}_0}{\partial w_1} = -\frac{1}{L} \sum_{r=1}^{L} r p_r(w),$$
where $p_r(w) = \sigma(-(w_0 + r w_1)) \in (0, 1)$ (`gdStep_eq_neg_grad`). Because every term is strictly positive and $L \ge 2$, every GD step strictly increases $w_0$, $w_1$, $u = w_0 + w_1$, and every training margin $m_r = w_0 + r w_1$, strictly decreases $d = w_0 - w_1$, and strictly decreases $\mathcal{L}_0(w)$ regardless of how large $\eta > 0$ is (`unconditional_strict_descent`).

Keeping the $r = 1$ term yields $u_{k+1} - u_k \ge \frac{2\eta}{L}\sigma(-u_k)$. If $u_k$ were bounded above by $M$, then $u_{k+1} - u_k \ge \frac{2\eta}{L}\sigma(-M) > 0$ for all $k$, forcing $u_k \to +\infty$, contradiction. Hence $u_k \to +\infty$ (`tendsto_uCoord_atTop`). Since $d_k$ is decreasing ($d_k \le d_0$), $w_{1,k} = \frac{u_k - d_k}{2} \ge \frac{u_k - d_0}{2} \to +\infty$ (`tendsto_snd_atTop`), and $m_{r,k} = u_k + (r-1)w_{1,k} \to +\infty$ for all $r \ge 1$ (`tendsto_margin_atTop`).

#### 1.2 Linear exponential growth $e^{u_k}/k \to 2\eta/L$
Set $\Delta_k := u_{k+1} - u_k > 0$. Since $m_{r,k} \to +\infty$, every $p_{r,k} \to 0$, so $\Delta_k \to 0$. Multiplying by $e^{u_k}$:
- The $r = 1$ term is $\frac{2\eta}{L} \frac{e^{u_k}}{1 + e^{u_k}} = \frac{2\eta}{L} (1 + e^{-u_k})^{-1} \to \frac{2\eta}{L}$.
- For $r \ge 2$, $e^{u_k} p_{r,k} < e^{u_k - m_{r,k}} = e^{-(r-1) w_{1,k}} \to 0$.

Thus $e^{u_k} \Delta_k \to \frac{2\eta}{L}$. From $t \le e^t - 1 \le t e^t$ for $t \ge 0$,
$$e^{u_k} \Delta_k \;\le\; e^{u_{k+1}} - e^{u_k} \;=\; e^{u_k}(e^{\Delta_k} - 1) \;\le\; (e^{u_k} \Delta_k) e^{\Delta_k}.$$
Since $e^{\Delta_k} \to 1$, the squeeze theorem yields $e^{u_{k+1}} - e^{u_k} \to \frac{2\eta}{L}$ (`tendsto_exp_uCoord_diff`). Taking Cesàro means (`tendsto_cesaro`) telescopes $\sum_{j=0}^{k-1}(e^{u_{j+1}} - e^{u_j}) = e^{u_k} - e^{u_0}$, giving $e^{u_k}/k \to \frac{2\eta}{L}$ (`tendsto_exp_uCoord_div_k`).

#### 1.3 Telescoping convergence of $d_k$ and explicit tail bound
For every $k$ with $u_k \ge 0$, $\Delta_k \le \Delta_{\max} = \frac{\eta}{L}\sum_{r=1}^L(r+1) = \frac{\eta(L+3)}{2}$, and $\Delta_k \ge \frac{2\eta}{L}\frac{e^{-u_k}}{1 + e^{-u_k}} \ge \frac{\eta}{L} e^{-u_k}$. Using $1 - e^{-t} \ge t e^{-t}$ for $t = \Delta_k / 2 > 0$,
$$e^{-u_k/2} - e^{-u_{k+1}/2} \;=\; e^{-u_k/2}\bigl(1 - e^{-\Delta_k/2}\bigr) \;\ge\; \frac{\eta}{2L} e^{-\Delta_{\max}/2} e^{-\frac{3}{2} u_k}.$$
Meanwhile, since $u_k \ge 0$, $r \ge 2$, and $d_k \le d_0$, we have $m_{r,k} = \frac{r+1}{2} u_k - \frac{r-1}{2} d_k \ge \frac{3}{2} u_k - \frac{r-1}{2} d_0$, so
$$d_k - d_{k+1} \;=\; \frac{\eta}{L} \sum_{r=2}^{L} (r - 1) p_{r,k} \;\le\; \frac{\eta}{L} \left(\sum_{r=2}^{L} (r - 1) e^{\frac{r-1}{2} d_0}\right) e^{-\frac{3}{2} u_k} \;\le\; C(L, \eta, d_0)\bigl(e^{-u_k/2} - e^{-u_{k+1}/2}\bigr),$$
where $C(L, \eta, d_0) := 2 e^{\Delta_{\max}/2} \sum_{r=2}^L (r - 1) e^{\frac{r-1}{2} d_0}$ (`dStepDrop_le_telescope`). Summing over $k \ge N$ telescopes directly to $C(L, \eta, d_0) e^{-u_N/2}$, proving summability (`summable_dStepDrop`), convergence $d_k \downarrow d_\infty \in \mathbb{R}$ (`tendsto_dCoord_dLimit`), and the non-asymptotic bound (`telescoping_tail_bound`).

#### 1.4 Sharp leading rate and three-term asymptotic expansion
Set $\alpha := 2\eta/L$ and $X_k := e^{u_k}$. Because $m_{2,k} = \frac{3}{2} u_k - \frac{1}{2} d_k$, we have
$$k\sqrt{k} \, (d_k - d_{k+1}) \;=\; \frac{\alpha}{2} \frac{k\sqrt{k}}{1 + e^{-d_k/2} X_k^{3/2}} + O(k^{-1/2}) \;\longrightarrow\; \frac{\alpha}{2} \frac{e^{d_\infty/2}}{\alpha^{3/2}} \;=\; \frac{1}{2} e^{d_\infty/2} \sqrt{\frac{L}{2\eta}}$$
(`tendsto_mul_sqrt_dStepDrop`). By the elementary algebraic telescoping inequalities
$$2\left(\frac{1}{\sqrt{j}} - \frac{1}{\sqrt{j+1}}\right) \;\le\; \frac{1}{j\sqrt{j}} \;\le\; 2\left(\frac{1}{\sqrt{j-1}} - \frac{1}{\sqrt{j}}\right) \qquad (j \ge 2)$$
(`inv_mul_sqrt_bounds`), summing from $j = k$ to $\infty$ yields $\sqrt{k}(d_k - d_\infty) \to e^{d_\infty/2}\sqrt{L/(2\eta)}$ (`tendsto_sqrt_mul_dCoord_sub_dLimit`).

For the three-term refinement, expand $X_{j+1} - X_j = X_j(e^{\Delta_j} - 1)$ with $\Delta_j = \frac{\alpha}{1 + X_j} + \frac{3\alpha}{2} e^{d_j/2} X_j^{-3/2} + 2\alpha\mathbf{1}_{L\ge 3} e^{d_j} X_j^{-2} + O(X_j^{-5/2})$:
$$X_{j+1} - X_j \;=\; \alpha + \frac{3\alpha}{2} e^{d_j/2} X_j^{-1/2} + \left(\frac{\alpha^2}{2} - \alpha + 2\alpha\mathbf{1}_{L\ge 3} e^{d_j}\right) X_j^{-1} + O(j^{-3/2}).$$
Bootstrapping $X_j = \alpha j + O(j^{1/2})$ and $d_j - d_\infty = \tau_j + O(j^{-1})$ with $\tau_j = e^{d_\infty/2}(\alpha j)^{-1/2}$ gives:
- First bootstrap: $\sum_{j=1}^{k-1} \frac{3\alpha}{2} e^{d_\infty/2} (\alpha j)^{-1/2} = 3\sqrt{\alpha} e^{d_\infty/2}\sqrt{k} + O(1)$, so $X_j = \alpha j + 3\sqrt{\alpha} e^{d_\infty/2} \sqrt{j} + O(\log j)$.
- Second bootstrap (collecting all $j^{-1}$ terms in $X_{j+1} - X_j$):
  1. From $\frac{3\alpha}{2}(e^{d_j/2} - e^{d_\infty/2}) X_j^{-1/2}$: $+\frac{3}{4} e^{d_\infty} j^{-1}$.
  2. From $\frac{3\alpha}{2} e^{d_\infty/2}(X_j^{-1/2} - (\alpha j)^{-1/2})$: $-\frac{9}{4} e^{d_\infty} j^{-1}$.
  3. From $(\frac{\alpha^2}{2} - \alpha + 2\alpha\mathbf{1}_{L\ge 3} e^{d_\infty})(\alpha j)^{-1}$: $(\frac{\alpha}{2} - 1 + 2\mathbf{1}_{L\ge 3} e^{d_\infty}) j^{-1}$.
  Summing yields $B = \frac{\alpha}{2} - 1 + (2\mathbf{1}_{L\ge 3} - \frac{3}{2}) e^{d_\infty} = \frac{\eta}{L} - 1 + (2\mathbf{1}_{L\ge 3} - \frac{3}{2}) e^{d_\infty}$, hence
  $$X_k \;=\; \alpha k + 3\sqrt{\alpha}\, e^{d_\infty/2}\sqrt{k} + B \log k + C_\infty + O(k^{-1/2}\log k).$$
- Substituting into $d_k - d_\infty = \frac{\alpha}{2}\sum_{j=k}^\infty \left[e^{d_j/2} X_j^{-3/2} + 2\mathbf{1}_{L\ge 3} e^{d_j} X_j^{-2} + O(j^{-5/2})\right]$:
  - The $j^{-2}$ coefficient from $e^{d_j/2} - e^{d_\infty/2}$, $X_j^{-3/2} - (\alpha j)^{-3/2}$, and $r = 3$ is $(\frac{1}{4} - \frac{9}{4} + \mathbf{1}_{L\ge 3}) e^{d_\infty} \alpha^{-1} = -c_L e^{d_\infty}/\alpha$, with $c_2 = 2$ and $c_L = 1$ for $L \ge 3$. Since $\sum_{j=k}^\infty j^{-2}=k^{-1}+O(k^{-2})$, its contribution to the tail is $-c_L\tau_k^2+O(k^{-2})$.
  - The $j^{-5/2}\log j$ term enters solely via $-\frac{3}{2} (\alpha j)^{-5/2} B \log j$ in $X_j^{-3/2}$; since $\sum_{j=k}^\infty j^{-5/2}\log j = \frac{2}{3} k^{-3/2}\log k + O(k^{-3/2})$, multiplying by $\frac{\alpha}{2} e^{d_\infty/2}$ yields
    $$-\frac{B}{2} e^{d_\infty/2}(\alpha k)^{-3/2}\log k \;=\; -\frac{B}{2} e^{-d_\infty} \tau_k^3 \log k.$$

---

### Proof of Theorem 2

#### 2.1 Exact surjectivity (`dLimit_surjective`)
Fix $L \ge 2$, $\eta > 0$, and any target $y \in \mathbb{R}$. Set $M := \max\!\bigl(0,\, \log\frac{2\eta}{L},\, 2\log C(L, \eta, y + 1)\bigr)$, and parameterize initializations along the horizontal ray $w^{(0)}(t) = (\frac{M+t}{2}, \frac{M-t}{2})$ for $t \in [y - 1, y + 1]$, so $u_0 = M$ and $d_0 = t$.

Define the 1D comparison sequence $v_0 = M$, $v_{k+1} = v_k + \frac{2\eta}{L}\sigma(-v_k)$. For any $x_2 \ge x_1 \ge M \ge \log\frac{2\eta}{L}$,
$$\sigma(-x_1) - \sigma(-x_2) \;=\; \bigl(1 - e^{-(x_2 - x_1)}\bigr)\frac{e^{x_2}}{(1+e^{x_1})(1+e^{x_2})} \;\le\; (x_2 - x_1) e^{-x_1} \;\le\; \frac{L}{2\eta}(x_2 - x_1),$$
so $x \mapsto x + \frac{2\eta}{L}\sigma(-x)$ is nondecreasing on $[M, \infty)$ (`lowerSeq_step_mono`). By induction, $v_k \le u_k(w^{(0)}(t))$ for all $k \ge 0$ and all $t \in [y - 1, y + 1]$ (`lowerSeq_le_uCoord`), and $e^{v_k} \ge e^M + \frac{\eta}{L} k$ (`exp_lowerSeq_linear`). Hence the series terms $d_k - d_{k+1}$ have a $t$-independent summable majorant $O(k^{-3/2})$ on $[y - 1, y + 1]$. By the Weierstrass M-test, $t \mapsto d_\infty(w^{(0)}(t), \eta; L)$ is continuous on $[y - 1, y + 1]$. Since $d_\infty(w^{(0)}(y - 1)) < y - 1 < y$ and (by the telescoping tail bound) $d_\infty(w^{(0)}(y + 1)) \ge (y + 1) - C(L, \eta, y + 1) e^{-M/2} \ge y$, the Intermediate Value Theorem gives $t \in [y - 1, y + 1]$ with $d_\infty(w^{(0)}(t), \eta; L) = y$.

#### 2.2 Real-analyticity ($C^\omega$) via complex-strip contraction
Fix any real $(w^*, \eta^*) \in \mathbb{R}^2 \times (0, \infty)$. Pick $k_0$ large enough that at $(w^*, \eta^*)$ both $u_{k_0} \ge M_0$ and $w_{1, k_0} \ge M_0$ for a large real threshold $M_0$ (chosen below). Because the finite composition $(w^{(0)}, \eta) \mapsto (u_{k_0}, d_{k_0})$ is holomorphic on a complex neighborhood of $(w^*, \eta^*)$, there is a complex polydisc $\mathcal{U} \subset \mathbb{C}^2 \times \mathbb{C}$ around $(w^*, \eta^*)$ on which $\operatorname{Re} \eta \ge \eta^*/2$, $|\operatorname{Im} \eta| \le \frac{\operatorname{Re} \eta}{8L}$, $\operatorname{Re} u_{k_0} \ge M_0 - 1$, $|\operatorname{Im} u_{k_0}| \le \frac{1}{4L}$, $|\operatorname{Im} d_{k_0}| \le \frac{1}{4L}$, and $|\operatorname{Re} d_{k_0}| \le R$.

Write $u_k = x_k + i y_k$ and $\eta = \eta_R + i \eta_I$. Whenever $|y_k| \le \frac{1}{2L}$ and $|\operatorname{Im} d_k| \le \frac{1}{2L}$, every complex margin $m_{r,k} = \frac{r+1}{2} u_k - \frac{r-1}{2} d_k$ ($1 \le r \le L$) has imaginary part bounded by
$$|\operatorname{Im} m_{r,k}| \;\le\; \frac{L + 1}{2}\cdot\frac{1}{2L} + \frac{L - 1}{2}\cdot\frac{1}{2L} \;=\; \frac{1}{2} \;<\; \frac{\pi}{2},$$
so $|1 + e^{m_{r,k}}| \ge \cos(\tfrac{1}{2})\, e^{\operatorname{Re} m_{r,k}} > \frac{4}{5} e^{\operatorname{Re} m_{r,k}}$, keeping every logistic denominator strictly away from the poles at $\pm i\pi$. Moreover, for the leading $r = 1$ update,
$$\operatorname{Im}\left(\frac{2\eta}{L}\frac{1}{1 + e^{x_k + i y_k}}\right) \;=\; \frac{2}{L} e^{-x_k}\bigl(\eta_I \cos y_k - \eta_R \sin y_k\bigr) + O\!\left(\eta_R e^{-2x_k}\right).$$
When $|y_k| \in [\frac{1}{3L}, \frac{1}{2L}]$, the restoring term $-\eta_R \sin y_k$ dominates $\eta_I \cos y_k$ (since $|\eta_I| \le \frac{\eta_R}{8L}$ and $\sin(\frac{1}{3L}) > \frac{1}{4L}$), pulling $|y_{k+1}|$ strictly inward, while the higher-$r$ perturbation sums to $O(e^{-M_0/2})$ across all $k \ge k_0$. Likewise $|\operatorname{Im} d_{k+1} - \operatorname{Im} d_k| = O(e^{-\frac{3}{2} x_k})$ sums to $O(e^{-M_0/2}) < \frac{1}{4L}$ for $M_0$ sufficiently large, and $\operatorname{Re}(u_{k+1} - u_k) \ge \frac{\eta_R}{L} e^{-x_k}$ forces $e^{x_k} \ge e^{M_0 - 1} + \frac{\eta^*}{2L}(k - k_0)$ uniformly on $\mathcal{U}$. By induction, the strip invariant $|y_k| \le \frac{1}{2L}$, $|\operatorname{Im} d_k| \le \frac{1}{2L}$ persists for all $k \ge k_0$, and the holomorphic series $d_0 - \sum_{k=0}^\infty \frac{\eta}{L}\sum_{r=2}^L (r-1)(1 + e^{m_{r,k}})^{-1}$ converges uniformly on $\mathcal{U}$. By Weierstrass's theorem for holomorphic functions, $d_\infty$ is holomorphic on $\mathcal{U}$, hence real-analytic on $\mathbb{R}^2 \times (0, \infty)$. The identical complex-strip invariant for the autonomous ODE $(\dot u, \dot d) = (\frac{1}{L}\sum(r+1)p_r, -\frac{1}{L}\sum(r-1)p_r)$ establishes real-analyticity of $w^{(0)} \mapsto d_\infty^{\mathrm{GF}}(w^{(0)}; L)$ on $\mathbb{R}^2$.

For continuity as $\eta\downarrow0$ at fixed $L$, the real flow has $\dot u\ge 2\sigma(-u)/L$, so $u(t)\to\infty$. Once $u\ge0$, the differential version of §1.3 gives
$$0\le -\dot d\le 2\left(\sum_{r=2}^L (r-1)e^{(r-1)d_0/2}\right)\left(-\frac{d}{dt}e^{-u/2}\right).$$
Thus the flow tail and, by §1.3, the discrete tail for $0<\eta\le1$ are bounded by a common constant times $e^{-u/2}$, locally uniformly in the initial data. Choose a finite time $T$ with flow margin as large as desired. The real vector field is bounded and globally Lipschitz by $p_r(1-p_r)\le 1/4$, so Euler iteration at $\lfloor T/\eta\rfloor$ converges to the flow at $T$, also for initial data converging to the given point. Both tails are then arbitrarily small, proving the extension.

#### 2.3 Jacobian structure and one-step folding gap
In $(u, d)$ coordinates, the one-step Jacobian $DF_\eta(u, d)$ is the self-adjoint matrix
$$DF_\eta(u, d) \;=\; \begin{pmatrix} 1 - \eta A(u, d) & \eta B(u, d) \\ \eta B(u, d) & 1 - \eta C(u, d) \end{pmatrix},$$
where $q_r := p_r(1 - p_r) \in (0, \frac{1}{4}]$ and
$$A = \frac{1}{2L}\sum_{r=1}^{L} (r+1)^2 q_r, \qquad B = \frac{1}{2L}\sum_{r=2}^{L} (r^2 - 1) q_r, \qquad C = \frac{1}{2L}\sum_{r=2}^{L} (r-1)^2 q_r.$$
Since $q_r \le \frac{1}{4}$ with simultaneous equality at $(u, d) = (0, 0)$, the global maximum of $A$ is $A_0 = \frac{1}{8L}\sum_{r=1}^L (r+1)^2 = \frac{2L^2 + 9L + 13}{48}$, and $A > C > 0$, $B > 0$ everywhere.
- **Cooperative monotonicity (`cooperative_monotone_step`, `cooperative_monotone_dLimit`):** For $0 < \eta \le \eta_{\mathrm{mono}}(L) = A_0^{-1}$, every entry of $DF_\eta(u, d)$ is nonnegative globally, so $(u_1, d_1) \le (u_2, d_2)$ implies $F_\eta(u_1, d_1) \le F_\eta(u_2, d_2)$ coordinatewise, and passing to $k \to \infty$ gives $d_\infty(u_1, d_1; \eta) \le d_\infty(u_2, d_2; \eta)$.
- **Universal folding gap (`folding_below_mono_threshold`):** Because $B_0 > 0$, the largest eigenvalue $\lambda_{\max}(H_0) = \frac{1}{2}\bigl(A_0 + C_0 + \sqrt{(A_0 - C_0)^2 + 4 B_0^2}\bigr)$ strictly exceeds $A_0$. Hence $\eta_{\mathrm{fold}}(L) = \lambda_{\max}(H_0)^{-1} < A_0^{-1} = \eta_{\mathrm{mono}}(L)$ for every $L \ge 2$. At any $\eta \in (\eta_{\mathrm{fold}}(L), \eta_{\mathrm{mono}}(L))$, $DF_\eta(0, 0)$ has strictly positive entries yet $\det DF_\eta(0, 0) = (1 - \eta A_0)(1 - \eta C_0) - (\eta B_0)^2 < 0$.
- **First iterate (`hasDerivAt_dStep_zero_d`):** At the origin $C_0=(L-1)(2L-1)/48$, so $\partial_{d_0}d_1=1-\eta C_0$. The first weight vector is $(\eta/2,\eta(L+1)/4)$, giving $m_{r,1}=\eta(2+r(L+1))/4$. This calculation concerns one update.
- **Injectivity:** In the original coordinates $0\preceq \nabla^2\mathcal L_0(w)\preceq H_0$ by the termwise bound on $q_r$. Below $\eta_{\mathrm{fold}}$ the Jacobian is uniformly positive definite, so integration on line segments gives strict monotonicity and injectivity, and the analytic inverse theorem gives the stated diffeomorphism. In the open folding interval the determinant is negative at zero and positive far along $w=(t,0)$ as $q_r\to0$. Equivalently, non-injectivity follows directly from the function $\|w\|^2/2-\eta\mathcal L_0(w)-F_\eta(0)\cdot w$: it is coercive since the logistic loss grows at most linearly, and zero is a stationary point with a negative Hessian direction. A global minimum therefore occurs at a different point with the same image under $F_\eta$.

---

### Proof of Theorem 3

#### 3.1 Exact $H$-step Bellman recursion (`coinProb_limitPolicy_exact`)
Under $\pi_\rho$, the hitting probability $P_H(p, c)$ satisfies $P_0(p, c) = \mathbf{1}_{p = c}$ and for $H \ge 0$, $P_{H+1}(c, c) = 1$, while for $p \neq c$:
- If $p < c$: $\pi_\rho(+1 \mid p, c) = 1$ and $\min(p+1, L) = p + 1$, so $P_{H+1}(p, c) = P_H(p + 1, c)$, giving $P_H(p, c) = \mathbf{1}_{c - p \le H}$ by induction on $H$.
- If $(p, c) = (L, L - 1)$: $\pi_\rho(+1 \mid L, L - 1) = \rho$ and $\min(L + 1, L) = L$ (right-wall clipping!), so $P_{H+1}(L, L - 1) = \rho P_H(L, L - 1) + (1 - \rho) \cdot 1$, giving $P_H(L, L - 1) = 1 - \rho^H$.
- If $p > c$ and $c \le L - 2$:
  - At $p = c + 1$: $c + 2 \le L$ (no clipping), so $P_{H+1}(c + 1, c) = (1 - \rho) + \rho P_H(c + 2, c)$. For $H \in \{0, 1\}$, $P_H(c + 2, c) = 0$ so $P_{H+1}(c + 1, c) = 1 - \rho$; for $H \ge 2$, the induction hypothesis gives $P_H(c + 2, c) = 1 - \rho^{\lfloor (H-2)/2 \rfloor + 1}$, hence $P_{H+1}(c + 1, c) = 1 - \rho^{\lfloor H/2 \rfloor + 1}$.
  - At $p \ge c + 2$: $\pi_\rho(+1 \mid p, c) = 0$, so $P_{H+1}(p, c) = P_H(p - 1, c)$, preserving $H - (p - c)$.

#### 3.2 Exact $H = 2L$ test return and polynomial recurrence (`testReturn_limitPolicy_sum`, `failPoly_closed_form_poly`)
Setting $H = 2L$ and summing failure probabilities $1 - P_{2L}(p, c)$ over all $(p, c) \in \{0, \dots, L\}^2$:
- Every pair with $p \le c$ has $c - p \le L \le 2L$, contributing $0$.
- Reindexing pairs with $p > c$ by $j = p - c \in \{1, \dots, L\}$:
  - $j = 1$ gives $1$ clipped pair $(L, L - 1)$ contributing $\rho^{2L}$, plus $L - 1$ unclipped pairs $(c + 1, c)$ ($0 \le c \le L - 2$) each contributing $\rho^L$.
  - Each $j \in \{2, \dots, L\}$ gives $L + 1 - j$ pairs (all with $c \le L - 2$), each contributing $\rho^{\lfloor (2L - j)/2 \rfloor + 1} = \rho^{L - \lceil j/2 \rceil + 1}$.

Let $S_L(\rho) := (L - 1)\rho^L + \sum_{j=2}^L (L + 1 - j)\rho^{L - \lceil j/2 \rceil + 1}$. Shifting $j \mapsto j + 2$ in $S_{L+2}(\rho)$ preserves the weight $(L + 2) + 1 - (j + 2) = L + 1 - j$ and increases the exponent by exactly $1$, yielding the exact two-step recurrence (`failPoly_step_two`)
$$S_{L+2}(\rho) \;=\; \rho\, S_L(\rho) + 2(L + 1)\rho^{L+2} + \rho^{L+1} \qquad (L \ge 2).$$
Strong induction on $L$ from the two base cases $S_2(\rho) = 2\rho^2$ and $S_3(\rho) = \rho^2 + 4\rho^3$ immediately yields the exact polynomial identity
$$(1 - \rho)^2 S_L(\rho) \;=\; \bigl(\delta_L + (4 - \delta_L)\rho\bigr)\rho^{K} - \rho^L - (2L + 1)\rho^{L+1} + 2(L - 1)\rho^{L+2}$$
for all $L \ge 2$ and $\rho \in \mathbb{R}$, dividing by $(1 - \rho)^2$ when $\rho \neq 1$.

#### 3.3 End-to-end return convergence and scaling transition (`tendsto_testReturn_gd`)
Write $q_k(p,c)=\pi_{w^{(k)}}(+1\mid p,c)$ and $\rho=\sigma(d_\infty)$. At fixed $L$, Theorem 1 gives $e^{u_k}\sim 2\eta k/L$ and $d_k-d_\infty=O(k^{-1/2})$. The logit at distance $j=p-c$ is $((1-j)u_k+(1+j)d_k)/2$. Thus:

- For $p<c$, $1-q_k=O(k^{-1})$. The state $p=c$ is absorbing for the hitting event, so its policy probability drops out of the recursion.
- At $p=c+1$, $q_k-\rho=\rho(1-\rho)(d_k-d_\infty)+O(k^{-1})$.
- At $p=c+2$, the logit is $-u_k/2+3d_k/2$, so $q_k\sim e^{3d_\infty/2}\sqrt{L/(2\eta k)}$. For $p\ge c+3$, $q_k=O(k^{-1})$.

Both distances one and two can affect the return at order $k^{-1/2}$. For example, with $L=2$, $c=0$, $p=2$ and $H=4$, a first left step gives subsequent success probability $P_3(1,0)=1-\rho^2$ under the limiting policy, while a right step clips at 2 and gives $P_3(2,0)=1-\rho$. The difference is $-\rho(1-\rho)$. For the rate bound, Bellman recursion makes the return at horizon $2L$ a polynomial in the nonabsorbing action probabilities. Its gradient is bounded on the compact probability cube, so the estimates above give
$$|V(\pi_{w^{(k)}},\mu^*)-V(\pi_\rho,\mu^*)|=O(k^{-1/2}).$$

For fixed $0<\rho<1$, dividing the formula for $(1-\rho)^2 S_L(\rho)$ by $\rho^K$ leaves $\delta_L+(4-\delta_L)\rho+O(L\rho^{L-K})$, bounded above and away from zero for large $L$. The clipped term $\rho^{2L}$ is smaller, giving the fixed-$\rho$ gap in Theorem 3(4).

In the scaling regime $d_\infty=\log(L/\lambda)$ with $\lambda>0$, $\rho=(1+\lambda/L)^{-1}$. Group the numerator before passing to the limit:
$$\frac{S_L(\rho)}{(L+1)^2}=\frac{(\delta_L+(4-\delta_L)\rho)\rho^K+\rho^L[-1-3\rho+2(L-1)\rho(\rho-1)]}{(L+1)^2(1-\rho)^2}.$$
Since $L(1-\rho)\to\lambda$, the bracket tends to $-4-2\lambda$ and the denominator tends to $\lambda^2$. Also $\rho^K\to e^{-\lambda/2}$ and $\rho^L\to e^{-\lambda}$. It follows that
$$\frac{S_L(\rho)}{(L+1)^2}\longrightarrow \frac{4}{\lambda^2}e^{-\lambda/2}-\left(\frac{2}{\lambda}+\frac{4}{\lambda^2}\right)e^{-\lambda}.$$
The clipped term contributes at most $(L+1)^{-2}$ to the failure probability, proving the scaling formula.

---

### Extension: General positive weights and arbitrary spacings

Suppose $m\ge 2$ and the training features are $(1, r_i)$ with $1 = r_1 < r_2 < \dots < r_m$ and arbitrary positive weights $\omega_1, \dots, \omega_m > 0$. The identical orthogonal decomposition gives $u_{k+1} - u_k = \eta \sum_{i=1}^m \omega_i (r_i + 1) p_{i,k}$ and $d_{k+1} - d_k = -\eta \sum_{i=2}^m \omega_i (r_i - 1) p_{i,k}$. For every $\eta > 0$ and $w^{(0)} \in \mathbb{R}^2$, $e^{u_k}/k \to 2\eta\omega_1$, $d_k \downarrow d_\infty \in \mathbb{R}$, and the leading residual rate is governed by the second-smallest feature $r_2$:
   $$d_k - d_\infty \;\sim\; \frac{\omega_2}{\omega_1}\, e^{\frac{r_2 - 1}{2} d_\infty}\, \bigl(2\eta \omega_1 k\bigr)^{-\frac{r_2 - 1}{2}}.$$

Indeed, the support term forces $u_k\to\infty$ as in §1.1 and $d_k\le d_0$, so $w_{1,k}\to\infty$. The argument of §1.2 gives $e^{u_k}\sim ak$ with $a=2\eta\omega_1$. Set $b_i=(r_i-1)/2$ and $b=b_2>0$. Then $p_{i,k}\le e^{b_i d_0-(1+b_i)u_k}=O(k^{-1-b_i})$ for $i\ge2$. The drops of $d_k$ are summable and the $i=2$ term dominates:
$$d_k-d_{k+1}\sim 2b\eta\omega_2 e^{b d_\infty}(ak)^{-1-b}.$$
Summing with $\sum_{j=k}^\infty j^{-1-b}\sim k^{-b}/b$ gives the displayed formula. Taking $r_2=2$ and $\omega_1=\omega_2=1/L$ recovers the leading rate in Theorem 1(5).

### Numerical flow example

Starting at zero, the finite flow tested at $L=4$ has $\dot w_1>0$ and satisfies
$$\frac{dd}{dw_1}=-\frac{\sum_{r=2}^L (r-1)p_r}{\sum_{r=1}^L r p_r},\qquad p_r=(1+\exp(d+(r+1)w_1))^{-1}.$$
`verify_o89.py` also experiments with the equation obtained by replacing the finite sums by infinite sums for $w_1>0$, starting with slope $-1$ at zero. Euler–Maclaurin approximation near zero and truncated sums elsewhere, with RK4 integration to $w_1=50$, give the numerical estimate $d(50)\approx-1.04522064348$. The comparison tolerance in the script measures agreement with a previous run.

---

## Machine Verification & Reproduction

- **Lean 4.33.0 (`MAIS_O89.lean`):** Machine-checks all 21 core theorems across Sections 1–5 (`gdStep_eq_neg_grad`, `unconditional_strict_descent`, `tendsto_uCoord_atTop`, `tendsto_exp_uCoord_div_k`, `summable_dStepDrop`, `tendsto_dCoord_dLimit`, `telescoping_tail_bound`, `tendsto_sqrt_mul_dCoord_sub_dLimit`, `tendsto_direction_half`, `dLimit_surjective`, `cooperative_monotone_dLimit`, `folding_below_mono_threshold`, `hasDerivAt_dStep_zero_d`, `coinProb_limitPolicy_exact`, `testReturn_limitPolicy_sum`, `failPoly_closed_form_poly`, `testReturn_limitPolicy_rational`, `testReturn_limitPolicy_zero`, `testReturn_limitPolicy_one`, `testReturn_limitPolicy_strictAntiOn`, `tendsto_testReturn_gd`) under `lake env lean --trust=0` with zero proof holes, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Python checks (`verify_o89.py`):** Exact rational comparisons at $\rho=3/7$ cover $2\le L\le8$ and $0\le H\le2L+1$, including the return at $H=2L$. The script also compares the logarithmic coefficient $B$ with finite-iteration estimates, tests the folding gap at four lengths, estimates the two flow trajectories above and compares $V_{2000}$ with the scaling formula at $\lambda=1,2,4$.
