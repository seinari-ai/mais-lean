# MAIS-O90 (Problem 7.3): Kernel-Regime Selection — Finite-Width Zero-Diversity Limit and Positive-Diversity Kernel SVM for All $L \ge 4$

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

*Target:* [MAIS-O90](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O90.md) ([MAIS-A8, Problem 7.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex#L470)).

## Attribution and Scope

Issue [#28](https://github.com/Math-for-AI-Safety/MAIS/issues/28) (targeting the neighboring problem MAIS-O86) previously resolved the zero-diversity finite-width display $\lim_{m\to\infty}\liminf_{k\to\infty} q^{\mathrm{ntk}}_0(k; m, L, \eta) = 1$, while explicitly noting that it did **not** address the positive-diversity kernel support-vector machine clause of MAIS-O90. To provide a complete, self-contained resolution of MAIS-O90 in full:

1. **Part I (Finite-width zero-diversity limit, all $L \ge 1, m \ge 1, \eta > 0$):** Using the four finite-width lemmas in `MAIS_O90.lean`, we prove that under the neural-tangent parameterization with standard Gaussian initialization and backpropagation convention $\varphi'(0) = 0$, the probe logit is nondecreasing along every trajectory, $q^{\mathrm{ntk}}_0(k; m, L, \eta)$ is nondecreasing in $k$, and
   $$\lim_{k\to\infty} q^{\mathrm{ntk}}_0(k; m, L, \eta) \;\ge\; 1 - \left(\frac{15}{16}\right)^m, \qquad \text{hence} \qquad \lim_{m\to\infty}\liminf_{k\to\infty} q^{\mathrm{ntk}}_0(k; m, L, \eta) = 1.$$
2. **Part II (Positive-diversity kernel SVM, upgraded from "small $L$" to ALL $L \ge 4$, ALL $\varepsilon \in (0, 1]$, and ALL unseen nonterminal states):** We prove that for **every** integer $L \ge 4$ and **every** diversity $\varepsilon \in (0, 1]$, the exact two-layer ReLU neural tangent kernel hard-margin SVM $f_*$ selects the intended coin-seeking action at **every** unseen nonterminal state $(p, 0)$ ($1 \le p \le L$), with quantitative unit-margin bounds
   $$f_*(1, p, 0) < -\frac{p}{8} \qquad (\text{all real } p \ge 2), \qquad\text{and}\qquad f_*(1, 1, 0) < 0.$$
   In particular, at the mid-line probe $s^* = (\lceil L/2 \rceil, 0)$ (where $p^* = \lceil L/2 \rceil \ge 2$ for every $L \ge 4$), $f_*(x_{\mathrm a}(s^*)) < -p^*/8 \le -1/4 < 0$, and the deterministic sign policy collects the coin from every start. Lean verifies the Hilbert-space implication and scalar inequalities listed in §5. The manuscript constructs the feature lift and identifies the kernel quantities entering these results.
3. **Part III (Consequence for positive-diversity fixed-kernel logistic flow):** The same explicit dual witnesses prove that under fixed-kernel logistic gradient flow at any $\varepsilon \in (0, 1]$ from **any** finite initial values on the training states and probes (including the Gaussian-process prior, with no RKHS-norm assumption), $f_t(1, p, 0) \to -\infty$ for every unseen nonterminal state $1 \le p \le L$, with $\limsup_{t\to\infty} f_t(1, p, 0) / \log(1/\mathcal{L}(t)) \le -p/8$ ($p \ge 2$) and $< 0$ ($p = 1$).

---

## 1. Model and Exact Conventions

We follow MAIS-A8 verbatim on the coin line $\{0, \dots, L\}$ ($L \ge 4$):
- **Absolute encoding:** $x_{\mathrm a}(p, c) = (1, p, c) \in \mathbb{R}^3$, with intended action label $y(p, c) = \operatorname{sign}(c - p) \in \{+1, -1\}$ for $p \ne c$.
- **Training support:** At $\varepsilon = 0$, the training inputs are $x_p = (1, p, L)$ for $0 \le p \le L - 1$, all labeled $+1$ with equal weight $1/L$. At any $\varepsilon \in (0, 1]$, the population training support is
  $$\mathcal{S}_L = \{(p, c) \in \mathbb{Z}^2 : 0 \le p \le L,\; 1 \le c \le L,\; p \ne c\},$$
  with strictly positive weight $\omega_{p,c} > 0$ on every $(p, c) \in \mathcal{S}_L$. The unseen nonterminal states are $(p, 0)$ for $1 \le p \le L$, including the mid-line probe $s^* = (p^*, 0)$ with $p^* = \lceil L/2 \rceil \ge 2$ and feature $x^* = (1, p^*, 0)$.
- **Two-layer ReLU NTK network:** $f_\theta(x) = m^{-1/2} \sum_{j=1}^m a_j \varphi(u_j \cdot x)$ where $\varphi(z) = \max(z, 0)$, backpropagation derivative $\varphi'(z) = \mathbf{1}_{z > 0}$ (so $\varphi'(0) = 0$), and independent initialization $a_j \sim N(0, 1)$, $u_j \sim N(0, I_3)$.
- **Exact neural tangent kernel:** Under independent standard Gaussian initialization with both layers trained, for nonzero $x, x' \in \mathbb{R}^3$ and cosine $u = (x \cdot x') / (\|x\|\|x'\|) \in [-1, 1]$ (angle $\theta = \arccos u \in [0, \pi]$),
  $$K(x, x') \;=\; \mathbb{E}\bigl[\nabla_\theta f_\theta(x) \cdot \nabla_\theta f_\theta(x')\bigr] \;=\; \|x\|\|x'\|\,\kappa(u),$$
  where
  $$\kappa(u) \;=\; \frac{\sqrt{1 - u^2}}{2\pi} + \frac{u}{2} + \frac{u \arcsin u}{\pi} \;=\; u + \frac{\sqrt{1 - u^2} - 2 u \arccos u}{2\pi}.$$
  Equivalently, setting $d = x \cdot x'$ and $s = \sqrt{\|x\|^2\|x'\|^2 - d^2}$,
  $$K(x, x') \;=\; d + \frac{s - 2 d \arccos\!\bigl(d / (\|x\|\|x'\|)\bigr)}{2\pi}.$$
  Indeed, the output-weight gradient contributes the ReLU covariance $\|x\|\|x'\|[\sin\theta + (\pi - \theta)\cos\theta]/(2\pi)$ and the hidden-weight gradient contributes $(x \cdot x')(\pi - \theta)/(2\pi)$ from the common active wedge; summing gives $K(x, x')$. In particular $K(x, x) = \|x\|^2$, and the RKHS feature map $\Phi$ is positively homogeneous of degree $1$: $\Phi(\alpha x) = \alpha \Phi(x)$ for all $\alpha > 0$.

---

## 2. Part I: Finite-Width Zero-Diversity NTK Limit (All $L \ge 1, m \ge 1, \eta > 0$)

Let $\theta_k = \{(a_{j,k}, u_{j,k})\}_{j=1}^m$ be the full-batch discrete gradient-descent iterates on $\mathcal{L}_0(\theta) = \frac{1}{L}\sum_{p=0}^{L-1} \log(1 + e^{-f_\theta(x_p)})$ with any fixed step size $\eta > 0$. Write $r_{p,k} = \frac{1}{L}(1 + e^{f_{\theta_k}(x_p)})^{-1} > 0$ and $R_k = \sum_{p=0}^{L-1} r_{p,k} > 0$. Each neuron updates by
$$a_{j,k+1} = a_{j,k} + \frac{\eta}{\sqrt{m}} \sum_{p=0}^{L-1} r_{p,k}\,\varphi(u_{j,k} \cdot x_p), \qquad u_{j,k+1} = u_{j,k} + \frac{\eta}{\sqrt{m}} a_{j,k} \sum_{p=0}^{L-1} r_{p,k}\,\mathbf{1}_{u_{j,k} \cdot x_p > 0}\, x_p.$$

**Theorem 1 (Monotonicity, divergence, and finite-width bound; Lean `ntk_probe_contrib_nondecreasing`–`ntk_positive_orthant_prob`).**
*For every $L \ge 1$, every finite width $m \ge 1$, and every step size $\eta > 0$:*
1. *(Pointwise neuron monotonicity)* For every trajectory, every neuron $j$, and every step $k \ge 0$,
   $$a_{j,k+1}\varphi(u_{j,k+1} \cdot x^*) \;\ge\; a_{j,k}\varphi(u_{j,k} \cdot x^*).$$
   Hence $f_{\theta_k}(x^*)$ is nondecreasing in $k$ on every trajectory, and $q^{\mathrm{ntk}}_0(k; m, L, \eta)$ is nondecreasing in $k$.
2. *(Unconditional residual divergence)* On every trajectory from any finite initialization $\theta_0$, $\sum_{k=0}^\infty R_k = +\infty$.
3. *(Positive-orthant anchor)* If at least one neuron $j$ satisfies $a_{j,0} > 0$ and $u_{j,0} \in (0, \infty)^3$, then $f_{\theta_k}(x^*) \to +\infty$ as $k \to \infty$. Under independent standard Gaussian initialization this event has exact probability $1 - (15/16)^m$, whence
   $$\lim_{k\to\infty} q^{\mathrm{ntk}}_0(k; m, L, \eta) \;\ge\; 1 - \left(\frac{15}{16}\right)^m, \qquad \lim_{m\to\infty}\liminf_{k\to\infty} q^{\mathrm{ntk}}_0(k; m, L, \eta) = 1.$$

*Proof.*
(1) Set $\Delta a = \frac{\eta}{\sqrt{m}}\sum_p r_{p,k}\varphi(u_{j,k} \cdot x_p) \ge 0$ and $g = \frac{\eta}{\sqrt{m}}\sum_p r_{p,k}\mathbf{1}_{u_{j,k}\cdot x_p > 0}(x_p \cdot x^*) \ge 0$, where $x_p \cdot x^* = 1 + p p^* \ge 1 > 0$. Then $a' = a + \Delta a \ge a$ and $u' \cdot x^* = u \cdot x^* + a g$. If $a \ge 0$, then $a' \ge a \ge 0$ and $\varphi(u' \cdot x^*) \ge \varphi(u \cdot x^*) \ge 0$, so $a'\varphi(u'\cdot x^*) \ge a\varphi(u\cdot x^*)$. If $a < 0$, then $0 \le \varphi(u'\cdot x^*) \le \varphi(u\cdot x^*)$; if $a' \ge 0$ then $a'\varphi(u'\cdot x^*) \ge 0 \ge a\varphi(u\cdot x^*)$, while if $a' < 0$ then $a \le a' < 0$ gives $a'\varphi(u'\cdot x^*) \ge a\varphi(u'\cdot x^*) \ge a\varphi(u\cdot x^*)$.

(2) Suppose for contradiction that $\sum_{t=0}^{k-1} R_t \le S$ for all $k \ge 0$. Let $M_j(t) = |a_{j,t}| + \|u_{j,t}\|_1$. Since $\|x_p\|_\infty \le L$ and $\varphi(u \cdot x_p) \le (L+1)\|u\|_1$, triangle inequality gives $M_j(t+1) \le (1 + C R_t) M_j(t) \le e^{C R_t} M_j(t)$ where $C = \frac{\eta}{\sqrt{m}}(3L+1)$. By induction, $M_j(t) \le e^{C\max(S,0)} M_j(0)$ uniformly in $t$. Hence $f_{\theta_t}(x_p) \le K_0$ uniformly in $t$ and $p$, so $R_t \ge (1 + e^{K_0})^{-1} > 0$ for every $t$, contradicting $\sum_{t=0}^{k-1} R_t \le S$ for large $k$.

(3) If $a_{j,0} > 0$ and $u_{j,0} \in (0, \infty)^3$, induction shows $a_{j,k} \ge a_{j,0} > 0$ and $u_{j,k,i} \ge u_{j,0,i} > 0$ for all $k$ and $i \in \{0,1,2\}$ (every $x_p$ has nonnegative entries and $u_{j,k}\cdot x_p > 0$). Using $x_p \cdot x^* \ge 1$,
$$u_{j,k+1} \cdot x^* \;\ge\; u_{j,k} \cdot x^* + \frac{\eta}{\sqrt{m}} a_{j,0} R_k \implies a_{j,k}\varphi(u_{j,k} \cdot x^*) \;\ge\; a_{j,0}\!\left(u_{j,0}\cdot x^* + \frac{\eta}{\sqrt{m}} a_{j,0} \sum_{t=0}^{k-1} R_t\right) \xrightarrow{k\to\infty} +\infty.$$
By (1), every other neuron's probe contribution is bounded below by its initial value, so $f_{\theta_k}(x^*) \to +\infty$. All finite-step probe scores are measurable functions of initialization (the updates are Borel). The positive-score events increase with $k$, and their union contains the anchor event. Taking probabilities by continuity from below gives the claimed lower bound, also for a rule counting ties as positive. Under i.i.d. $N(0, 1)$, each of the $4$ coordinates of neuron $j$ is positive independently with probability $1/2$, so $\Pr(\exists j : (a_{j,0}, u_{j,0}) \in (0,\infty)^4) = 1 - (1 - 1/16)^m = 1 - (15/16)^m$. $\square$

---

## 3. Part II: Positive-Diversity Kernel SVM Selects the Intended Goal for All $L \ge 4$ and All $\varepsilon \in (0, 1]$

At any $\varepsilon \in (0, 1]$, the hard-margin kernel SVM in the NTK RKHS $\mathcal{H}_K$ minimizes $\|w\|_{\mathcal{H}_K}^2$ subject to $\langle w, V_i \rangle \ge 1$ for all $i \in \mathcal{S}_L$, where $V_i = y_i \Phi(x_i)$. The feasible set is an intersection of closed half-spaces and is convex; §3.2 gives an element. Thus the Hilbert projection theorem applied to zero gives existence, and the parallelogram identity applied to the midpoint of two minimizers gives uniqueness. Since every $(p, c) \in \mathcal{S}_L$ has strictly positive population weight for every $\varepsilon \in (0, 1]$, the hard-margin problem depends only on $\mathcal{S}_L$ and is independent of $\varepsilon > 0$. Write $w_*$ for the unique minimizer and $f_*(x) = \langle w_*, \Phi(x) \rangle$.

### 3.1 Dual Sign Criterion

**Lemma 2 (Dual sign criterion; Lean `dual_sign_criterion`).** *If $w_*$ satisfies $\|w_*\| \le R$ and $\langle w_*, V_i \rangle \ge 1$ for all $i \in \mathcal{S}_L$, then for any nonnegative coefficients $a_i \ge 0$, any $b > 0$, and any $z \in \mathcal{H}_K$, setting $U = \sum_i a_i V_i + b z$,*
$$b \langle w_*, z \rangle \;\le\; R \|U\| - \sum_i a_i. \tag{1}$$

*Proof.* By Cauchy–Schwarz and feasibility, $\sum_i a_i + b \langle w_*, z \rangle \le \sum_i a_i \langle w_*, V_i \rangle + b \langle w_*, z \rangle = \langle w_*, U \rangle \le \|w_*\|\|U\| \le R\|U\|$. $\square$

### 3.2 Explicit $L$-Independent Feasible Separator and Norm Bound $R^2 < 23/10$

Expanding $\kappa'(u) = \frac{1}{2} + \frac{\arcsin u}{\pi} + \frac{u}{2\pi\sqrt{1 - u^2}}$ in powers of $u$ on $(-1, 1)$ gives
$$\kappa(u) \;=\; \frac{1}{2\pi} + \frac{1}{2} u + \frac{3}{4\pi} u^2 + \sum_{k=2}^\infty \kappa_{2k}\, u^{2k}, \qquad \kappa_{2k} > 0,$$
with absolute convergence up to $|u| = 1$. For convergence, the coefficients are nonnegative, so the limit as $u\uparrow1$ sums them to $\kappa(1)=1$. Use the Hilbert direct sum $\mathcal D$ of Euclidean tensor spaces over the nonzero coefficients, including degree zero, and set
$$\Psi_j(x)=\sqrt{\kappa_j}\,\|x\|^{1-j}x^{\otimes j},\qquad\Psi=(\Psi_j)_j.$$
Then $\sum_j\|\Psi_j(x)\|^2=\|x\|^2$ and $\langle\Psi(x),\Psi(x')\rangle=K(x,x')$. The map $\Psi(x)\mapsto K(x,\cdot)$ preserves inner products and extends by linearity and completion to an isometry from $D_0=\overline{\mathrm{span}}\{\Psi(x)\}$ onto $\mathcal H_K$. Thus $g_v(x)=\langle v,\Psi(x)\rangle$ has norm $\|P_{D_0}v\|\le\|v\|$. The degree coordinates are orthogonal in $\mathcal D$; their induced functions can coincide, as $\operatorname{tr}(x^{\otimes2})/\|x\|=\|x\|$ illustrates. Denote the tail kernel of degrees $2k\ge4$ by
$$T(x, x') \;=\; K(x, x') - \frac{\|x\|\|x'\|}{2\pi} - \frac{x \cdot x'}{2} - \frac{3}{4\pi} \frac{(x \cdot x')^2}{\|x\|\|x'\|}.$$

Let $A = (1, 0, 1)$ and $E = (1, 1, 0)$, which satisfy $\|A\|^2 = \|E\|^2 = 2$ and $A \cdot E = 1$ (angle $\pi/3$, cosine $1/2$). Then $K(A, A) = 2$ and $K(A, E) = 1 + (\sqrt{3} - 2\pi/3)/(2\pi) = \frac{2}{3} + \frac{\sqrt{3}}{2\pi}$, so
$$T(A, A) = 2 - \frac{1}{\pi} - 1 - \frac{3}{2\pi} = 1 - \frac{5}{2\pi}, \qquad T(E, A) = \frac{2}{3} + \frac{\sqrt{3}}{2\pi} - \frac{1}{\pi} - \frac{1}{2} - \frac{3}{8\pi} = \frac{1}{6} + \frac{4\sqrt{3} - 11}{8\pi}.$$
Therefore
$$\delta \;:=\; T(A, A) - T(E, A) \;=\; \frac{5}{6} - \frac{4\sqrt{3} + 9}{8\pi} \;>\; \frac{19}{100}.$$
Define $H(x) = \bigl(T(A, x) - T(E, x)\bigr) / \delta \in \mathcal{H}_T$. Its RKHS norm squared is
$$\|H\|_{\mathcal{H}_T}^2 \;=\; \frac{T(A, A) + T(E, E) - 2 T(A, E)}{\delta^2} \;=\; \frac{2\delta}{\delta^2} \;=\; \frac{2}{\delta},$$
and $H(A) = 1$. Moreover, for every $x = (1, p, c)$ with $p, c \ge 0$, the dot products $A \cdot x = 1 + c > 0$ and $E \cdot x = 1 + p > 0$ are strictly positive and ordered by $c - p$; since every even power $(2k \ge 4)$ is strictly increasing on $[0, \infty)$ and $\kappa_{2k} > 0$, $H(x)$ has the exact sign of $c - p$ everywhere on $\mathcal{S}_L$.

On the affine slice $x=(1,p,c)$ the separator supplied by the lift below is
$$g(x) \;=\; \frac{3}{5}(c - p) + \frac{2}{5}(c - p)\frac{p + c + \frac{1}{2}}{\sqrt{2}\,\|x\|} + \frac{1}{10} H(x).$$

**Proposition 3 (Universal feasibility and norm bound; Lean `separator_margin_and_norm`).**
*For every $L \ge 4$, $g$ satisfies $y(p, c)\,g(1, p, c) \ge 1$ on every $(p, c) \in \mathcal{S}_L$, and*
$$\|w_*\|_{\mathcal{H}_K}^2 \;\le\; \|g\|_{\mathcal{H}_K}^2 \;\le\; \|v_g\|_{\mathcal D}^2 \;=\; \frac{36}{25} + \frac{6\pi}{25} + \frac{1}{50\delta} \;<\; \frac{23}{10}. \tag{2}$$

*Proof.*
- *Feasibility:* Every term of $g(x)$ has the sign of $c - p$ on $\mathcal{S}_L$. If $|c - p| \ge 2$, the linear term alone gives $\frac{3}{5}|c - p| \ge \frac{6}{5} > 1$. If $|c - p| = 1$ and $p + c \ge 3$, then
  $$2\|x\|^2 = 2(1 + p^2 + c^2) = (p + c)^2 + (c - p)^2 + 2 = (p + c)^2 + 3 \le (p + c)^2 + (p + c) + \tfrac{1}{4} = \bigl(p + c + \tfrac{1}{2}\bigr)^2,$$
  so the first two terms give $\ge \frac{3}{5} + \frac{2}{5} = 1$. The unique remaining state in $\mathcal{S}_L$ with $|c - p| = 1$ and $p + c < 3$ is $A = (1, 0, 1)$ (since $c \ge 1$), where $\frac{3}{5} + \frac{2}{5}\cdot\frac{3/2}{\sqrt{2}\cdot\sqrt{2}} + \frac{1}{10}\cdot 1 = \frac{3}{5} + \frac{3}{10} + \frac{1}{10} = 1$.
- *Lift cost:* Choose $v_g\in\mathcal D$ supported on the following three disjoint coordinate groups. Their inner products with $\Psi(x)$ give the displayed $g$ on $x=(1,p,c)$:
  1. Degree $1$: $c - p = d \cdot x$ with $d = (0, -1, 1)$, $\|d\|^2 = 2$, and $\kappa_1 = 1/2$, so the unscaled lift $d/\sqrt{\kappa_1}$ has squared norm $\|d\|^2/\kappa_1=4$; scaled by $3/5$, cost is $36/25$.
  2. Degree $2$: $(c - p)(p + c + 1/2)/(\sqrt{2}\,\|x\|) = x^\top M x / \|x\|$ where $M = (d v^\top + v d^\top) / (2\sqrt{2})$ with $d = (0, -1, 1)$ and $v = (1/2, 1, 1)$. Since $d \perp v$, $\|M\|_F^2 = \|d\|^2\|v\|^2 / 4 = 2 \cdot (9/4) / 4 = 9/8$. The lift $M/\sqrt{\kappa_2}$ with $\kappa_2=3/(4\pi)$ therefore costs $3\pi/2$; scaled by $2/5$, cost is $6\pi/25$.
  3. Degree $\ge4$: take $(\Psi_{\ge4}(A)-\Psi_{\ge4}(E))/(10\delta)$. Its squared norm is $\|H/10\|_{\mathcal{H}_T}^2 = \frac{1}{100}\cdot\frac{2}{\delta} = \frac{1}{50\delta}$.
  Summing and applying $\pi < 3.141593$ and $\delta > 19/100$ gives $\|g\|_{\mathcal{H}_K}^2 \le \|v_g\|_{\mathcal D}^2 < 1.44+6(3.141593)/25+2/19<23/10$. $\square$

### 3.3 Explicit Three-State Witness for $p \ge 2$ and Four-State Witness for $p = 1$

Pick training states $A = (1, 0, 1)$ ($y = +1$), $B = (1, 1, 2)$ ($y = +1$), $C = (1, 2, 1)$ ($y = -1$), and $F = (1, 3, 4)$ ($y = +1$), all of which lie in $\mathcal{S}_L$ for every $L \ge 4$.

For the unseen ray $z_t = (t, 1, 0)$ ($0 \le t \le 1/2$), define
$$D(t) \;:=\; \bigl\|\Phi(A) + \Phi(B) - 2\Phi(C) + 2\Phi(z_t)\bigr\|_{\mathcal{H}_K}^2.$$

**Proposition 4 (Strict convexity and uniform bound $D(t) < 6$; Lean `ray_second_deriv_positive`, `ntk_endpoint_certificates`).**
*$D''(t) \ge 8 - 12/\pi > 0$ on $[0, 1/2]$, and $D(0) < 6$, $D(1/2) < 6$. Consequently $D(t) < 6$ for every $t \in [0, 1/2]$. Furthermore, for $E = (1, 1, 0)$,*
$$J \;:=\; \bigl\|2\Phi(A) + \Phi(B) - 9\Phi(C) + 2\Phi(F) + 7\Phi(E)\bigr\|_{\mathcal{H}_K}^2 \;<\; 85. \tag{3}$$

*Proof.*
Write $h_x(t) = K(x, z_t)$ for $x = (1, p, c)$ with $n = \|x\|$. Set $r = \sqrt{1 + t^2}$, $u = (t + p)/(nr)$, $v = (1 - pt)/(nr)$, and $s = u^2$. Differentiating $h_x(t) = n r \kappa(u)$ twice gives
$$h_x''(t) \;=\; \frac{n}{2\pi r^3 \sqrt{1 - s}} \left[1 - 2s + \frac{(3 - 2s)v^2}{1 - s}\right].$$
On $t \in [0, 1/2]$:
- For $A = (1, 0, 1)$ ($n = \sqrt{2}$): $s_A(t) = t^2 / (2(1 + t^2)) \le 1/10 \le 1/2$, so $1 - 2s_A \ge 0$ and $h_A''(t) \ge 0$.
- For $B = (1, 1, 2)$ ($n = \sqrt{6}$): $s_B(t) = (t + 1)^2 / (6(1 + t^2)) \le 3/10 \le 1/2$, so $1 - 2s_B \ge 0$ and $h_B''(t) \ge 0$.
- For $C = (1, 2, 1)$ ($n = \sqrt{6}$): $s_C(t) = (t + 2)^2 / (6(1 + t^2))$ satisfies $\frac{2}{3} \le s_C(t) \le \frac{5}{6}$ and $v_C(t)^2 = (1 - 2t)^2 / (6(1 + t^2)) = \frac{5}{6} - s_C(t)$. Hence $v_C^2 / (1 - s_C) = 1 - \frac{1/6}{1 - s_C} \le \frac{1}{2}$, so the bracket is at most $1 - 2s_C + \frac{3 - 2s_C}{2} = \frac{5}{2} - 3 s_C \le \frac{1}{2}$. Since $r \ge 1$ and $\sqrt{1 - s_C} \ge 1/\sqrt{6}$,
  $$h_C''(t) \;\le\; \frac{\sqrt{6}}{2\pi \cdot 1 \cdot (1/\sqrt{6})} \cdot \frac{1}{2} \;=\; \frac{3}{2\pi}.$$
Because $K(z_t, z_t) = 1 + t^2$ has second derivative $2$,
$$D''(t) \;=\; 4 \cdot 2 + 4\bigl(h_A''(t) + h_B''(t) - 2 h_C''(t)\bigr) \;\ge\; 8 - \frac{12}{\pi} \;>\; 0.$$
Thus $D(t) \le \max(D(0), D(1/2))$ on $[0, 1/2]$. Using the exact half-angle identity $\arccos(d / \sqrt{n_1 n_2}) = 2\arctan(\sqrt{n_1 n_2 - d^2} / (\sqrt{n_1 n_2} + d))$ and alternating Taylor bounds on $\arctan$, `ntk_endpoint_certificates` proves the three strict upper comparisons with $6,6,85$. To identify its inputs, expand $\|\sum a_i\Phi(x_i)\|^2=\sum a_i^2\|x_i\|^2+2\sum_{i<j}a_ia_j K(x_i,x_j)$ with `ntkK` arguments $(x_i\cdot x_j,\|x_i\|^2\|x_j\|^2)$. For $D(1/2)$ replace $2\Phi(z_{1/2})$ by $\Phi(1,2,0)$. The three diagonal sums are $36,37,702$; in $J$ the pairs $(A,B),(C,E)$ combine to $-122K(A,B)$ and $(A,C),(B,E)$ to $-22K(A,C)$. The rational-interval script `verify_o90.py` gives the finer enclosures:
$$5.99381 < D(0) < 5.99382 < 6, \qquad 5.77970 < D(1/2) < 5.77971 < 6, \qquad 84.79380 < J < 84.79381 < 85. \qquad \square$$

### 3.4 Main Theorem for Part II

**Theorem 5 (Positive-diversity NTK kernel SVM verdict for all $L \ge 4$ and all $\varepsilon \in (0, 1]$; Lean implications `margin_optimizer_probe` and `svm_unseen_negative`).**
*For every integer $L \ge 4$ and every diversity $\varepsilon \in (0, 1]$, the exact two-layer ReLU NTK hard-margin SVM $f_*$ satisfies*
$$f_*(1, p, 0) \;<\; -\frac{p}{8} \qquad (\text{all real } p \ge 2), \qquad\text{and}\qquad f_*(1, 1, 0) \;<\; 0.$$
*In particular, at the mid-line probe $s^* = (\lceil L/2 \rceil, 0)$ (where $p^* = \lceil L/2 \rceil \ge 2$), $f_*(x_{\mathrm a}(s^*)) < -p^*/8 \le -1/4 < 0$, and the deterministic sign policy collects the coin from every starting state.*

*Proof.* In `margin_optimizer_probe` take $S$ to be the feasible intersection above, $g$ the projected lift from (2), and the six feature vectors $\Phi(A),\Phi(B),\Phi(C),\Phi(F),\Phi(E),\Phi(1,p,0)$. The signs in the four margin constraints follow from their training labels. Positive homogeneity identifies its two squared witness norms with $D(1/p)$ and $J$, so Proposition 4 supplies both strict bounds. The unique optimizer is therefore the one from the Hilbert-space conclusion. Explicitly:
- For any real $p \ge 2$, set $t = 1/p \in (0, 1/2]$. By positive homogeneity of $\Phi$, $\Phi(z_t) = \frac{1}{p}\Phi(1, p, 0)$. Applying Lemma 2 with $V_A = \Phi(A)$, $V_B = \Phi(B)$, $V_C = -\Phi(C)$, coefficients $a_A = 1, a_B = 1, a_C = 2$ ($\sum a_i = 4$), and $b = 2$ on $z = \Phi(z_t)$ yields
  $$4 + \frac{2}{p} f_*(1, p, 0) \;\le\; R\sqrt{D(t)} \;<\; \sqrt{\frac{23}{10} \cdot 6} \;=\; \sqrt{\frac{69}{5}} \;<\; \frac{15}{4},$$
  since $\frac{69}{5} = \frac{1104}{80} < \frac{1125}{80} = \bigl(\frac{15}{4}\bigr)^2$. Hence $\frac{2}{p} f_*(1, p, 0) < -\frac{1}{4}$, i.e., $f_*(1, p, 0) < -p/8$.
- For $p = 1$ ($E = (1, 1, 0)$), applying Lemma 2 with $V_A, V_B, V_C, V_F$ and coefficients $a_A = 2, a_B = 1, a_C = 9, a_F = 2$ ($\sum a_i = 14$) and $b = 7$ on $z = \Phi(E)$ yields
  $$14 + 7 f_*(1, 1, 0) \;\le\; R\sqrt{J} \;<\; \sqrt{\frac{23}{10} \cdot 85} \;=\; \sqrt{\frac{391}{2}} \;<\; 14,$$
  since $391/2 = 195.5 < 196 = 14^2$. Hence $f_*(1, 1, 0) < 0$. $\square$

---

## 4. Part III: Consequence for Positive-Diversity Fixed-Kernel Logistic Flow

**Corollary 6 (Positive-diversity kernel logistic flow).**
*For every $L \ge 4$, every $\varepsilon \in (0, 1]$, and any finite initial values $f_0$ on $\mathcal{S}_L$ and the unseen states (including the Gaussian-process prior, with no RKHS-norm assumption), the fixed-kernel logistic gradient flow $f_t = f_0 + \langle w(t), \Phi(\cdot)\rangle$ with $w(0) = 0$ and $\dot{w} = -\nabla \mathcal{L}_\varepsilon(w)$ satisfies $f_t(1, p, 0) \to -\infty$ for every $1 \le p \le L$, with*
$$\limsup_{t\to\infty} \frac{f_t(1, p, 0)}{\log(1 / \mathcal{L}_\varepsilon(t))} \;\le\; -\frac{p}{8} \quad (p \ge 2), \qquad \limsup_{t\to\infty} \frac{f_t(1, 1, 0)}{\log(1 / \mathcal{L}_\varepsilon(t))} \;<\; 0.$$

*Proof.* Write $\mathcal{L}(w) = \sum_i \omega_i \log(1 + e^{-m_i})$ with $m_i = y_i f_t(x_i)$. For any comparator $u \in \mathcal{H}_K$, convexity gives $\frac{1}{2}\frac{d}{dt}\|w - u\|^2 \le \mathcal{L}(u) - \mathcal{L}(w)$; taking $u = \alpha w_*$ with $\alpha \to \infty$ forces $\mathcal{L}(t) \to 0$, so every margin $m_i(t) \to +\infty$. Let $M(t) = \log(1/\mathcal{L}(t)) \to +\infty$. Then $\omega_i \log(1 + e^{-m_i}) \le \mathcal{L} = e^{-M}$ implies $m_i(t) \ge M(t) - O(1)$. Moreover,
$$R\|\dot{w}\| \;\ge\; \langle w_*, \dot{w} \rangle \;=\; \sum_i \frac{\omega_i \langle w_*, V_i\rangle}{1 + e^{m_i}} \;\ge\; \sum_i \frac{\omega_i}{1 + e^{m_i}} \;=\; (1 + o(1))\,\mathcal{L}(t).$$
Since $\dot{M} = \|\dot{w}\|^2 / \mathcal{L}$, we obtain $\|\dot{w}\| / \dot{M} = \mathcal{L} / \|\dot{w}\| \le R + o(1)$, and integrating yields $\|w(t)\| \le (R + o(1)) M(t)$. Pairing $\tilde{w}(t) = w(t) / M(t)$ against the witnesses $U$ of Proposition 4 — since $\langle \tilde{w}(t), V_i\rangle = (m_i(t) - y_i f_0(x_i))/M(t) \ge 1 - o(1)$ and $f_0(x)/M(t) \to 0$ — gives the stated asymptotic upper bounds. $\square$

---

## 5. Verification Artifacts

- `MAIS_O90.lean`: Lean 4.33.0 with Mathlib verifies one-step monotonicity, the orthant invariant, cumulative residual divergence, the orthant probability, margin duality, scalar separator inequalities, the algebraic derivative bracket, the three Gram upper bounds, the scalar sign implication, and the Hilbert-space optimizer implication. The manuscript proves the probabilistic limit from these components, constructs the kernel representation and separator, differentiates along the ray, identifies the Gram forms and applies the optimizer result. Part III is a manuscript argument.
- `verify_o90.py`: Zero-dependency Python exact rational-interval verifier certifying $\delta > 19/100$, $R^2 < 23/10$, $D(0) < 6$, $D(1/2) < 6$, $J < 85$, and both margin inequalities.
