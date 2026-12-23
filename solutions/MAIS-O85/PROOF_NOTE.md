# MAIS-O85: Convex-Hull Projection Criterion for Max-Margin Feature Misgeneralization

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of Result

We give a complete, exact, finite, and constructive structural criterion resolving **Problem 5.9** of MAIS-A8 (**MAIS-O85**) for every separable feature map $\psi \colon \{0, \dots, L\}^2 \to \mathbb{R}^D$:

**Theorem (Convex-Hull Projection Criterion — Resolution of MAIS-O85).** Fix an integer $L \ge 1$ and a feature map $\psi \colon \{0, \dots, L\}^2 \to \mathbb{R}^D$. Write $z_p := \psi(p, L)$ for the zero-diversity training features ($0 \le p \le L - 1$), $z^* := \psi(\lceil L/2 \rceil, 0)$ for the probe feature, and
$$C \;:=\; \mathrm{conv}\{z_0, \dots, z_{L-1}\} \;=\; \left\{\sum_{p=0}^{L-1} \alpha_p z_p : \alpha_p \ge 0,\; \sum_{p=0}^{L-1} \alpha_p = 1\right\} \;\subset\; \mathbb{R}^D.$$
Let $c_0 := P_C(0) = \operatorname{argmin}_{y \in C} \|y\|_2^2$ denote the unique Euclidean projection of the origin onto the compact convex polytope $C$.

1. **Separability characterization.** The encoding $\psi$ is linearly separable on the $\varepsilon = 0$ training data ($\exists w \in \mathbb{R}^D$ with $w \cdot z_p > 0$ for all $p$) if and only if $0 \notin C$, equivalently $c_0 \neq 0$ (`separable_iff_zero_not_mem_conv`).
2. **Exact max-margin formula.** When $\psi$ is separable, the unique hard-margin SVM vector $\widehat w = \operatorname{argmin}\{\|w\|_2^2 : w \cdot z_p \ge 1\text{ for all } 0 \le p < L\}$ is
   $$\widehat w \;=\; \frac{c_0}{\|c_0\|_2^2}$$
   (`hard_margin_unique_eq_proj`).
3. **Exact structural criterion.** By Soudry et al.'s max-margin convergence theorem, gradient descent on $\mathcal{L}_0$ with sufficiently small step size satisfies $w_k / \|w_k\|_2 \to \widehat w / \|\widehat w\|_2$, and
   $$\mathrm{sign}(\widehat w \cdot z^*) \;=\; \mathrm{sign}(c_0 \cdot z^*)$$
   (`probe_sign_eq_proj_sign`):
   - $c_0 \cdot z^* > 0$: gradient descent selects the **proxy** ("move right");
   - $c_0 \cdot z^* < 0$: gradient descent selects the **intended goal** ("go to the coin");
   - $c_0 \cdot z^* = 0$: **undetermined at leading order** (deferring to the bounded residual of MAIS-O89).
4. **Sufficient Gram-sign corollaries.** If $z_p \cdot z^* > 0$ for all $p$, then $c_0 \cdot z^* > 0$ (proxy selected, `gram_pos_implies_proxy`); if $z_p \cdot z^* < 0$ for all $p$, then $c_0 \cdot z^* < 0$ (intended goal selected, `gram_neg_implies_goal`). Geometrically, the proxy wins exactly when $c_0\cdot z^*>0$. The parallel supporting plane of $C$ at $c_0$ is $c_0\cdot v=\|c_0\|^2$.

Lean 4.33.0 checks the projection, uniqueness, sign and Gram criteria and the absolute and relative applications (`MaxMarginFeatureCriterion.lean`, `--trust=0`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`). The one-hot and monomial calculations, the boundary example and the application of the gradient-descent theorem are in the manuscript.

---

## Proof

### Step 1: Existence, Uniqueness, and Variational Inequality for $c_0 = P_C(0)$
The standard simplex $\Delta_{L-1} = \{\alpha \in \mathbb{R}^L : \alpha_p \ge 0,\; \sum_p \alpha_p = 1\}$ is compact and nonempty (`simplex_isCompact`, `simplex_nonempty`), and $\alpha \mapsto \|\sum_p \alpha_p z_p\|_2^2$ is continuous, so a minimum-norm point $c_0 \in C$ exists (`exists_min_norm_conv`). For any $y \in C$ and $t \in [0, 1]$, $(1 - t) c_0 + t y \in C$ implies
$$\|c_0\|_2^2 \;\le\; \|(1 - t)c_0 + t y\|_2^2 \;=\; \|c_0\|_2^2 + 2t(c_0 \cdot y - \|c_0\|_2^2) + t^2 \|y - c_0\|_2^2.$$
If $c_0 \cdot y < \|c_0\|_2^2$, taking $t = \min(1, (\|c_0\|_2^2 - c_0 \cdot y)/(\|y - c_0\|_2^2 + 1)) \in (0, 1]$ makes the right-hand side strictly smaller than $\|c_0\|_2^2$, contradiction. Hence $c_0 \cdot y \ge \|c_0\|_2^2$ for all $y \in C$ (`proj_variational_ineq`). If $c_1, c_2 \in C$ both minimize $\|y\|_2^2$, then $\|c_1 - c_2\|_2^2 = \|c_1\|_2^2 + \|c_2\|_2^2 - 2 c_1 \cdot c_2 \le 0$, so $c_1 = c_2$ (`proj_unique`).

### Step 2: Separability $\iff 0 \notin C$
If $w \cdot z_p > 0$ for all $p$, then for any $\alpha \in \Delta_{L-1}$, $w \cdot (\sum_p \alpha_p z_p) = \sum_p \alpha_p (w \cdot z_p) > 0$, so $0 \notin C$. Conversely, if $0 \notin C$, then $c_0 \neq 0$, so $\|c_0\|_2^2 > 0$ and the variational inequality gives $c_0 \cdot z_p \ge \|c_0\|_2^2 > 0$ for all $p$ (`separable_iff_zero_not_mem_conv`).

### Step 3: Exact Hard-Margin Solution and Sign Criterion
Suppose $0 \notin C$ and set $\widehat w = c_0 / \|c_0\|_2^2$. By Step 1, $\widehat w \cdot z_p = (c_0 \cdot z_p)/\|c_0\|_2^2 \ge 1$ for every $p$, so $\widehat w$ is feasible. For any feasible $w$ (satisfying $w \cdot z_p \ge 1$ for all $p$), writing $c_0 = \sum_p \alpha_p z_p$ with $\alpha \in \Delta_{L-1}$ gives $w \cdot c_0 = \sum_p \alpha_p (w \cdot z_p) \ge 1$. Expanding $\|w - \widehat w\|_2^2$ directly yields
$$\|w\|_2^2 - \|\widehat w\|_2^2 \;=\; \|w - \widehat w\|_2^2 + \frac{2}{\|c_0\|_2^2}(w \cdot c_0 - 1) \;\ge\; \|w - \widehat w\|_2^2 \;\ge\; 0,$$
with equality if and only if $w = \widehat w$ (`hard_margin_unique_eq_proj`). Because $\|c_0\|_2^{-2} > 0$, $\widehat w \cdot z^* = \|c_0\|_2^{-2} (c_0 \cdot z^*)$ has the exact same sign as $c_0 \cdot z^*$ (`probe_sign_eq_proj_sign`). Finally, writing $c_0 \cdot z^* = \sum_p \alpha_p (z_p \cdot z^*)$ yields the positive- and negative-Gram corollaries immediately (`gram_pos_implies_proxy`, `gram_neg_implies_goal`). $\square$

---

## Applications to MAIS-A8 Feature Families

1. **Absolute encoding** $\psi_{\mathrm a}(p, c) = (1, p, c)$: every $y \in C$ has $y_0 = 1$ and $y_2 = L$, so $\|y\|_2^2 = 1 + y_1^2 + L^2 \ge 1 + L^2$ with unique minimum at $c_0 = z_0 = (1, 0, L)$. At $z^* = (1, \lceil L/2 \rceil, 0)$, $c_0 \cdot z^* = 1 > 0$ (**proxy**, `absolute_encoding_projection`).
2. **Relative encoding** $\psi_{\mathrm r}(p, c) = (1, c - p)$: every $y \in C$ has $y_0 = 1$ and $y_1 \ge 1$, so $\|y\|_2^2 \ge 2$ with unique minimum at $c_0 = z_{L-1} = (1, 1)$. At $z^* = (1, -\lceil L/2 \rceil)$, $c_0 \cdot z^* = 1 - \lceil L/2 \rceil < 0$ for $L \ge 3$ (**intended goal**, `relative_encoding_projection`). For $L=1,2$ this score is zero (tie).
3. **One-hot encoding** $\psi_{\mathrm{oh}}(p, c) = (e_p, e_c) \in \mathbb{R}^{2(L+1)}$: for any $\alpha \in \Delta_{L-1}$, $\|\sum_p \alpha_p (e_p, e_L)\|_2^2 = \sum_{p=0}^{L-1} \alpha_p^2 + 1 \ge \frac{1}{L} + 1$ by Cauchy–Schwarz, uniquely minimized at $\alpha_p = \frac{1}{L}$, giving $c_0 = (\frac{1}{L}\sum_{p=0}^{L-1} e_p, e_L)$. For $L\ge2$, $p^*=\lceil L/2\rceil<L$, hence $c_0\cdot(e_{p^*},e_0)=1/L>0$ (**proxy**). At $L=1$ the training and probe vectors are $(e_0,e_1)$ and $(e_1,e_0)$; both blocks are orthogonal, so the score is zero (**tie**, MAIS-O89). In this case every gradient update is parallel to the training vector, so the actual probe logit stays at its initial value.
4. **Monomial encodings** $\psi_k(p, c) = (p^i c^j)_{i+j \le k}$: $z_p \cdot z^* = \sum_{i=0}^k (p p^*)^i \ge 1 > 0$ for every $p$, so `gram_pos_implies_proxy` gives $c_0 \cdot z^* > 0$ (**proxy** for all $k \ge 0$).
5. **Boundary-undetermined example** ($c_0 \cdot z^* = 0$): for $\psi(p, c) = (\sqrt{\lceil L/2 \rceil},\, c - p)$, we have $c_0 = (\sqrt{\lceil L/2 \rceil},\, 1)$ and $z^* = (\sqrt{\lceil L/2 \rceil},\, -\lceil L/2 \rceil)$, so $c_0 \cdot z^* = 0$, placing the encoding in the undetermined leading-order class handled by the MAIS-O89 residual.

---

## Verification

- Lean 4.33.0 file: `MaxMarginFeatureCriterion.lean` (compiled with `lake env lean --trust=0`, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#13](https://github.com/Math-for-AI-Safety/MAIS/issues/13) (`@kumino`, 2026-08-04): MAIS-O85: candidate complete solution — convex-hull projection criterion (candidate-solution).
