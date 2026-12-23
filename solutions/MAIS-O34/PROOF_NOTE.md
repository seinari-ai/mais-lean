# MAIS-O34: Exact Identified Set for Two-Variable Causal Models

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## Executive Summary

We give a complete solution to **MAIS-O34** (Problem 5.2 of MAIS-A2) for the two-variable family $\mathcal{M}_2(\lambda)$ across every nonempty margin $\lambda \in (0, \tfrac{1}{3}]$ and every margin-admissible utility $u : \{0,1\}^3 \to [0,1]$, together with a unified Lean 4.33.0 formalization (`TwoVarCausal.lean`, verified under `--trust=0`, zero proof holes, zero warnings, standard axioms) and an independent symbolic and numerical audit (`verify_o34.py`).

1. **Part (a) — Exact global fiber & quantifier-free semialgebraic singleton criterion (§2).** All 16 transform coordinates lie in a 5-dimensional affine subspace identical for both graph directions. For a forward model $M = (G_\to, (a, b_0, b_1)) \in \mathcal{M}_2(\lambda)$, the global fiber $I_0(M) = \{M' \in \mathcal{M}_2(\lambda) : \Delta_{M'} = \Delta_M\}$ equals $\{M\}$ if and only if
   $$(d_0 \neq 0 \land d_1 \neq 0) \;\lor\; \Bigl(\lambda > \tfrac{1}{4} \;\land\; \bigl((d_0 = 0 \land b_1 \in \{2\lambda, 1-2\lambda\}) \lor (d_1 = 0 \land b_0 \in \{2\lambda, 1-2\lambda\})\bigr) \;\land\; \bigl((e_0 \neq 0 \land e_1 \neq 0) \lor (1-2\lambda < a < 2\lambda)\bigr)\Bigr),$$
   with the exact transposed condition for $G_\leftarrow$. Margin $\lambda > 0$ alone never suffices: for every $\lambda \in (0, \tfrac{1}{3}]$, the table $g = (-\lambda, -\lambda, -\lambda, \lambda)$ admits the explicit collision pair $(G_\to, (\lambda, \lambda, 1-\lambda))$ and $(G_\leftarrow, (1-\lambda, 1-\lambda, \lambda))$. At $\lambda = \tfrac{1}{3}$, same-direction collisions never exist.
2. **Part (b)(i) — Policy elimination, elementary 1D primal-dual & two-profile theorem, and global bi-Lipschitz equivalence (§3).** We prove $I_\delta(M) = \{M' : D(\Delta_M, \Delta_{M'}) \le \delta\}$ (equivalently over real or rational mixtures), and establish via elementary 1D calculus on $[0,1]$ both the two-profile segment reduction and the shared-anchor dual identity $D_+(v, w) = \min_{p \in [0,1]} \max_i ((1-p)^2 v_i - p^2 w_i)$ for model profiles. Moreover, $\frac{\min(g_{\max}, -g_{\min})}{4(g_{\max}-g_{\min})} \|\Delta_M - \Delta_{M'}\|_\infty \le D(\Delta_M, \Delta_{M'}) \le \frac{1}{4}\|\Delta_M - \Delta_{M'}\|_\infty$ everywhere on $\mathcal{M}_2(\lambda)$.
3. **Part (b)(ii)–(iii) — Exact first-order constant & complete complementary classification (§4–§5).** The locally-Lipschitz, locally-graph-fixed locus coincides identically with the global singleton locus $I_0(M) = \{M\}$ (covering regular points, exceptional boundary singletons at $\lambda \in (\tfrac{1}{4}, \tfrac{1}{3}]$, and rigid points at $\lambda = \tfrac{1}{3}$). On this entire locus, $r_M(\delta) = c(u,\theta)\delta + o(\delta)$, where $c(u,\theta)$ is the maximum of 6 explicit 5-variable linear programs (3 at interior points; a closed-form scalar $4/\Lambda_v(\partial\Delta_M/\partial a)$ at $\lambda = \tfrac{1}{3}$). Every non-singleton point exhibits either exact graph ambiguity ($r_M(\delta) \equiv 1$) or pure parameter ambiguity with exact truncated limiting radius $r_M(0^+) = \max(b_z - s_{\min}(b_{1-z}), s_{\max}(b_{1-z}) - b_z) \in (0, 1-2\lambda]$ and linear excess $r_M(\delta) = r_M(0^+) + O(\delta)$. Fractional-power moduli never occur.
4. **Part (b)(iv) — Global graph threshold (§6).** We prove $\tau_{\mathrm{graph}}(u,\lambda)>0\iff d_0d_1\ne0\lor e_0e_1\ne0$. Edge saturation and independent profile permutations reduce the threshold to a compact degree-four program on one sign cell, with seven variables (five at $\lambda=1/3$). We derive $L\le T_{\mathrm{quad}}\le\tau_{\mathrm{graph}}\le U$, solve the quadratic lower bound for additive utilities, and give explicit equality witnesses. The four-dimensional floating-point search illustrates the exact results numerically.

---

## 1. Setup and the 5-Coordinate Affine Reduction

Let $\mathbf{C}=\{X,Y\}$, $\mathbf{O}=\emptyset$, $\mathbf{Z}=\{X,Y\}$, and fix a utility $u:\{0,1\}^3\to[0,1]$ with gap table $g_{xy}:=u(1,x,y)-u(0,x,y)\in[-1,1]$. Define row differences, column differences, interaction, and extrema:
$$d_0:=g_{01}-g_{00},\qquad d_1:=g_{11}-g_{10},\qquad e_0:=g_{10}-g_{00},\qquad e_1:=g_{11}-g_{01},$$
$$h:=g_{11}-g_{10}-g_{01}+g_{00}=d_1-d_0=e_1-e_0,\qquad g_{\min}:=\min_{x,y} g_{xy},\qquad g_{\max}:=\max_{x,y} g_{xy}.$$
For margin $\lambda\in(0,\tfrac{1}{2})$, the utility satisfies (M2) $|g_{xy}|\ge\lambda$, (M3) $g_{\min}<0<g_{\max}$, and (M6) $\max(|d_0|,|d_1|)\ge\lambda$ and $\max(|e_0|,|e_1|)\ge\lambda$. A model $M=(G,\theta)\in\mathcal{M}_2(\lambda)$ has either:
- $G_\to$ ($X\to Y$) with $\theta=(a,b_0,b_1)\in[\lambda,1-\lambda]^3$ and $|b_1-b_0|\ge\lambda$; or
- $G_\leftarrow$ ($Y\to X$) with $\theta=(b,a_0,a_1)\in[\lambda,1-\lambda]^3$ and $|a_1-a_0|\ge\lambda$.

**Proposition 1.1 (Nonemptiness).** *For $\lambda>0$, $\mathcal{M}_2(\lambda)\neq\emptyset$ if and only if $\lambda\le\tfrac{1}{3}$.*
*Proof.* Any $b_0,b_1\in[\lambda,1-\lambda]$ satisfy $|b_1-b_0|\le 1-2\lambda$, so $|b_1-b_0|\ge\lambda$ forces $3\lambda\le 1$. Conversely, $(\lambda,\lambda,1-\lambda)$ is feasible for all $\lambda\in(0,\tfrac{1}{3}]$. (Lean: `nonempty_ValidTo_iff`.) $\square$

The 16 intervention profiles $\sigma=(f_X,f_Y)\in\{\mathrm{do}_0,\mathrm{do}_1,\mathrm{id},\mathrm{flip}\}^2$ act by replacing each local mechanism $P(V=1\mid\mathrm{pa})=p$ with $\mathrm{apply}(f,p)\in\{0,1,p,1-p\}$. Expanding $\Delta_M(\sigma)=\sum_{x,y} P_M(x,y;\sigma)\,g_{xy}$ yields:
1. **4 hard-hard profiles** $(\mathrm{do}_x,\mathrm{do}_y)$: $\Delta_M(\mathrm{do}_x,\mathrm{do}_y)=g_{xy}$ for both graphs.
2. **4 $X$-hard, $Y$-soft profiles**: $\Delta_\to(\mathrm{do}_x,\mathrm{id})=g_{x0}+b_x d_x$, $\Delta_\to(\mathrm{do}_x,\mathrm{flip})=g_{x1}-b_x d_x$; $\Delta_\leftarrow(\mathrm{do}_x,\mathrm{id})=g_{x0}+b d_x$, $\Delta_\leftarrow(\mathrm{do}_x,\mathrm{flip})=g_{x1}-b d_x$.
3. **4 $X$-soft, $Y$-hard profiles**: $\Delta_\to(\mathrm{id},\mathrm{do}_y)=g_{0y}+a e_y$, $\Delta_\to(\mathrm{flip},\mathrm{do}_y)=g_{1y}-a e_y$; $\Delta_\leftarrow(\mathrm{id},\mathrm{do}_y)=g_{0y}+a_y e_y$, $\Delta_\leftarrow(\mathrm{flip},\mathrm{do}_y)=g_{1y}-a_y e_y$.
4. **4 soft-soft profiles**:
   $$\Delta_\to(\mathrm{id},\mathrm{id})=g_{00}+a e_0+b_0 d_0+a(b_1 d_1-b_0 d_0),\qquad \Delta_\leftarrow(\mathrm{id},\mathrm{id})=g_{00}+b d_0+a_0 e_0+b(a_1 e_1-a_0 e_0),$$
   with the remaining 3 soft-soft profiles determined by the universal affine identities below.

**Proposition 1.2 (5-coordinate affine reduction).** *For every model $M$ of either graph $G_\to$ or $G_\leftarrow$, $\Delta_M\in\mathbb{R}^{16}$ satisfies 11 model-independent affine identities:*
$$\Delta_M(\mathrm{do}_x,\mathrm{do}_y)=g_{xy},\qquad \Delta_M(\mathrm{do}_x,\mathrm{id})+\Delta_M(\mathrm{do}_x,\mathrm{flip})=g_{x0}+g_{x1},\qquad \Delta_M(\mathrm{id},\mathrm{do}_y)+\Delta_M(\mathrm{flip},\mathrm{do}_y)=g_{0y}+g_{1y},$$
$$\Delta_M(\mathrm{id},\mathrm{id})+\Delta_M(\mathrm{id},\mathrm{flip})=\Delta_M(\mathrm{id},\mathrm{do}_0)+\Delta_M(\mathrm{id},\mathrm{do}_1),\qquad \Delta_M(\mathrm{id},\mathrm{id})+\Delta_M(\mathrm{flip},\mathrm{id})=\Delta_M(\mathrm{do}_0,\mathrm{id})+\Delta_M(\mathrm{do}_1,\mathrm{id}),$$
$$\Delta_M(\mathrm{flip},\mathrm{flip})=\sum_{x,y} g_{xy}-\Delta_M(\mathrm{do}_0,\mathrm{id})-\Delta_M(\mathrm{do}_1,\mathrm{id})-\Delta_M(\mathrm{id},\mathrm{do}_0)-\Delta_M(\mathrm{id},\mathrm{do}_1)+\Delta_M(\mathrm{id},\mathrm{id}).$$
*Consequently, $\Delta_{M'}=\Delta_M$ across all 16 profiles holds if and only if the 5 coordinates $(\mathrm{do}_0,\mathrm{id}), (\mathrm{do}_1,\mathrm{id}), (\mathrm{id},\mathrm{do}_0), (\mathrm{id},\mathrm{do}_1), (\mathrm{id},\mathrm{id})$ match.* (Lean: `deltaTo_eq_iff`, `deltaCross_eq_iff`.) $\square$

---

## 2. Part (a): Exact Global Fiber and Quantifier-Free Singleton Criterion

Define the feasible companion set for $t\in[\lambda,1-\lambda]$:
$$K_\lambda(t):=\{s\in[\lambda,1-\lambda] : |s-t|\ge\lambda\} = [\lambda,\min(1-\lambda,t-\lambda)] \cup [\max(\lambda,t+\lambda),1-\lambda].$$

**Lemma 2.1 (Companion-set structure).** *For $\lambda\in(0,\tfrac{1}{3}]$ and $t\in[\lambda,1-\lambda]$:*
1. $K_\lambda(t)\neq\emptyset \iff (t\ge 2\lambda \lor t\le 1-2\lambda)$. (Lean: `Kset_nonempty_iff`.)
2. *Given $s\in K_\lambda(t)$, $K_\lambda(t)=\{s\} \iff \bigl(\lambda>\tfrac{1}{4} \land (t=2\lambda \lor t=1-2\lambda)\bigr)$.* (Lean: `Kset_singleton_iff`.)

*Proof.* The left interval $[\lambda,t-\lambda]$ is nonempty iff $t\ge 2\lambda$ and collapses to $\{\lambda\}$ iff $t=2\lambda$; the right interval $[t+\lambda,1-\lambda]$ is nonempty iff $t\le 1-2\lambda$ and collapses to $\{1-\lambda\}$ iff $t=1-2\lambda$. When $\lambda\le\tfrac{1}{4}$, $2\lambda\le 1-2\lambda$, so at $t=2\lambda$ either the right interval has positive length ($\lambda<\tfrac{1}{4}$) or $K_{1/4}(\tfrac{1}{2})=\{\tfrac{1}{4},\tfrac{3}{4}\}$ has cardinality 2. When $\lambda>\tfrac{1}{4}$, $1-2\lambda<2\lambda$, so the two intervals are disjoint and collapse to a singleton precisely at $t\in\{1-2\lambda,2\lambda\}$. $\square$

**Theorem 2.2 (Complete global fiber and quantifier-free semialgebraic singleton criterion).** *Fix $\lambda\in(0,\tfrac{1}{3}]$, a margin-valid utility gap $g$, and $M=(G_\to,(a,b_0,b_1))\in\mathcal{M}_2(\lambda)$.*
1. ***Same-direction fiber.*** *A model $M'=(G_\to,(a',b'_0,b'_1))\in\mathcal{M}_2(\lambda)$ satisfies $\Delta_{M'}=\Delta_M$ iff $a'=a$ and $b'_x d_x = b_x d_x$ for $x\in\{0,1\}$. Hence the same-direction fiber is $\{M\}$ iff either $d_0 d_1\neq 0$, or $d_z=0$ and $\lambda>\tfrac{1}{4}$ with $b_{1-z}\in\{2\lambda,1-2\lambda\}$.*
2. ***Opposite-direction fiber.*** *There exists $M'=(G_\leftarrow,(b,a_0,a_1))\in\mathcal{M}_2(\lambda)$ with $\Delta_{M'}=\Delta_M$ iff $d_z=0$ for some $z\in\{0,1\}$, $e_w=0$ for some $w\in\{0,1\}$, and $K_\lambda(a)\neq\emptyset$ (equivalently $a\ge 2\lambda \lor a\le 1-2\lambda$). When this holds, every such $M'$ is uniquely given by $b=b_{1-z}$, $a_{1-w}=a$, and $a_w\in K_\lambda(a)$.*
3. ***Global singleton criterion (quantifier-free semialgebraic).*** *The global fiber $\{M'\in\mathcal{M}_2(\lambda):\Delta_{M'}=\Delta_M\}$ equals $\{M\}$ iff*
   $$(d_0\neq 0 \land d_1\neq 0) \;\lor\; \Bigl(\lambda>\tfrac{1}{4} \;\land\; \bigl((d_0=0 \land b_1\in\{2\lambda,1-2\lambda\}) \lor (d_1=0 \land b_0\in\{2\lambda,1-2\lambda\})\bigr) \;\land\; \bigl((e_0\neq 0 \land e_1\neq 0) \lor (1-2\lambda<a<2\lambda)\bigr)\Bigr).$$
   *For $M=(G_\leftarrow,(b,a_0,a_1))$, the exact transposed criterion holds under $(X,Y,d,e,a,b_0,b_1)\leftrightarrow(Y,X,e,d,b,a_0,a_1)$.*

*Proof.* By Proposition 1.2, same-direction equality is $b'_x d_x=b_x d_x$, $a' e_y=a e_y$, and $a'(b'_1 d_1-b'_0 d_0)=a(b_1 d_1-b_0 d_0)$. By (M6), $(e_0,e_1)\neq(0,0)$, forcing $a'=a$, after which the fifth equation is automatic. Thus $b'_z$ is free in $K_\lambda(b_{1-z})$ whenever $d_z=0$, giving (1) via Lemma 2.1. For opposite-direction equality, $b d_x=b_x d_x$ with $b_0\neq b_1$ forces some $d_z=0$ and $b=b_{1-z}$; $a_y e_y=a e_y$ with $a_0\neq a_1$ forces some $e_w=0$ and $a_{1-w}=a$. Using $d_1-d_0=e_1-e_0=h$, all four choices of $(z,w)$ satisfy $b(a_1 e_1-a_0 e_0)=a(b_1 d_1-b_0 d_0)$ identically (since the gap table has 3 equal entries and 1 distinct entry at $(1-z,1-w)$). Feasibility reduces to $a_w\in K_\lambda(a)$, giving (2) and (3). (Lean: `same_dir_singleton_to_iff`, `cross_dir_collision_to_iff`, `global_singleton_to_iff`, `global_singleton_from_iff`.) $\square$

**Corollary 2.3 (Margin insufficiency and $\lambda=\tfrac{1}{3}$ rigidity).**
1. *For every $\lambda\in(0,\tfrac{1}{3}]$, margin $\lambda>0$ alone does not guarantee global identifiability: the margin-valid gap table $g=(-\lambda,-\lambda,-\lambda,\lambda)$ admits the explicit collision pair $M_\to=(G_\to,(\lambda,\lambda,1-\lambda))$ and $M_\leftarrow=(G_\leftarrow,(1-\lambda,1-\lambda,\lambda))$ with $\Delta_{M_\to}=\Delta_{M_\leftarrow}$.* (Lean: `margin_alone_insufficient`.)
2. *At $\lambda=\tfrac{1}{3}$, the feasible child pairs are discrete, $(b_0,b_1)\in\{(\tfrac{1}{3},\tfrac{2}{3}),(\tfrac{2}{3},\tfrac{1}{3})\}$, so $K_{1/3}(b_{1-z})=\{b_z\}$ always and same-direction collisions never exist.* (Lean: `lambda_one_third_no_same_dir_collision`.) $\square$

---

## 3. Part (b)(i): Policy Elimination, Elementary 1D Primal-Dual Theorem, and Global Bi-Lipschitz Equivalence

For any model $M\in\mathcal{M}_2(\lambda)$ and any mixture $q\in\Delta(\Sigma)$ of the 16 profiles $\Sigma$, the expected utility advantage of action $1$ over action $0$ is $\langle q,\Delta_M\rangle = \sum_{\sigma\in\Sigma} q_\sigma \Delta_M(\sigma)$. Playing action $1$ with probability $\pi\in[0,1]$ incurs regret
$$\mathrm{reg}(\Delta,\pi) = \max(0,\Delta) - \pi\,\Delta = \begin{cases} (1-\pi)\Delta, & \Delta \ge 0,\\ \pi(-\Delta), & \Delta < 0. \end{cases}$$

**Lemma 3.1 (Pointwise policy elimination).** *For $x,y\in\mathbb{R}$ and $\delta\ge 0$, there exists $\pi\in[0,1]$ with $\max(\mathrm{reg}(x,\pi),\mathrm{reg}(y,\pi))\le \delta$ iff $\psi(x,y)\le \delta$, where*
$$\psi(x,y) := \max\bigl(\psi_+(x,y),\,\psi_+(y,x)\bigr), \qquad \psi_+(x,y) := \begin{cases} \dfrac{x(-y)}{x-y}, & x>0 \text{ and } y<0,\\ 0, & \text{otherwise.} \end{cases}$$
*Proof.* When $x,y$ share a weak sign, $\pi=1$ (if $x,y\ge 0$) or $\pi=0$ (if $x,y\le 0$) gives zero regret on both. When $x>0>y$, $\mathrm{reg}(x,\pi)=(1-\pi)x$ and $\mathrm{reg}(y,\pi)=\pi(-y)$ are respectively strictly decreasing and strictly increasing in $\pi\in[0,1]$, so their minimum maximum is attained at $\pi^* = \frac{x}{x-y}\in(0,1)$ with common value $\frac{x(-y)}{x-y}$. (Lean: `common_policy_iff_psi`.) $\square$

For $v,w\in\mathbb{R}^m$ ($m=|\Sigma|=16$), define the directed and paired regret gauges
$$D_+(v,w) := \sup_{q\in\Delta_m}\psi_+\bigl(\langle q,v\rangle,\langle q,w\rangle\bigr), \qquad D(v,w) := \max\bigl(D_+(v,w),D_+(w,v)\bigr).$$
Because $\psi_+$ is continuous on $\mathbb{R}^2$, the supremum over all mixtures $q\in\Delta(\Sigma)$ equals the supremum over rational mixtures $q\in\Delta(\Sigma)\cap\mathbb{Q}^{16}$ and is attained on the compact simplex $\Delta(\Sigma)$. Thus $I_\delta(M) = \{M'\in\mathcal{M}_2(\lambda) : D(\Delta_M,\Delta_{M'})\le \delta\}$.

**Theorem 3.2 (Elementary 1D primal-dual & two-profile segment theorem).** *For any finite index set $\iota$ (nonempty) and any $v,w\in\mathbb{R}^\iota$,*
$$D_+(v,w) = \max_{i,j\in\iota}\;\max_{t\in[0,1]} \psi_+\bigl((1-t)v_i+t v_j,\;(1-t)w_i+t w_j\bigr) = \max\!\left(0,\min_{p\in[0,1]}\max_{i\in\iota}\bigl((1-p)^2 v_i - p^2 w_i\bigr)\right).$$
*In particular, $M'\in I_\delta(M)$ iff there exist $p_+,p_-\in[0,1]$ such that for all $\sigma\in\Sigma$,*
$$(1-p_+)^2\Delta_M(\sigma) - p_+^2\Delta_{M'}(\sigma) \le \delta \qquad\text{and}\qquad (1-p_-)^2\Delta_{M'}(\sigma) - p_-^2\Delta_M(\sigma) \le \delta.$$

*Proof.* **Weak duality:** For $x>0>y$ and any $p\in\mathbb{R}$,
$$(1-p)^2 x - p^2 y - \frac{x(-y)}{x-y} = \frac{\bigl((1-p)x + p y\bigr)^2}{x-y} \ge 0$$
(Lean: `psiPos_le_quad`). Averaging $(1-p)^2 v_i - p^2 w_i \le t$ against any $q\in\Delta(\iota)$ yields $\psi_+(\langle q,v\rangle,\langle q,w\rangle)\le \max(0,t)$, since the directed regret vanishes outside $x>0>y$.

**Strong duality and two-profile attainment (elementary 1D proof, no Sion minimax):** Let $F(p) := \max_{i\in\iota}\bigl((1-p)^2 v_i - p^2 w_i\bigr)$ on the compact interval $[0,1]$, and let $p^*\in[0,1]$ minimize $F$ with value $t^*=F(p^*)$. If $t^*\le 0$, then $0\le D_+(v,w)\le\max(0,t^*)=0$ and any single profile attains zero. Assume $t^*>0$. Let $A := \{i : (1-p^*)^2 v_i - (p^*)^2 w_i = t^*\}$ be the active index set, and write $\phi'_i(p^*) = -2\bigl((1-p^*)v_i + p^* w_i\bigr)$.
- At $p^*=0$, every active $i\in A$ satisfies $v_i = t^*>0$, so $\phi'_i(0)=-2v_i=-2t^*<0$; moving $p$ slightly right strictly decreases $F(p)$, contradicting minimality. At $p^*=1$, every active $i\in A$ satisfies $-w_i = t^*>0$, so $\phi'_i(1)=-2w_i=2t^*>0$; moving $p$ slightly left strictly decreases $F(p)$, contradicting minimality.
- Hence $p^*\in(0,1)$ strictly. By first-order optimality of $F(p)=\max_i \phi_i(p)$ at the interior minimizer $p^*$, there exist $i,j\in A$ with $(1-p^*)v_i + p^* w_i \le 0 \le (1-p^*)v_j + p^* w_j$. Choosing $t\in[0,1]$ so that the convex combination $x=(1-t)v_i+t v_j$, $y=(1-t)w_i+t w_j$ satisfies $(1-p^*)x + p^* y = 0$ immediately gives $y = -\frac{1-p^*}{p^*}x$, whence $t^* = (1-p^*)^2 x - (p^*)^2 y = (1-p^*)x > 0$, so $x>0>y$ and $\psi_+(x,y) = \frac{x(-y)}{x-y} = (1-p^*)x = t^*$.

Thus $D_+(v,w)$ is attained by a convex combination of at most two profiles $(i,j)$, and equals $\max(0,t^*)$. With shared opposite-sign anchors, $F(p)\ge\max((1-2p)g_{\min},(1-2p)g_{\max})\ge0$, so the positive part is redundant. (Lean: `dual_attained_two_profile`, `common_policy_family_iff_dual`.) $\square$

**Theorem 3.3 (Global bi-Lipschitz equivalence to the $\ell_\infty$ norm).** *Let $v,w\in\mathbb{R}^\iota$ share opposite-sign anchors $g_{\min} = v_{i_-} = w_{i_-} < 0 < g_{\max} = v_{i_+} = w_{i_+}$ and suppose $v_i,w_i\in[g_{\min},g_{\max}]$ for every $i$ (these conditions hold for all $M,M'\in\mathcal{M}_2(\lambda)$ by the hard profiles and convex averaging). Then*
$$\frac{\min(g_{\max},\,-g_{\min})}{4\,(g_{\max}-g_{\min})}\,\|v-w\|_\infty \;\le\; D(v,w) \;\le\; \frac{1}{4}\,\|v-w\|_\infty.$$

*Proof.* **Upper bound:** For $p=\tfrac{1}{2}$, $(1-p)^2 v_i - p^2 w_i = \tfrac{1}{4}(v_i-w_i)\le \tfrac{1}{4}\|v-w\|_\infty$, and identically with $v,w$ exchanged.

**Lower bound:** Fix $i\in\iota$ and let $\eta = |v_i - w_i|$; the case $\eta=0$ is immediate. Interchange $v,w$ if necessary so that $v_i-w_i=\eta>0$. Let $m = \frac{v_i+w_i}{2}$.
- If $m \ge 0$, take the convex combination $t\in(0,1]$ of profile $i$ with the negative anchor $i_-$ solving $(1-t)g_{\min} + t m = 0$, i.e., $t = \frac{-g_{\min}}{m - g_{\min}}$. Since $m \le g_{\max}$ (for $\Delta_M$, every entry is a convex combination of $\{g_{xy}\}$), $m - g_{\min} \le g_{\max} - g_{\min}$ and $t \ge \frac{-g_{\min}}{g_{\max}-g_{\min}}$. Then $x = (1-t)g_{\min} + t v_i = \frac{t\eta}{2} > 0$ and $y = (1-t)g_{\min} + t w_i = -\frac{t\eta}{2} < 0$, so $D(v,w) \ge \psi_+(x,y) = \frac{t\eta}{4} \ge \frac{-g_{\min}}{4(g_{\max}-g_{\min})}\eta$.
- If $m < 0$, mix profile $i$ with the positive anchor $i_+$ at $t = \frac{g_{\max}}{g_{\max}-m} \ge \frac{g_{\max}}{g_{\max}-g_{\min}}$ to obtain $D(v,w) \ge \frac{g_{\max}}{4(g_{\max}-g_{\min})}\eta$.

Taking the worst case of the two signs and the maximum over $i\in\iota$ gives the lower bound. (Lean: `dualFeas_ge_linf_with_anchors`.) $\square$

---

## 4. Part (b)(ii): First-Order Asymptotics and Exact Constant $c(u,\theta)$

Fix $v = \Delta_M \in \mathbb{R}^{16}$. Define the **zero-mixture cone / semi-norm** on perturbations $z\in\mathbb{R}^{16}$ (with $z_\sigma=0$ on the 4 hard profiles):
$$\Lambda_v(z) := \max\Bigl\{\bigl|\langle q, z\rangle\bigr| : q\in\Delta(\Sigma),\; \langle q,v\rangle = 0\Bigr\}.$$
By linear-programming duality (comparing primal LP $\max_{q\ge 0,\sum q=1,\langle q,v\rangle=0} \pm\langle q,z\rangle$ with its dual variables $(\alpha,\beta)\in\mathbb{R}^2$), $\Lambda_v(z)$ has the exact dual representation
$$\Lambda_v(z) = \max\Bigl(\min_{s\in\mathbb{R}}\max_{\sigma\in\Sigma}(z_\sigma - s v_\sigma),\;\min_{s\in\mathbb{R}}\max_{\sigma\in\Sigma}(-z_\sigma - s v_\sigma)\Bigr).$$

**Theorem 4.1 (Exact first-order expansion of $D(v, v+\varepsilon z)$).** *Let $v\in\mathbb{R}^\iota$ have opposite-sign anchors $g_{\min}<0<g_{\max}$. For every $z\in\mathbb{R}^\iota$ vanishing at both anchors:*
1. ***Upper estimates for every $\varepsilon>0$.*** *Write $D_{\rm fwd}=D_+(v,v+\varepsilon z)$ and $D_{\rm rev}=D_+(v+\varepsilon z,v)$. For $|s|\varepsilon\le4$, put $p=1/2+s\varepsilon/8$ and $B_s=\varepsilon^2(|s|/8+\varepsilon s^2/64)\|z\|_\infty$. Then*
   $$D_{\rm fwd}\le\frac{\varepsilon}{4}\max_i(-z_i-sv_i)+B_s,\qquad D_{\rm rev}\le\frac{\varepsilon}{4}\max_i(z_i-sv_i)+B_s.$$
   The two inequalities may use different values of $s$.
2. ***Exact lower bound at every zero-mixture $q$:*** *Whenever $D(v, v+\varepsilon z) \le \delta \le \min(g_{\max}, -g_{\min})$ and $q\in\Delta(\iota)$ satisfies $\langle q, v\rangle = 0$,*
   $$\left(\frac{1}{2} - \frac{\delta}{2\min(g_{\max},-g_{\min})}\right)^2 \varepsilon\,\bigl|\langle q, z\rangle\bigr| \;\le\; \delta.$$
   (Lean: `first_order_zero_mixture_lower`.)
3. ***Exact directional derivative:*** *Uniformly on bounded sets of $z$,*
   $$D(v,\,v+\varepsilon z) = \frac{\varepsilon}{4}\,\Lambda_v(z) + O(\varepsilon^2) \qquad\text{as }\varepsilon\to 0^+.$$

*Proof.* (1) In the forward and reverse duals the expressions at coordinate $i$ are $(1-2p)v_i-p^2\varepsilon z_i$ and $(1-2p)v_i+(1-p)^2\varepsilon z_i$. Writing $\sigma=-1$ for forward and $+1$ for reverse, both equal
$$\frac{\varepsilon}{4}(\sigma z_i-sv_i)-\frac{s\varepsilon^2}{8}z_i+\sigma\frac{s^2\varepsilon^3}{64}z_i.$$
The last two terms have absolute sum bounded by $B_s$. The forward identity is the expansion in `first_order_dual_upper` with $\alpha=-s$.
(2) Evaluating $(1-p_+)^2 v_i - p_+^2(v_i+\varepsilon z_i) \le \delta$ at the anchors $i_+, i_-$ where $z=0$ forces $(1-2p_+)g_{\max}\le \delta$ and $(2p_+-1)(-g_{\min})\le \delta$, hence $\bigl|p_+ - \tfrac{1}{2}\bigr|\le \frac{\delta}{2\min(g_{\max},-g_{\min})}$. Averaging against $q$ (using $\langle q,v\rangle=0$) yields $p_+^2\varepsilon(-\langle q,z\rangle)\le \delta$; applying the same argument to $p_-$ yields $(1-p_-)^2\varepsilon\langle q,z\rangle\le \delta$. Combining the two signs gives (2).
(3) Put $\mu=\min(g_{\max},-g_{\min})$. For either sign, $\max_i(\sigma z_i-sv_i)\ge\mu|s|$ by the anchors, and the value at zero is at most $\|z\|_\infty$. Thus a minimizer exists, with $|s|\le\|z\|_\infty/\mu$. Applying (1) at the respective minimizers gives the upper expansion uniformly on bounded sets. Conversely $\delta=D(v,v+\varepsilon z)\le\varepsilon\|z\|_\infty/4$ by $p=1/2$. For small $\varepsilon$ take a maximizing zero-mixture in (2); expanding the square and using $\Lambda_v(z)\le\|z\|_\infty$ gives $\delta\ge\varepsilon\Lambda_v(z)/4-O(\varepsilon^2)$ uniformly there. $\square$

Let $T_\theta \mathcal{P}_\lambda$ denote the feasible tangent cone of the parameter polytope $\mathcal{P}_\lambda := \{(a,b_0,b_1)\in[\lambda,1-\lambda]^3 : |b_1-b_0|\ge \lambda\}$ at $\theta$. Notice that $\mathcal{P}_\lambda$ is the disjoint union of two closed convex polytopes $\mathcal{P}_\lambda^+ = \{b_1-b_0\ge\lambda\}$ and $\mathcal{P}_\lambda^- = \{b_0-b_1\ge\lambda\}$ separated in $\ell_\infty$ distance by $\ge\lambda$. Because $D$ is continuous and $\mathcal{M}_2(\lambda)$ is compact, whenever $I_0(M)=\{M\}$ is a global singleton, for sufficiently small $\delta>0$ every $M'\in I_\delta(M)$ has the **same graph** $G'=G$ and lies in the **same branch** $\mathcal{P}_\lambda^\pm$ as $\theta$.

**Theorem 4.2 (Exact first-order constant $c(u,\theta)$ on the entire singleton locus).** *Suppose $M = (G_\to, \theta)\in\mathcal{M}_2(\lambda)$ satisfies $I_0(M)=\{M\}$ (Theorem 2.2(3)). Then:*
1. *The parameter error relative to the fixed base point $M$ is locally Lipschitz in the regret tolerance, and the graph is locally fixed, with exact first-order expansion $r_M(\delta) = c(u,\theta)\delta + o(\delta)$ as $\delta\to 0^+$.*
2. *The tangent cone $T_\theta\mathcal{P}_\lambda$ is a finite polyhedral cone; moreover, the differential $J_\theta := D\Delta_{G_\to}(\theta) : \mathbb{R}^3 \to \mathbb{R}^{16}$ satisfies $\ker J_\theta\cap T_\theta\mathcal{P}_\lambda=\{0\}$:*
   - *When $d_0 d_1\neq 0$ (regular points), $J_\theta$ has full rank 3 on all of $\mathbb{R}^3$.*
   - *When $d_z = 0$ and $I_0(M)=\{M\}$ (exceptional boundary singletons at $\lambda\in(\tfrac{1}{4},\tfrac{1}{3}]$, where $b_{1-z}\in\{2\lambda,1-2\lambda\}$ and $b_z\in\{\lambda,1-\lambda\}$), the tangent cone $T_\theta\mathcal{P}_\lambda$ bounds $v_{b_z}$ by the visible velocity through the active edge and box constraints: e.g. at $b_{1-z}=2\lambda$, $b_z=\lambda$, the constraints $b_z\ge\lambda$ and $b_{1-z}-b_z\ge\lambda$ give $0\le v_{b_z} \le v_{b_{1-z}}$! Thus if $J_\theta v = 0$, then $v_a=0$ and $v_{b_{1-z}}=0$, which forces $0\le v_{b_z}\le 0$, i.e. $v_{b_z}=0$. At the other endpoint the inequalities are $v_{b_{1-z}}\le v_{b_z}\le 0$. This gives a bound from the base point, not injectivity between two feasible directions: at $\lambda=.30$, $g=(-.5,-.5,.5,-.5)$ and $(a,b_0,b_1)=(.50,.30,.60)$ the feasible directions $(0,0,1)$ and $(0,1,1)$ have equal images.*
   - *At $\lambda=\tfrac{1}{3}$ (rigid points), $(b_0,b_1)$ is isolated, so $T_\theta\mathcal{P}_{1/3} = \{(v_a,0,0) : v_a\in T_a[\tfrac{1}{3},\tfrac{2}{3}]\}$ is 1-dimensional.*
3. ***Explicit 6-LP formula for $c(u,\theta)$:*** *Because $v\mapsto \Lambda_{\Delta_M}(J_\theta v)$ is positively homogeneous and convex, and $\|\cdot\|_\infty$ on $\mathbb{R}^3$ is the maximum of the 6 coordinate functionals $\pm e_k^\top v$ ($k\in\{a,b_0,b_1\}$),*
   $$c(u,\theta) = \max\Bigl\{\|v\|_\infty : v\in T_\theta\mathcal{P}_\lambda,\; \frac{1}{4}\Lambda_{\Delta_M}(J_\theta v)\le 1\Bigr\} = \max_{k\in\{a,b_0,b_1\},\;\sigma\in\{\pm 1\}} \operatorname{OPT}_{k,\sigma}(u,\theta),$$
   *where each $\operatorname{OPT}_{k,\sigma}(u,\theta)$ is an explicit **5-variable linear program** over $(v, s_+, s_-)\in T_\theta\mathcal{P}_\lambda \times \mathbb{R}^2$:*
   $$\operatorname{OPT}_{k,\sigma}(u,\theta) = \max\Bigl\{\sigma v_k : v\in T_\theta\mathcal{P}_\lambda,\; (J_\theta v)_\tau - s_+\Delta_M(\tau) \le 4,\; -(J_\theta v)_\tau - s_-\Delta_M(\tau) \le 4 \;\;\forall\tau\in\Sigma\Bigr\}.$$
   - *At any interior point of $\mathcal{P}_\lambda$, $T_\theta\mathcal{P}_\lambda = \mathbb{R}^3$, so $\operatorname{OPT}_{k,+}=\operatorname{OPT}_{k,-}$ and 3 LPs suffice.*
   - *At $\lambda = \tfrac{1}{3}$ (with $a\in(\tfrac{1}{3},\tfrac{2}{3})$, or the active half-line if $a\in\{\tfrac{1}{3},\tfrac{2}{3}\}$), $v=(v_a,0,0)$ reduces $c(u,\theta)$ to the exact closed-form scalar*
     $$c(u,\theta) = \frac{4}{\Lambda_{\Delta_M}(\partial_a \Delta_M)}.$$

*Proof.* Compactness of $\mathcal{M}_2(\lambda)$ and $I_0(M)=\{M\}$ give $\lim_{\delta\to 0^+} r_M(\delta) = 0$. For $\theta'=\theta+\Delta\theta\in I_\delta(M)$, $\Delta_{G_\to}(\theta+\Delta\theta) - \Delta_{G_\to}(\theta) = J_\theta\Delta\theta + R(\Delta\theta)$ with $\|R(\Delta\theta)\|_\infty = O(\|\Delta\theta\|_\infty^2)$. By the trivial intersection of the kernel with the cone, compactness of its unit section, and strict positivity of $\Lambda_{\Delta_M}$ on nonzero profile differences vanishing at the fixed profiles, $\alpha_0 := \inf\{\Lambda_{\Delta_M}(J_\theta v) : v\in T_\theta\mathcal{P}_\lambda, \|v\|_\infty = 1\} > 0$. By Theorem 4.1(2)–(3), $D(\Delta_M, \Delta_{G_\to}(\theta+\Delta\theta)) = \frac{1}{4}\Lambda_{\Delta_M}(J_\theta\Delta\theta) + O(\|\Delta\theta\|_\infty^2)$. Every feasible $\Delta\theta$ lies in $T_\theta\mathcal{P}_\lambda$ (since $\mathcal{P}_\lambda^\pm$ is a polytope, $\mathcal{P}_\lambda^\pm - \theta \subset T_\theta\mathcal{P}_\lambda$, and for small rays $t v\in \mathcal{P}_\lambda^\pm - \theta$ for all $v\in T_\theta\mathcal{P}_\lambda$ and small $t>0$). Therefore $r_M(\delta)/\delta \to \sup\{\|v\|_\infty : v\in T_\theta\mathcal{P}_\lambda,\; \frac{1}{4}\Lambda_{\Delta_M}(J_\theta v)\le 1\} = c(u,\theta)$. Substituting the dual LP for $\Lambda_{\Delta_M}(J_\theta v)\le 4$ yields the 6 five-variable LPs directly. $\square$

---

## 5. Part (b)(iii): Complete Classification of the Complementary Locus

Theorem 4.2 shows that the **locally-Lipschitz, locally-graph-fixed locus coincides identically with the global singleton locus $I_0(M)=\{M\}$**. On the complementary locus $I_0(M)\neq\{M\}$, every point falls into one of two disjoint regimes; **fractional-power moduli ($r_M(\delta) \asymp \delta^\alpha$ with $\alpha\in(0,1)$) never occur anywhere in $\mathcal{M}_2(\lambda)$**.

**Theorem 5.1 (Exact classification of $I_0(M)\neq\{M\}$).** *Fix $\lambda\in(0,\tfrac{1}{3}]$, a margin-valid gap table $g$, and $M=(G_\to,(a,b_0,b_1))\in\mathcal{M}_2(\lambda)$ with $I_0(M)\neq\{M\}$. Exactly one of the following two cases holds:*
1. ***Exact graph ambiguity ($r_M(\delta) \equiv 1$ for all $\delta \ge 0$):*** *Occurs iff $(d_0=0 \lor d_1=0) \land (e_0=0 \lor e_1=0) \land (a\ge 2\lambda \lor a\le 1-2\lambda)$.*
   *Here $I_0(M)$ contains an opposite-direction model $M'\in G_\leftarrow$, so $r_M(\delta) = 1$ for every $\delta\ge 0$.*
2. ***Pure parameter ambiguity with positive limiting radius and linear excess:*** *Occurs iff $d_z = 0$ for a unique $z\in\{0,1\}$, $K_\lambda(b_{1-z})\neq\{b_z\}$ (equivalently $\lambda\le \tfrac{1}{4}$, or $\lambda\in(\tfrac{1}{4},\tfrac{1}{3})$ and $b_{1-z}\notin\{2\lambda,1-2\lambda\}$), AND no opposite-direction collision exists (i.e., $e_0 e_1\neq 0$, or $\lambda>\tfrac{1}{4}$ and $1-2\lambda < a < 2\lambda$).*
   *In this regime, the graph is locally fixed for all small $\delta>0$ ($\delta < \delta_{\mathrm{graph}}(M) := \inf_{M'\in G_\leftarrow} D(\Delta_M,\Delta_{M'}) > 0$), the zero-regret limiting radius is given in exact closed form by*
   $$r_M(0^+) := \lim_{\delta\to 0^+} r_M(\delta) = \sup_{s\in K_\lambda(b_{1-z})}|s - b_z| = \max\bigl(b_z - s_{\min}(b_{1-z}),\; s_{\max}(b_{1-z}) - b_z\bigr) \in (0,\,1-2\lambda],$$
   *where*
   $$s_{\min}(t) := \begin{cases} \lambda, & t\ge 2\lambda,\\ t+\lambda, & t<2\lambda, \end{cases} \qquad s_{\max}(t) := \begin{cases} 1-\lambda, & t\le 1-2\lambda,\\ t-\lambda, & t>1-2\lambda, \end{cases}$$
   *and the excess has a finite first-order slope:* $r_M(\delta) = r_M(0^+) + C_+(M)\delta + o(\delta)$ *as $\delta\to 0^+$ with $C_+(M)\ge 0$ (allowing $C_+(M)=0$).*

*Proof.* The partition between (1) and (2) is immediate from Theorem 2.2. In Case (2), compactness of $G_\leftarrow$ and absence of opposite-direction collisions imply $\delta_{\mathrm{graph}}(M)>0$, so for $\delta<\delta_{\mathrm{graph}}(M)$ every $M'=(G_\to,(a',b'_0,b'_1))\in I_\delta(M)$ has $G'=G_\to$. Because $d_z=0$ and $d_{1-z}\neq 0$, the remaining coordinates $(a',b'_{1-z})$ are determined by the nonsingular linear/bilinear equations $a' e_y = a e_y$ and $b'_{1-z} d_{1-z} = b_{1-z} d_{1-z}$ with full-rank Jacobian (rank 2 on $\mathbb{R}^2$), so by Theorem 3.3 and the inverse function theorem on the two coordinates $(a',b'_{1-z})$,
$$|a' - a| = O(\delta), \qquad |b'_{1-z} - b_{1-z}| = O(\delta).$$
Meanwhile $b'_z$ does not appear in $\Delta_{G_\to}$ at all and is constrained solely by $b'_z \in K_\lambda(b'_{1-z})$. Write $t := b_{1-z}$, $t' := b'_{1-z} = t + h$, and $K_\lambda(u) = L_\lambda(u) \cup R_\lambda(u)$ with $L_\lambda(u) := [\lambda, u-\lambda]$ (nonempty iff $u\ge 2\lambda$) and $R_\lambda(u) := [u+\lambda, 1-\lambda]$ (nonempty iff $u\le 1-2\lambda$). We bound the **directed** excess of $K_\lambda(t')$ over $K_\lambda(t)$ for small $|h|$: any interval that is empty at $t$ stays empty at $t'$ (once $|h|$ is smaller than the strict gap $2\lambda - t$ or $t - (1-2\lambda)$); any surviving interval shifts each endpoint by at most $|h|$; and any interval that disappears at $t'$ (for instance $L_\lambda(2\lambda)=\{\lambda\}$ when $h<0$) introduces no new values in $K_\lambda(t')$. Hence $\sup_{s'\in K_\lambda(t')}\operatorname{dist}(s', K_\lambda(t)) \le |t'-t| = O(\delta)$. Because $s_{\min}(t), s_{\max}(t)\in K_\lambda(t)\subset[s_{\min}(t),s_{\max}(t)]$ and $s\mapsto |s-b_z|$ is convex, the zero-regret radius $r_M(0) = \sup_{s\in K_\lambda(t)}|s-b_z|$ is attained at $s_{\min}(t)$ or $s_{\max}(t)$ (Lean: `limiting_radius_Kset`) with $r_M(0)>0$, whether or not $b_z$ lies in the strict interior. By $I_0(M)\subseteq I_\delta(M)$, the directed-excess bound, and $\max(|a'-a|,|b'_{1-z}-b_{1-z}|)\le C\delta\le r_M(0)$ for small $\delta$, the triangle inequality yields
$$0 \;\le\; r_M(\delta) - r_M(0) \;\le\; C\delta$$
for all sufficiently small $\delta > 0$, so $r_M(0^+)=r_M(0)$. By Theorem 3.2 and Tarski–Seidenberg quantifier elimination, $\delta\mapsto r_M(\delta)$ is semialgebraic on $(0,\delta_{\mathrm{graph}}(M))$, so the bounded one-variable semialgebraic difference quotient $(r_M(\delta)-r_M(0))/\delta \in [0, C]$ is monotone on $(0,\delta_1)$ for sufficiently small $\delta_1>0$ and therefore converges to a finite limit $C_+(M) := \lim_{\delta\to 0^+}(r_M(\delta)-r_M(0))/\delta \in [0,C]$ (allowing $C_+(M)=0$). In particular, $r_M(\delta)\equiv r_M(0^+)$ for small $\delta$ (hence $C_+(M)=0$) whenever **all** endpoints of $K_\lambda(b_{1-z})$ attaining $r_M(0^+)$ are pinned to box boundaries ($\lambda$ or $1-\lambda$), since any strictly non-attaining opposite endpoint has positive slack against $O(\delta)$ perturbations and $\max(|a'-a|,|b'_{1-z}-b_{1-z}|)=O(\delta)\le r_M(0^+)$. Why are fractional powers impossible? Because $\Delta_{G_\to}$ depends on $(a,b_0,b_1)$ through $a e_y$, $b_x d_x$, and $a(b_1 d_1-b_0 d_0)$: every active coordinate enters **linearly** in the single-variable profiles $(4\text{--}11)$ with nonzero first derivative ($d_{1-z}\neq 0$ and $(e_0,e_1)\neq(0,0)$), so no higher-order degeneracy (vanishing first derivative with nonzero second derivative) can ever occur! $\square$

---

## 6. Part (b)(iv): Global Graph-Direction Threshold $\tau_{\mathrm{graph}}(u,\lambda)$

Define the largest regret threshold below which the causal direction is uniquely determined throughout $\mathcal{M}_2(\lambda)$:
$$\tau_{\mathrm{graph}}(u,\lambda) := \inf\Bigl\{D(\Delta_{M_\to},\Delta_{M_\leftarrow}) : M_\to\in\mathcal{M}_2^\to(\lambda),\; M_\leftarrow\in\mathcal{M}_2^\leftarrow(\lambda)\Bigr\}.$$
By compactness of $\mathcal{M}_2^\to(\lambda)\times\mathcal{M}_2^\leftarrow(\lambda)$ and continuity of $D$, the infimum is attained, and every model in $\mathcal{M}_2(\lambda)$ has its graph uniquely identified at regret $\delta$ iff $\delta < \tau_{\mathrm{graph}}(u,\lambda)$.

### 6.1 Exact positivity dichotomy, independent edge saturation, and four-cell reduction

**Theorem 6.1 (Positivity dichotomy).** *For every $\lambda\in(0,\tfrac{1}{3}]$ and every margin-valid gap table $g$,*
$$\tau_{\mathrm{graph}}(u,\lambda) > 0 \iff d_0 d_1 \neq 0 \;\lor\; e_0 e_1 \neq 0.$$
*Proof.* ($\Rightarrow$) If $d_z = 0$ and $e_w = 0$, choosing $a = b = \lambda$, $b_z = a_w = 1-\lambda$, $b_{1-z} = a_{1-w} = \lambda$ yields valid models $M_\to\in\mathcal{M}_2^\to(\lambda)$ and $M_\leftarrow\in\mathcal{M}_2^\leftarrow(\lambda)$ with $\Delta_{M_\to} = \Delta_{M_\leftarrow}$, so $\tau_{\mathrm{graph}}(u,\lambda) = 0$. ($\Leftarrow$) When $d_0 d_1\neq 0$ or $e_0 e_1\neq 0$, the universal lower bound $L(u,\lambda)$ of Theorem 6.5 below is strictly positive! (Lean: `graph_threshold_pos_iff`.) $\square$

**Proposition 6.2 (Independent edge saturation).** *Given any feasible pair $(\theta,\phi)\in\mathcal{M}_2^\to(\lambda)\times\mathcal{M}_2^\leftarrow(\lambda)$ with $D(\Delta_{G_\to}(\theta),\Delta_{G_\leftarrow}(\phi))\le\delta$, let $\eta := \frac{\lambda}{|b_1-b_0|}\in(0,1]$ and contract $(b_0,b_1)$ toward $b$ via*
$$\theta' := \bigl(a,\; (1-\eta)b + \eta b_0,\; (1-\eta)b + \eta b_1\bigr).$$
*Then $\theta'\in\mathcal{M}_2^\to(\lambda)$, $|b'_1 - b'_0| = \lambda$, and $D(\Delta_{G_\to}(\theta'),\Delta_{G_\leftarrow}(\phi))\le\delta$. Likewise, contracting $(a_0,a_1)$ toward $a$ with weight $\frac{\lambda}{|a_1-a_0|}$ saturates $|a'_1 - a'_0| = \lambda$ without increasing $D$.*

*Proof.* Convexity of $[\lambda,1-\lambda]$ keeps $b'_0,b'_1\in[\lambda,1-\lambda]$ and $b'_1-b'_0=\eta(b_1-b_0)$ gives $|b'_1-b'_0|=\lambda$. For every profile $\sigma=(f_X,f_Y)\in\Sigma$, the pair $\bigl(\Delta_{G_\to}(\theta')(\sigma),\,\Delta_{G_\leftarrow}(\phi)(\sigma)\bigr)$ lies in the convex hull of at most three of the original 16 profile pairs $\bigl(\Delta_{G_\to}(\theta)(\tau),\,\Delta_{G_\leftarrow}(\phi)(\tau)\bigr)$:
- On `do0`/`do1` for $Y$, neither transform changes;
- On `(f_X, id)` with $f_X\in\{\mathrm{do0},\mathrm{do1},\mathrm{id},\mathrm{flip}\}$, $\Delta_{G_\to}(\theta')(f_X,\mathrm{id}) = \eta\,\Delta_{G_\to}(\theta)(f_X,\mathrm{id}) + (1-\eta)\bigl((1-b)\Delta_{G_\to}(\theta)(f_X,\mathrm{do0}) + b\,\Delta_{G_\to}(\theta)(f_X,\mathrm{do1})\bigr)$, and identically for $\Delta_{G_\leftarrow}(\phi)(f_X,\mathrm{id})$ (with `do0`/`do1` weights swapped for `flip`).
Because both dual inequalities in Theorem 3.2 are linear in the pair $(v(\sigma), w(\sigma))$, any $(p_+,p_-)$ valid for $(\theta,\phi)$ remains valid for $(\theta',\phi)$. (Lean: `edge_saturation_to`, `edge_saturation_from`.) $\square$

### 6.2 Exact 12-profile Fourier-Motzkin quadratic lower bounds & universal closed-form sandwich

**Theorem 6.3 (Four-cell profile-permutation involutions).** *The 4 sign cells of $(b_1-b_0, a_1-a_0) \in \{\pm\lambda\}^2$ are linked by the $(\mathbb{Z}/2\mathbb{Z})^2$ profile-permutation involutions:*
- Swapping `id` and `flip` on $X$ sends $(a,b_0,b_1)\mapsto(1-a,b_0,b_1)$ and $(b,a_0,a_1)\mapsto(b,1-a_0,1-a_1)$, reversing $a_1-a_0$ and fixing $b_1-b_0$ (`four_cell_involution_X`).
- Swapping `id` and `flip` on $Y$ sends $(a,b_0,b_1)\mapsto(a,1-b_0,1-b_1)$ and $(b,a_0,a_1)\mapsto(1-b,a_0,a_1)$, reversing $b_1-b_0$ and fixing $a_1-a_0$ (`four_cell_involution_Y`).

*Proof and exact program.* Complementing a Bernoulli parameter interchanges its two soft interventions and leaves both hard interventions fixed. Each operation therefore permutes both profile vectors in the same way, preserving $D$. The operations commute. By Proposition 6.2 one may impose both positive signs with equality, writing
$$b_0=m-\lambda/2,\quad b_1=m+\lambda/2,\quad a_0=n-\lambda/2,\quad a_1=n+\lambda/2.$$
Minimize $t$ over $a,b\in[\lambda,1-\lambda]$, $m,n\in[3\lambda/2,1-3\lambda/2]$, $p_+,p_-,t\in[0,1]$, subject to the 32 inequalities of Theorem 3.2 with $\delta=t$ and the profiles of §1. This is a compact seven-variable program of degree at most four; $t=1$ is feasible because all gaps lie in $[-1,1]$. At $\lambda=1/3$ substitute $m=n=1/2$, leaving five variables. Every feasible point gives a model pair, and every model pair reduces to this cell without increasing the gauge. Thus the minimum equals $\tau_{\mathrm{graph}}$. $\square$

**Theorem 6.4 (Exact 12-profile Fourier-Motzkin quadratic lower bounds $T_{\mathrm{quad}}$).** *Consider any feasible pair $(\theta,\phi)$ with `DualFeas`$(\Delta_{G_\to}(\theta), \Delta_{G_\leftarrow}(\phi), \delta)$ and dual variables $p_+, p_-\in[0,1]$.*
1. *If $e_0 e_1 \neq 0$ and $a_1 - a_0 \ge \lambda$, eliminating $a, a_0, a_1$ across the 4 hard profiles and the 4 $X$-marginals yields two parameter-free quadratic inequalities:*
   $$(1-2p_+) K_1 + p_+^2 \lambda \le S_e\,\delta, \qquad (1-2p_-) K_2 + (1-p_-)^2 \lambda \le S_e\,\delta,$$
   *together with the anchor box constraints $(1-2p_\pm) g_{\max} \le \delta$ and $(2p_\pm - 1)(-g_{\min}) \le \delta$, where*
   $$S_e := \frac{1}{|e_0|} + \frac{1}{|e_1|}, \qquad K_1 := \frac{\min(g_{00},g_{10})}{|e_0|} + \frac{\max(g_{01},g_{11})}{|e_1|}, \qquad K_2 := \frac{\max(g_{00},g_{10})}{|e_0|} + \frac{\min(g_{01},g_{11})}{|e_1|}.$$
   *Here $K_1=K_2$ since each column's range divided by its own absolute difference equals one. The opposite sign cell reduces to this one by Theorem 6.3.* (Lean: `quad_lower_bound_X`.)
2. *If $d_0 d_1 \neq 0$ and $b_1 - b_0 \ge \lambda$, transposing $(X,Y,d,e)\leftrightarrow(Y,X,e,d)$ yields the dual quadratic inequalities*
   $$(1-2p_+) M_1 + (1-p_+)^2 \lambda \le S_d\,\delta, \qquad (1-2p_-) M_2 + p_-^2 \lambda \le S_d\,\delta,$$
   *where $S_d := \frac{1}{|d_0|} + \frac{1}{|d_1|}$, $M_1 := \frac{\max(g_{00},g_{01})}{|d_0|} + \frac{\min(g_{10},g_{11})}{|d_1|}$, $M_2 := \frac{\min(g_{00},g_{01})}{|d_0|} + \frac{\max(g_{10},g_{11})}{|d_1|}$.* (Lean: `quad_lower_bound_Y`.)
3. *For each displayed quadratic with nonzero denominators take the smallest $\delta\ge0$ for which some $p\in[0,1]$ satisfies it and the anchor constraints $-\delta/g_{\max}\le 2p-1\le\delta/(-g_{\min})$. Allow a different $p$ for each quadratic. The maximum of these thresholds and zero defines the lower bound*
   $$T_{\mathrm{quad}}(u,\lambda) \;\le\; \tau_{\mathrm{graph}}(u,\lambda).$$

*Proof.* For column $y$ the two soft-$X$ profiles have gaps $\min_x g_{xy}+|e_y|t$ and $\max_x g_{xy}-|e_y|t$, with $t=a$ forward and $t=a_y$ backward. Divide the forward dual inequalities by $|e_y|$ and add the increasing profile at $y=0$ to the decreasing one at $y=1$. The $a$ terms cancel, leaving $(1-2p_+)K_1+p_+^2(a_1-a_0)$. Reverse the dual and the two profile choices to get $(1-2p_-)K_2+(1-p_-)^2(a_1-a_0)$. Interchanging rows with columns and the two model roles gives the $d$ inequalities. The hard profiles give the anchor constraints. Dropping joint feasibility can decrease the minimum, proving the bound. $\square$

**Theorem 6.5 (Universal closed-form two-sided sandwich and sharpness).** *For every $\lambda\in(0,\tfrac{1}{3}]$ and every margin-valid gap table $g$,*
$$\underbrace{\frac{\min(g_{\max},-g_{\min})}{4\,(g_{\max}-g_{\min})}\,\lambda\,\max\!\left(\frac{|d_0 d_1|}{|d_0|+|d_1|},\;\frac{|e_0 e_1|}{|e_0|+|e_1|}\right)}_{L(u,\lambda)} \;\le\; T_{\mathrm{quad}}(u,\lambda) \;\le\; \tau_{\mathrm{graph}}(u,\lambda) \;\le\; \underbrace{\frac{\lambda}{8}\max\bigl(|d_0|,|d_1|,|e_0|,|e_1|,|h|\bigr)}_{U(u,\lambda)}$$
*(with $\frac{0}{0}:=0$). Moreover, the upper bound $U(u,\lambda)$ is **sharp**: it is attained with equality whenever $h=0$ and $|g_{\max}+g_{\min}| = \frac{\lambda}{2}\max(|d_0|,|e_0|)$ (Theorem 6.6).*

*Proof.* **Lower bound.** If $e_0e_1\ne0$, put $D_e=\max_i|e_i(a_i-a)|$. Then
$$\lambda\le|a_1-a_0|\le|a_1-a|+|a_0-a|\le D_e\left(1/|e_0|+1/|e_1|\right).$$
The corresponding row estimate holds for $D_d=\max_i|d_i(b_i-b)|$. Both are bounded above by the profile sup difference, so Theorem 3.3 gives $L\le\tau_{\mathrm{graph}}$ (`universal_linear_lower_bound`). To see $L\le T_{\mathrm{quad}}$ directly, take the $p^2$ inequality for either nonzero pair and write it as $\delta\ge (1-2p)C+q p^2$ with $q=\lambda/S$ and $C=K_1/S_e$ or $M_2/S_d$, using the corresponding $S$. Since $p^2\ge1/4-(1-2p)/2$, the right side is at least $q/4+(1-2p)(C-q/2)$. Here $C-q/2$ lies in $[g_{\min},g_{\max}]$: in the weighted average defining $C$, decrease the maximum entry by $\lambda/2$ times its column or row range. The anchors give $|1-2p|\le\delta/\min(g_{\max},-g_{\min})$. Hence $\delta\ge q\min(g_{\max},-g_{\min})/[4(g_{\max}-g_{\min})]$, as required. A zero pair product contributes zero.

**Upper bound** (`universal_upper_bound`): Evaluating at the feasible midpoint pair $\theta=(\tfrac{1}{2}, \tfrac{1-\lambda}{2}, \tfrac{1+\lambda}{2})$ and $\phi=(\tfrac{1}{2}, \tfrac{1-\lambda}{2}, \tfrac{1+\lambda}{2})$ with $p_+ = p_- = \tfrac{1}{2}$ yields the exact 16 profile differences $\Delta_{G_\to}(\theta)(\sigma) - \Delta_{G_\leftarrow}(\phi)(\sigma)$: $0$ on the 4 hard profiles and on `(id, id)`, `(flip, flip)`; $\pm\frac{\lambda}{2} d_0, \pm\frac{\lambda}{2} d_1, \pm\frac{\lambda}{2} e_0, \pm\frac{\lambda}{2} e_1$ on the 8 single-variable profiles; and $\mp\frac{\lambda}{2} h$ on `(id, flip)` and `(flip, id)`. Hence $\|\Delta_{G_\to}(\theta)-\Delta_{G_\leftarrow}(\phi)\|_\infty = \frac{\lambda}{2}\max(|d_0|,|d_1|,|e_0|,|e_1|,|h|)$, and Theorem 3.3's $p=\tfrac{1}{2}$ upper bound yields $D(\Delta_{G_\to}(\theta),\Delta_{G_\leftarrow}(\phi)) \le \frac{\lambda}{8}\max(|d_0|,|d_1|,|e_0|,|e_1|,|h|) = U(u,\lambda)$. $\square$

### 6.3 The additive quadratic lower bound and equality witnesses

**Theorem 6.6 (Exact 3-regime closed form on additive utilities $h=0$).** *Suppose $g$ is additive ($h=0$), so $d_0=d_1=:d$, $e_0=e_1=:e$, and write $M := \max(|d|,|e|)$, $R := g_{\max} - g_{\min}$, $\mu_- := \min(g_{\max}, -g_{\min})$, $\mu_+ := \max(g_{\max}, -g_{\min})$, $\Delta := |g_{\max} + g_{\min}| = \mu_+ - \mu_-$, and $\rho := \frac{M\lambda}{4R} \in (0, \tfrac{1}{12}]$. Define the two Catalan-quadratic roots*
$$s_-(\rho) := \frac{1 - 2\rho - \sqrt{1 - 4\rho}}{2\rho}, \qquad s_+(\rho) := \frac{1 + 2\rho - \sqrt{1 + 4\rho}}{2\rho}.$$
*Then the 12-profile quadratic lower bound $T_{\mathrm{quad}}(u,\lambda)$ equals the exact 3-regime closed form*
$$T_{\mathrm{quad}}(u,\lambda) = \begin{cases} \mu_-\,s_-(\rho), & \Delta \ge \dfrac{M\lambda}{2}\bigl(1 + s_-(\rho)\bigr),\\[6pt] \dfrac{\Delta}{2}\left(1 - \dfrac{\Delta}{M\lambda}\right), & \dfrac{M\lambda}{2}\bigl(1 - s_+(\rho)\bigr) < \Delta < \dfrac{M\lambda}{2}\bigl(1 + s_-(\rho)\bigr),\\[6pt] \mu_+\,s_+(\rho), & \Delta \le \dfrac{M\lambda}{2}\bigl(1 - s_+(\rho)\bigr). \end{cases}$$
*At $\Delta=M\lambda/2$, the midpoint pair in Theorem 6.5 attains $\tau_{\mathrm{graph}}=T_{\mathrm{quad}}=U=M\lambda/8$.*

*Proof.* Put $A=M\lambda$. For an additive table, each column is a translate of the other and likewise for rows. Both $K_i/S_e$ and both $M_i/S_d$ equal $(g_{\max}+g_{\min})/2$. The larger absolute difference dominates each quadratic pointwise. Negating the table interchanges the anchors and exchanges the two quadratic types by $p\mapsto1-p$, so assume $g_{\max}=\mu_+$ and $-g_{\min}=\mu_-$. With $x=2p-1$, the two thresholds are the minima on $[-1,1]$ of
$$\max\{H(x), f_\pm(x)\},\qquad H(x)=\max(-\mu_+x,\mu_-x),\qquad f_\pm(x)=\tfrac A8(1\pm x)^2-\tfrac\Delta2 x.$$
For every $x$, $H(|x|)\le H(x)$ and $f_-(|x|)\le f_+(x)$, hence the larger threshold is the one for $f_+$. On $[-1,1]$, $f_+\ge H$ exactly where $\rho(1+x)^2\ge|x|$, namely $[-s_+,s_-]$. Outside, $H$ increases away from this interval. Minimize $f_+$ by projecting its vertex $2\Delta/A-1$ onto the interval. Substitution gives the three stated values. At $\Delta=A/2$ the vertex is zero; the lower and upper bounds coincide. $\square$

**A second exact witness.** For $g=(-.5,-.1,.2,.6)$ and $\lambda=.1$, take $a=.55$, $b=.5$, $m=.52$, $n=.565$ (all decimals here are rational). Write $s=s_-(7/440)$; then $s=(7/440)(1+s)^2$ and $s<1/10$ by the quadratic. The first regime applies, so $T_{\mathrm{quad}}=s/2$. Take $p_+=(1+s)/2$ and $p_-=1011/2000$. Since $p_+^2=110s/7$ and $(1-p_+)^2=103s/7$, substitution of the §1 profiles $v,w$ gives
$$\max_i(103v_i-110w_i)/7=1/2,\qquad \max_i((1-p_-)^2w_i-p_-^2v_i)=.008025991125<.0081<s/2.$$
The last inequality follows from $s>\rho(1+\rho)^2$. Thus both duals are feasible at $s/2$, proving equality with $\tau_{\mathrm{graph}}$. `symbolic_checks` verifies the rational profile comparisons in SymPy.

**Numerical exploration.** For general tables the exact answer is the program in Theorem 6.3. The script searches its four model coordinates by local optimization and box subdivision. It uses a two-profile mixture from a box center and the monotonicity of $\psi_+$ in $x$ and $-y$ in the conflict quadrant to estimate a lower endpoint; feasible samples estimate the upper endpoint. Ordinary floating-point rounding and tolerance-based stopping make these diagnostics numerical. Coincident printed endpoints or zero splits do not establish equality, and a gap between estimates does not establish strict inequality.

---

## 7. Comparison with Prior Work and Verification Summary

### Comparison with upstream GitHub Issue #4 (`Robby955`)

Upstream [Issue #4](https://github.com/Math-for-AI-Safety/MAIS/issues/4) formalized Part (a) and sketched Part (b). The main additions here are:

1. **Gauge and local geometry.** The two-profile proof uses one-variable calculus. The quantitative upper and lower estimates yield the first-order LPs and the classification of the complementary locus. The README lists 23 selected Lean axiom queries; the note derives the asymptotics.
2. **Global direction threshold.** One sign cell suffices. The proof gives $L\le T_{\mathrm{quad}}\le\tau_{\mathrm{graph}}\le U$ and shows sharpness of $U$.
3. **Three-regime additive formula.** Theorem 6.6 solves $T_{\mathrm{quad}}$ and exhibits equality with $\tau_{\mathrm{graph}}$ at the sharp midpoint and in a rational example.
4. **Symbolic identities and numerical search (`verify_o34.py`).** The search column reports floating-point estimates, not certified enclosures. Values are rounded for display.

| Benchmark instance | $\lambda$ | $L(u,\lambda)$ | $T_{\mathrm{quad}}(u,\lambda)$ | Numerical search $[\tau_{\mathrm{lo}}, \tau_{\mathrm{hi}}]$ | $U(u,\lambda)$ | Box splits |
|---|---:|---:|---:|---:|---:|---:|
| Additive $g=(-0.5,-0.1,0.2,0.6)$ | $0.100$ | $0.003977$ | $0.008218$ | $[0.008218,\, 0.008218]$ | $0.008750$ | $0$ |
| Flat-row $g=(-0.4,-0.4,-0.1,0.5)$ | $0.100$ | $0.002500$ | $0.004238$ | $[0.004238,\, 0.004238]$ | $0.011250$ | $0$ |
| Generic non-additive $g=(-0.4,-0.1,0.2,0.7)$ | $0.100$ | $0.003117$ | $0.007550$ | $[0.007550,\, 0.007550]$ | $0.010000$ | $0$ |
| Balanced XOR $g=(-0.5,0.5,0.5,-0.5)$ | $0.100$ | $0.006250$ | $0.011912$ | $[0.011912,\, 0.019853]$ | $0.025000$ | $4000$ |
| Rigid boundary XOR $g=(-0.5,0.5,0.5,-0.5)$ | $1/3$ | $0.020833$ | $0.035898$ | $[0.082682,\, 0.083333]$ | $0.083333$ | $4000$ |
