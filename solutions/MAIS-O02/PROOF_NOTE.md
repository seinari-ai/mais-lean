# MAIS-O2: Sampled Causal Tomography — Exact Floor, Corruption Converse, and a Sharp Two-Root Example

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Target problem.** [MAIS-O2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O2.md) ([MAIS-A2, Problem 4.5](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex#L290)): in the compact semialgebraic causal-influence-diagram setting of Problem 4.3, replace the exact policy-probability oracle by independently sampled actions from an adversary's pre-committed $\delta$-optimal policy family, with known independent response corruption $\zeta \in [0, \tfrac12)$. Determine the minimax query budget $N(\varepsilon,\delta,\zeta)$ for recovering the causal graph and conditional probability tables to expected error at most $\varepsilon$ (or prove impossibility), separate the three contributions—locating switching surfaces, estimating stochastic policies, and irreducible regret ambiguity—and determine the cost of response corruption $\zeta$.

## Executive summary

Let $\mathcal{N}\subseteq\mathcal{M}(\mathsf{s},\lambda)$ be any compact semialgebraic class satisfying the hypotheses of Problem 4.3: behavioral identifiability, uniform small-regret inverse Lipschitz bound $e(M,M')\le L\delta$ for $0\le\delta<\delta_0$, and a richness box of dimension $K(G_0)\ge 1$ and side $\rho>0$. Let $d:=\max_G \dim(\Theta_G(\mathcal{N})) \ge K(G_0)\ge 1$ be the **intrinsic semialgebraic dimension** of $\mathcal{N}$, and write $b:=1-2\zeta\in(0,1]$ for the channel bias.

1. **Irreducible regret floor and failure of the literal $\varphi(\delta;\mathsf{s},\lambda)$ criterion (Theorems 1–2).**
   Under expected loss and randomized estimators, the exact infinite-budget minimax risk $R_\infty(\delta)=\lim_{N\to\infty} R_N(\delta,\zeta)$ is independent of $\zeta\in[0,\tfrac12)$ and is given by the finite semialgebraic optimization over compatible tuples with at most two models per graph (extending the two-model overlap gauge of [#4](https://github.com/Math-for-AI-Safety/MAIS/issues/4) and matching [#69](https://github.com/Math-for-AI-Safety/MAIS/issues/69)). Targets $\varepsilon<R_\infty(\delta)$ are impossible ($N=\infty$), while every $\varepsilon>R_\infty(\delta)$ is achievable with finite budget. For all $0<\delta<\min(\delta_0,1/L)$, no cross-graph pair is $\delta$-compatible, so $R_\infty(\delta)=\tfrac12\varphi_{\mathcal{N}}(\delta)\le\tfrac12\varphi(\delta;\mathsf{s},\lambda)$, refuting the literal printed claim that $\varepsilon<\varphi(\delta;\mathsf{s},\lambda)$ is impossible (even on a 1-variable margin class where zero queries attain $\tfrac12\varphi$). Furthermore, for **arbitrary observation masks** $\mathbf{O}'\subseteq\mathbf{O}$, we prove the exact small-$\delta$ tangent law:
   $$
   \lim_{\delta\downarrow 0}\frac{R_\infty(\delta)}{\delta}
   = c^*(\mathcal{N})
   := \frac{2}{\displaystyle \min_{(M,v)\in S_{\mathcal{N}}}\;\max_{\mathbf{O}'\subseteq\mathbf{O}}\;\max_{\sigma\in\Sigma(\mathbf{C})}\sum_{\substack{w\in\dom(\mathbf{O}')\\ \Delta_M^{\mathbf{O}'}(\sigma,w)=0}}\bigl|J_M^{\mathbf{O}'}(\sigma,w)\cdot v\bigr|}
   \in (0, L/2],
   $$
   together with real-analytic Puiseux regularity $R_\infty((1+h)\delta)-R_\infty(\delta)\asymp_{\mathcal{N}}\delta h$ for all sufficiently small $\delta>0$ and $h\in[0,1]$.

2. **Switching.** For all these classes the budget at $\varepsilon\ge C\delta$ is $\Theta_{\mathcal N}(b^{-2}\log(1/\varepsilon))$ as $\varepsilon\downarrow0$. At $\delta=\zeta=0$ the leading term is $d\log_2(1/\varepsilon)$. At fixed positive corruption Theorem 3 gives a stricter converse than division by Shannon capacity.

3. **Stochastic estimation.** For $\eta=\varepsilon-R_\infty(\delta)$ in $[C_1\delta^2,c_2\delta]$, Theorem 5 gives the upper bound
   $$N\le C_{\mathcal N} b^{-2}\bigl(\log(1/\delta)+(\delta/\eta)^2\bigr).$$
   Both terms are necessary on an explicit box of two independent roots. The second lower bound uses four models: a hidden sign costs the ambiguity radius up to $O(\delta^2)$ on **every** transcript, and estimating a transverse displacement adds a testing cost. For a general class, (18) gives a two-point lower bound and does not imply a positive excess. Section 5 characterizes the minimax budget at arbitrary precision by finite games, including classes for which the near-floor asymptotic rate is open.

---

## 1. Setup, behavioral transform, and exact multi-mask compatibility

Fix a skeleton $\mathsf{s}=(\mathbf{C},\mathbf{O},\mathbf{Z},u)$ with $|\mathbf{C}|=m$, $P:=4^m$ local intervention profiles $\Prof(\mathbf{C})$, mixture simplex $\Sigma(\mathbf{C})=\Delta_P$, and margin class $\mathcal{M}(\mathsf{s},\lambda)$ satisfying (M1)–(M6) of MAIS-A2 Definition 3.1. Write $g(z):=u(1,z)-u(0,z)\in[-1,1]$. For a model $M=(G,\theta)$, mask $\mathbf{O}'\subseteq\mathbf{O}$, mixture $\sigma\in\Sigma(\mathbf{C})$, and observation $w\in\dom(\mathbf{O}')$, the behavioral transform entry is
$$
\Delta_M^{\mathbf{O}'}(\sigma,w):=\sum_{c:\,c_{\mathbf{O}'}=w} P_M(c;\sigma)\,g(c_{\mathbf{Z}}),
\qquad \sum_{w\in\dom(\mathbf{O}')}\bigl|\Delta_M^{\mathbf{O}'}(\sigma,w)\bigr|\le 1.
$$
For a stochastic policy $p:\dom(\mathbf{O}')\to[0,1]$, its task regret is
$$
r_M^{\mathbf{O}'}(p;\sigma)=\sum_{w\in\dom(\mathbf{O}')}\Bigl[\bigl(\Delta_M^{\mathbf{O}'}(\sigma,w)\bigr)_+ - p_w\,\Delta_M^{\mathbf{O}'}(\sigma,w)\Bigr]. \tag{1}
$$
Since $r_M^{\mathbf{O}'}(p;\sigma)=\max_{a\in[0,1]^{\dom(\mathbf{O}')}}(a-p)\cdot\Delta_M^{\mathbf{O}'}(\sigma,\cdot)$, regret is affine in $p$, $1$-Lipschitz in $p$ (sup norm), and $1$-Lipschitz in $\sigma$ ($\ell_1$ norm).

**Query and loss contract.** Nature pre-commits $M\in\mathcal{N}$ and an admissible family $\Pi=(\pi_{\sigma,\mathbf{O}'})$ satisfying $r_M^{\mathbf{O}'}(\pi_{\sigma,\mathbf{O}'};\sigma)\le\delta$ for every $(\sigma,\mathbf{O}')\in\Sigma^{\mathrm{mask}}(\mathbf{C},\mathbf{O})$. At each adaptive step $t=1,\dots,N$, the analyst chooses a query $(\sigma_t,\mathbf{O}'_t,w_t)$ with rational mixture weights and observes an independent draw
$$
A_t\sim\mathrm{Bernoulli}\!\Bigl(\zeta+(1-2\zeta)\pi_{\sigma_t,\mathbf{O}'_t}(w_t)\Bigr), \qquad b:=1-2\zeta\in(0,1].
$$
The loss of output $(\widehat G,\widehat\theta)$ against $M=(G,\theta)$ is $e(M;\widehat G,\widehat\theta):=1$ if $\widehat G\neq G$ and $\max_i|\widehat\theta_i-\theta_i|$ otherwise. Denote by $R_N(\delta,\zeta)$ the minimax expected error at budget $N$ (allowing private randomization and unrestricted computation between queries), and by $N(\varepsilon,\delta,\zeta):=\inf\{N\ge 0:R_N(\delta,\zeta)\le\varepsilon\}$.

**Exact multi-mask compatibility gauge.** For any finite tuple $C=(M_1,\dots,M_t)\in\mathcal{N}^t$, define
$$
J_C(\sigma,\mathbf{O}'):=\min_{p\in[0,1]^{\dom(\mathbf{O}')}}\max_{1\le i\le t} r_{M_i}^{\mathbf{O}'}(p;\sigma),
\qquad
D(C):=\max_{\mathbf{O}'\subseteq\mathbf{O}}\max_{\sigma\in\Sigma(\mathbf{C})} J_C(\sigma,\mathbf{O}'). \tag{2}
$$
By finite-dimensional bilinear minimax (replacing $\max_i$ by $\max_{\alpha\in\Delta_t}$ and minimizing independently in each $p_w\in[0,1]$),
$$
J_C(\sigma,\mathbf{O}')=\max_{\alpha\in\Delta_t}\left[\sum_{i=1}^t \alpha_i\sum_{w}(\Delta_{M_i}^{\mathbf{O}'}(\sigma,w))_+ - \sum_w\Bigl(\sum_{i=1}^t\alpha_i\Delta_{M_i}^{\mathbf{O}'}(\sigma,w)\Bigr)_+\right]. \tag{3}
$$
For a pair $C=(M_1,M_2)$, each observation $w$ contributes $0$ if $\Delta_{M_1}^{\mathbf{O}'}(\sigma,w)$ and $\Delta_{M_2}^{\mathbf{O}'}(\sigma,w)$ share a sign, and $\min(\alpha x_w,(1-\alpha)y_w)$ if they have opposite signs of magnitudes $x_w,y_w>0$. A tuple $C$ admits a common $\delta$-admissible policy family across all tasks if and only if $D(C)\le\delta$; continuity of $J_C$ implies that rational mixtures yield the same supremum $D(C)$.

---

## 2. Contribution 3: Exact regret floor and multi-mask tangent law

### Theorem 1 (Exact minimax floor and failure of the literal $\varphi$ threshold)

For any nonempty compact set $C\subseteq\mathcal{N}$ spanning distinct graphs $G_1,\dots,G_s$ with sup-norm table diameters $d_i$ and half-diameters $a_i=d_i/2\le\tfrac12$, the exact minimax expected loss with no informative observations is
$$
r(C)=1-\frac{1}{\sum_{i=1}^s (1-a_i)^{-1}}, \tag{4}
$$
attained by outputting graph $G_i$ with probability $p_i^*=(1-a_i)^{-1}/\sum_j(1-a_j)^{-1}$ and its coordinatewise table midrange (formalized in `CausalTomography.graph_minimax_attain` and `graph_minimax_converse`). Define
$$
R_\infty(\delta):=\max\bigl\{r(C) : C\subseteq\mathcal{N}\text{ has }\le 2\text{ models per graph},\; D(C)\le\delta\bigr\}. \tag{5}
$$
Then for every $\delta\ge 0$ and every $\zeta\in[0,\tfrac12)$,
$$
\lim_{N\to\infty} R_N(\delta,\zeta)=R_\infty(\delta).
$$
Consequently, $N(\varepsilon,\delta,\zeta)=\infty$ whenever $\varepsilon<R_\infty(\delta)$, and $N(\varepsilon,\delta,\zeta)<\infty$ whenever $\varepsilon>R_\infty(\delta)$.

*Proof sketch.* Any compatible tuple $C$ with $D(C)\le\delta$ admits a common $\delta$-admissible family giving identical transcript laws under all models in $C$, so $R_N(\delta,\zeta)\ge r(C)$ for all $N$, whence $R_N(\delta,\zeta)\ge R_\infty(\delta)$. Conversely, for any $h>0$, querying every mask/observation on an $L^1$-mesh of width $h/3$ on $\Delta_P$ with $O(b^{-2}h^{-2}\log(A_J/\eta))$ samples per query estimates all grid policy means within $h/3$ with probability $1-\eta$; the surviving set $\widehat C$ of models with sample-mean grid regret $\le\delta+h/3$ shares a $(\delta+h)$-admissible family, so outputting its randomized center (4) achieves $R_{A_J T}(\delta,\zeta)\le R_\infty(\delta+h)+\eta$. Right-continuity of $R_\infty$ (from compactness of $\mathcal{N}$ and continuity of $D$) completes the limit. $\square$

**Refutation of the literal $\varphi(\delta;\mathsf{s},\lambda)$ threshold.** Whenever $0<\delta<\min(\delta_0,1/L)$, hypothesis (b) implies $D(M,M')\le\delta\Rightarrow e(M,M')\le L\delta<1$, so every $\delta$-compatible tuple lies on a single graph ($s=1$) and
$$
R_\infty(\delta)=\tfrac12\varphi_{\mathcal{N}}(\delta)\le\tfrac12\varphi(\delta;\mathsf{s},\lambda).
$$
Thus every $\varepsilon\in(\tfrac12\varphi_{\mathcal{N}}(\delta),\varphi(\delta;\mathsf{s},\lambda))$ is achievable. Explicitly, on the 1-variable margin class $m=1$, $\mathbf{O}=\emptyset$, $u(d,x)=\mathbf{1}\{d=x\}$, $\lambda=\tfrac38$, $\mathcal{N}=[\tfrac38,\tfrac58]$: mixing the identity profile with weight $4/5$ and hard anchors with weight $1/5$ yields $D(\theta_1,\theta_2)\ge\tfrac25|\theta_1-\theta_2|$ (so Problem 4.3 holds with $L=\tfrac52$ and richness $\rho=\tfrac14$), while at $\delta=\tfrac18$ every mixture has advantage gap $\le\tfrac12$, hence $D\le\tfrac18$ on the entire interval (`scalar_counterexample_inverse`, `scalar_counterexample_compat`, `scalar_counterexample_midpoint`). Here $\varphi(\tfrac18)=\tfrac14$, whereas the zero-query midpoint $\hat\theta=\tfrac12$ achieves risk $\tfrac18<\tfrac{3}{16}<\varphi$.

### Lemma 1 (Slice-isolated hard-profile shifting and exact vertex approximation)

Fix a model $M_0\in\mathcal{N}$, mask $\mathbf{O}'\subseteq\mathbf{O}$, and nonempty subset $S\subseteq\dom(\mathbf{O}')$. By (M3), for every $w\in S$ there exist hard profiles $\sigma^{+,w},\sigma^{-,w}\in\Prof(\mathbf{C})$ pinning all chance variables so that $c^{\pm,w}_{\mathbf{O}'}=w$, $\Delta_M^{\mathbf{O}'}(\sigma^{+,w},w)=g_+^w\ge\lambda$, $\Delta_M^{\mathbf{O}'}(\sigma^{-,w},w)=-g_-^w\le-\lambda$ identically for all $M$, and $\Delta_M^{\mathbf{O}'}(\sigma^{\pm,w},w')=0$ for all $w'\neq w$. Define the compact polytope
$$
Q_S(\mathbf{O}',M_0):=\bigl\{\sigma\in\Sigma(\mathbf{C}):\Delta_{M_0}^{\mathbf{O}'}(\sigma,w)=0\text{ for all }w\in S\bigr\},
$$
with finite vertex set $\mathcal{V}_S(\mathbf{O}',M_0)$ (each vertex supported on at most $|S|+1$ profiles). For $M\in B(M_0,C_0\delta)$ (same graph $G$), set $t_{q,\mathbf{O}',w}(M):=\Delta_M^{\mathbf{O}'}(q,w)/\delta$. Then there is a constant $C_3$ depending only on $(\mathcal{N},C_0,\lambda)$ such that for all $M,N\in\mathcal{N}\cap B(M_0,C_0\delta)$ and all sufficiently small $\delta>0$,
$$
\left|\frac{4 D(M,N)}{\delta}-\max_{\mathbf{O}'\subseteq\mathbf{O}}\max_{S\subseteq\dom(\mathbf{O}')}\max_{q\in\mathcal{V}_S(\mathbf{O}',M_0)}\sum_{w\in S}\bigl|t_{q,\mathbf{O}',w}(M)-t_{q,\mathbf{O}',w}(N)\bigr|\right|\le C_3\delta. \tag{6}
$$

*Proof.* **Upper bound.** Fix $\mathbf{O}'$ and $\sigma\in\Sigma(\mathbf{C})$, and let $S$ be the set of observations $w$ where $\Delta_M^{\mathbf{O}'}(\sigma,w)$ and $\Delta_N^{\mathbf{O}'}(\sigma,w)$ have strictly opposite signs. For $w\in S$, $|\Delta_{M_0}^{\mathbf{O}'}(\sigma,w)|\le 3 C_{\mathrm{Lip}} C_0\delta$. Mixing $\sigma$ with weights $\tau_w:=|\Delta_{M_0}^{\mathbf{O}'}(\sigma,w)|/g_{\mathrm{sgn}}^w\le(3C_{\mathrm{Lip}}C_0/\lambda)\delta$ on the slice-isolated hard profiles $\sigma^{\pm,w}$ produces $\tilde\sigma=(1+\tau_{\mathrm{tot}})^{-1}(\sigma+\sum_{w\in S}\tau_w\sigma^{\pm,w})\in Q_S(\mathbf{O}',M_0)$. Because hard profiles are model-independent (`CausalTomography.slice_isolated_shift`), $\Delta_N^{\mathbf{O}'}(\tilde\sigma,w)-\Delta_M^{\mathbf{O}'}(\tilde\sigma,w)=(1+\tau_{\mathrm{tot}})^{-1}(\Delta_N^{\mathbf{O}'}(\sigma,w)-\Delta_M^{\mathbf{O}'}(\sigma,w))$ identically on $S$. By (3) and `dual_slice_le_overlap` + `overlap_defect_identity`, $4 J_{\{M,N\}}(\sigma,\mathbf{O}')\le\sum_{w\in S}|\Delta_N^{\mathbf{O}'}(\sigma,w)-\Delta_M^{\mathbf{O}'}(\sigma,w)|$. Maximizing the convex function $\tilde\sigma\mapsto\sum_{w\in S}|\Delta_N^{\mathbf{O}'}(\tilde\sigma,w)-\Delta_M^{\mathbf{O}'}(\tilde\sigma,w)|$ over the polytope $Q_S(\mathbf{O}',M_0)$ attains its maximum at a vertex $q\in\mathcal{V}_S(\mathbf{O}',M_0)$, yielding $4D(M,N)/\delta\le(1+\tau_{\mathrm{tot}})\max_{\mathbf{O}',S,q}\sum_{w\in S}|t_{q,\mathbf{O}',w}(M)-t_{q,\mathbf{O}',w}(N)|$.

**Lower bound.** Conversely, for any $\mathbf{O}'$, $S$, and $q\in\mathcal{V}_S(\mathbf{O}',M_0)$, shift $q$ by weights $\tau_w=|\Delta_M^{\mathbf{O}'}(q,w)+\Delta_N^{\mathbf{O}'}(q,w)|/(2 g_w)=O(\delta)$ on $\sigma^{\pm,w}$ so that $\Delta_M^{\mathbf{O}'}(\hat q,w)=-\Delta_N^{\mathbf{O}'}(\hat q,w)=(2(1+\tau_{\mathrm{tot}}))^{-1}(\Delta_M^{\mathbf{O}'}(q,w)-\Delta_N^{\mathbf{O}'}(q,w))$ simultaneously for all $w\in S$. Setting $\alpha=\tfrac12$ in (3) yields $4D(M,N)/\delta\ge (1+\tau_{\mathrm{tot}})^{-1}\sum_{w\in S}|t_{q,\mathbf{O}',w}(M)-t_{q,\mathbf{O}',w}(N)|$. Since $\tau_{\mathrm{tot}}=O(\delta)$ and $|t_{q,\mathbf{O}',w}|\le C_{\mathrm{Lip}}C_0$, (6) follows. $\square$

### Theorem 2 (Exact multi-mask small-$\delta$ tangent law and semialgebraic regularity)

Let $S_{\mathcal{N}}$ be the compact unit secant bundle of all limits $(M,v)=\lim_{k\to\infty}(M_k,(N_k-M_k)/e(M_k,N_k))$ along distinct same-graph pairs $(M_k,N_k)\in\mathcal{N}^2$ with $e(M_k,N_k)\to 0$. Because $\mathcal{N}$ contains a richness box of dimension $K(G_0)\ge 1$, $S_{\mathcal{N}}$ is nonempty. Then:
1. **Exact limit:**
   $$
   \lim_{\delta\downarrow 0}\frac{R_\infty(\delta)}{\delta}
   = c^*(\mathcal{N})
   := \frac{2}{\displaystyle \min_{(M,v)\in S_{\mathcal{N}}}\;\max_{\mathbf{O}'\subseteq\mathbf{O}}\;\max_{\sigma\in\Sigma(\mathbf{C})}\sum_{\substack{w\in\dom(\mathbf{O}')\\ \Delta_M^{\mathbf{O}'}(\sigma,w)=0}}\bigl|J_M^{\mathbf{O}'}(\sigma,w)\cdot v\bigr|}
   \in (0, L/2]. \tag{7}
   $$
2. **Semialgebraic Puiseux regularity:** Since $\mathcal{N}$ is compact semialgebraic and $D(M,N)$ is semialgebraic (via Tarski–Seidenberg quantifier elimination on (2)), $R_\infty(\delta)$ is a semialgebraic function of $\delta$ and is therefore real-analytic on $(0,\delta_2)$ for some $\delta_2>0$, with convergent Puiseux expansion $R_\infty(\delta)=c^*(\mathcal{N})\delta+c_1\delta^{1+\beta}+\dots$ ($\beta\in\mathbb{Q}_{>0}$). Consequently, for all sufficiently small $\delta>0$ and all $h\in[0,1]$,
   $$
   \frac{c^*(\mathcal{N})}{2}\,\delta h
   \;\le\; R_\infty((1+h)\delta)-R_\infty(\delta)
   \;\le\; 2 c^*(\mathcal{N})\,\delta h. \tag{8}
   $$

*Proof.* Along any sequence $(M_k,N_k)$ with $e(M_k,N_k)=\ell_k\downarrow 0$ and $(M_k,(N_k-M_k)/\ell_k)\to(M,v)\in S_{\mathcal{N}}$, applying the slice-isolated shift argument of Lemma 1 (first shifting $\sigma$ by $O(\|M_k-M\|)=o(1)$ onto $Q_S(\mathbf{O}',M_k)$, then by $O(\ell_k)$ to center the pair midpoint on $S$) yields $\lim_{k\to\infty} D(M_k,N_k)/\ell_k = \tfrac14\max_{\mathbf{O}',\sigma}\sum_{w:\Delta_M^{\mathbf{O}'}(\sigma,w)=0}|J_M^{\mathbf{O}'}(\sigma,w)\cdot v|$. Taking extrema over $S_{\mathcal{N}}$ gives $\limsup_{\delta\downarrow 0} R_\infty(\delta)/\delta=c^*(\mathcal{N})$ for any compact $\mathcal{N}$; semialgebraicity converts the limsup into the limit (7) and gives (8) by termwise differentiation of the Puiseux expansion on $(0,\delta_2)$. $\square$

---

## 3. Contribution 1 & response corruption: intrinsic dimension and converse exponent $E_0(1/d,\zeta)$

### Theorem 3 (Noiseless intrinsic-dimension rate and universal corruption lower bound)

Let $\mathcal{N}\subseteq\mathcal{M}(\mathsf{s},\lambda)$ be any compact semialgebraic class satisfying Problem 4.3, with intrinsic semialgebraic dimension $d:=\max_G\dim(\Theta_G(\mathcal{N}))\ge K(G_0)\ge 1$.

1. **Noiseless sampled actions ($\delta=0,\zeta=0$):**
   $$
   N(\varepsilon,0,0)=d\log_2(1/\varepsilon)+O_{\mathcal{N}}(1). \tag{9}
   $$
2. **Corrupted sampled actions ($\zeta\in(0,\tfrac12)$, all $\delta\ge 0$):** Write $\alpha:=\frac{d}{d+1}$ and define
   $$
   E_0(1/d,\zeta):=\frac{\log 2}{d}-\left(1+\frac{1}{d}\right)\log\!\left(\zeta^\alpha+(1-\zeta)^\alpha\right). \tag{10}
   $$
   Then for all $q\in(0,1)$ and $q^*:=\zeta^\alpha/(\zeta^\alpha+(1-\zeta)^\alpha)$, the exact tilted identity
   $$
   D_{\mathrm{KL}}(q\|\zeta)+\frac{\log 2 - h(q)}{d}-E_0(1/d,\zeta)=\left(1+\frac{1}{d}\right)D_{\mathrm{KL}}(q\|q^*) \tag{11}
   $$
   holds (`CausalTomography.expE0_variational_identity`), whence $E_0(1/d,\zeta)=\min_{0<q<1}\{D_{\mathrm{KL}}(q\|\zeta)+(\log 2-h(q))/d\}$. Against **every** adaptive randomized query strategy (even allowing arbitrary measurable binary questions),
   $$
   R_n(\delta,\zeta)\;\ge\; R_n(0,\zeta)\;\ge\; c_{\mathcal{N},\zeta}\,n^{-1/d}\exp\!\bigl(-n\,E_0(1/d,\zeta)\bigr), \tag{12}
   $$
   and hence
   $$
   N(\varepsilon,\delta,\zeta)\;\ge\; \frac{\log(1/\varepsilon)}{E_0(1/d,\zeta)}-\frac{\log\log(1/\varepsilon)}{d\,E_0(1/d,\zeta)}-O_{\mathcal{N},\zeta}(1). \tag{13}
   $$
3. **Universal refutation of the Shannon capacity factor:** For every $d\ge 1$ and every $\zeta\in(0,\tfrac12)$, plugging $q=\zeta\neq q^*$ into (11) yields (`CausalTomography.expE0_strict_lt_shannon`)
   $$
   d\,E_0(1/d,\zeta) < \log 2 - h(\zeta) = (1-H_2(\zeta))\log 2. \tag{14}
   $$
   Thus the liminf of the budget multiplier over the noiseless leading term is at least $\log 2/(d E_0(1/d,\zeta))$, strictly above the capacity prediction. As $\zeta\uparrow\tfrac12$ (writing $\zeta=(1-b)/2$), $E_0(1/d,\zeta)=b^2/(2(d+1))+O(b^4)$ and $C(\zeta)=\log2-h(\zeta)=b^2/2+O(b^4)$. The ratio of this lower bound to the capacity prediction tends to $1+1/d$.

*Proof.* **Part 1.** At $\delta=0,\zeta=0$, every non-tie query returns a deterministic bit and at exact ties either outcome is valid. Map $M\in\mathcal{N}$ to its vector $S(M)\in[-1,1]^D$ ($D=4^m 3^{|\mathbf{O}|}$) of normalized two-profile switch coordinates $s(x)=x/(x+b)$ ($x\ge 0$) or $x/(a-x)$ ($x<0$) relative to the (M3) hard anchors $-b,a$. For $z\ge0$ mix the profile with weight $1-z$ and the negative anchor with weight $z$; for $z<0$ use weight $1+z$ and the positive anchor with weight $-z$. In either case the sign is that of $s_j(M)-z$ and the absolute gap is at least $(\lambda/2)|s_j(M)-z|$: on a common branch factor the denominator; across zero the gap is $(1-|z|)|x|+|z|g$ with $|x|\ge\lambda |s|$ and $g\ge\lambda$, and $2(v+w-vw)\ge v+w$ on $[0,1]^2$. Conversely the inverse coordinate maps are uniformly Lipschitz on their compact ranges; the full profile vector controls $D$ by using a policy optimal for one model on both. Apply hypothesis (b) when $D$ is small and $e\le1$ otherwise. Each rational coordinate threshold $s_j(M)\lessgtr z$ is implemented by a single legal rational two-profile mixture, and $e(M,M')\le L_S\|S(M)-S(M')\|_\infty$. By semialgebraic cell decomposition, $S(\mathcal{N})$ meets $A_J=O_{\mathcal{N}}(J^d)$ closed cubes of mesh $h=1/J$. At each coordinate weight each available bin by its number of feasible completions. An ordered binary code of length $\le\log_2(W/w)+2$ for a bin of weight $w$ out of total $W$ is obtained by taking the first dyadic prefix whose interval around the weighted-quantile midpoint lies inside its bin of probability $w/W$ (length $\lceil\log_2(W/w)\rceil+1$ suffices). Child partitions are ordered, so each branch uses a rational bin threshold. Whichever branch a tie selects has a closed bin containing the target and all its subsequent coordinates still admit a feasible completion. Summing the lengths telescopes in $W/w$. This coding localizes the feasible closed cube in $\lfloor\log_2 A_J\rfloor+2D=d\log_2(1/\varepsilon)+O_{\mathcal{N}}(1)$ queries, tolerating arbitrary tie-breaking by retaining closed bins. The matching lower bound packs $\Omega(\varepsilon^{-d})$ models inside a $d$-dimensional smooth cell of $\mathcal{N}$ and applies Markov plus transcript counting.

**Part 2.** By definition of semialgebraic dimension $d$, some graph $G$ admits a $d$-dimensional subcube $Q\subset\mathbb{R}^d$ of side $\rho_0>0$ with a continuous semialgebraic section $Q\hookrightarrow\mathcal{N}$ whose $d$ coordinates are a subset of $\theta$. Rescale $Q$ to $[0,1]^d$ and place the uniform prior on $Q$ with deterministic optimal tie-breaking. Under the fair-bit reference law $\mathbb{P}_{\mathrm{fair}}$ (i.i.d. $\mathrm{Bern}(\tfrac12)$ responses), let $f_t(x)$ be the likelihood ratio of the transcript at $x\in[0,1]^d$. Each query multiplies $f_t(x)$ by $u:=2(1-\zeta)$ on one side and $v:=2\zeta$ on the other. Set $A(f):=(\int_{[0,1]^d} f^\alpha\,dx)^{1/\alpha}$. Averaging over the two fair bits multiplies $\int f^\alpha$ by $\tfrac12(u^\alpha+v^\alpha)=2^{\alpha-1}(\zeta^\alpha+(1-\zeta)^\alpha)=e^{-\alpha E_0(1/d,\zeta)}$ identically for any measurable query. By convexity of $t\mapsto t^{1/\alpha}$, $\mathbb{E}_{\mathrm{fair}}[A(f_n)]\ge e^{-n E_0(1/d,\zeta)}$. For any terminal estimate $\hat x$ clipped to $[0,1]^d$ and $w(x):=\|x-\hat x\|_\infty+\beta$ ($\beta\in(0,1)$), Hölder's inequality with exponents $(1/\alpha, 1/(1-\alpha))=(1+1/d, d+1)$ gives
$$
A(f_n)\le\Bigl(\int f_n w\Bigr)\Bigl(\int w^{-d}\Bigr)^{1/d}\le C_d\bigl(1+\log(1/\beta)\bigr)^{1/d}\int f_n w.
$$
Averaging over $\mathbb{P}_{\mathrm{fair}}$ (so $\mathbb{E}_{\mathrm{fair}}\int f_n w=\text{Bayes risk}+\beta$) and setting $\beta=e^{-n(1+E_0)}$ proves (12); private randomization averages the same inequality. $\square$

### Theorem 4 (Localization on every class)

For $u=\max(\varepsilon,\delta)>0$ small and $0<p<1/2$, one can find a model $M_0$ with $e(M,M_0)\le C_0 u$ except with probability $p$ using
$$N_{\rm loc}=O_{\mathcal N}\!\left(b^{-2}(\log(1/u)+\log(1/p))\right).\tag{17}$$
Consequently $N(\varepsilon,\delta,\zeta)=\Theta_{\mathcal N}(b^{-2}\log(1/\varepsilon))$ for $\varepsilon\ge C_{\rm rob}\delta$ and small $\varepsilon$.

*Proof.* For each switch coordinate use three rational grids of mesh $h\asymp u$, offset by $0,h/3,2h/3$, with $h\ge 60u/\lambda$. At least two grids have every interior threshold at distance $\ge h/6$ from the truth. On either such grid the absolute slice gap exceeds $4\delta$ by the coordinate estimate above, so a corrupted answer is correct with probability $\ge1/2+b/4$. A majority of $O(b^{-2})$ fresh responses therefore gives each comparison conditional error at most $1/30$.

Use a balanced binary tree of the grid bins with a downward chain appended to each leaf. At a node check both internal endpoints of its interval, stepping to the parent on rejection; otherwise use the midpoint comparison to descend, following the chain deterministically at a leaf or chain node. The root has no endpoints to reject. With conditional probability $\ge9/10$ all comparisons at a step are correct. The depth of the last common ancestor with the true infinite path minus the distance back to that ancestor increases by one on such a step and drops by at most one otherwise. Hoeffding's exponential supermartingale bound therefore puts the walk on the correct leaf or chain after $O(\log(1/h)+\log(D/p))$ steps with error at most $p/(3D)$: a score above the maximum leaf depth suffices. Use an arbitrary bin on unfinished walks. Median the three reported midpoints per coordinate; after a union bound the vector is within $h$ in sup norm. Choose the nearest feasible vector and invert it as in Theorem 3. This proves (17). Apply it at precision $\varepsilon/(2C_0)$ and failure probability $\varepsilon/2$ for the robust upper bound. Conversely a $4\varepsilon$-packing, Markov decoding and Fano give $n(\log 2-h(\zeta))\gtrsim_{\mathcal N}\log(1/\varepsilon)$: conditional on each history the channel conveys at most this capacity per query, even for randomized inputs. Since $\log 2-h(\zeta)\asymp b^2$ uniformly, the stated lower bound follows. $\square$

---

## 4. Stochastic estimation near the regret floor

### Theorem 5 (General bounds and a matching two-root class)

For all sufficiently small $\delta>0$:

1. For $0<h\le1$, $n\ge1$, and $0<\zeta<1/2$,
   $$R_n(\delta,\zeta)\ge\max\{R_\infty(\delta),\;(1-bh\sqrt{n/(2\zeta(1-\zeta))})_+\, R_\infty((1+h)\delta)\}.\tag{18}$$
   At $\zeta=0$ the factor $1-bh\sqrt{n/(2\zeta(1-\zeta))}$ can be replaced by $1-nh/(1+h)$.
2. After localization to radius $C_0\delta$ with failure probability $p$, $k\ge1$ additional calls achieve
   $$R_{N_{\rm loc}+k}(\delta,\zeta)\le R_\infty(\delta)+C\delta((b\sqrt k)^{-1}+\delta)+p.\tag{20}$$
3. For $C_1\delta^2\le\eta\le c_2\delta$ with suitable class constants, all classes satisfy
   $$c b^{-2}\log(1/\delta)\le N(R_\infty(\delta)+\eta,\delta,\zeta)\le C b^{-2}(\log(1/\delta)+(\delta/\eta)^2).\tag{21}$$
   The right side is sharp up to constants on the two-root box below.

*Proof of (18).* Choose two models at distance $2R_\infty((1+h)\delta)$ admitting a common $(1+h)\delta$-policy $p^*$ by Theorem 1. For model $i$ mix this family with an optimal family $a_i$ to get $(p^*+h a_i)/(1+h)$. This is $\delta$-admissible by affinity. The resulting means differ by at most $bh/(1+h)$. At positive corruption, `corrupted_kl_coupling` bounds the one-query relative entropy by $b^2h^2/(\zeta(1-\zeta))$. Conditional on private coins, the chain rule and Pinsker give the stated variation bound. At zero corruption couple each answer while histories agree and take a union bound. The triangle inequality on common transcript mass gives the second term in (18); the first follows directly from Theorem 1. These are two lower bounds on the same risk, not additive payments. In particular for a linear floor, multiplying the enlarged radius by $1/2$ gives less than the original radius for $h<1$. We use a different experiment for an additive bound.

**Part 2 (Multi-observation online projection + Helly decoding).** Given a localization center $M_0\in\mathcal{N}$ with truth $M^*\in B(M_0,C_0\delta)$, enumerate the finitely many triples $(\mathbf{O}',S,q)$ with $\mathbf{O}'\subseteq\mathbf{O}$, $\emptyset\neq S\subseteq\dom(\mathbf{O}')$, and $q\in\mathcal{V}_S(\mathbf{O}',M_0)$ from Lemma 1; write $M_{\mathrm{tot}}$ for their total weighted count $\sum |S|$ (a constant depending only on $(m,|\mathbf{O}|)$). If $k<M_{\mathrm{tot}}$, output $M_0$ and increase the constant in (20). Otherwise divide $k$ local calls into $L=\lfloor k/M_{\mathrm{tot}}\rfloor$ iterations per triple. Fix one triple $(\mathbf{O}',S,q)$ and write $t(M):=(t_{q,\mathbf{O}',w}(M))_{w\in S}\in[-B_1,B_1]^S$ ($B_1:=C_{\mathrm{Lip}}C_0$).

Initialize $s_0=0\in[-B_1,B_1]^S$ and set step size $\eta:=B_1/\sqrt{L}$. At iteration $l=0,\dots,L-1$:
1. Construct the single rational mixture $\tilde q(s_l)$ shifting $q$ by weights $\tau_w=\delta|s_{l,w}|/g_w$ on the slice-isolated hard profiles $\sigma^{\pm,w}$ ($w\in S$), rounded to rationals within $\delta^2$ in $\ell_1$, so that $|\Delta_M^{\mathbf{O}'}(\tilde q(s_l),w)/\delta - (t_w(M)-s_{l,w})|\le C_4\delta$ simultaneously for all $w\in S$.
2. Issue $|S|$ queries $(\tilde q(s_l),\mathbf{O}',w)$ ($w\in S$) at this **single** shifted task, obtaining signs $Y_{l,w}:=2A_{l,w}-1\in\{-1,+1\}$ with conditional mean $Y^{\mathrm{mean}}_{l,w}:=\mathbb{E}[Y_{l,w}\mid\text{past}]=b(2p_{l,w}-1)$, where $p_l=\pi_{\tilde q(s_l),\mathbf{O}'}$ satisfies $r_{M^*}^{\mathbf{O}'}(p_l;\tilde q(s_l))\le\delta$.
3. Update coordinatewise by box projection: $s_{l+1,w}:=\mathrm{boxProj}_{B_1}(s_{l,w}+\eta Y_{l,w})$.

By `CausalTomography.slice_regret_identity` and `multi_obs_drift`, the summed slice regret $r_{M^*}^{\mathbf{O}'}(p_l;\tilde q(s_l))\le\delta$ implies the exact multi-observation drift inequality
$$
\sum_{w\in S}(s_{l,w}-t_w(M^*))\,Y^{\mathrm{mean}}_{l,w}\;\le\;-b\Bigl(\|s_l-t(M^*)\|_1 - R\Bigr),
\qquad R:=2+2|S|C_4\delta.
$$
By `CausalTomography.online_projection_telescoping`, the ergodic average $\bar s:=\frac{1}{L}\sum_{l=0}^{L-1} s_l$ satisfies the **pathwise** inequality
$$
\bigl(\|\bar s-t(M^*)\|_1 - R\bigr)_+\;\le\;\frac{|S|B_1}{b\sqrt{L}}+\frac{1}{b L}\left(\sum_{l=0}^{L-1} M_l\right)_+, \tag{22}
$$
where $M_l:=\sum_{w\in S}(s_{l,w}-t_w(M^*))(Y_{l,w}-Y^{\mathrm{mean}}_{l,w})$ is a bounded martingale difference sequence ($|M_l|\le 4|S|B_1$). By orthogonality of martingale differences, $\mathbb{E}[(\sum M_l)_+]\le\sqrt{\sum\mathbb{E}[M_l^2]}\le 4|S|B_1\sqrt{L}$, yielding $\mathbb{E}[(\|\bar s-t(M^*)\|_1-R)_+]\le C_7/(b\sqrt{L})$ (and by Azuma–Hoeffding, $\mathbb{P}(\|\bar s-t(M^*)\|_1>R+C_6/(b\sqrt{L})+u)\le\exp(-c b^2 L u^2)$).

Define the candidate excess $u(M):=\max_{\mathbf{O}',S,q}(\|\bar s_{q,\mathbf{O}',S}-t_{q,\mathbf{O}',S}(M)\|_1-R)_+$. For any two local candidates $M,N\in\mathcal{N}\cap B(M_0,C_0\delta)$, the triangle inequality and Lemma 1 give
$$
D(M,N)\;\le\;\delta\Bigl(1+C_9\delta+\frac{u(M)+u(N)}{4}\Bigr).
$$
By the bounded derivative in (8) (integrated up to a fixed multiple of $\delta$, since all $u$ are uniformly bounded), $e(M,N)\le 2R_\infty(\delta)+A'\delta(\delta+u(M)+u(N))$. For each table coordinate $i\in\{1,\dots,K(G)\}$, form the closed intervals $[\theta_i(M)-r(M),\theta_i(M)+r(M)]$ with radius $r(M):=R_\infty(\delta)+A'\delta(\delta+u(M))$. These intervals intersect pairwise; by `CausalTomography.helly_interval_decoding`, their common intersection contains a point $\hat\theta_i\in[0,1]$ satisfying $|\hat\theta_i-\theta_i(M^*)|\le R_\infty(\delta)+A'\delta(\delta+u(M^*))$ deterministically on the localization event. Taking expectations over $u(M^*)$ proves (20). Use $p=\eta/3$, $k=\lceil 9 C^2 \delta^2/(b^2\eta^2)\rceil$, and $C_1\ge3 C$ in (20). Equation (17) costs $O(b^{-2}\log(1/\delta))$ on this range. The packing argument of Theorem 4 gives the converse for the logarithmic term because the target is $O(\delta)$.

### A four-model experiment that retains the floor

Take two independent binary roots with probabilities $(\theta_1,\theta_2)\in[3/8,5/8]^2$, no observations and utility one for correctly predicting whether the two bits agree, zero otherwise. Conditions M1–M6 hold with $\lambda=3/8$ (M4 is vacuous). Write $A=1/4$, $a_i=2\theta_i-1$. Every task has gap
$$F=c_0+c_1 a_1+c_2 a_2+c_3 a_1a_2,\qquad \sum_{j=0}^3|c_j|\le1,$$
since the pure intervention profiles give the signed monomials. In particular $a_i$ is observable alone. For any pair of models take the coordinate of greatest difference, mix that profile with a constant anchor to center its two gaps at zero, and retain weight $1/(1+|\bar a_i|)$ on the profile, where the bar is the pair mean. By (3),
$$D\ge\|\theta-\theta'\|_\infty/(2(1+A)),\qquad R_\infty(\delta)\le(1+A)\delta.$$
This also verifies the required inverse bound and identifiability.

Put $q=5/8-3\delta$, $r=(1+A)\delta-40\delta^2$, and use independent fair signs $s,\tau\in\{-1,1\}$ for the four models
$$\theta=(q+sr+\tau t,\ q+sr-\tau t),\qquad 0<t\le\delta.$$
They are in the box for small $\delta$. For a fixed $\tau$ let $x$ be the average of the two gaps over $s$, and $y$ half their difference. With $u=2q-1+2\tau t$ and $v=2q-1-2\tau t$,
$$x=c_0+c_1u+c_2v+c_3(uv+4r^2),\quad y=2r(c_1+c_2+(u+v)c_3).$$
Globally $|y|\le 2r<\pi\delta$. If $|x|\le\pi\delta$, then $|y|\le2\delta$: indeed $x_A=c_0+A(c_1+c_2)+A^2c_3$ differs from $x$ by at most $8\delta$ for small $\delta$, since $|u-A|,|v-A|\le8\delta$ and $|u|,|v|\le A$. Subtracting $x_A/(1+A)$ from $c_1+c_2+2Ac_3$ leaves coefficients bounded by $1/(1+A)$ since $2A+A^2\le1$. Thus
$$|y|/(2r)\le (1+(8+\pi)\delta)/(1+A)+16\delta\le1/(1+A)+25\delta,$$
which suffices by the choice of $r$.

Precommit for both signs $s$ the same policy at each task:
$$P(x)=\tfrac12(1+\sin(\operatorname{clip}(x/(2\delta),-\pi/2,\pi/2))).$$
Outside the strip both gaps have the same sign and this action is optimal. Inside, by reversing the two actions if necessary, put $z=|x|/(2\delta)$. The maximum positive-gap and negative-gap regrets divided by $\delta$ are bounded by $(1+z)(1-\sin z)$ and $(1-z)_+(1+\sin z)$. Both are at most one: $\sin z\le z$ and $\sin z\ge z/(1+z)$ on this interval (use $z-z^3/6$ up to one and $\sin 1$ thereafter). Thus every policy is admissible, including when $\zeta=0$.

The vector of square roots of the corrupted Bernoulli probabilities, as a function of $z=x/(2\delta)$ before clipping, has Euclidean speed at most $b/2$: its squared speed in the open strip is $b^2\cos^2 z/[4(1-b^2\sin^2 z)]$. It is continuous at the endpoints. Switching $\tau$ changes $x$ by at most $4t$, so the one-step square-root distance is at most $bt/\delta$. Conditional on the private seed the same estimate holds at every common history. Summing the products of square roots over both next bits shows that transcript affinity is at least $(1-b^2t^2/(2\delta^2))^n$. Thus by Cauchy–Schwarz the transcript variation is at most $b\sqrt n\, t/\delta$, also after mixing the seed. Set $t=(\delta/2)\min(1,1/(b\sqrt n))$ to make variation at most $1/2$.

We may replace a wrong graph by the known graph and constant tables without increasing loss. Write $U=(\hat\theta_1+\hat\theta_2)/2-q$ and $V=(\hat\theta_1-\hat\theta_2)/2$. The loss is **exactly** $|U-sr|+|V-\tau t|$ (`diagonal_loss`). Given $\tau$ and the transcript, $s$ is still fair, so the first term costs at least $r$ pointwise (`hidden_sign_floor`). Integrating the second term against the shared transcript mass costs at least $t(1-\mathrm{TV})$. We obtain, **on this box**,
$$R_n(\delta,\zeta)\ \ge\ R_\infty(\delta)-40\delta^2+\frac{\delta}{4}\min\left(1,\frac1{b\sqrt n}\right).\tag{23}$$
For $\eta\ge C_1\delta^2$ and $\eta\le c_2\delta$, increase $C_1$ to at least $40$ and take $c_2<1/8$. Equation (23) forces $n\ge \delta^2/(64b^2\eta^2)$. The maximum of this bound and the packing bound controls half their sum, proving sharpness in (21) on this class. $\square$

---

## 5. Finer targets and fixed-budget characterization

**Finer targets.** For small $\delta$ and $0<\eta<C_1\delta^2$, localize at failure probability $\eta/4$. On the local graph use an internal $a\eta$-net in the $C_0\delta$ ball; an ambient box grid gives $O((\delta/\eta)^{K(G)})$ points for fixed $a>0$. For every net pair select a mask and rational mixture witnessing its $D$ within $a\eta$. Estimate all its policy entries to $a\eta/\delta$ by debiasing and clipping the sample means. Take $O(b^{-2}(\delta/\eta)^2\log(\delta/\eta))$ samples per entry so simultaneous failure has probability $\le\eta/(8(C_0+1)\delta)$ by Hoeffding and a union bound. At each witness restrict the regret check to slices where $|\Delta_{M_0}|\le C_{\rm Lip} C_0\delta$. The other slices have a common optimal action on the local ball. On the retained slices the gaps are $O(\delta)$; hence the estimation error in regret is $\le C'a\eta$. Retain the local models whose estimated restricted regret is $\le\delta+C'a\eta$ at every witness. On success the truth survives. For any surviving pair use the witness for their nearest net points, completing its estimated policy with the common optimal actions. Lipschitz continuity of the regrets in the models, and thus of $J$ and $D$, gives $D\le\delta+O(a\eta)$ for this pair. By (8) the coordinate midrange has error $\le R_\infty(\delta)+\eta/2$ for small enough $a$. Use the center if the set is empty. On local sampling failure the loss is at most $2 C_0\delta$ given successful localization. The resulting expected risk is at most $R_\infty(\delta)+\eta$. This gives finite budgets without a $\delta^2$ cutoff.

**Finite matrix games.** For fixed $N$, $\delta>0$, restrict mixtures to a rational grid of $\ell_1$ mesh $h$, taking all masks and observations. Take internal $v$-nets of (i) the joint set of model and feasible policy vectors on this grid, and (ii) possible outputs, using the maximum of table loss and sup policy error, with distinct graphs at distance one. A row is a deterministic depth-$N$ grid-query decision tree with net outputs at its leaves; a column is a net point in (i). Compute payoffs by multiplying the corrupted bit probabilities along each path and summing the leaf losses. Let $V_{N,h,v}$ be the finite game value with randomized rows. Then
$$V_{N,h,v}-v-Nh/(\delta+h)\le R_N(\delta,\zeta)\le V_{N,h,v}+(N+1)v.$$
For the upper bound couple a true grid column to its net point one bit at a time, paying at most $Nv$ in disagreement and $v$ in loss. For the lower bound extend any net column to every off-grid task by mixing the nearest grid policy with an optimal policy at the new task in proportion $h/(\delta+h)$. Its regret is at most $(1-h/(\delta+h))(\delta+h)=\delta$. Rounding an arbitrary strategy's queries to the grid while retaining its internal history costs at most $Nh/(\delta+h)$ by the same coupling; rounding its outputs costs $v$. Private coins give a mixture of these finite rows. Semialgebraic feasibility constructs the nets cell by cell for algebraic input data.

At $\delta=0$, $R_N(0,\zeta)=\lim_{s\downarrow0}R_N(s,\zeta)$. Indeed, approximate a near-optimal strategy by one on finitely many rational-query trees: the depth is bounded, rational query trees form a countable set, and output rounding costs arbitrarily little. For its finite task set the feasible columns are nested compact sets shrinking to the zero-regret columns; the maximum of its continuous risk converges. This gives right continuity after taking the strategy error to zero. Thus the smallest $N$ for which the indicated limiting value is at most $\varepsilon$ (infinity for an empty set) characterizes the budget, including at equality. The positive-regret error bars give numerical enclosures. Exactly deciding equality from finite precision is a different question.

**Numerical illustration.** 2. **Masked two-variable causal diagram ($O\to H$, $|\mathbf{O}|=1$, $g=\begin{pmatrix}-0.8 & 0.9\\ 0.7 & -0.6\end{pmatrix}$):** At $M_0=(0.45,0.30,0.75)$, `verify_o2.py` compares the multi-mask tangent formula (7) against exact compatibility LPs $D(M_0,M_0+\ell v)/\ell$ at $\ell=10^{-4}$ across four directions, matching to relative error $\le 7.1\times 10^{-5}$ (and $2.9\times 10^{-11}$ along the root coordinate). Simulating the multi-observation online projection estimator against an adversarial regret-$1$ policy over two simultaneous slices ($S=\{0,1\}$, $\zeta=0.10$) yields $\sqrt{L}\cdot\mathbb{E}[(\|\bar s-t(M^*)\|_1-2)_+]\in[7.73,7.91]$ across $L\in\{800,3200,12800\}$, confirming the $O(1/(b\sqrt{L}))$ scaling of (22).

---

## 6. Formal verification and computational audit

1. **Lean 4.33.0 (`CausalTomography.lean`):** 24 named component results with zero `sorry`, zero warnings, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only:
   - Multi-mask compatibility & randomized floor: `slice_regret_identity`, `overlap_defect_identity`, `dual_slice_le_overlap`, `graph_minimax_attain`, `graph_minimax_converse`, `scalar_counterexample_inverse`, `scalar_counterexample_compat`, `scalar_counterexample_midpoint`, `slice_isolated_shift`, `geom_mean_overlap_bound`, `geom_mean_floor_inversion`.
   - Corruption converse and exponent identities: `expE0_variational_identity`, `expE0_strict_lt_shannon`, `expE0_lt_half_chernoff`.
   - Online multi-observation projection, Helly decoding & KL coupling: `multi_obs_drift`, `boxProj_nonexpansive`, `projected_step_sq`, `online_projection_telescoping`, `helly_interval_decoding`, `binKL_le_chisq`, `corrupted_kl_coupling`, `interior_kl_coupling`.
   - Four-model probability reduction: `diagonal_loss`, `hidden_sign_floor` verify the deterministic loss inequalities. The statistical and minimax arguments are in prose.
2. **Computational checks (`verify_o2.py`):** Verifies the finite-dimensional corruption exponents and $1+1/d$ high-noise limits across $d\in\{1,2,3,5,10\}$, the multi-mask tangent law (7) against exact compatibility LPs, the $O(1/(b\sqrt{L}))$ scaling of the multi-observation online projection estimator against an adversarial regret-$\delta$ policy, and a Monte Carlo check on $\mathcal{M}_2(0.1)$.

## Prior work and credits

This analysis builds on Richens and Everitt (ICLR 2024, arXiv:2402.10877), the two-variable overlap geometry of [#4](https://github.com/Math-for-AI-Safety/MAIS/issues/4), the two-point phase transition and scalar Shannon-factor counterexample of [#51](https://github.com/Math-for-AI-Safety/MAIS/issues/51), the randomized minimax floor and finite-game discretization of [#69](https://github.com/Math-for-AI-Safety/MAIS/issues/69), and the exact-oracle threshold/adaptivity analysis of [#77](https://github.com/Math-for-AI-Safety/MAIS/issues/77), together with classical noisy search and estimation bounds (Rivest et al. 1980, Feige et al. 1994, Karp–Kleinberg 2007, Ben-Or–Hassidim 2008, Merhav 2011).

