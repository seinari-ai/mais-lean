# MAIS-O25: Query Complexity of Causal Model Extraction from Optimal Policies

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

*Resolution of [MAIS-O25](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O25.md) ([MAIS-A2, Problem 4.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex#L280-L282)).*

---

## Executive Summary

We resolve every clause of **MAIS-O25** (`MAIS-A2`, Problem 4.3) — the minimax adaptive query budget $N_{\mathrm{adapt}}(\varepsilon)$, uniform polynomiality in $(K, 1/\lambda, L, 1/\rho)$ together with the exact role of the Problem 4.2(b) recovery threshold $\delta_0$, the adaptive versus non-adaptive separation, and the depth-compounding question posed in the agenda commentary — and formalize the core theorems of all five mathematical pillars in Lean 4.33.0 (`CausalExtraction.lean`, verified under `lake env lean --trust=0` with zero `sorry`, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only).

### Relation to prior progress and improvements

Prior contributions on [Issue #77](https://github.com/Math-for-AI-Safety/MAIS/issues/77) and [PR #91](https://github.com/Math-for-AI-Safety/MAIS/pull/91) established:
- Fixed-class rates $\Theta(\log(1/\varepsilon))$ (adaptive) vs. $\Theta(1/\varepsilon)$ (non-adaptive), a degree-4 adaptive upper bound $16(K+1)^4 \log_2\bigl(\frac{24(K+1)(1+L+1/\tau)}{\varepsilon}\bigr)$, and a 5-variable ambient threshold lower bound $N_{\mathrm{ad}}(0.10) > (\log_2(1/\tau) - 52)/5$ (Mike Musty, `#77`; related O2 sampled-action bounds in Minrui Xu `#69`).
- A quantitative mask-reduction bound $\eta_{\mathrm{all}} \le \frac{8 \cdot 3^m}{\lambda}\eta_1$, a two-phase Auerbach-Jacobian adaptive upper bound $K \log_2(1/\varepsilon) + O\bigl((1 + |\mathbf{O}|)K(m + \log\frac{KL}{\lambda} + \log_+\frac{1}{L\delta_0})\bigr)$, the exact Shannon lower bound $K(G_0)\log_2(\frac{\rho}{4\varepsilon})$, the block-affine non-adaptive bound $\Omega\bigl(\max(1, K(G_0)/m)\,\rho/\varepsilon\bigr)$, and the depth-$m$ chain dichotomy (comment on `#77`, Dec 21, 2026), leaving open the elimination of the $(1 + |\mathbf{O}|)$ multiplier in the warm-up term and formalizing only 2-variable dropout and the 1D chain Lipschitz bound in Lean 4.

The present resolution strictly improves every open quantitative, structural, and formal aspect:

1. **Sharper uniform adaptive upper bound (Theorem 2):** Combining exact score-coordinate ordered dyadic address search in Phase 1 with Auerbach maximum-volume Jacobian bisection in Phase 2 eliminates the $(1 + |\mathbf{O}|)$ multiplier on $m$, $\log(KL/\lambda)$, and $\log_+(1/(L\delta_0))$ completely:
   $$N_{\mathrm{adapt}}(\varepsilon) \;\le\; K \log_2\!\left(\frac{1}{\varepsilon}\right) + K\!\left(12m + 12(1+|\mathbf{O}|) + 12\log_2 K + 4\log_2(2L) + 6\log_2\!\left(\frac{1}{\lambda}\right) + 2\log_{2,+}\!\left(\frac{1}{L\delta_0}\right) + 33\right)$$
   for every $\varepsilon \in (0, 1/2]$. Under the global-modulus reading $\delta_0 \ge 1/L$ (and more generally whenever $\delta_0 \ge \exp(-\mathrm{poly}(K, 1/\lambda, L, 1/\rho))$), this is $K\log_2(1/\varepsilon) + O(K(m + \log(KL/\lambda))) \le \mathrm{poly}(K, 1/\lambda, L)\log(1/\varepsilon)$ uniformly — quadratic ($O(K^2)$) rather than cubic ($O(K^3)$) or quartic ($O(K^4\log(1/\varepsilon))$) in $K$, logarithmic in $L$ and $1/\lambda$, independent of $1/\rho$, and exact even for irrational utilities with zero threshold-rounding error.
2. **Exact intrinsic-dimension rate (Corollary 2.6 & Theorem 3):** For every fixed compact semialgebraic class $\mathcal{N}$ of intrinsic dimension $d(\mathcal{N}) := \max_G \dim(\mathcal{N}_G) \in [K(G_0), K]$,
   $$N_{\mathrm{adapt}}(\varepsilon) \;=\; d(\mathcal{N})\log_2\!\left(\frac{1}{\varepsilon}\right) + O_{\mathcal{N}}(1),$$
   matching the sharp minimax lower bound $K(G_0)\log_2\bigl(\frac{K(G_0)}{2(K(G_0)+1)}\frac{\rho}{\varepsilon}\bigr)$ with exact Shannon constant $1$ whenever $K(G_0) = K$ (and for every fixed $\mathcal{N}$ via $d(\mathcal{N})$).
3. **Zero-$\log\log$ threshold necessity on 3 variables (Theorem 4):** On a 3-variable skeleton with fixed $(m, K, \lambda, L, \rho) = (3, 4, 0.1, 12, 0.1)$ and $J = \lfloor 0.30 / (4\sqrt{\delta_0})\rfloor + 1$ discrete parabolic pairs, every affine query separates at most $2$ pairs, forcing $N_{\mathrm{adapt}}(1/4) \ge \log_2(J/4 + 1) = \frac{1}{2}\log_2(1/\delta_0) - O(1)$ with zero $\log\log(1/\delta_0)$ loss. Alongside Musty's 5-variable ambient pinning family (`#77`) and the 2-variable `(M1)`–`(M6)` dropout and $\lambda \in (1/3, 1/2)$ vacuity split, this pins down the exact uniform vs. local-threshold dichotomy under both subclass and ambient readings of Problem 4.2(b).
4. **Exponential adaptive vs. non-adaptive separation (Theorem 5):** Non-adaptive complexity is $\Theta_{m, K, \lambda, L, \rho}(1/\varepsilon)$, with explicit lower bound $\max\bigl(\frac{\rho}{4\varepsilon} - 1, \frac{K(G_0)\rho}{4em\varepsilon}\bigr)$ for $\varepsilon < \rho/8$ and an exact rational score-coordinate grid upper bound $(1 + |\mathbf{O}|) 4^m \lceil \frac{64 \cdot 6^m L}{\lambda^2 \varepsilon} \rceil$, giving separation factor $\Omega\bigl(\frac{\max(1, K(G_0)/m)\,\rho}{K\,\varepsilon\log(1/\varepsilon)}\bigr) \to \infty$.
5. **Depth-$m$ chain dichotomy (Theorem 6):** Stability $L$ is genuinely exponential in diagram depth ($L \ge \frac{1}{2}(2\lambda)^{-(m-1)}$), yet adaptive query complexity stays polynomial in general and completely free of $\lambda$ and $L$ on unknown permutation chains: $(2m-1)\lceil\log_2(1/\varepsilon)\rceil + 2m\lceil\log_2 m\rceil + m$ queries in polynomial time via tie-free Stage A binary search and Stage B denominator-canceling 3-profile differential mixtures (extended to unbalanced utilities $g(0) < 0 < g(1)$).
6. **Full 5-pillar Lean 4.33.0 formalization (`CausalExtraction.lean`):** 32 kernel-verified theorems covering score-coordinate exact sign equivalence and bi-Lipschitz bounds, ordered dyadic address search, closed-bin covering, Phase 1 union bound, DAG edge counts, mask-reduction algebra, discrete `rpow` Jensen and Shannon lower bounds, 1D Cauchy–Schwarz and Schläfli–Buck binomial bounds, the complete 3-variable discrete parabolic decision-tree lower bound, 2-variable dropout and $\lambda > 1/3$ vacuity, and both halves of the depth-$m$ chain dichotomy.

---

## Setup and Notation

We follow `MAIS-A2`, §§2–4 verbatim.

- **Skeleton and models:** $\mathsf{s} = (\mathbf{C}, \mathbf{O}, \mathbf{Z}, u)$ consists of $m = |\mathbf{C}|$ binary chance variables, observation set $\mathbf{O} \subseteq \mathbf{C}$, utility parents $\mathbf{Z} \subseteq \mathbf{C}$, and known utility $u \colon \{0,1\} \times \mathrm{dom}(\mathbf{Z}) \to [0, 1]$ with gap $g(z) := u(1, z) - u(0, z) \in [-1, 1]$. A compatible model $M = (G, \theta)$ pairs a DAG $G$ on $\mathbf{C}$ with conditional probability tables (CPTs) $\theta = \{P_M(C_i = 1 \mid \mathrm{pa}_i)\}$ having $K(G) = \sum_{i=1}^m 2^{|\mathrm{Pa}_G(C_i)|}$ free entries. Notice $m \le K(G)$ for every DAG $G$.
- **Interventions, masks, and behavioral transform:** A profile $\sigma \in \mathsf{Prof}(\mathbf{C}) = \{\mathrm{id}, \mathrm{do}(0), \mathrm{do}(1), \mathrm{neg}\}^m$ ($|\mathsf{Prof}(\mathbf{C})| = 4^m$) applies a local map $f_i \colon \{0,1\} \to \{0,1\}$ to each $C_i$. A mixture $\sigma = \sum_j p_j \sigma_j \in \Sigma(\mathbf{C})$ is a probability vector over profiles. For $\mathbf{O}' \subseteq \mathbf{O}$ and $w \in \mathrm{dom}(\mathbf{O}')$,
  $$\Delta_M^{\mathbf{O}'}(\sigma, w) := \sum_{c \in \mathrm{dom}(\mathbf{C}) :\, c_{\mathbf{O}'} = w} P_M(c; \sigma)\, g(c_{\mathbf{Z}}), \qquad \boldsymbol{\Delta}_M := (\Delta_M^{\mathbf{O}'})_{\mathbf{O}' \subseteq \mathbf{O}}.$$
  The regret of a policy $\pi \colon \mathrm{dom}(\mathbf{O}') \to [0, 1]$ is
  $$\mathrm{reg}_M^{\mathbf{O}'}(\pi; \sigma) = \sum_{w \in \mathrm{dom}(\mathbf{O}')} \bigl(\mathbf{1}\{\Delta_M^{\mathbf{O}'}(\sigma, w) > 0\} - \pi(w)\bigr)\,\Delta_M^{\mathbf{O}'}(\sigma, w).$$
  Let $B_\delta(M)$ be the set of policy families $\Pi = (\pi_{\sigma, \mathbf{O}'})$ satisfying $\mathrm{reg}_M^{\mathbf{O}'}(\pi_{\sigma, \mathbf{O}'}; \sigma) \le \delta$ for all $(\sigma, \mathbf{O}') \in \Sigma^{\mathrm{mask}}(\mathbf{C}, \mathbf{O})$.
- **Margin class $\mathcal{M}(\mathsf{s}, \lambda)$:** For $\lambda \in (0, 1/2)$, models satisfying: (M1) CPT entries in $[\lambda, 1-\lambda]$; (M2) $|g(z)| \ge \lambda$ for all $z \in \mathrm{dom}(\mathbf{Z})$; (M3) for every $w \in \mathrm{dom}(\mathbf{O})$ there exist $z^+, z^- \in \mathrm{dom}(\mathbf{Z})$ agreeing with $w$ on $\mathbf{O} \cap \mathbf{Z}$ with $g(z^+) > 0 > g(z^-)$; (M4) every edge $C_i \to C_j$ has strength $\ge \lambda$; (M5) $\mathrm{Anc}(U) = \mathbf{C}$ and $\mathbf{O} \subsetneq \mathbf{C}$ (so $1 + |\mathbf{O}| \le m$); (M6) $u$ is $\lambda$-sensitive to every $C_j \in \mathbf{Z}$.
- **Admissible class $\mathcal{N}$, loss, and query model:** Let $\mathcal{N} \subseteq \mathcal{M}(\mathsf{s}, \lambda)$ be compact semialgebraic with $K := \max_{(G, \theta) \in \mathcal{N}} K(G) \le K(\mathsf{s}, \lambda)$. Loss is $e(M; G', \theta') := 1$ if $G' \ne G$ and $\|\theta - \theta'\|_\infty$ if $G' = G$. Assume:
  - **(a) Injectivity:** $\boldsymbol{\Delta}_M = \boldsymbol{\Delta}_{M'} \implies M = M'$ for $M, M' \in \mathcal{N}$.
  - **(b) Lipschitz recovery:** There exist $L > 0$ and $\delta_0 > 0$ such that for all $\delta \in [0, \delta_0]$ and $M, M' \in \mathcal{N}$, $B_\delta(M) \cap B_\delta(M') \ne \emptyset \implies e(M; M') \le L\delta$. (When $\delta_0 \ge 1/L$, this holds for all $\delta \ge 0$ because $e \le 1$; all our upper bounds use only the weaker subclass form $M, M' \in \mathcal{N}$, hence hold automatically under the stronger ambient form $M' \in \mathcal{M}(\mathsf{s}, \lambda)$.)
  - **(Richness):** For some graph $G_0$ and $\rho > 0$, $\mathcal{N}_{G_0} := \{\theta : (G_0, \theta) \in \mathcal{N}\}$ contains an axis-aligned box $B = \prod_{j=1}^{K(G_0)} [a_j, a_j + \rho]$.
  - **Policy-probability oracle at $\delta = 0$:** Before interaction, an adversary fixes $M^* \in \mathcal{N}$ and $\Pi \in B_0(M^*)$. Each query $(\sigma_t, \mathbf{O}'_t, w_t)$ has rational mixture weights $\sigma_t \in \Sigma(\mathbf{C}) \cap \mathbb{Q}^{4^m}$ and returns $\pi_{\sigma_t, \mathbf{O}'_t}(w_t)$ (equal to $1$ if $\Delta > 0$, $0$ if $\Delta < 0$, and arbitrary in $[0, 1]$ if $\Delta = 0$). Let $N_{\mathrm{adapt}}(\varepsilon)$ and $N_{\mathrm{non\text{-}adapt}}(\varepsilon)$ denote the minimal budgets achieving minimax expected error $\le \varepsilon$ over $\mathcal{N}$ and $B_0(M^*)$.

---

## Section 1. Quantitative Mask-Reduction and Exact Score Coordinates

Define the $1 + |\mathbf{O}| \le m$ single-slice channels
$$\mathcal{C}_1 := \{(\emptyset, \emptyset)\} \cup \{(\{O_i\}, 1) : O_i \in \mathbf{O}\}.$$
For any two compatible models $M_1, M_2$, set
$$\eta_1 := \max_{c \in \mathcal{C}_1,\ \sigma \in \mathsf{Prof}(\mathbf{C})} \bigl|\Delta_{M_1}^c(\sigma) - \Delta_{M_2}^c(\sigma)\bigr|, \qquad
\eta_{\le 1} := \max_{|\mathbf{O}'| \le 1,\ w,\ \sigma \in \mathsf{Prof}(\mathbf{C})} \bigl|\Delta_{M_1}^{\mathbf{O}'}(\sigma, w) - \Delta_{M_2}^{\mathbf{O}'}(\sigma, w)\bigr|,$$
$$\eta_{\mathrm{all}} := \max_{\mathbf{O}' \subseteq \mathbf{O},\ w \in \mathrm{dom}(\mathbf{O}'),\ \sigma \in \Sigma(\mathbf{C})} \bigl|\Delta_{M_1}^{\mathbf{O}'}(\sigma, w) - \Delta_{M_2}^{\mathbf{O}'}(\sigma, w)\bigr|.$$
Since $\Delta_M^{\{O_i\}}(\sigma, 0) = \Delta_M^{\emptyset}(\sigma) - \Delta_M^{\{O_i\}}(\sigma, 1)$, we have $\eta_{\le 1} \le 2\eta_1$ (Lean: `eta_le1_le_two_eta1`).

### Proposition 1.1 (Observed-variable CPT control from single-variable masks)

Under (M2) with margin $\lambda \in (0, 1/2)$, for any two compatible models $M_1 = (G_1, \theta_1)$ and $M_2 = (G_2, \theta_2)$, any $O_i \in \mathbf{O}$, any assignment $x_{-i} \in \{0,1\}^{\mathbf{C} \setminus \{O_i\}}$, any $w_i \in \{0,1\}$, and any $f \in \{\mathrm{id}, \mathrm{neg}\}$,
$$\bigl|P_{M_1}(O_i = w_i \mid x_{\mathrm{Pa}_{G_1}(O_i)}; f) - P_{M_2}(O_i = w_i \mid x_{\mathrm{Pa}_{G_2}(O_i)}; f)\bigr| \;\le\; \frac{\eta_{\le 1}}{\lambda}.$$

*Proof.* Under the profile $\sigma$ hard-fixing $\mathbf{C} \setminus \{O_i\} = x_{-i}$ and applying $f$ to $O_i$, the unique configuration with $c_{O_i} = w_i$ and positive probability is $c^* = (x_{-i}, O_i = w_i)$, so $\Delta_{M_r}^{\{O_i\}}(\sigma, w_i) = P_{M_r}(O_i = w_i \mid x_{\mathrm{Pa}_{G_r}(O_i)}; f)\,g(c^*_{\mathbf{Z}})$. Subtracting and dividing by $|g(c^*_{\mathbf{Z}})| \ge \lambda$ gives the bound. $\square$

### Proposition 1.2 (Single-model quantitative mask reduction)

Under (M2) with margin $\lambda \in (0, 1/2)$, let $M = (G, \theta)$ be compatible with $\mathsf{s}$. Fix $V \in \mathbf{C}$, $x \in \{0,1\}^{\mathbf{C} \setminus \{V\}}$, a strict descendant subset $S \subseteq \mathrm{Desc}_G(V)$, local maps $\sigma_S \in \{\mathrm{id}, \mathrm{neg}\}^S$, a mask $\mathbf{O}' \subseteq \mathbf{O}$ with $V \notin \mathbf{O}'$, and $w \in \mathrm{dom}(\mathbf{O}')$. Writing
$$F(V = h;\ S, \sigma_S, x, \mathbf{O}', w) := \Delta_M^{\mathbf{O}'}\!\Bigl(\mathrm{do}\bigl(V = h,\ \mathbf{C} \setminus (S \cup \{V\}) = x_{\mathbf{C} \setminus (S \cup \{V\})}\bigr),\, \sigma_S,\ w\Bigr)$$
and $\eta := |F(V=1) - F(V=0)|$, there exist $\widetilde{S} \subseteq S$, an assignment $\widetilde{x}$ agreeing with $x$ on $\mathbf{C} \setminus (S \cup \{V\})$, a mask $\widetilde{\mathbf{O}} \subseteq \widetilde{S} \cap \mathbf{O}$ with $|\widetilde{\mathbf{O}}| \le 1$, and $\widetilde{w} \in \mathrm{dom}(\widetilde{\mathbf{O}})$ such that
$$\bigl|F(V = 1;\ \widetilde{S}, \sigma_S|_{\widetilde{S}}, \widetilde{x}, \widetilde{\mathbf{O}}, \widetilde{w}) - F(V = 0;\ \widetilde{S}, \sigma_S|_{\widetilde{S}}, \widetilde{x}, \widetilde{\mathbf{O}}, \widetilde{w})\bigr| \;\ge\; \frac{\lambda}{4}\, 3^{-|S|}\,\eta.$$

*Proof.* Induct on $s := |S| \ge 0$ simultaneously over all $(V, x, \sigma_S, \mathbf{O}', w)$ with $V \notin \mathbf{O}'$.
- **Base case $s = 0$:** Every $O_i \in \mathbf{O}'$ is hard-fixed by $x$; either $x_{\mathbf{O}'} \ne w$ (so $\eta = 0$) or dropping $\mathbf{O}'$ leaves $F$ unchanged and achieves $\eta \ge \frac{\lambda}{4}\eta$.
- **Inductive step $s \ge 1$:** Any $O_i \in \mathbf{O}' \setminus S$ is hard-fixed, so we may assume $\mathbf{O}' \subseteq S$; if $|\mathbf{O}'| \le 1$ we are done. Otherwise $|\mathbf{O}'| \ge 2$ and $\mathbf{O}' \subseteq S$. Choose a source $W$ of $G[S]$ (so $\mathrm{Pa}_G(W) \cap S = \emptyset$), set $S' := S \setminus \{W\}$ ($|S'| = s - 1$), and write $q(h) := P_M(W = 1 \mid (x, V=h)_{\mathrm{Pa}_G(W)}; \sigma_W)$.
  - **Branch A ($W \in \mathbf{O}'$):** Set $w^* := w_W$, $\mathbf{O}'' := \mathbf{O}' \setminus \{W\}$, $w'' := w_{\mathbf{O}''}$, $q^*(h) := P_M(W = w^* \mid (x, V=h)_{\mathrm{Pa}_G(W)}; \sigma_W)$, and $B(h) := F(V=h; S', \sigma_{S'}, x^{(w^*)}, \mathbf{O}'', w'')$ (where $x^{(w^*)}$ sets $W = w^*$). Since $F(V=h) = q^*(h)B(h)$ with $|B(h)| \le 1$, $\eta \le |B(1) - B(0)| + |q^*(1) - q^*(0)|$.
    - If $|B(1) - B(0)| \ge \frac{1}{3}\eta$, apply the induction hypothesis to $(V, S', \sigma_{S'}, x^{(w^*)}, \mathbf{O}'', w'')$, obtaining separation $\ge \frac{\lambda}{4} 3^{-(s-1)} \cdot \frac{1}{3}\eta = \frac{\lambda}{4} 3^{-s}\eta$.
    - Otherwise $|q^*(1) - q^*(0)| \ge \frac{2}{3}\eta$. Let $g_h := g((x^{(w^*)}, V=h)_{\mathbf{Z}})$. Comparing $\widetilde{S}_1 = \emptyset, \widetilde{\mathbf{O}}_1 = \emptyset, \widetilde{x}_1 = x^{(w^*)}$ (separation $|g_1 - g_0|$) against $\widetilde{S}_2 = \{W\}, \widetilde{\mathbf{O}}_2 = \{W\}, \widetilde{w}_2 = (w^*), \widetilde{x}_2 = x$ (separation $|q^*(1)g_1 - q^*(0)g_0|$), `mask_branch_A2` (using $|g_0| \ge \lambda$ and $0 \le q^*(1) \le 1$) gives $\max(|g_1 - g_0|, |q^*(1)g_1 - q^*(0)g_0|) \ge \frac{\lambda}{2}|q^*(1) - q^*(0)| \ge \frac{\lambda}{3}\eta \ge \frac{\lambda}{4} 3^{-s}\eta$.
  - **Branch B ($W \notin \mathbf{O}'$):** For $w_0 \in \{0,1\}$, let $B(h, w_0) := F(V=h; S', \sigma_{S'}, x^{(w_0)}, \mathbf{O}', w)$. Since $F(V=h) = (1 - q(h))B(h, 0) + q(h)B(h, 1)$, we have $\eta \le \max_{w_0} |B(1, w_0) - B(0, w_0)| + |q(1) - q(0)|\cdot |B(0, 1) - B(0, 0)|$.
    - If $\max_{w_0} |B(1, w_0) - B(0, w_0)| \ge \frac{1}{3}\eta$, recurse on the maximizing $w_0^*$ with $S'$.
    - Otherwise $|q(1) - q(0)| \cdot |B(0, 1) - B(0, 0)| \ge \frac{2}{3}\eta$. Partition $S' = S'_D \sqcup S'_N$ where $S'_D := S' \cap \mathrm{Desc}_G(W)$ and $S'_N := S' \setminus \mathrm{Desc}_G(W)$. Because $P_M(S'_N = z; \sigma_{\mathrm{fix}})$ does not depend on $W = w_0$ and sums to $\le 1$, averaging over $z$ yields $z^* \in \{0,1\}^{S'_N}$ with $|F(W=1; S'_D, \dots) - F(W=0; S'_D, \dots)| \ge |B(0,1) - B(0,0)|$. Applying the induction hypothesis to $(W, S'_D)$ (noting $|S'_D| \le s - 1$ and $W \notin \mathbf{O}' \setminus S'_N$) produces $\widetilde{S}_D \subseteq S'_D$, $\widetilde{x}_0$ agreeing with $x$ on $\mathbf{C} \setminus (S \cup \{V\})$ with $V = 0$, and $|\widetilde{\mathbf{O}}| \le 1$ ($\widetilde{\mathbf{O}} \subseteq \widetilde{S}_D \cap \mathbf{O}$) whose $\widetilde{B}(h, w_0)$ satisfies $|\widetilde{B}(0,1) - \widetilde{B}(0,0)| \ge \frac{\lambda}{4} 3^{-(s-1)} |B(0,1) - B(0,0)|$. Setting $\widetilde{S} := \widetilde{S}_D \cup \{W\}$, $W$ remains a source of $\widetilde{S}$ with probability $q(h)$ and $W \notin \widetilde{\mathbf{O}}$, so $|q(1) - q(0)|\cdot|\widetilde{B}(0,1) - \widetilde{B}(0,0)| \ge 2 \cdot \frac{\lambda}{4} 3^{-s}\eta$. Applying `mask_branch_B2` with $T = \frac{\lambda}{4} 3^{-s}\eta$ yields separation at least $T$ from either $\widetilde{S}_D$ (at $W = w_0^*$) or $\widetilde{S}$. $\square$

### Theorem 1 (Two-Model Quantitative Mask-Reduction Theorem)

Under (M2) with margin $\lambda \in (0, 1/2)$, for any two compatible models $M_1 = (G_1, \theta_1)$ and $M_2 = (G_2, \theta_2)$ (possibly with $G_1 \ne G_2$),
$$\eta_{\mathrm{all}} \;\le\; \frac{4 \cdot 3^m}{\lambda}\,\eta_{\le 1} \;\le\; \frac{8 \cdot 3^m}{\lambda}\,\eta_1.$$

*Proof.* Let $U(\sigma) := \{V \in \mathbf{C} : \sigma_V \in \{\mathrm{id}, \mathrm{neg}\}\}$ and $E_k := \max_{|U(\sigma)| \le k, \mathbf{O}', w} |\Delta_{M_1}^{\mathbf{O}'}(\sigma, w) - \Delta_{M_2}^{\mathbf{O}'}(\sigma, w)|$. Clearly $E_0 = 0$. For $|U(\sigma)| = k \ge 1$ with $|\mathbf{O}'| \ge 2$ and $\mathbf{O}' \subseteq U(\sigma)$, pick a source $V$ of $G_1[U(\sigma)]$ (with probability $p_1$ under fixed non-$U(\sigma)$ assignment $x$) and partition $U(\sigma) \setminus \{V\} = N_2 \sqcup D_2$ where $D_2 := U(\sigma) \cap \mathrm{Desc}_{G_2}(V)$ ($|D_2| \le k - 1$).
- **Case A ($V \in \mathbf{O}'$):** Expanding $M_2$ over $N_2 = z$ and replacing $q_2^*(z) = P_{M_2}(V = w_V \mid (x,z)_{\mathrm{Pa}_{G_2}(V)}; \sigma_V)$ by $p_1^*$ incurs error $\le \eta_{\le 1}/\lambda$ by Proposition 1.1, leaving $p_1^*(\Delta_{M_1}^{\mathbf{O}''} - \Delta_{M_2}^{\mathbf{O}''})$ bounded by $E_{k-1}$.
- **Case B ($V \notin \mathbf{O}'$):** For each $z \in \{0,1\}^{N_2}$, apply Proposition 1.2 to $(M_2, V, D_2, \mathbf{O}' \setminus N_2)$ to obtain $\widetilde{S} \subseteq D_2$ and $|\widetilde{\mathbf{O}}| \le 1$ with $|\widetilde{F}_2(1) - \widetilde{F}_2(0)| \ge \frac{\lambda}{4} 3^{-(k-1)} |F_2(z, 1) - F_2(z, 0)|$. Because $\widetilde{S} \subseteq D_2 \subseteq \mathrm{Desc}_{G_2}(V)$ and $V$ is a source of $G_1[U(\sigma)]$, $V$ has probability $p_1$ in $M_1$ and $q_2(z)$ in $M_2$ under $\widetilde{\sigma}$. Subtracting $M_1$ and $M_2$ on $(\widetilde{\sigma}, \widetilde{\mathbf{O}}, \widetilde{w})$ yields $|p_1 - q_2(z)|\cdot|\widetilde{F}_2(1) - \widetilde{F}_2(0)| \le 2\eta_{\le 1}$, hence $|p_1 - q_2(z)|\cdot|F_2(z, 1) - F_2(z, 0)| \le \frac{8 \cdot 3^{k-1}}{\lambda}\eta_{\le 1}$. Replacing $q_2(z)$ by $p_1$ in $M_2$ gives $E_k \le E_{k-1} + \frac{8 \cdot 3^{k-1}}{\lambda}\eta_{\le 1}$.

Summing $k = 1, \dots, m$ via `mask_telescope_sum` gives $E_m \le \frac{4(3^m - 1)}{\lambda}\eta_{\le 1} \le \frac{8 \cdot 3^m}{\lambda}\eta_1$, and convexity over mixtures gives $\eta_{\mathrm{all}} = E_m$. $\square$

### Proposition 1.3 (From $\mathcal{C}_1$-closeness to regret and model error)

Let $\mathcal{N} \subseteq \mathcal{M}(\mathsf{s}, \lambda)$ satisfy (b) with $(L, \delta_0)$. Then for all $M_1, M_2 \in \mathcal{N}$:
1. Any $\Pi \in B_0(M_1)$ satisfies $\Pi \in B_\delta(M_2)$ for $\delta = 2^{|\mathbf{O}|}\eta_{\mathrm{all}} \le \frac{4 \cdot 6^m}{\lambda}\eta_1$.
2. If $e(M_1; M_2) \ge \alpha' > 0$ with $\alpha' \le 2 L \delta_0$, then $\eta_1 \ge \frac{\lambda \alpha'}{8 L \cdot 6^m}$.
3. Under richness ($\mathcal{N}_{G_0}$ contains a box of side $\rho > 0$), $L \ge 1/2$.

*Proof.* (1) Each $w \in \mathrm{dom}(\mathbf{O}')$ where $\pi(w)$ is suboptimal for $M_2$ contributes at most $|\Delta_{M_2}^{\mathbf{O}'}(\sigma, w) - \Delta_{M_1}^{\mathbf{O}'}(\sigma, w)| \le \eta_{\mathrm{all}}$; summing over $|\mathrm{dom}(\mathbf{O}')| \le 2^{|\mathbf{O}|} \le 2^{m-1}$ (by (M5)) gives $2^{m-1}\cdot\frac{8 \cdot 3^m}{\lambda}\eta_1 = \frac{4 \cdot 6^m}{\lambda}\eta_1$. (2) Contrapositive of (1) + (b) at $\delta < \alpha'/(2L) \le \delta_0$. (3) Perturbing one CPT entry inside $B$ by $\eta \in (0, \min(\rho, \delta_0/2))$ changes total variation by $\le \eta$, hence regret by $\le 2\eta$, forcing $\eta \le L(2\eta)$. $\square$

### Proposition 1.4 (Exact rational-threshold score coordinate)

Fix a channel $c = (\mathbf{O}', w)$. By (M2)–(M3), choose hard profiles $\sigma_c^+, \sigma_c^-$ setting $\mathbf{O}' = w$ with $\Delta_M^c(\sigma_c^+) = a_c \in [\lambda, 1]$ and $\Delta_M^c(\sigma_c^-) = -b_c \in [-1, -\lambda]$. Define $s_c \colon [-1, 1] \to (-1, 1)$ by
$$s_c(x) := \begin{cases} \dfrac{x}{x + b_c} & x \ge 0, \\[6pt] \dfrac{x}{a_c - x} & x < 0. \end{cases}$$
Then for every rational threshold $z \in (-1, 1) \cap \mathbb{Q}$ and every rational mixture $\sigma \in \Sigma(\mathbf{C}) \cap \mathbb{Q}^{4^m}$:
1. Querying the valid rational mixture $\sigma' = (1 - z)\sigma + z\sigma_c^-$ (if $z \ge 0$) or $\sigma' = (1 + z)\sigma + (-z)\sigma_c^+$ (if $z < 0$) on channel $c$ produces a score $\Delta_M^c(\sigma')$ with **exact** sign equivalence $\operatorname{sign}(\Delta_M^c(\sigma')) = \operatorname{sign}(s_c(\Delta_M^c(\sigma)) - z)$, even when $u$ is irrational (Lean: `scoreCoord_sign_nonneg`, `scoreCoord_sign_neg`).
2. For all $x, y \in [-1, 1]$, $\frac{\lambda}{4}|x - y| \le |s_c(x) - s_c(y)| \le \frac{1}{\lambda}|x - y|$ (Lean: `scoreCoord_bilipschitz`).

---

## Section 2. Sharp Uniform Adaptive Upper Bound (Ordered Address + Auerbach Jacobian)

We assemble four modular tools before proving Theorem 2.

### Proposition 2.1 (Ordered dyadic address search with adversarial tie-breaking)

Let $S \colon \mathcal{N} \to [-1, 1]^{D'}$ be a vector of $D'$ score coordinates $S(M)_j = s_{c_j}(\Delta_M^{c_j}(p_j))$ with rational mixtures $p_j$. For any integer $J \ge 1$, partition $[-1, 1]$ into $2J$ closed bins $I_b := [-1 + b/J, -1 + (b+1)/J]$ ($b \in \{0, \dots, 2J - 1\}$) of width $h = 1/J$, and let $\mathcal{A} \subseteq \{0, \dots, 2J-1\}^{D'}$ be the finite set of feasible addresses meeting $S(\mathcal{N})$, with $A := |\mathcal{A}| \ge 1$. Then there is a deterministic adaptive strategy issuing at most
$$\lfloor \log_2 A \rfloor + 2 D'$$
exact rational-weight queries (using Proposition 1.4(1)) that outputs an address $\mathbf{b} \in \mathcal{A}$ such that $S(M^*) \in \prod_{j=1}^{D'} I_{b_j}$, for every $M^* \in \mathcal{N}$ and every admissible $\delta = 0$ tie-breaking rule.

*Proof.* Search coordinates $j = 1, \dots, D'$ sequentially. Maintain the invariant that the surviving prefix $(b_1, \dots, b_{j-1})$ satisfies $S(M^*)_i \in I_{b_i}$ for all $i < j$, so at least one surviving address $\mathbf{b}' \in \mathcal{A}$ matches $M^*$. At coordinate $j$, let $n$ be the number of surviving addresses in $\mathcal{A}$, let $B_{\mathrm{rem}}$ be the sorted list of surviving bin indices $b_j$, and let $w_b \ge 1$ be the count of surviving addresses with coordinate $j$ equal to $b$ ($\sum_b w_b = n$). Setting $a_b = \sum_{b' < b} w_{b'}$, `ordered_address_block` assigns each $b \in B_{\mathrm{rem}}$ a dyadic interval $[k_b n / 2^{l_b}, (k_b+1)n / 2^{l_b}] \subseteq [a_b, a_b + w_b]$ with $2^{l_b} w_b < 4n$. By `ordered_address_disjoint`, these intervals are pairwise disjoint and in bin order, forming a prefix-free binary tree whose leaves are sorted by $b$.

Traverse the tree from the root, skipping unary nodes. Every branching node splits the surviving bins into $B_L$ and $B_R$ with $\max B_L < b^* := \min B_R$. Issue the single rational-weight query testing $S(M^*)_j$ against $z^* := -1 + b^*/J \in (-1, 1) \cap \mathbb{Q}$.
- If $S(M^*)_j > z^*$, the response is $1$, and every feasible bin for $M^*$ lies in $B_R$; move to $B_R$.
- If $S(M^*)_j < z^*$, the response is $0$, and every feasible bin for $M^*$ lies in $B_L$; move to $B_L$.
- If $S(M^*)_j = z^*$, then $z^* \in I_{b^*-1} \cap I_{b^*}$, and neither $b^* - 1$ nor $b^*$ could have been eliminated by any earlier branch in coordinate $j$ (earlier branches to the right had split index $\le b^*-1$, and earlier branches to the left had split index $> b^*$). Hence $b^* - 1 \in B_L$ and $b^* \in B_R$ are both feasible for $M^*$. Moving to $B_R$ on response $\ge 1/2$ (or selecting $b^*$ directly on any interior response in $(0, 1)$) and to $B_L$ on response $< 1/2$ preserves the invariant in all cases.

Arriving at bin $b_j$ takes at most $l_{b_j}$ queries, with $2^{l_{b_j}} w_{b_j} \le 4n$. Telescoping across $j = 1, \dots, D'$ via `address_query_bound` gives total queries $q \le \lfloor \log_2 A \rfloor + 2 D'$. $\square$

### Proposition 2.2 (DAG count and $\gamma$-net cardinality)

Let $\mathcal{G}_K$ be the set of DAGs $G$ on $m$ labeled vertices with $K(G) \le K$ (so $m \le K$). Then $|\mathcal{G}_K| \le (2K^2)^K$, and for any $\gamma \in (0, 1/2]$, $\mathcal{N}$ admits a $\gamma$-net $\mathcal{H} \subset \mathcal{N}$ under $e(\cdot; \cdot)$ of size $|\mathcal{H}| \le (4K^2/\gamma)^K$.

*Proof.* By `dag_edge_count_le`, $|E(G)| = \sum_i |\mathrm{Pa}_G(C_i)| \le K(G) - m \le K - m$. Choosing at most $K - m$ directed edges from $m(m-1) \le K^2$ ordered pairs gives $|\mathcal{G}_K| \le \sum_{e=0}^{K-m} \binom{m(m-1)}{e} \le (K+1)K^{2K} \le (2K^2)^K$. Partitioning $[0, 1]^{K(G)}$ into $\lceil 1/\gamma \rceil^{K(G)} \le (2/\gamma)^K$ cubes of side $\gamma$ and picking one point of $\mathcal{N}_G$ per nonempty cube yields $|\mathcal{H}| \le (4K^2/\gamma)^K$. $\square$

### Proposition 2.3 (Multilinear forward Lipschitz and second-derivative bounds)

Fix a DAG $G$ on $\mathbf{C}$ and write $\Phi_G(\theta) := \boldsymbol{\Delta}_{(G, \theta)}$ for $\theta \in [0, 1]^{K(G)}$. For all $\theta, \theta_0, \theta_1, \theta_2 \in [0, 1]^{K(G)}$ and $v, h \in \mathbb{R}^{K(G)}$:
1. $\|\Phi_G(\theta_2) - \Phi_G(\theta_1)\|_\infty \le 2m \|\theta_2 - \theta_1\|_\infty$.
2. $\|D^2 \Phi_G(\theta)[v, h]\|_\infty \le 4 m(m-1)\|v\|_\infty \|h\|_\infty$.
3. Whenever $\max(\|\theta_1 - \theta_0\|_\infty, \|\theta_2 - \theta_0\|_\infty) \le r$,
   $$\bigl\|(\Phi_G(\theta_2) - \Phi_G(\theta_1)) - J_G(\theta_0)(\theta_2 - \theta_1)\bigr\|_\infty \;\le\; 4 m(m-1)\, r\, \|\theta_2 - \theta_1\|_\infty.$$

*Proof.* (1) Telescoping one CPT factor at a time in topological order and summing in reverse topological order bounds $\|P_{\theta_2}(\cdot; \sigma) - P_{\theta_1}(\cdot; \sigma)\|_1 \le 2m\|\theta_2 - \theta_1\|_\infty$; $|g| \le 1$ gives the claim. (2) Each CPT factor is affine in its own block, so $D^2 P_\theta(c; \sigma)[v, h] = \sum_{i \ne j} (D p_i[v])(D p_j[h])\prod_{k \notin \{i, j\}} p_k$; reverse topological summation multiplies each of the $m(m-1)$ pairs by $4\|v\|_\infty\|h\|_\infty$. (3) Integral Taylor remainder $\int_0^1 (J_G(\theta_1 + t(\theta_2 - \theta_1)) - J_G(\theta_0))(\theta_2 - \theta_1)\,dt$ combined with (2). $\square$

### Proposition 2.4 (Auerbach maximum-volume submatrix and rational-weight bisection)

1. *(Max-volume coordinate compression [GT01])* For any nonzero matrix $A \in \mathbb{R}^{N_{\mathrm{rows}} \times K}$ of rank $d' \in \{1, \dots, K\}$, there exist $d'$ rows forming $B \in \mathbb{R}^{d' \times K}$ such that $\|B v\|_\infty \ge \frac{1}{d'}\|A v\|_\infty$ for all $v \in \mathbb{R}^K$.
2. *(Rational-weight 1D bisection)* If $y^* = \Delta_{M^*}^{\mathbf{O}'}(\sigma_0, w) \in [a_0, b_0] \subseteq [-1, 1]$ with $W_0 = b_0 - a_0 > 2\eta > 0$, then at most $T = \lceil \log_2(W_0/\eta) \rceil$ valid rational-weight queries locate $y^*$ to additive error $\le \eta$ under arbitrary $\delta = 0$ ties.

*Proof.* (1) Factor $A = \widetilde{A} R$ with $\widetilde{A}$ consisting of $d'$ linearly independent columns; select $d'$ rows maximizing $|\det(\widetilde{B})| > 0$ and set $B := \widetilde{B} R$. By Cramer's rule, every row $\widetilde{a}_j^T = \alpha_j^T \widetilde{B}$ has $\|\alpha_j\|_\infty \le 1$, so $|a_j^T v| = |\alpha_j^T B v| \le d' \|B v\|_\infty$. (2) Set $\epsilon' := 1/(2T)$. At each step, approximate the midpoint $\mu = (a_t + b_t)/2$ within $\frac{\epsilon'}{2}W_t$ by a rational-weight mixture threshold $\mu'$ (using density of $\mathbb{Q}$ and the hard endpoints $\sigma^\pm$ of Proposition 1.4). Interior responses in $(0, 1)$ return $y^* = \mu'$ exactly; binary responses shrink width by $\le (1 + \epsilon')/2$, giving $W_T \le e^{1/2} 2^{-T} W_0 < 2\eta$. $\square$

### Theorem 2 (Sharp Uniform Adaptive Upper Bound)

Let $\mathcal{N} \subseteq \mathcal{M}(\mathsf{s}, \lambda)$ be a compact class satisfying Problem 4.2(a)–(b) with constants $(L, \delta_0)$ (with $L \ge 1/2$ automatic under richness by Proposition 1.3(3); else replace $L$ by $\max(L, 1/2)$), and let $K := \max_{(G, \theta) \in \mathcal{N}} K(G)$. Then for every $\varepsilon \in (0, 1/2]$, there is a deterministic adaptive rational-weight strategy achieving worst-case error $\le \varepsilon$ against every $M^* \in \mathcal{N}$ and $\Pi \in B_0(M^*)$ in at most
$$N_{\mathrm{adapt}}(\varepsilon) \;\le\; K \log_2\!\left(\frac{1}{\varepsilon}\right) + K\!\left(12 m + 12(1 + |\mathbf{O}|) + 12\log_2 K + 4\log_2(2L) + 6\log_2\!\left(\frac{1}{\lambda}\right) + 2\log_{2,+}\!\left(\frac{1}{L\delta_0}\right) + 33\right)$$
queries. In particular:
1. Under the global-modulus reading $\delta_0 \ge 1/L$, for all $\varepsilon \in (0, 1/2]$,
   $$N_{\mathrm{adapt}}(\varepsilon) \;\le\; K \log_2\!\left(\frac{1}{\varepsilon}\right) + O\!\left(K\Bigl(m + \log\frac{KL}{\lambda}\Bigr)\right) \;\le\; \mathrm{poly}(K, 1/\lambda, L)\,\log\!\left(\frac{1}{\varepsilon}\right).$$
   More generally, $\delta_0 \ge \exp(-\mathrm{poly}(K, 1/\lambda, L, 1/\rho))$ suffices for uniform polynomiality.
2. Compared to prior work, this removes the $(1 + |\mathbf{O}|)$ factor multiplying $m$, $\log(KL/\lambda)$, and $\log_+(1/(L\delta_0))$ completely (reducing worst-case warm-up from $O(K^3)$ to $O(K^2)$ and keeping all $\log(KL/(\lambda\delta_0))$ terms strictly linear in $K$).

*Proof.* Set $D := 4^m$, $C := 1 + |\mathbf{O}| \le m$, and Phase 1 target radius
$$\alpha := r_1 := \min\!\left(\frac{1}{16 K m^2 2^{|\mathbf{O}|} L},\; \frac{L\delta_0}{2},\; \frac{1}{2}\right).$$
Since $2L \ge 1$, $16 K m^2 2^{|\mathbf{O}|} L \ge 8 > 2$ and $2^{|\mathbf{O}|} \le 2^{m-1}$, giving $\frac{1}{\alpha} \le 8 K m^2 2^m L \max(1, 1/(L\delta_0))$.

**Phase 1 (Ordered dyadic address search on $D' = 4(1 + |\mathbf{O}|)K$ random $\mathcal{C}_1$-projections).**
Define
$$\delta_1 := \frac{\lambda \alpha}{16 L \cdot 6^m}, \qquad A_0 := \frac{200 K^2 m D}{\lambda^2 \delta_1}, \qquad \kappa := 32 A_0, \qquad \tau := \frac{\delta_1}{\kappa},$$
$$J := \left\lceil \frac{5 \kappa D}{\lambda \delta_1} \right\rceil, \qquad h := \frac{1}{J} \le \frac{\lambda \delta_1}{5 \kappa D}, \qquad \gamma := \frac{\lambda h}{5 m}.$$
Since $\frac{5\kappa D}{\lambda\delta_1} > 1$, we have $J \le \frac{10\kappa D}{\lambda\delta_1}$, hence $\gamma \ge \frac{\lambda^2 \delta_1}{50 m \kappa D}$ and $\frac{4K^2}{\gamma} \le A_0 \kappa$. Let $\mathcal{H} \subset \mathcal{N}$ be a $\gamma$-net of size $|\mathcal{H}| \le (4K^2/\gamma)^K \le (A_0 \kappa)^K$ (Proposition 2.2).

By Proposition 1.3(2) at $\alpha' = \alpha/2 \le L\delta_0/4$, every pair $(M_1, M_2) \in \mathcal{H}^2$ with $e(M_1; M_2) \ge \alpha/2$ has a separating channel $c^* \in \mathcal{C}_1$ with $\|\Delta_{M_1}^{c^*} - \Delta_{M_2}^{c^*}\|_\infty \ge \delta_1$. Draw $s := 4K$ independent mixtures $p^{(c, 1)}, \dots, p^{(c, s)} \in \Delta^{D-1}$ per channel $c \in \mathcal{C}_1$ via $X_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}[1/2, 1]$ and $p_j = X_j / \sum_i X_i$. Deterministically $\sum_i X_i \le D$, so conditioning on all coordinates except an $\ell_\infty$-maximizer gives $\Pr[|\langle p, u \rangle| \le \tau/D] \le \Pr[|\langle X, u \rangle| \le \tau] \le 4\tau/\|u\|_\infty$. By independence over $s = 4K$ draws and a union bound over $|\mathcal{H}|^2 \le (A_0 \kappa)^{2K}$ pairs (`phase1_union_bound`),
$$\Pr[\text{some bad pair fails separation } > \tau/D] \;\le\; (A_0 \kappa)^{2K} \left(\frac{4}{\kappa}\right)^{4K} = \left(\frac{1}{4}\right)^K < 1.$$
By openness of strict separation on finite $\mathcal{H}^2$ and density of $\Delta^{D-1} \cap \mathbb{Q}^D$, fix deterministic rational mixtures $\{p^{(c, r)} : c \in \mathcal{C}_1, 1 \le r \le 4K\}$ separating every bad pair in $\mathcal{H}^2$ by strictly more than $\tau/D$.

Stack the $D' := 4 C K = 4(1 + |\mathbf{O}|)K$ score coordinates $S(M) := (s_{c_j}(\Delta_M^{c_j}(p_j)))_{j=1}^{D'} \in [-1, 1]^{D'}$. On each graph $G$, $S$ is $(2m/\lambda)$-Lipschitz by Propositions 1.4(2) and 2.3(1). Thus for every net point $M \in \mathcal{H}$, every $M' \in \mathcal{N}$ with $e(M'; M) \le \gamma < 1$ has $G(M') = G(M)$ and $\|S(M') - S(M)\|_\infty \le \frac{2m}{\lambda}\gamma = \frac{2}{5}h < \frac{h}{2}$. By `grid_bins_per_small_ball`, each coordinate interval of half-width $\frac{2}{5}h$ meets at most $2$ closed bins of width $h$, so $S(B_e(M, \gamma))$ intersects at most $2^{D'}$ closed grid cubes. Summing over $\mathcal{H}$ gives
$$A := |\mathcal{A}| \;\le\; |\mathcal{H}| \cdot 2^{D'} \;\le\; (32 A_0^2)^K \cdot 2^{D'}.$$
Running Proposition 2.1 on $S$ uses at most
$$N_{\text{Phase 1}} \;\le\; \lfloor \log_2 A \rfloor + 2 D' \;\le\; K \log_2(32 A_0^2) + 3 D'$$
valid rational-weight queries and outputs a closed grid cube containing $S(M^*)$ together with a representative $M_0 \in \mathcal{N}$ in that cube.

*Decoding:* Since $\|S(M_0) - S(M^*)\|_\infty \le h$, Proposition 1.4(2) gives $|\Delta_{M_0}^{c_j}(p_j) - \Delta_{M^*}^{c_j}(p_j)| \le \frac{4}{\lambda}h$ for every $j$. Picking net points $M_1, M_2 \in \mathcal{H}$ within $\gamma$ of $M_0, M^*$ gives
$$|\Delta_{M_1}^{c_j}(p_j) - \Delta_{M_2}^{c_j}(p_j)| \;\le\; \frac{4}{\lambda}h + 4m\gamma = \left(\frac{4}{\lambda} + \frac{4\lambda}{5}\right)h < \frac{5}{\lambda}h \le \frac{\tau}{D}$$
for all $j$, forcing $e(M_1; M_2) < \alpha/2$ and hence $e(M_0; M^*) < \alpha/2 + 2\gamma < \alpha = r_1 \le 1/2 < 1$. Therefore $G(M_0) = G^*$ exactly and $\theta^* \in \mathcal{N}_{G^*} \cap \overline{B}_\infty(\theta_0, r_1)$. Substituting $A_0 \le 6400 K^6 (2L)^2 48^m \lambda^{-3} \max(1, 1/(L\delta_0))$ (using $m \le K$) and $6400 < 2^{13}$, $48^2 = 2304 < 2^{12}$ gives
$$\log_2(32 A_0^2) \;\le\; 12 m + 12\log_2 K + 4\log_2(2L) + 6\log_2\!\left(\frac{1}{\lambda}\right) + 2\log_{2,+}\!\left(\frac{1}{L\delta_0}\right) + 31,$$
and $3 D' = 12(1 + |\mathbf{O}|)K$. If $\varepsilon \ge r_1$, output $M_0$ and halt.

**Phase 2 (Local Auerbach-Jacobian bisection along Proposition 3.2 segments).**
Assume $\varepsilon < r_1$ and write $G := G^*$, $\Phi := \Phi_G$. For any $\theta_1, \theta_2 \in \mathcal{N}_G \cap \overline{B}_\infty(\theta_0, r_1)$, setting $\delta' := 2^{|\mathbf{O}|}\|\Phi(\theta_2) - \Phi(\theta_1)\|_\infty$, either $\delta' \le \delta_0$ (so (b) gives $\|\theta_2 - \theta_1\|_\infty \le L\delta'$) or $\delta' > \delta_0$ (so $L\delta' > L\delta_0 \ge 2r_1 \ge \|\theta_2 - \theta_1\|_\infty$). Thus $\|\Phi(\theta_2) - \Phi(\theta_1)\|_\infty \ge \frac{\|\theta_2 - \theta_1\|_\infty}{2^{|\mathbf{O}|}L}$. By Proposition 2.3(3) with $r_1 \le (16 K m^2 2^{|\mathbf{O}|}L)^{-1}$, the Jacobian $J(\theta_0)$ satisfies $\|J(\theta_0)(\theta_2 - \theta_1)\|_\infty \ge \frac{1}{2 \cdot 2^{|\mathbf{O}|}L}\|\theta_2 - \theta_1\|_\infty$.

Let $d' := \mathrm{rank}(J(\theta_0)) \le K(G) \le K$ (if $d' = 0$, $\mathcal{N}_G \cap \overline{B}_\infty(\theta_0, r_1) = \{\theta_0\}$ and $0$ queries suffice). Proposition 2.4(1) selects $d'$ single-profile rows forming $\Phi_{\mathrm{sub}} \colon [0, 1]^{K(G)} \to [-1, 1]^{d'}$ with $\|B(\theta_2 - \theta_1)\|_\infty \ge \frac{1}{2 K(G) 2^{|\mathbf{O}|}L}\|\theta_2 - \theta_1\|_\infty$, and Proposition 2.3(3) gives
$$\|\Phi_{\mathrm{sub}}(\theta_2) - \Phi_{\mathrm{sub}}(\theta_1)\|_\infty \;\ge\; \frac{\|\theta_2 - \theta_1\|_\infty}{4 K(G) \cdot 2^{|\mathbf{O}|} L} \qquad \forall \theta_1, \theta_2 \in \mathcal{N}_G \cap \overline{B}_\infty(\theta_0, r_1).$$
Each coordinate $\Phi_{\mathrm{sub}}(\theta^*)_r$ lies in an interval of width $W_0 \le 4 m r_1$ around $\Phi_{\mathrm{sub}}(\theta_0)_r$ (Proposition 2.3(1)). Bisecting each of the $d'$ coordinates to precision $\eta_2 := \frac{\varepsilon}{8 K(G) 2^{|\mathbf{O}|}L}$ via Proposition 2.4(2) and choosing any feasible $\widehat{\theta} \in \mathcal{N}_G \cap \overline{B}_\infty(\theta_0, r_1)$ with $\|\Phi_{\mathrm{sub}}(\widehat{\theta}) - \hat{y}\|_\infty \le \eta_2$ gives $\|\widehat{\theta} - \theta^*\|_\infty \le 4 K(G) 2^{|\mathbf{O}|}L \cdot 2\eta_2 = \varepsilon$. Since
$$\frac{W_0}{\eta_2} \;\le\; \frac{4m \cdot (16 K m^2 2^{|\mathbf{O}|} L)^{-1}}{\varepsilon / (8 K(G) 2^{|\mathbf{O}|} L)} = \frac{2 K(G)}{K m\,\varepsilon} \;\le\; \frac{2}{\varepsilon},$$
Phase 2 uses at most $d'\lceil \log_2(2/\varepsilon)\rceil \le K\log_2(1/\varepsilon) + 2K$ queries. Summing Phases 1 and 2 completes the proof. $\square$

### Corollary 2.6 (Exact intrinsic-dimension rate for any fixed compact semialgebraic class)

For any fixed compact semialgebraic class $\mathcal{N} \subseteq \mathcal{M}(\mathsf{s}, \lambda)$ satisfying Problem 4.2(a)–(b), let $d(\mathcal{N}) := \max_G \dim(\mathcal{N}_G) \in [K(G_0), K]$ be its intrinsic semialgebraic dimension. Replacing independent Phase 2 bisection by Proposition 2.1's ordered dyadic address search on the $d' \le K(G^*)$ score-transformed Auerbach coordinates $s_{c_r}(\Phi_{\mathrm{sub}}(\theta)_r)$ at mesh $h_2 = \frac{\lambda \varepsilon}{16 K(G^*) 2^{|\mathbf{O}|}L}$ uses $\lfloor \log_2 A_2 \rfloor + 2d'$ queries. Because the image of the semialgebraic set $\mathcal{N}_{G^*} \cap \overline{B}_\infty(\theta_0, r_1)$ under the semialgebraic map $s \circ \Phi_{\mathrm{sub}}$ has dimension at most $d(\mathcal{N})$, standard semialgebraic cell-decomposition covering bounds give $A_2 = O_{\mathcal{N}}(h_2^{-d(\mathcal{N})}) = O_{\mathcal{N}}(\varepsilon^{-d(\mathcal{N})})$. Together with Theorem 3 (applied to a $d(\mathcal{N})$-dimensional interior box of the maximizing graph slice $\mathcal{N}_{G_{\max}}$), this yields the exact asymptotic formula
$$N_{\mathrm{adapt}}(\varepsilon) \;=\; d(\mathcal{N})\log_2\!\left(\frac{1}{\varepsilon}\right) + O_{\mathcal{N}}(1) \qquad (\varepsilon \to 0).$$

---

## Section 3. Sharp Adaptive Minimax Lower Bound and Exact Shannon Limit

### Theorem 3 (Sharp Adaptive Minimax Lower Bound)

Let $\mathcal{N} \subseteq \mathcal{M}(\mathsf{s}, \lambda)$ contain a $d$-dimensional axis-aligned box $B = \prod_{j=1}^d [a_j, a_j + \rho] \subseteq \mathcal{N}_{G_0}$ with $d = K(G_0)$ and $\rho > 0$. Then for every $\varepsilon > 0$,
$$N_{\mathrm{adapt}}(\varepsilon) \;\ge\; d \log_2\!\left(\frac{d}{2(d+1)} \cdot \frac{\rho}{\varepsilon}\right) \;\ge\; K(G_0)\log_2\!\left(\frac{\rho}{4\varepsilon}\right).$$
Combined with Theorem 2, $N_{\mathrm{adapt}}(\varepsilon) = \Theta_{m, K, \lambda, L, \rho}(\log(1/\varepsilon))$ as $\varepsilon \to 0$, and whenever $K(G_0) = K$ the exact Shannon limit holds:
$$\lim_{\varepsilon \to 0} \frac{N_{\mathrm{adapt}}(\varepsilon)}{K \log_2(1/\varepsilon)} \;=\; 1.$$

*Proof.* Fix the admissible deterministic binary policy $\pi_{\sigma, \mathbf{O}'}(w) = \mathbf{1}\{\Delta_M^{\mathbf{O}'}(\sigma, w) > 0\}$ and put the uniform prior $\mu$ on $B$. If budget $N$ achieves minimax expected error $\le \varepsilon$, then for any $\zeta > 0$ Yao's principle yields a deterministic depth-$N$ binary tree $\mathcal{T}$ with $M \le 2^N$ leaves $\ell_1, \dots, \ell_M$ partitioning $B$ into measurable regions $R_1, \dots, R_M$ of volumes $v_\ell = \mathrm{Vol}(R_\ell)$ ($\sum_\ell v_\ell = \rho^d$) and expected error $\le \varepsilon + \zeta$. For each leaf $\ell$ with $v_\ell > 0$:
- If $\widehat{G}(\ell) = G_0$, let $Q_\ell := \widehat{\theta}(\ell) + [-r_\ell, r_\ell]^d$ with $r_\ell = \frac{1}{2}v_\ell^{1/d}$ have volume $v_\ell$. Rearrangement gives $\int_{R_\ell} \|\theta - \widehat{\theta}(\ell)\|_\infty\,d\theta \ge \int_{Q_\ell} \|\theta - \widehat{\theta}(\ell)\|_\infty\,d\theta = \frac{d}{2(d+1)} v_\ell^{1 + 1/d}$.
- If $\widehat{G}(\ell) \ne G_0$, $\int_{R_\ell} 1\,d\theta = v_\ell \ge \frac{d}{2(d+1)} v_\ell^{1 + 1/d}$ because $v_\ell^{1/d} \le \rho \le 1$.

Summing over $\ell$ and applying `jensen_rpow_sum` yields $\varepsilon + \zeta \ge \frac{d}{2(d+1)}\rho M^{-1/d}$; sending $\zeta \downarrow 0$ and applying `adaptive_shannon_lower` gives $N \ge d\log_2\bigl(\frac{d}{2(d+1)}\frac{\rho}{\varepsilon}\bigr) \ge d\log_2(\frac{\rho}{4\varepsilon})$. $\square$

---

## Section 4. Threshold Necessity, Dropout, and the Uniformity Dichotomy

Why does Theorem 2 include the explicit additive term $2K\log_{2,+}(1/(L\delta_0))$? Problem 4.2(b) guarantees $e(M; M') \le L\delta$ only below a threshold $\delta_0$, which Problem 4.3 omits from $(m, K, \lambda, L, \rho)$. We prove that without controlling $\delta_0$, no finite bound depending only on $(m, K, \lambda, L, \rho)$ can exist even at fixed error $\varepsilon = 1/4$.

### Theorem 4 (Sharp 3-Variable Discrete Parabolic Threshold Lower Bound and Dropout/Vacuity)

1. **(Sharp subclass threshold lower bound, zero $\log\log$ loss):** Fix the 3-variable skeleton $\mathbf{C} = \mathbf{Z} = \{X, Y, W\}$, $\mathbf{O} = \emptyset$, $\lambda = 0.1$, and utility gap
   $$g(0, y, w) = -1, \qquad g(1, y, w) = -1 + \frac{4}{3}y + \frac{2}{3}w.$$
   For every $\delta_0 \in (0, 10^{-4}]$, set $h_t := 4\sqrt{\delta_0}$, $J := \lfloor 0.30 / h_t \rfloor + 1$, $t_j := 0.50 + j h_t$, $w_j := 0.50 + 0.20\, t_j^2$ ($0 \le j < J$), and define the compact semialgebraic class $\mathcal{N}_{\delta_0} := B \cup \{M_j^{(0)}, M_j^{(1)} : 0 \le j < J\} \subset \mathcal{M}(\mathsf{s}, 0.1)$, where:
   - $B := \{(G_0, (p_X, p_Y, p_W)) : (p_X, p_Y, p_W) \in [0.25, 0.35]^3\}$ (empty graph $G_0$, richness $\rho = 0.1$),
   - $M_j^{(0)} := (G_0, (0.4, t_j, w_j))$,
   - $M_j^{(1)} := (G_1, (0.4, 0.15, t_j, w_j + \delta_0))$ (graph $G_1: X \to Y$, with $b_0 = 0.15, b_1 = t_j$).

   Then with fixed $(m, K, \lambda, L, \rho) = (3, 4, 0.1, 12, 0.1)$, $\mathcal{N}_{\delta_0}$ satisfies Problem 4.2(a)–(b) within $\mathcal{N}_{\delta_0}$ for all $\delta < \delta_0 / 12$, yet every adaptive strategy (deterministic or randomized) achieving minimax expected error $\le 1/4$ satisfies
   $$N_{\mathrm{adapt}}(1/4) \;\ge\; \log_2\!\left(\frac{J}{4} + 1\right) \;=\; \frac{1}{2}\log_2\!\left(\frac{1}{\delta_0}\right) - O(1).$$
2. **(Ambient recovery & 2-variable dropout / vacuity):**
   - On $\mathbf{C} = \mathbf{Z} = \{X, Y\}$, $\mathbf{O} = \emptyset$, $g(1,1) = +1$ and $g = -1$ elsewhere, (M1)–(M6) hold for every $\lambda \in (0, 1/3]$, yet $\Delta_M(\sigma)$ is identically independent of $b_0 = P_M(Y=1 \mid X=0)$ on $X \to Y$ (Lean: `twoVar_delta_indep_b0`). Moreover, (M1) and (M4) force $\lambda \le |b_1 - b_0| \le 1 - 2\lambda$, so edge-bearing models in $\mathcal{M}(\mathsf{s}, \lambda)$ exist if and only if $\lambda \in (0, 1/3]$ (Lean: `margin_edge_vacuous`).
   - Under the stronger *ambient* reading of Problem 4.2(b) (comparing $M \in \mathcal{N}$ against all $M' \in \mathcal{M}(\mathsf{s}, \lambda)$), Mike Musty's 5-variable edge-strength pinning family (`#77`) shows that the same logarithmic threshold necessity $N_{\mathrm{adapt}}(0.10) = \Omega(\log(1/\tau))$ persists even against all ambient rivals. Thus, under either reading, uniform polynomiality in $(K, 1/\lambda, L, 1/\rho)$ holds if and only if $\delta_0$ is controlled (e.g., $\delta_0 \ge 1/L$ or $\delta_0 \ge \exp(-\mathrm{poly}(K, 1/\lambda, L, 1/\rho))$).

*Proof of Part (1).*
- **Margins:** `threeVar_margins` verifies (M2), (M3), (M6) at $\lambda = 0.1$ ($|g| \ge 1/3 > 0.1$). Every CPT entry lies in $[0.15, 0.80] \subset [0.1, 0.9]$, and in $M_j^{(1)}$ the edge strength is $|b_1 - b_0| = t_j - 0.15 \ge 0.35 > 0.1$, verifying (M1) and (M4).
- **Exact transform and $L = 12$ recovery for $\delta < \delta_0 / 12$:** By `threeVar_deltaG0_formula` and `threeVar_deltaG1_eq_G0`, for every profile $(f_X, f_Y, f_W)$,
  $$\Delta_{G_0}(p_X, p_Y, p_W) = -1 + f_X(p_X)\Bigl(\frac{4}{3}f_Y(p_Y) + \frac{2}{3}f_W(p_W)\Bigr) = \Delta_{G_1}(p_X, b_0, p_Y, p_W).$$
  Note that if two models differ on some profile $\sigma$ by $|\Delta_1(\sigma) - \Delta_2(\sigma)| = d > 0$, mixing $\sigma$ with the opposite-sign hard anchor $\mathrm{do}(X=1, Y=1, W=1)$ ($g=+1$) or $\mathrm{do}(X=0, Y=0, W=0)$ ($g=-1$) at weight $q = |m|/(1 + |m|)$ (where $m = (\Delta_1 + \Delta_2)/2 \in [-1, 1]$) creates opposite scores $\pm (1-q)d/2$ of magnitude $\ge d/4$, forcing any shared policy to incur regret $\ge d/8$. Evaluating on the three direct profiles:
  - $\mathrm{do}(Y=1, W=1)$ gives $\Delta = 2 p_X - 1$ (slope $2$, hence $|p_X - p_X'| \le 4\delta$),
  - $\mathrm{do}(X=1, W=0)$ gives $\Delta = -1 + \frac{4}{3}p_Y$ (slope $4/3$, hence $|p_Y - p_Y'| \le 6\delta$),
  - $\mathrm{do}(X=1, Y=0)$ gives $\Delta = -1 + \frac{2}{3}p_W$ (slope $2/3$, hence $|p_W - p_W'| \le 12\delta$).

  Therefore, for $\delta < \delta_0/12$: (i) $M_j^{(0)}$ and $M_j^{(1)}$ have $|p_W - p_W'| = \delta_0 > 12\delta$, so cannot share a $\delta$-optimal policy; (ii) distinct indices $j \ne j'$ have $|t_j - t_{j'}| \ge 4\sqrt{\delta_0} \gg 6\delta$; (iii) $B$ has $p_X \le 0.35$ vs. $0.40$ ($0.05 \gg 4\delta$); (iv) within $B$ (same graph $G_0$), $e(M; M') \le 12\delta$. Thus Problem 4.2(a)–(b) holds on $\mathcal{N}_{\delta_0}$ with $L = 12$ for all $\delta < \delta_0 / 12$.
- **Affine 2-pair separation and tree lower bound:** Fix the deterministic binary tie rule $\pi(\sigma) = \mathbf{1}\{\Delta_M(\sigma) > 0\}$. At fixed $p_X = 0.4$, `threeVar_delta_affine` proves that every profile — and hence every mixture $\sigma \in \Sigma(\mathbf{C})$ — evaluates an affine function $L_\sigma(y, w) = \alpha y + \beta w + \gamma$ of $(y, w)$ on both $M_j^{(0)} = (t_j, w_j)$ and $M_j^{(1)} = (t_j, w_j + \delta_0)$. By `parabola_affine_separates_le_two`, any affine sign test $L_\sigma > 0$ separates **at most $2$** pairs $(M_j^{(0)}, M_j^{(1)})$: after normalizing by $\beta \ne 0$ and completing the square around $s_0 = -\frac{5}{2}(\alpha/\beta)$, any two distinct separated indices on the same side of $s_0$ satisfy
  $$\frac{1}{5}\bigl|(t_a - s_0)^2 - (t_b - s_0)^2\bigr| \;\ge\; \frac{1}{5}(t_a - t_b)^2 \;\ge\; \frac{1}{5}(16\delta_0) = 3.2\,\delta_0 > \delta_0,$$
  contradicting the vertical strip width $\delta_0$.

  Place the uniform prior over the $2J$ models $\{M_j^{(0)}, M_j^{(1)}\}$. By Yao's principle, any randomized adaptive $N$-query strategy of minimax expected error $\le 1/4$ yields (up to $\zeta \downarrow 0$) a deterministic depth-$N$ binary tree $T$ whose internal nodes each separate $\le 2$ pairs. By `pairTree_separates_card_le`, $T$ separates at most $2(2^N - 1)$ pairs. Every unseparated pair lands at a single leaf, where the predicted graph misses at least one of $\{G_0, G_1\}$, contributing error $\ge 1$ per unseparated pair. Hence expected error is at least $\frac{J - 2(2^N - 1)}{2J}$; bounding this by $1/4$ forces $J \le 4(2^N - 1)$ (`threshold_tree_lower`), i.e., $N \ge \log_2(J/4 + 1) = \frac{1}{2}\log_2(1/\delta_0) - O(1)$. $\square$

---

## Section 5. Non-Adaptive Query Complexity and Exponential Separation

### Theorem 5 (Non-Adaptive Query Complexity: $\Theta(1/\varepsilon)$)

Let $\mathcal{N} \subseteq \mathcal{M}(\mathsf{s}, \lambda)$ satisfy the hypotheses of Problem 4.3 with richness box $B \subset \mathcal{N}_{G_0}$ of dimension $d = K(G_0)$ and side $\rho > 0$, and let $b := \max_i 2^{|\mathrm{Pa}_{G_0}(C_i)|} \ge K(G_0)/m$.
1. **(Lower bound)** For every $\varepsilon > 0$, $N_{\mathrm{non\text{-}adapt}}(\varepsilon) \ge \frac{\rho}{4\varepsilon} - 1$; and for every $\varepsilon \in (0, \rho/8)$,
   $$N_{\mathrm{non\text{-}adapt}}(\varepsilon) \;\ge\; \max\!\left(\frac{\rho}{4\varepsilon} - 1,\; \frac{b\rho}{4 e\,\varepsilon}\right) \;\ge\; \max\!\left(\frac{\rho}{4\varepsilon} - 1,\; \frac{K(G_0)\,\rho}{4 e m\,\varepsilon}\right).$$
2. **(Upper bound)** For every $\varepsilon \in (0, L\delta_0]$ (all $\varepsilon \in (0, 1]$ under $\delta_0 \ge 1/L$),
   $$N_{\mathrm{non\text{-}adapt}}(\varepsilon) \;\le\; (1 + |\mathbf{O}|)\,4^m \left\lceil \frac{64 \cdot 6^m L}{\lambda^2 \varepsilon} \right\rceil \;=\; O_{m, K, \lambda, L}\!\left(\frac{1}{\varepsilon}\right).$$
3. **(Exponential separation)** As $\varepsilon \to 0$,
   $$\frac{N_{\mathrm{non\text{-}adapt}}(\varepsilon)}{N_{\mathrm{adapt}}(\varepsilon)} \;=\; \Omega\!\left(\frac{\max(1, K(G_0)/m)\,\rho}{K\,\varepsilon\log(1/\varepsilon)}\right) \;\longrightarrow\; \infty.$$

*Proof.* **(1) Lower bound.** For every profile $\sigma_j$, $P_{(G_0, \theta)}(c; \sigma_j)$ contains at most one entry of the CPT block $\theta^{(i)}$ of each variable $C_i$, linearly. Hence every query $(\sigma_t, \mathbf{O}'_t, w_t)$ is affine in each block $\theta^{(i)}$ when all other blocks are fixed.
- *1D slice:* Fixing all coordinates except $\theta_1 \in [a_1, a_1 + \rho]$, Yao's principle gives $N$ affine sign tests partitioning $(a_1, a_1 + \rho)$ into $M \le N + 1$ open intervals of lengths $\ell_k$ ($\sum \ell_k = \rho$), suffering expected error $\ge \frac{1}{\rho}\sum_k \ell_k^2/4$. Applying `one_d_nonadapt_lower` yields $N \ge \frac{\rho}{4\varepsilon} - 1$.
- *Block-affine hyperplane arrangement:* Fixing all coordinates outside the largest block $\theta^{(i^*)}$ of dimension $b \ge K(G_0)/m$, the Schläfli–Buck theorem [Buc43] bounds the number of constant-transcript open cells by $M \le \sum_{j=0}^b \binom{N}{j}$. If $N < b$, then $M < 2^b$ and Theorem 3's rearrangement bound gives $\varepsilon + \zeta \ge \frac{b}{2(b+1)}\rho \cdot 2^{-1} \ge \frac{\rho}{8}$, contradicting $\varepsilon < \rho/8$. Hence $N \ge b$, and `binomial_prefix_le_exp_pow` gives $M \le (e N / b)^b$. Substituting into Theorem 3's rearrangement bound yields $\varepsilon + \zeta \ge \frac{1}{4}\rho \cdot \frac{b}{eN}$; sending $\zeta \downarrow 0$ gives $N \ge \frac{b\rho}{4 e \varepsilon}$.

**(2) Upper bound.** Set $J := \lceil \frac{32 \cdot 6^m L}{\lambda^2 \varepsilon} \rceil$ (mesh $h = 1/J$) and issue, for every channel $c \in \mathcal{C}_1$ and every profile $\sigma \in \mathsf{Prof}(\mathbf{C})$, the $2J - 1 < 2J$ non-adaptive exact rational-weight queries testing $s_c(\Delta_{M^*}^c(\sigma))$ against $z_k = -1 + k/J$ ($k = 1, \dots, 2J - 1$) via Proposition 1.4(1). An interior response in $(0, 1)$ reveals $s_c(\Delta_{M^*}^c(\sigma))$ exactly; otherwise the monotone binary responses locate $s_c(\Delta_{M^*}^c(\sigma))$ in an interval of width $h$, so the midpoint $\hat{s}$ has $|\hat{s} - s_c(\Delta_{M^*}^c(\sigma))| \le h/2$, and inverting $s_c$ gives $|\hat{y} - \Delta_{M^*}^c(\sigma)| \le \frac{4}{\lambda}\cdot\frac{h}{2} = \frac{2h}{\lambda} \le \frac{\lambda \varepsilon}{16 \cdot 6^m L}$. Picking any $\widehat{M} \in \mathcal{N}$ matching all estimates within $\frac{2h}{\lambda}$ gives $\eta_1 \le \frac{\lambda\varepsilon}{8 \cdot 6^m L}$, hence $\widehat{M} \in I_{\varepsilon/(2L)}(M^*)$ by Proposition 1.3(1), hence $e(M^*; \widehat{M}) \le \varepsilon/2 < \varepsilon$. Part (3) combines (1) with Theorem 2. $\square$

---

## Section 6. The Depth-$m$ Chain Dichotomy

### Theorem 6 (Exponential Stability Blow-Up vs. Zero-Compounding Extraction)

Fix $\mathbf{C} = \{C_0, \dots, C_{m-1}\}$ ($m \ge 2$), $\mathbf{O} = \emptyset$, $\mathbf{Z} = \{C_0\}$, and $g(0) = -1, g(1) = +1$ (see Remark 6.1 for general unbalanced $g(0) < 0 < g(1)$). Let $\mathcal{N}_{\mathrm{chain}}(\lambda)$ be the class of all permutation chains $C_{\pi(m-1)} \to \dots \to C_{\pi(1)} \to C_0$ ($\pi \in S_{\{1, \dots, m-1\}}$) in $\mathcal{M}(\mathsf{s}, \lambda)$ ($K = 2m - 1$, nonempty iff $\lambda \in (0, 1/3]$).
1. **(Exponential stability blow-up):** On any subset of $\mathcal{N}_{\mathrm{chain}}(\lambda)$ containing a chain with edge strengths $|b_j - a_j| \in [\lambda, 2\lambda]$ and a nontrivial root-marginal interval $[p_0, p_1]$, every profile $\sigma \in \mathsf{Prof}(\mathbf{C})$ satisfies $|\Delta_M(\sigma; p) - \Delta_M(\sigma; p')| \le 2(2\lambda)^{m-1}|p - p'|$, forcing $L \ge \frac{1}{2}(2\lambda)^{-(m-1)}$ (Lean: `chainDelta_lipschitz`, `chain_forces_large_L`).
2. **(Zero-compounding polynomial-time extraction):** There is an explicit polynomial-time deterministic adaptive algorithm that recovers the exact permutation $\pi$ and all $2m - 1$ CPT parameters of any $M^* \in \mathcal{N}_{\mathrm{chain}}(\lambda)$ to error $\le \varepsilon$ under arbitrary $\delta = 0$ ties using at most
   $$(2m - 1)\left\lceil \log_2\!\left(\frac{1}{\varepsilon}\right) \right\rceil + 2m \lceil \log_2 m \rceil + m$$
   valid rational-weight queries — with **zero dependence on $\lambda$ or $L$** and bit-length $O(m\log(1/\lambda) + \log(1/\varepsilon))$.

*Proof.* **(1)** Under any profile with no hard intervention, $q_j = a_j + (b_j - a_j)q_{j+1}$ (or $1 - a_j - (b_j - a_j)q_{j+1}$ under $\mathrm{neg}$), so $|q_0(p) - q_0(p')| = \bigl(\prod_{j=0}^{m-2}|b_j - a_j|\bigr)|p - p'| \le (2\lambda)^{m-1}|p - p'|$ (`chainQ_lipschitz`), and any hard intervention makes $\Delta_M$ constant in $p$. Multiplying by $2$ gives `chainDelta_lipschitz`, and perturbing $p$ across $[p_0, p_1]$ forces $1 \le 2L(2\lambda)^{m-1}$ (`chain_forces_large_L`).

**(2)** Discover vertices outward from $v_0 := C_0$. Given $v_0, \dots, v_k$ ($0 \le k \le m - 2$) and remaining set $R_k = \mathbf{C} \setminus \{v_0, \dots, v_k\}$ containing the unknown parent $v_{k+1}$ of $v_k$, let $c_1^{(k+1)} := 2\prod_{j=0}^k (b_j - a_j)$; by (M4), $|c_1^{(k+1)}| \ge 2\lambda^{k+1}$.

- **Stage A (Tie-free binary search for $v_{k+1}$ and $\mathrm{sign}(c_1^{(k+1)})$):** For any $S \subseteq R_k$, let $\sigma_1$ keep $v_0, \dots, v_k$ at $\mathrm{id}$ and set $\mathrm{do}(S = 1, R_k \setminus S = 0)$, and let $\sigma_0$ set $\mathrm{neg}(v_0)$, keep $v_1, \dots, v_k$ at $\mathrm{id}$, and set $\mathrm{do}(R_k = 0)$. Then $\Delta_M(\frac{1}{2}\sigma_1 + \frac{1}{2}\sigma_0)$ equals $0$ if $v_{k+1} \notin S$, and $\frac{1}{2}c_1^{(k+1)}$ if $v_{k+1} \in S$. Pick rational $\lambda_{\mathbb{Q}} \in (0, \lambda]$ and set $\eta_k := \frac{1}{4}\lambda_{\mathbb{Q}}^{k+1}$. Query
  $$\mu_S^+ := (1 - \eta_k)\Bigl(\frac{1}{2}\sigma_1 + \frac{1}{2}\sigma_0\Bigr) + \eta_k\,\mathrm{do}(C_0 = 1), \qquad
    \mu_S^- := (1 - \eta_k)\Bigl(\frac{1}{2}\sigma_1 + \frac{1}{2}\sigma_0\Bigr) + \eta_k\,\mathrm{do}(C_0 = 0).$$
  By `stageA_tie_free`, $(1 - \eta_k)\lambda^{k+1} > \eta_k$, so zero ties occur: $(1, 0) \iff v_{k+1} \notin S$, $(1, 1) \iff (v_{k+1} \in S \wedge c_1^{(k+1)} > 0)$, and $(0, 0) \iff (v_{k+1} \in S \wedge c_1^{(k+1)} < 0)$. Halving $R_k$ identifies $v_{k+1}$ in $\le 2\lceil\log_2(m - 1 - k)\rceil$ queries, plus at most $1$ tie-free sign query on $\frac{1}{2}\sigma_1 + \frac{1}{2}\sigma_0$ at $S = \{v_{k+1}\}$ if $v_{k+1} \notin S$ on every halving step. Total across $k = 0, \dots, m - 2$: at most $2m\lceil\log_2 m\rceil + m$ queries.
- **Stage B (Exact denominator-canceling dyadic bisection):** For each $k \in \{0, \dots, m-1\}$ and parent assignment $x \in \{0, 1\}$ (empty if $k = m-1$), fixing all ancestors above $v_k$ gives $\Delta = c_0^{(k)} + c_1^{(k)} p$ with known sign $s_k = \mathrm{sign}(c_1^{(k)})$. For any dyadic rational $\tau \in [0, 1]$:
  - If $k \ge 1$, the 3-profile mixture $\sigma_\tau := \frac{1}{2}\sigma_{\mathrm{id}} + \frac{1-\tau}{2}\sigma_{\mathrm{do}(v_k=0),\mathrm{neg}(v_0)} + \frac{\tau}{2}\sigma_{\mathrm{do}(v_k=1),\mathrm{neg}(v_0)}$ satisfies $\Delta_M(\sigma_\tau) = \frac{1}{2}c_1^{(k)}(p - \tau)$ identically (`stageB_diff_cancellation`).
  - If $k = 0$, $\sigma_\tau := \frac{1}{2}\sigma_{\mathrm{id}} + \frac{1-\tau}{2}\mathrm{do}(v_0=1) + \frac{\tau}{2}\mathrm{do}(v_0=0)$ satisfies $\Delta_M(\sigma_\tau) = p - \tau$.

  Thus $\operatorname{sign}(\Delta_M(\sigma_\tau)) = s_k \operatorname{sign}(p - \tau)$ with zero dependence on $c_0^{(k)}$ or $|c_1^{(k)}|$. Dyadic bisection takes at most $\lceil \log_2(1/\varepsilon) \rceil$ queries per parameter (stopping immediately on any interior tie response), giving total budget $(2m - 1)\lceil \log_2(1/\varepsilon)\rceil + 2m\lceil \log_2 m \rceil + m$. $\square$

### Remark 6.1 (General unbalanced utility $g(0) < 0 < g(1)$)

When $s_g := g(0) + g(1) \ne 0$, negating $v_0$ yields $\Delta(\sigma_{\mathrm{neg}(v_0)}) = s_g - \Delta(\sigma)$, so the 3-profile core evaluates to $\frac{1}{2}s_g + \frac{1}{2}c_1^{(k)}(p - \tau)$. Mixing with weight $\beta = |s_g|/(|s_g| + 2|g_{\mathrm{opp}}|)$ against the opposite-sign hard endpoint ($\mathrm{do}(C_0 = 0)$ if $s_g > 0$, $\mathrm{do}(C_0 = 1)$ if $s_g < 0$) cancels $\frac{1}{2}s_g$ identically (`stageB_unbalanced_cancellation_nonneg`, `stageB_unbalanced_cancellation_neg`), preserving the exact query budget.

---

## References

- **[RE24]** J. Richens and T. Everitt, *Robust agents learn causal world models*, ICLR 2024, `arXiv:2402.10877`.
- **[EGS05]** F. Eberhardt, C. Glymour, and R. Scheines, *On the number of experiments sufficient and in the worst case necessary to identify all causal relations among $N$ variables*, UAI 2005, pp. 178–184.
- **[GT01]** S. A. Goreinov and E. E. Tyrtyshnikov, *The maximum-volume concept in approximation by low-rank matrices*, Contemporary Mathematics **280**, AMS, 2001, pp. 47–51.
- **[Buc43]** R. C. Buck, *Partition of space*, Amer. Math. Monthly **50** (1943), no. 9, pp. 541–544.
- **[CN08]** R. M. Castro and R. D. Nowak, *Minimax bounds for active learning*, IEEE Trans. Inform. Theory **54** (2008), no. 5, pp. 2339–2353.
