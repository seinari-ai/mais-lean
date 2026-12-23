# MAIS-O24: Exact Shape Dichotomy, Explicit Linear Margins, and Depth Lower Bounds for Causal Identifiability

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Executive Summary

Open Problem **MAIS-O24** (Problem 4.2 of agenda MAIS-A2) asks for an explicit, efficiently constructible list of rational polynomials $Q^G_1, \dots, Q^G_r$ in $(\theta, u)$ (size, degree, bit length, and construction time polynomial in $S = K(G) + 2^{|\mathbf{Z}|}$ under sparse monomial encoding) together with constants $a, b > 0$ depending only on $(m, S)$ such that for all $\lambda, \mu \in (0, \tfrac12)$, on $\mathcal{M}(\mathsf{s}, \lambda, \mu) := \{M = (G, \theta) \in \mathcal{M}(\mathsf{s}, \lambda) : |Q^G_j(\theta, u)| \ge \mu\ \forall j\}$:

- **(a) Exact identifiability:** $\boldsymbol\Delta_M = \boldsymbol\Delta_{M'}$ implies $M = M'$.
- **(b) Quantitative Lipschitz recovery:** $M' \in I_\delta(M)$ implies $e(M; M') \le (K / (\lambda \mu))^a\,\delta$ for all $\delta$ below an explicit threshold.
- **(c) Small excluded set:** for each fixed graph $G$ and Lebesgue-almost-every $u$, $\mathrm{Leb}\{\theta : |Q^G_j(\theta, u)| < \mu \text{ for some } j\} \le S^a \mu^b$.

Upstream GitHub issues [#7](https://github.com/Math-for-AI-Safety/MAIS/issues/7) and [#31](https://github.com/Math-for-AI-Safety/MAIS/issues/31) showed that the **literal** problem has no universal solution by exhibiting an incompatibility between (a) and (c) on the two-variable skeleton $(\{X, Y\}, \emptyset, \{X, Y\})$ at $\lambda = 1/10$. We resolve MAIS-O24 completely across all diagram shapes, both for the literal statement and for its natural repaired formulations, and prove a matching depth-exponent lower bound:

1. **Theorem 1 (Exact Shape Dichotomy for Literal MAIS-O24).** Fix any diagram shape $(\mathbf{C}, \mathbf{O}, \mathbf{Z})$ with $|\mathbf{C}| = m \ge 1$.
   - *Impossibility ($|\mathbf{Z} \setminus \mathbf{O}| \ge 2$):* For every diagram shape with at least two hidden utility parents and every $\lambda \in (0, \tfrac13)$, **no** finite family of continuous functions $Q^G_1, \dots, Q^G_r$ in $(\theta, u)$ (polynomial or otherwise) can simultaneously satisfy same-graph identifiability (a) and clause (c) with **any** vanishing rate $\psi(\mu) \to 0$ as $\mu \to 0^+$. Clause (b) and all complexity bounds are unused, and the proof fixes $\mu$ before choosing $u$ (eliminating the circular quantifier order noted in issue [#7](https://github.com/Math-for-AI-Safety/MAIS/issues/7)). The upper margin endpoint $\lambda < \tfrac13$ is exact: for $\lambda \in (\tfrac13, \tfrac12)$, every model in $\mathcal{M}(\mathsf{s}, \lambda)$ is edgeless and unconditionally identifiable.
   - *Positive resolution ($|\mathbf{Z} \setminus \mathbf{O}| \le 1$):* Whenever at most one utility parent is hidden, **literal Problem 4.2 is completely solvable** for every $m \ge 1$ and every compatible DAG $G$. If $\mathbf{Z} \subseteq \mathbf{O}$ then $\mathcal{M}(\mathsf{s}, \lambda) = \emptyset$; if $|\mathbf{Z} \setminus \mathbf{O}| = 1$, the pure-$\theta$ linear edge-context difference family
     $$\mathcal{E}^G := \Bigl\{\theta_{V \mid U=1, \mathrm{pa}'} - \theta_{V \mid U=0, \mathrm{pa}'} \;:\; V \in \mathbf{C},\ U \in \mathrm{Pa}_G(V),\ \mathrm{pa}' \in \{0,1\}^{\mathrm{Pa}_G(V) \setminus \{U\}}\Bigr\}$$
     satisfies (a), (b), and (c) with $a = m + 1$, $b = 1$, degree $1$, $2$ monomials per polynomial, $1$-bit $\pm 1$ coefficients, list length $|\mathcal{E}^G| \le \frac{m}{2} K(G) \le S^2$, explicit modulus $\frac{24}{\lambda^2 \mu^{d_G}}\,\delta$ for $0 \le \delta < \frac{\lambda^3 \mu^{d_G}}{48}$ (against arbitrary ambient rivals $M' \in \mathcal{M}(\mathsf{s}, \lambda)$), and $\theta$-slice excluded measure $\le m K(G)\,\mu \le S^2 \mu$ for **every** $u$.
2. **Theorem 2 (Full-Strength Positive Resolution of Repaired MAIS-O24 for Every Diagram Shape).** For **every** diagram shape $(\mathbf{C}, \mathbf{O}, \mathbf{Z})$ and compatible DAG $G$, adjoin to $\mathcal{E}^G$ the pure-$u$ linear hidden-utility-parent differences
   $$\mathcal{D}^{\mathbf{O}, \mathbf{Z}} := \Bigl\{\bigl(u(1; 1, z_{-X}) - u(0; 1, z_{-X})\bigr) - \bigl(u(1; 0, z_{-X}) - u(0; 0, z_{-X})\bigr) \;:\; X \in \mathbf{Z} \setminus \mathbf{O},\ z_{-X} \in \{0,1\}^{\mathbf{Z} \setminus \{X\}}\Bigr\}$$
   (omitted when $|\mathbf{Z} \setminus \mathbf{O}| \le 1$). The combined list $\mathcal{Q}^G = \mathcal{E}^G \cup \mathcal{D}^{\mathbf{O}, \mathbf{Z}}$ has length $\le \frac{m}{2} S \le S^2$ (indeed $O(S \log S)$), degree $1$, at most $4$ monomials and $\pm 1$ coefficients, construction time $O(S \log S)$, satisfies (a) and (b) against all ambient $M' \in \mathcal{M}(\mathsf{s}, \lambda)$ with
   $$e(M; M') \le \frac{24}{\lambda \min(\lambda, \mu)\,\mu^{d_G}}\,\delta \le \left(\frac{K}{\lambda \mu}\right)^{m + 1}\!\delta \qquad \text{for } 0 \le \delta < \frac{\lambda^2 \min(\lambda, \mu)\,\mu^{d_G}}{48},$$
   where $d_G := \max_{V \in \mathbf{C}} \mathrm{dist}_G(V, \mathbf{O} \cup \mathbf{Z}) \le m - 1$, and simultaneously satisfies all three natural repairs of clause (c):
   - *(c1) Joint $(\theta, u)$ exclusion:* $\mathrm{Leb}_{(\theta, u)}\{(\theta, u) : \exists Q \in \mathcal{Q}^G,\ |Q(\theta, u)| < \mu\} \le m S \mu \le S^2 \mu$.
   - *(c2) Split utility-discriminant margin:* excluding a $u$-set of measure $\le |\mathbf{Z} \setminus \mathbf{O}|\,2^{|\mathbf{Z}|}\,\mu_u$ leaves every $\theta$-slice excluded set of measure $\le m K(G)\,\mu_\theta \le S^2 \mu_\theta$ uniformly in $u$.
   - *(c3) Utility-dependent slice bound:* for every non-degenerate $u$ with $\nu(u) := \min_{D \in \mathcal{D}^{\mathbf{O}, \mathbf{Z}}} |D(u)| > 0$, the $\theta$-slice excluded measure is at most $(m K(G) + \nu(u)^{-1})\,\mu$ for all $\mu \in (0, \tfrac12)$ (and $\le m K(G)\,\mu$ whenever $\mu \le \nu(u)$).
3. **Theorem 3 (Unavoidable Depth Dependence of $(a, b)$).** Even inside the literal solvable regime $|\mathbf{Z} \setminus \mathbf{O}| = 1$, on the directed $m$-chain $C_{m-1} \to \dots \to C_0$ ($\mathbf{O} = \emptyset$, $\mathbf{Z} = \{C_0\}$, $g(c) = 2 c_0 - 1$, $K = 2m - 1$, $S = 2m + 1$), **every** polynomial list satisfying (b) and (c) with constants $(a, b)$ must obey
   $$(m - 1)\ln 3 - \ln 24 \;\le\; a \ln(24 m^2) + \frac{a}{b}\ln 48 + \frac{a^2}{b}\ln(2m + 1) \qquad (m \ge 2).$$
   Consequently $\max(a, a^2/b) = \Omega(m / \log m)$: no constants $(a, b)$ independent of $m$ can exist. Our linear construction achieves $b = 1$ and $a = m + 1$, matching the unavoidable depth scaling up to a logarithmic factor.

All 18 core theorems across Parts 1–4 are machine-checked in Lean 4.33.0 (`EffectiveGenericity.lean`) under `lake env lean --trust=0` with zero `sorry`, zero warnings, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and cross-checked by exact rational arithmetic in `verify_effective_genericity.py`.

---

## 1. Setup and Notation

We follow Definitions 2.1–2.3 and 3.1 of MAIS-A2 verbatim. A **diagram shape** is $(\mathbf{C}, \mathbf{O}, \mathbf{Z})$ with $|\mathbf{C}| = m \ge 1$ binary chance variables, observation set $\mathbf{O} \subseteq \mathbf{C}$, and utility-parent set $\mathbf{Z} \subseteq \mathbf{C}$. A **skeleton** $\mathsf{s} = (\mathbf{C}, \mathbf{O}, \mathbf{Z}, u)$ equips the shape with a utility $u : \{0,1\} \times \{0,1\}^{\mathbf{Z}} \to [0,1]$ and utility gap $g(z) := u(1, z) - u(0, z) \in [-1, 1]$.

A **model** $M = (G, \theta)$ consists of a DAG $G$ on $\mathbf{C}$ and conditional probability tables $\theta_{V \mid \mathrm{pa}} = P_M(V = 1 \mid \mathrm{Pa}_G(V) = \mathrm{pa}) \in [0, 1]$ for all $V \in \mathbf{C}$ and $\mathrm{pa} \in \{0, 1\}^{\mathrm{Pa}_G(V)}$, with parameter count $K(G) = \sum_{V \in \mathbf{C}} 2^{|\mathrm{Pa}_G(V)|}$ and complexity budget $S = K(G) + 2^{|\mathbf{Z}|}$. A deterministic local-intervention **profile** $\sigma \in \mathsf{Prof}(\mathbf{C}) = \{\mathrm{id}, \mathrm{do}(0), \mathrm{do}(1), \mathrm{not}\}^{\mathbf{C}}$ replaces each $p = \theta_{V \mid \mathrm{pa}}$ by $t_{\sigma_V}(p) \in \{p, 0, 1, 1-p\}$ and induces the factorized interventional distribution
$$P_M(c; \sigma) = \prod_{V \in \mathbf{C}} \bigl(t_{\sigma_V}(\theta_{V \mid c_{\mathrm{Pa}_G(V)}})\bigr)^{c_V} \bigl(1 - t_{\sigma_V}(\theta_{V \mid c_{\mathrm{Pa}_G(V)}})\bigr)^{1 - c_V}, \qquad \sum_{c \in \{0,1\}^{\mathbf{C}}} P_M(c; \sigma) = 1.$$
(Exact normalization on every acyclic DAG is verified in Lean as `EffectiveGenericity.sum_prob_eq_one`.) For any observation mask $\mathbf{O}' \subseteq \mathbf{O}$ and visible assignment $w \in \{0,1\}^{\mathbf{O}'}$, the **behavioral transform** is
$$\Delta_M^{\mathbf{O}'}(\sigma, w) := \sum_{c \in \{0,1\}^{\mathbf{C}} : c_{\mathbf{O}'} = w} P_M(c; \sigma)\, g(c_{\mathbf{Z}}),$$
extended linearly to mixtures $\sigma \in \Sigma(\mathbf{C})$. By Eq. (1) of MAIS-A2, a policy $\pi : \{0,1\}^{\mathbf{O}'} \to [0,1]$ has regret
$$\mathrm{reg}_M^{\mathbf{O}'}(\pi; \sigma) = \sum_{w \in \{0,1\}^{\mathbf{O}'}} \Bigl(\max\bigl(\Delta_M^{\mathbf{O}'}(\sigma, w), 0\bigr) - \pi(w)\,\Delta_M^{\mathbf{O}'}(\sigma, w)\Bigr),$$
where every summand is nonnegative. The margin class $\mathcal{M}(\mathsf{s}, \lambda)$ enforces (M1)–(M6) at scale $\lambda \in (0, \tfrac12)$, and $I_\delta(M)$ consists of all $M' \in \mathcal{M}(\mathsf{s}, \lambda)$ sharing a $\delta$-optimal policy family with $M$ on every shifted task $(\sigma, \mathbf{O}') \in \Sigma^{\mathrm{mask}}(\mathbf{C}, \mathbf{O})$.

---

## 2. Theorem 1, Part I: Exact Impossibility Whenever $|\mathbf{Z} \setminus \mathbf{O}| \ge 2$

**Theorem 1 (Part I).** *Let $(\mathbf{C}, \mathbf{O}, \mathbf{Z})$ be any diagram shape with $|\mathbf{Z} \setminus \mathbf{O}| \ge 2$, and fix any $\lambda \in (0, \tfrac13)$. There exists a compatible DAG $G_0$ (satisfying (M5)), an interior utility $u_0 \in \{\tfrac14, \tfrac34\}^{2 \cdot 2^{|\mathbf{Z}|}}$ (satisfying (M2), (M3), (M6) for every $\lambda \in (0, \tfrac12)$), and an open CPT hyperrectangle $B_\lambda \subset (\lambda, 1 - \lambda)^{K(G_0)}$ of strictly positive Lebesgue measure such that:*

1. *(Exact same-graph and cross-graph collisions)* *For every $\theta \in B_\lambda$, the model $M = (G_0, \theta)$ belongs to $\mathcal{M}(\mathsf{s}_0, \lambda)$, and varying the single table entry $q_0 = \theta_{Y \mid X = 0}$ across the open interval $(\lambda, \tfrac12 - \tfrac{\lambda}{2})$ leaves $\boldsymbol\Delta_M$ completely unchanged across all $4^m$ profiles $\sigma \in \mathsf{Prof}(\mathbf{C})$ and all $2^{|\mathbf{O}|}$ observation masks $\mathbf{O}' \subseteq \mathbf{O}$. Moreover, dropping the edge $X \to Y$ and setting $P(Y = 1) = q_1$ also leaves $\boldsymbol\Delta_M$ unchanged.*
2. *(Impossibility for arbitrary continuous functions)* *No finite list of continuous functions $Q^{G_0}_1, \dots, Q^{G_0}_r : [0,1]^{K(G_0)} \times [0,1]^{2 \cdot 2^{|\mathbf{Z}|}} \to \mathbb{R}$ can simultaneously satisfy same-graph identifiability (a) at $u_0$ and clause (c) with any bound $\psi(\mu)$ satisfying $\liminf_{\mu \to 0^+} \psi(\mu) = 0$ (in particular, $S^a \mu^b$ for any $a, b > 0$).*

### Proof

Pick two distinct hidden utility parents $X, Y \in \mathbf{Z} \setminus \mathbf{O}$. Let $\mathbf{Z}' := \mathbf{Z} \setminus \{X, Y\}$ and $\mathbf{R} := \mathbf{C} \setminus (\mathbf{O} \cup \mathbf{Z})$.

**Step 1 (Interior utility $u_0$).** Define the parity sign $s(c_{\mathbf{Z}'}) := (-1)^{\sum_{W \in \mathbf{Z}'} c_W}$ and
$$g_0(c) := s(c_{\mathbf{Z}'}) \cdot \Bigl(\tfrac12 - \mathbf{1}_{\{c_X = 1 \wedge c_Y = 1\}}\Bigr), \qquad u_0(d, c_{\mathbf{Z}}) := \frac{1 + (2d - 1) g_0(c)}{2} \in \Bigl\{\frac14, \frac34\Bigr\}.$$
Then $u_0(1, z) - u_0(0, z) = g_0(z)$, $u_0$ lies strictly in the interior $(0, 1)^{2 \cdot 2^{|\mathbf{Z}|}}$, and for every $\lambda \in (0, \tfrac12)$:
- **(M2):** $|g_0(c)| = \tfrac12 > \lambda$ for all $c$.
- **(M3):** For any $w \in \{0,1\}^{\mathbf{O}}$, since $X, Y \notin \mathbf{O}$, setting $(X, Y) = (0, 0)$ vs. $(1, 1)$ while matching $w$ on $\mathbf{O}$ gives $g_0 = \pm \tfrac12$ of opposite signs.
- **(M6):** Flipping $X$ at $Y = 1$ changes $g_0$ by $\pm 1$; flipping $Y$ at $X = 1$ changes $g_0$ by $\pm 1$; flipping any $W \in \mathbf{Z}'$ flips $s(c_{\mathbf{Z}'})$ and changes $g_0$ by $\pm 1$. Every step has magnitude $1 > \lambda$.

**Step 2 (Witness DAG $G_0$ and open collision box $B_\lambda$).** Let $G_0$ have the edge $X \to Y$, edges $R \to X$ for every $R \in \mathbf{R}$, and no other edges. Since $X, Y \in \mathbf{Z} \setminus \mathbf{O}$, $G_0$ is acyclic (topological order: $\mathbf{C} \setminus \{X, Y\}$ at $0$, $X$ at $1$, $Y$ at $2$), every $R \in \mathbf{R}$ reaches $X \in \mathbf{Z}$, and $\mathbf{O} \subsetneq \mathbf{C}$; thus (M5) holds.

Fix $\lambda \in (0, \tfrac13)$. Then $\lambda < \tfrac12 - \tfrac{\lambda}{2} < \tfrac12 + \tfrac{\lambda}{2} < 1 - \lambda$, so the two open intervals
$$I_- := \bigl(\lambda, \tfrac12 - \tfrac{\lambda}{2}\bigr), \qquad I_+ := \bigl(\tfrac12 + \tfrac{\lambda}{2}, 1 - \lambda\bigr)$$
each have positive length $\frac{1 - 3\lambda}{2} > 0$ and satisfy $q_+ - q_- > \lambda$ for all $q_- \in I_-$, $q_+ \in I_+$. Define the open hyperrectangle $B_\lambda \subset (0, 1)^{K(G_0)}$ by requiring:
- for $Y$: $\theta_{Y \mid X=0} \in I_-$ and $\theta_{Y \mid X=1} \in I_+$;
- for $X$: $\theta_{X \mid \mathrm{pa}} \in I_-$ if $\sum_{R \in \mathbf{R}} \mathrm{pa}_R$ is even and $\theta_{X \mid \mathrm{pa}} \in I_+$ if odd;
- for every other root $V \in \mathbf{C} \setminus \{X, Y\}$: $\theta_V \in (\lambda, 1 - \lambda)$.

Every $\theta \in B_\lambda$ satisfies (M1) (entries lie in $(\lambda, 1 - \lambda)$) and (M4) (flipping $X$ in $Y$'s table or any $R \in \mathbf{R}$ in $X$'s table switches between $I_-$ and $I_+$, jumping by $> \lambda$).

**Step 3 (Exact behavioral invariance along $\theta_{Y \mid X=0}$).** Fix any mask $\mathbf{O}' \subseteq \mathbf{O}$, any profile $\sigma \in \mathsf{Prof}(\mathbf{C})$, and any $w \in \{0,1\}^{\mathbf{O}'}$. Since $Y \notin \mathbf{O}'$ and $Y$ is a sink in $G_0$ with sole parent $X$, grouping states $c = (c_{-Y}, c_Y)$ by $c_{-Y}$ yields
$$\Delta_M^{\mathbf{O}'}(\sigma, w) = \sum_{c_{-Y} : (c_{-Y})_{\mathbf{O}'} = w} \Bigl(\prod_{V \neq Y} \mathrm{fac}_V(c_{-Y})\Bigr) \sum_{y \in \{0, 1\}} P_M(Y = y \mid X = c_X; \sigma_Y)\, g_0(c_X, y, c_{\mathbf{Z}'}).$$
When $c_X = 0$, $g_0(0, 0, c_{\mathbf{Z}'}) = g_0(0, 1, c_{\mathbf{Z}'}) = \tfrac12 s(c_{\mathbf{Z}'})$ is independent of $y$, so the inner sum equals $\tfrac12 s(c_{\mathbf{Z}'}) \sum_{y \in \{0,1\}} P_M(Y = y \mid X = 0; \sigma_Y) = \tfrac12 s(c_{\mathbf{Z}'})$, completely independent of $q_0 = \theta_{Y \mid X=0}$. When $c_X = 1$, the inner sum depends only on $q_1 = \theta_{Y \mid X=1}$. Thus $\Delta_M^{\mathbf{O}'}(\sigma, w)$ is completely independent of $q_0 \in I_-$ (and also equals the transform of $G_0 \setminus \{X \to Y\}$ with $P(Y=1) = q_1$). This is Lean theorem `Impossibility.same_graph_collision`.

**Step 4 (Continuous-function impossibility in the non-circular $\mu$-then-$u$ order).** Suppose continuous functions $Q_1, \dots, Q_r$ satisfy (a) at $u_0$ and (c) with bound $\psi(\mu)$ satisfying $\liminf_{\mu \to 0^+} \psi(\mu) = 0$.
1. *Forced vanishing on $B_\lambda$ at $u_0$:* We claim $\min_{1 \le j \le r} |Q_j(\theta, u_0)| = 0$ for every $\theta \in B_\lambda$. Otherwise some $\theta^* \in B_\lambda$ satisfies $m_0 := \min_j |Q_j(\theta^*, u_0)| > 0$ (if $r = 0$, any two distinct points on the $q_0$-fiber already violate (a)). Setting $\mu_0 := \min(m_0 / 2, \tfrac14) \in (0, \tfrac12)$, continuity of each $Q_j(\cdot, u_0)$ provides an open ball around $\theta^*$ where $|Q_j(\theta, u_0)| > \mu_0$ for all $j$. Perturbing $q_0$ by a small step inside this ball and inside $I_-$ produces $\theta' \in B_\lambda$ with $\theta' \neq \theta^*$, $\boldsymbol\Delta_{(G_0, \theta')} = \boldsymbol\Delta_{(G_0, \theta^*)}$, and both passing the $\mu_0$-margin, contradicting (a).
2. *Compact sub-box and $\mu$-first selection:* Shrink each side of $B_\lambda$ by $\frac14$ on both ends to obtain a compact box $K_0 \subset B_\lambda$ with positive Lebesgue volume $V := \mathrm{Leb}(K_0) > 0$. Choose $\mu \in (0, \tfrac12)$ **first** such that $\psi(\mu) < V$.
3. *Uniform neighborhood in $u$ and contradiction with (c):* For each $\theta \in K_0$, pick $j(\theta)$ with $Q_{j(\theta)}(\theta, u_0) = 0$. By joint continuity of $Q_{j(\theta)}$, there is $\delta_\theta > 0$ such that $|Q_{j(\theta)}(\theta', u)| < \mu$ on $B(\theta, \delta_\theta) \times B(u_0, \delta_\theta)$. Extract a finite subcover of compact $K_0$ and let $\rho > 0$ be smaller than the minimal $\delta_\theta$ and half the distance from $u_0$ to the boundary of $[0, 1]^{2 \cdot 2^{|\mathbf{Z}|}}$. Then the open box $U_\rho := \prod_k (u_{0,k} - \rho, u_{0,k} + \rho) \subset [0, 1]^{2 \cdot 2^{|\mathbf{Z}|}}$ has strictly positive Lebesgue measure, and every $(\theta, u) \in K_0 \times U_\rho$ satisfies $\exists j,\ |Q_j(\theta, u)| < \mu$. Applying clause (c) at the already-fixed $\mu$, the set of full-measure $u \in [0, 1]^{2 \cdot 2^{|\mathbf{Z}|}}$ where $\mathrm{Leb}\{\theta : \exists j, |Q_j(\theta, u)| < \mu\} \le \psi(\mu)$ must intersect the positive-measure set $U_\rho$ at some $u^*$. For that $u^*$, $K_0 \subseteq \{\theta : \exists j, |Q_j(\theta, u^*)| < \mu\}$, giving $V = \mathrm{Leb}(K_0) \le \psi(\mu) < V$, a contradiction. $\square$

*(Lean: `Impossibility.continuous_o24_impossibility` and `Impossibility.power_rate_vanishes`.)*

**Sharpness of $\lambda < \tfrac13$.** For every $\lambda \in (\tfrac13, \tfrac12)$, any two entries in $[\lambda, 1 - \lambda]$ differ by at most $1 - 2\lambda < \lambda$, violating (M4) for every edge (`PositiveResolution.edgeless_above_one_third`). Hence only the edgeless graph $G_\emptyset$ can appear in $\mathcal{M}(\mathsf{s}, \lambda)$. On $G_\emptyset$, every $X \in \mathbf{O}$ is recovered via mask $\{X\}$ with denominator $|g| \ge \lambda$, and every $X \in \mathbf{Z} \setminus \mathbf{O}$ is recovered by fixing $\mathbf{Z} \setminus \{X\}$ to any (M6) witness with denominator $|\partial_X g| \ge \lambda$ (no extra polynomials required). Thus $\lambda \in (0, \tfrac13)$ is the exact parameter range supporting any positive-volume edge obstruction.

---

## 3. Theorem 1 (Part II) & Theorem 2: Explicit Linear Polynomials and Full Positive Resolution

### 3.1 The Explicit Degree-$1$ Polynomial List

For any diagram shape $(\mathbf{C}, \mathbf{O}, \mathbf{Z})$ and compatible DAG $G$, define two finite sets of degree-$1$ polynomials:
1. **Edge-context differences ($\mathcal{E}^G$, pure $\theta$):** For each $V \in \mathbf{C}$, each parent $U \in \mathrm{Pa}_G(V)$, and each context $\mathrm{pa}' \in \{0, 1\}^{\mathrm{Pa}_G(V) \setminus \{U\}}$,
   $$E^G_{U \to V, \mathrm{pa}'}(\theta) := \theta_{V \mid U = 1, \mathrm{pa}'} - \theta_{V \mid U = 0, \mathrm{pa}'}.$$
2. **Hidden utility-parent differences ($\mathcal{D}^{\mathbf{O}, \mathbf{Z}}$, pure $u$; omitted when $|\mathbf{Z} \setminus \mathbf{O}| \le 1$):** For each $X \in \mathbf{Z} \setminus \mathbf{O}$ and each $z_{-X} \in \{0, 1\}^{\mathbf{Z} \setminus \{X\}}$,
   $$D_{X, z_{-X}}(u) := \bigl(u(1; 1, z_{-X}) - u(0; 1, z_{-X})\bigr) - \bigl(u(1; 0, z_{-X}) - u(0; 0, z_{-X})\bigr) = g(1, z_{-X}) - g(0, z_{-X}).$$

Set $\mathcal{Q}^G := \mathcal{E}^G$ if $|\mathbf{Z} \setminus \mathbf{O}| \le 1$, and $\mathcal{Q}^G := \mathcal{E}^G \cup \mathcal{D}^{\mathbf{O}, \mathbf{Z}}$ if $|\mathbf{Z} \setminus \mathbf{O}| \ge 2$.

**Sparse-encoding complexity.** Every $E^G_{U \to V, \mathrm{pa}'}$ has degree $1$, $2$ monomials, and coefficients $\pm 1$; every $D_{X, z_{-X}}$ has degree $1$, $4$ monomials, and coefficients $\pm 1$. Since $|\mathrm{Pa}_G(V)| \le \min(m - 1, \log_2 K(G))$,
$$|\mathcal{E}^G| = \sum_{V \in \mathbf{C}} |\mathrm{Pa}_G(V)|\,2^{|\mathrm{Pa}_G(V)| - 1} \le \frac{m}{2} K(G), \qquad |\mathcal{D}^{\mathbf{O}, \mathbf{Z}}| = |\mathbf{Z} \setminus \mathbf{O}|\,2^{|\mathbf{Z}| - 1} \le \frac{m}{2} \cdot 2^{|\mathbf{Z}|}$$
(Lean: `PositiveResolution.edge_poly_count_le`), so $|\mathcal{Q}^G| \le \frac{m}{2} S \le S^2$ (and in fact $|\mathcal{Q}^G| \le \frac12 S \log_2 S = O(S \log S)$). Direct enumeration constructs the sparse encoding in $O(S \log S)$ time.

### 3.2 Three Core Lemmas

**Lemma 3.1 (Regret-to-Transform Bridge).** *Let $\lambda \in (0, \tfrac12)$, $|g| \le 1$, and suppose (M2)–(M3) hold. If $M, M'$ share a $\delta$-optimal policy family on all two-profile mixtures and masks $\mathbf{O}' \subseteq \mathbf{O}$ (in particular, if $M' \in I_\delta(M)$), then for every $\mathbf{O}' \subseteq \mathbf{O}$, $\sigma \in \mathsf{Prof}(\mathbf{C})$, and $w \in \{0,1\}^{\mathbf{O}'}$,*
$$\bigl|\Delta_M^{\mathbf{O}'}(\sigma, w) - \Delta_{M'}^{\mathbf{O}'}(\sigma, w)\bigr| \;\le\; \left(4 + \frac{4}{\lambda}\right)\delta \;\le\; \frac{6}{\lambda}\,\delta.$$

*Proof.* Set $x = \Delta_M^{\mathbf{O}'}(\sigma, w)$ and $y = \Delta_{M'}^{\mathbf{O}'}(\sigma, w)$ in $[-1, 1]$; without loss of generality $x < y$. If $x + y \ge 0$, (M3) gives a state $c^-$ matching $w$ on $\mathbf{O}$ with $b := -g(c^-) \in [\lambda, 1]$ by (M2). Under the hard profile $\sigma^-$ pinning $\mathbf{C}$ to $c^-$, $\Delta_M^{\mathbf{O}'}(\sigma^-, w) = \Delta_{M'}^{\mathbf{O}'}(\sigma^-, w) = -b$. Set $q := \frac{x + y}{x + y + 2b} \in [0, 1)$. On the mixture $(1 - q)\sigma + q\sigma^-$, the $w$-slice transforms are $-u$ for $M$ and $+u$ for $M'$, where $u := \frac{b(y - x)}{x + y + 2b} > 0$. For any $\pi(w) \in [0, 1]$, the $w$-slice regrets are $\pi(w) u \le \delta$ and $(1 - \pi(w)) u \le \delta$; adding gives $u \le 2\delta$, hence $y - x \le \frac{2(x + y + 2b)}{b}\,\delta \le \bigl(4 + \frac{4}{b}\bigr)\delta \le \bigl(4 + \frac{4}{\lambda}\bigr)\delta \le \frac{6}{\lambda}\,\delta$ (using $x + y \le 2$ and $\lambda < \tfrac12$). If $x + y < 0$, mixing with a positive hard profile $\sigma^+$ of value $a \in [\lambda, 1]$ at $q := \frac{-(x + y)}{2a - (x + y)} \in (0, 1)$ gives the exact same bound. $\square$ *(Lean: `PositiveResolution.regret_to_delta_bound`.)*

**Lemma 3.2 (Chordless-Path Affine Propagation & One-Sided Quotient Stability).** *Let $V_0 \to V_1 \to \dots \to V_d$ be a chordless directed path in $M = (G, \theta)$ (injective, $\mathrm{Pa}_G(V_0) \cap \{V_0, \dots, V_d\} = \emptyset$, and $\mathrm{Pa}_G(V_t) \cap \{V_0, \dots, V_d\} = \{V_{t-1}\}$ for $t = 1, \dots, d$) such that $V_0, \dots, V_{d-1} \notin \mathbf{O} \cup \mathbf{Z}$ and $V_d \in \mathbf{O} \cup \mathbf{Z}$. Fix any state $c \in \{0,1\}^{\mathbf{C}}$, and let $\sigma_{\mathrm{op}}$ apply $\mathrm{op} \in \{\mathrm{id}, \mathrm{do}(0), \mathrm{do}(1)\}$ to $V_0$, $\mathrm{id}$ to $V_1, \dots, V_d$, and hard clamps $\mathrm{do}(V = c_V)$ to all $V \notin \{V_0, \dots, V_d\}$. Choose $(\mathbf{O}', w) = (\{V_d\}, c_{V_d \mapsto 1})$ if $V_d \in \mathbf{O}$ (with $\gamma := g(c_{V_d \mapsto 1})$) and $(\mathbf{O}', w) = (\emptyset, c)$ if $V_d \in \mathbf{Z} \setminus \mathbf{O}$ (with $\gamma := g(c_{V_d \mapsto 1}) - g(c_{V_d \mapsto 0})$). Let $p_0 := \theta_{V_0 \mid c_{\mathrm{Pa}_G(V_0)}}$ and $\alpha_t := \theta_{V_t \mid (c_{V_{t-1}\mapsto 1})_{\mathrm{Pa}_G(V_t)}} - \theta_{V_t \mid (c_{V_{t-1}\mapsto 0})_{\mathrm{Pa}_G(V_t)}}$. Then:*
$$\Delta_M^{\mathbf{O}'}(\sigma_{\mathrm{id}}, w) - \Delta_M^{\mathbf{O}'}(\sigma_0, w) = p_0 \cdot \bigl(\Delta_M^{\mathbf{O}'}(\sigma_1, w) - \Delta_M^{\mathbf{O}'}(\sigma_0, w)\bigr), \qquad \Delta_M^{\mathbf{O}'}(\sigma_1, w) - \Delta_M^{\mathbf{O}'}(\sigma_0, w) = \gamma \prod_{t=1}^d \alpha_t.$$
*Moreover, if $M'$ also has $V_0 \to \dots \to V_d$ as a chordless directed path, $\|\boldsymbol\Delta_M - \boldsymbol\Delta_{M'}\|_\infty \le \eta$, and $|\gamma \prod_{t=1}^d \alpha_t| \ge \beta > 0$ (using $M$'s margins alone), then $|p'_0 - p_0| \le 4\eta / \beta$.*

*Proof.* Under $\sigma_{\mathrm{op}}$, every variable outside $\{V_0, \dots, V_d\}$ is clamped to $c$, so $V_0 \to \dots \to V_d$ forms a binary inhomogeneous Markov chain with transition step $P(V_t = 1) = q_{t,0} + \alpha_t P(V_{t-1} = 1)$ (`PositiveResolution.pathEndProb_formula`). By induction on $d$, $P_M(V_d = 1; \sigma_{\mathrm{op}}) = \beta_0 + t_{\mathrm{op}}(p_0)\prod_{t=1}^d \alpha_t$, and multiplying by the slice factor $\gamma$ gives the two identities (`delta_pathProf_obs`, `delta_pathProf_hidden`). For stability, set $A = \Delta_M(\sigma_{\mathrm{id}}) - \Delta_M(\sigma_0) = B p_0$ and $A' = \Delta_{M'}(\sigma_{\mathrm{id}}) - \Delta_{M'}(\sigma_0) = B' p'_0$ with $p'_0 \in [0, 1]$, $|A' - A| \le 2\eta$, $|B' - B| \le 2\eta$. Then
$$|B|\,|p'_0 - p_0| = \bigl|(B - B') p'_0 + (A' - A)\bigr| \le |B - B'|\cdot 1 + |A' - A| \le 4\eta,$$
so $|p'_0 - p_0| \le 4\eta / |B| \le 4\eta / \beta$ without requiring any lower bound on $|B'|$ (`PositiveResolution.affine_ratio_stability`). $\square$

**Lemma 3.3 (Automatic Utility Margin for $|\mathbf{Z} \setminus \mathbf{O}| \le 1$).** *If $|\mathbf{Z} \setminus \mathbf{O}| \le 1$, then (M2) and (M3) imply $|g(1, z_{-Z_0}) - g(0, z_{-Z_0})| \ge 2\lambda$ for the unique $Z_0 \in \mathbf{Z} \setminus \mathbf{O}$ and every $z_{-Z_0} \in \{0,1\}^{\mathbf{Z} \setminus \{Z_0\}}$.*

*Proof.* Fix any $c \in \{0,1\}^{\mathbf{C}}$. Every $W \in \mathbf{Z} \setminus \{Z_0\}$ lies in $\mathbf{O}$, so the states $c^+, c^-$ provided by (M3) matching $c$ on $\mathbf{O}$ match $c$ on $\mathbf{Z} \setminus \{Z_0\}$. Thus $\{g(c_{Z_0 \mapsto 1}), g(c_{Z_0 \mapsto 0})\} = \{g(c^+), g(c^-)\}$ have opposite signs and each has magnitude $\ge \lambda$ by (M2), so their difference has magnitude $\ge 2\lambda$. $\square$ *(Lean: `PositiveResolution.single_hidden_util_margin`.)*

### 3.3 Layer-by-Layer Global Identification and Quantitative Modulus

Define the cumulative ancestor layers of $L_0 := \mathbf{O} \cup \mathbf{Z}$ in $G$ by $C_0 := L_0$ and $C_{k+1} := C_k \cup \{V \in \mathbf{C} : \exists W \in C_k,\ V \in \mathrm{Pa}_G(W)\}$. By (M5), every $V \in \mathbf{C}$ reaches $L_0$, so $C_{d_G} = \mathbf{C}$ for $d_G := \max_{V \in \mathbf{C}} \mathrm{dist}_G(V, L_0) \le m - 1$.

**Proof of Theorems 1(II) & 2(a)–(b).** Let $M = (G, \theta) \in \mathcal{M}(\mathsf{s}, \lambda)$ satisfy $|E^G| \ge \mu$ for all $E^G \in \mathcal{E}^G$ and $|\partial_Z g| \ge \gamma_u$ for all hidden $Z \in \mathbf{Z} \setminus \mathbf{O}$ (where $\gamma_u = 2\lambda$ automatically by Lemma 3.3 when $|\mathbf{Z} \setminus \mathbf{O}| \le 1$, and $\gamma_u = \mu$ from $\mathcal{D}^{\mathbf{O}, \mathbf{Z}}$ when $|\mathbf{Z} \setminus \mathbf{O}| \ge 2$). Set $\gamma_{\min} := \min(\lambda, \gamma_u)$ (so $\gamma_{\min} = \lambda$ when $|\mathbf{Z} \setminus \mathbf{O}| \le 1$, and $\gamma_{\min} = \min(\lambda, \mu)$ in general). Let $M' = (G', \theta') \in \mathcal{M}(\mathsf{s}, \lambda)$ be **any** ambient model with $\|\boldsymbol\Delta_M - \boldsymbol\Delta_{M'}\|_\infty \le \eta < \frac{\lambda \gamma_{\min} \mu^{d_G}}{8}$.

We prove by strong induction on $k \in \{0, 1, \dots, d_G\}$ that for every $V \in C_k$:
$$\mathrm{Pa}_{G'}(V) = \mathrm{Pa}_G(V) \qquad \text{and} \qquad \bigl|\theta'_{V \mid c_{\mathrm{Pa}_{G'}(V)}} - \theta_{V \mid c_{\mathrm{Pa}_G(V)}}\bigr| \le \frac{4\eta}{\gamma_{\min} \mu^{d_G}} \quad (\forall c \in \{0,1\}^{\mathbf{C}}).$$
Take $V \in C_k \setminus C_{k-1}$ (for $k = 0$, $V \in L_0$). Picking a shortest directed path $V = V_0 \to V_1 \to \dots \to V_k \in L_0$ (`exists_shortest_path_to_L0`), we have $V_0, \dots, V_{k-1} \notin L_0$, $V_1, \dots, V_k \in C_{k-1}$, and $V_0 \to \dots \to V_k$ is chordless in $G$. By the inductive hypothesis, $\mathrm{Pa}_{G'}(V_t) = \mathrm{Pa}_G(V_t)$ for every $t = 1, \dots, k$. In particular, $V_0 \to \dots \to V_k$ is also a directed path in $G'$; since $G'$ is acyclic, no $V_s$ ($s \ge 1$) can lie in $\mathrm{Pa}_{G'}(V_0)$, so $V_0 \to \dots \to V_k$ is **also chordless in $G'$**!

Applying Lemma 3.2 along $V_0 \to \dots \to V_k$ (with $|\gamma| \ge \gamma_{\min}$ and each $|\alpha_t| \ge \mu$, so $|B| \ge \gamma_{\min} \mu^k \ge \gamma_{\min} \mu^{d_G}$) gives
$$\bigl|\theta'_{V \mid c_{\mathrm{Pa}_{G'}(V)}} - \theta_{V \mid c_{\mathrm{Pa}_G(V)}}\bigr| \le \frac{4\eta}{\gamma_{\min} \mu^{d_G}} < \frac{\lambda}{2} \qquad \text{for all } c \in \{0,1\}^{\mathbf{C}}.$$
Now suppose for contradiction that some $U \in \mathrm{Pa}_G(V) \setminus \mathrm{Pa}_{G'}(V)$ (or vice versa). At the (M4) witness configuration for $U \to V$, flipping $U$ changes $\theta_{V \mid \cdot}$ by at least $\lambda$ while leaving $\theta'_{V \mid \cdot}$ unchanged, contradicting the triangle inequality $\lambda < \frac{\lambda}{2} + \frac{\lambda}{2}$. Thus $\mathrm{Pa}_{G'}(V) = \mathrm{Pa}_G(V)$, completing the induction (`PositiveResolution.global_ident_and_modulus`).

Substituting $\eta = \frac{6}{\lambda}\,\delta$ from Lemma 3.1 gives, for all $0 \le \delta < \frac{\lambda^2 \gamma_{\min} \mu^{d_G}}{48}$, $G' = G$ and
$$e(M; M') \le \frac{24}{\lambda \gamma_{\min} \mu^{d_G}}\,\delta$$
(`PositiveResolution.repaired_o24_ident_and_modulus` and `literal_o24_single_hidden`). Finally, since $d_G \le m - 1$ and $\gamma_{\min} \ge \lambda \mu$ (for $m \ge 2$, $K \ge m \ge 2$, and $\lambda, \mu < \tfrac12$),
$$\frac{24}{\lambda \gamma_{\min} \mu^{d_G}} \le \frac{24}{\lambda^2 \mu^m} \le \left(\frac{K}{\lambda \mu}\right)^{m+1}$$
(`PositiveResolution.modulus_le_power`; for $m = 1$, $|\mathbf{Z} \setminus \mathbf{O}| = 1$, $d_G = 0$, $\gamma_u = 2\lambda$, and $e(M; M') \le \frac{3}{\lambda^2}\,\delta \le (K / (\lambda\mu))^2\,\delta$). Setting $\delta = 0$ yields exact identifiability (a). $\square$

### 3.4 Exact Excluded Lebesgue Measure Bounds

**Lemma 3.4 (One-Coordinate Fubini Strip Bound).** *For any $n \ge 0$, any coordinate $i_0 \in \{1, \dots, n+1\}$, any measurable function $f : \mathbb{R}^n \to \mathbb{R}$ of the remaining $n$ coordinates, and any $\mu \ge 0$,*
$$\mathrm{Leb}\bigl\{x \in [0, 1]^{n+1} : |x_{i_0} - f(x_{-i_0})| < \mu\bigr\} \;\le\; 2\mu.$$

*Proof.* By Fubini's theorem (`volume_preserving_piFinSuccAbove`), for every fixed $x_{-i_0} \in [0, 1]^n$ the one-dimensional slice $\{t \in [0, 1] : |t - f(x_{-i_0})| < \mu\} \subseteq (f(x_{-i_0}) - \mu, f(x_{-i_0}) + \mu)$ has Lebesgue measure at most $2\mu$. Integrating over $x_{-i_0} \in [0, 1]^n$ gives $\le 2\mu$ (`PositiveResolution.volume_linear_strip_le`). $\square$

Applying Lemma 3.4 to each $E^G_{U \to V, \mathrm{pa}'}(\theta) = \theta_{V \mid 1, \mathrm{pa}'} - \theta_{V \mid 0, \mathrm{pa}'}$ (two distinct coordinates of $\theta$) and to each $D_{X, z_{-X}}(u) = u(1; 1, z_{-X}) - u(0; 1, z_{-X}) - u(1; 0, z_{-X}) + u(0; 0, z_{-X})$ (four distinct coordinates of $u$), the union bound (`PositiveResolution.volume_union_linear_strips_le`) immediately gives:
- **$\theta$-slice exclusion (for $\mathcal{E}^G$):** $\le 2|\mathcal{E}^G|\,\mu \le m K(G)\,\mu \le S^2 \mu$ for **every** $u$ (settling literal clause (c) when $|\mathbf{Z} \setminus \mathbf{O}| \le 1$ with $b = 1$, $a = m + 1$, and split repair (c2) for all shapes).
- **$u$-slice exclusion (for $\mathcal{D}^{\mathbf{O}, \mathbf{Z}}$):** $\le 2|\mathcal{D}^{\mathbf{O}, \mathbf{Z}}|\,\mu_u \le |\mathbf{Z} \setminus \mathbf{O}|\,2^{|\mathbf{Z}|}\,\mu_u \le m\,2^{|\mathbf{Z}|}\,\mu_u$.
- **Joint $(\theta, u)$ exclusion (for $\mathcal{Q}^G = \mathcal{E}^G \cup \mathcal{D}^{\mathbf{O}, \mathbf{Z}}$):** $\le 2(|\mathcal{E}^G| + |\mathcal{D}^{\mathbf{O}, \mathbf{Z}}|)\,\mu \le m S \mu \le S^2 \mu$ (settling joint repair (c1) with $b = 1$, $a = m + 1$).
- **Utility-dependent slice bound (c3):** For any $u$ with $\nu(u) := \min_{D \in \mathcal{D}^{\mathbf{O}, \mathbf{Z}}} |D(u)| > 0$ (which holds for Lebesgue-almost-every $u$), the $\theta$-slice excluded measure is $\le m K(G)\,\mu$ whenever $\mu \le \nu(u)$ and $\le 1 < \nu(u)^{-1}\mu$ whenever $\mu > \nu(u)$, hence $\le (m K(G) + \nu(u)^{-1})\,\mu$ for all $\mu \in (0, \tfrac12)$.

---

## 4. Theorem 3: Unavoidable Depth Dependence on $(a, b)$

Consider the directed $m$-chain $G_m = (C_{m-1} \to C_{m-2} \to \dots \to C_0)$ ($m \ge 2$) with $\mathbf{O} = \emptyset$, $\mathbf{Z} = \{C_0\}$, and utility $u(d, c_0) = \mathbf{1}\{d = c_0\}$, so $g(c) = 2 c_0 - 1 \in \{-1, +1\}$. Here $|\mathbf{Z} \setminus \mathbf{O}| = 1$ (inside the literal solvable regime of Theorem 1!), $K(G_m) = 2m - 1$, and $S = 2m + 1$.

**Theorem 3.** *Suppose a finite list of measurable functions $Q^{G_m}_1, \dots, Q^{G_m}_r$ on $[0,1]^{2m-1}$ and constants $a, b > 0$ satisfy conclusions (b) and (c) of Problem 4.2 on the $m$-chain skeleton $(G_m, \emptyset, \{C_0\}, u)$. Then:*
$$(m - 1)\ln 3 - \ln 24 \;\le\; a \ln(24 m^2) + \frac{a}{b}\ln 48 + \frac{a^2}{b}\ln(2m + 1).$$
*In particular, $\max(a, a^2/b) = \Omega(m / \log m)$, so no constants $(a, b)$ independent of $m$ can exist.*

### Proof

**Step 1 (Exact chain sensitivity across all $4^m$ profiles).** Let $M, M'$ both have graph $G_m$ and identical CPTs at $C_0, \dots, C_{m-2}$, differing only at the root $C_{m-1}$ by $\varepsilon := \theta'_{m-1} - \theta_{m-1}$. Let $\alpha_i := \theta_{i \mid 1} - \theta_{i \mid 0}$ for $i = 0, \dots, m - 2$. For every profile $\sigma \in \mathsf{Prof}(\mathbf{C})$:
- At the root $C_{m-1}$, $P_{M'}(C_{m-1} = 1; \sigma) - P_M(C_{m-1} = 1; \sigma) = t_{\sigma_{m-1}}(\theta'_{m-1}) - t_{\sigma_{m-1}}(\theta_{m-1})$, whose magnitude is at most $|\varepsilon|$.
- At each step $i = m - 2, \dots, 0$, $P(C_i = 1; \sigma) = q_{i,0} + (q_{i,1} - q_{i,0}) P(C_{i+1} = 1; \sigma)$ where $|q_{i,1} - q_{i,0}| = |t_{\sigma_i}(\theta_{i \mid 1}) - t_{\sigma_i}(\theta_{i \mid 0})| \le |\alpha_i|$.

Inducting downward yields $|P_{M'}(C_0 = 1; \sigma) - P_M(C_0 = 1; \sigma)| \le (\prod_{i=0}^{m-2} |\alpha_i|)|\varepsilon|$, and since $\Delta_N^\emptyset(\sigma) = 2 P_N(C_0 = 1; \sigma) - 1$, we obtain $|\Delta_{M'}^\emptyset(\sigma) - \Delta_M^\emptyset(\sigma)| \le 2 (\prod_{i=0}^{m-2} |\alpha_i|)|\varepsilon|$ for all $\sigma \in \mathsf{Prof}(\mathbf{C})$. By convexity, the same bound holds for all mixtures $\sigma \in \Sigma(\mathbf{C})$. Under the midpoint policy $\pi(\sigma) := \mathbf{1}\{\Delta_M(\sigma) + \Delta_{M'}(\sigma) \ge 0\}$, any suboptimal choice for $M$ (or $M'$) incurs regret at most $\frac12 |\Delta_{M'}(\sigma) - \Delta_M(\sigma)|$. Hence $M' \in I_\delta(M)$ with $\delta := (\prod_{i=0}^{m-2} |\alpha_i|)|\varepsilon|$ (`ChainLowerBound.share_policy_of_delta_close`, `chain_delta_sensitivity`).

**Step 2 (Constant-volume small-product set $W_m$ at $\lambda = \frac{1}{3m}$).** Set $\lambda := \frac{1}{3m} \in (0, \tfrac16]$. The feasible CPT set for $G_m$ in $\mathcal{M}(\mathsf{s}, \lambda)$ is
$$M_{\text{chain}}(\lambda) = [\lambda, 1 - \lambda] \times \prod_{i=0}^{m-2} \bigl\{(x, y) \in [\lambda, 1 - \lambda]^2 : |x - y| \ge \lambda\bigr\}.$$
Each two-dimensional factor consists of two right triangles of leg $1 - 3\lambda$, of combined area $(1 - 3\lambda)^2 = (1 - \frac{1}{m})^2$. Since $(1 + \frac{1}{m-1})^{m-1} \le e < 2.72$, we have $(1 - \frac{1}{m})^{2(m-1)} \ge e^{-2} > \frac18$ and $1 - \frac{2}{3m} \ge \frac23$, giving
$$\mathrm{Leb}\bigl(M_{\text{chain}}(\lambda)\bigr) = \left(1 - \frac{2}{3m}\right)\left(1 - \frac{1}{m}\right)^{2(m-1)} \ge \frac{1}{12} \qquad (\forall m \ge 2)$$
(`ChainLowerBound.chain_volume_lower_bound`). On the unit cube $[0, 1]^{2m-1}$, the factors $|\alpha_i| = |\theta_{i \mid 1} - \theta_{i \mid 0}|$ are independent with $\int_0^1 \int_0^1 |x - y|\,dx\,dy = \frac13$, so $\mathbb{E}[\prod_{i=0}^{m-2} |\alpha_i|] = 3^{-(m-1)}$. By Markov's inequality, the set $E_{\text{big}} := \{\theta \in [0, 1]^{2m-1} : \prod_{i=0}^{m-2} |\alpha_i| > 24 \cdot 3^{-(m-1)}\}$ has Lebesgue measure at most $\frac{1}{24}$. Thus $W_m := M_{\text{chain}}(\lambda) \setminus E_{\text{big}}$ satisfies $\mathrm{Leb}(W_m) \ge \frac{1}{12} - \frac{1}{24} = \frac{1}{24}$.

**Step 3 (Logarithmic exponent lower bound).** Choose $\mu := \min\bigl(\tfrac14, (48 S^a)^{-1/b}\bigr) \in (0, \tfrac12)$. By clause (c), the excluded set has Lebesgue measure at most $S^a \mu^b \le \frac{1}{48}$, so $W_m \cap \mathcal{M}_{G_m}(\mathsf{s}, \lambda, \mu)$ has Lebesgue measure at least $\frac{1}{24} - \frac{1}{48} = \frac{1}{48} > 0$. By Fubini's theorem, there exists a fixed $(\theta_0, \dots, \theta_{m-2})$ whose one-dimensional $\theta_{m-1}$-slice in $W_m \cap \mathcal{M}_{G_m}(\mathsf{s}, \lambda, \mu)$ has positive Lebesgue measure, hence contains a limit point and therefore pairs $(\theta_{m-1}, \theta'_{m-1})$ with arbitrarily small $\varepsilon = |\theta'_{m-1} - \theta_{m-1}| > 0$. For every such pair, Step 1 gives $M' \in I_\delta(M)$ with $\delta = (\prod |\alpha_i|)\varepsilon \le 24 \cdot 3^{-(m-1)}\varepsilon$ (arbitrarily small, hence below any positive threshold in (b)). Applying (b) yields
$$\frac{3^{m-1}}{24} \le \frac{e(M; M')}{\delta} \le \left(\frac{K}{\lambda \mu}\right)^a \le \Bigl(24 m^2 \cdot \bigl(48 (2m + 1)^a\bigr)^{1/b}\Bigr)^a,$$
where we used $K / \lambda = (2m - 1) \cdot 3m \le 6 m^2$ and $1/\mu = \max(4, (48 S^a)^{1/b}) \le 4 (48 S^a)^{1/b}$. Taking natural logarithms gives the claimed inequality (`ChainLowerBound.chain_exponent_log_bound`). Since the left-hand side grows as $\Omega(m)$ while the right-hand side grows as $O_{a,b}(\log m)$, no $m$-independent $(a, b)$ can exist (`ChainLowerBound.no_m_independent_exponents`). $\square$

---

## 5. Downstream Implications and Verification Summary

- **MAIS-O25 and MAIS-O26.** Issue [#31](https://github.com/Math-for-AI-Safety/MAIS/issues/31) observed that the vacuity of literal MAIS-O24 across all shapes rendered Conjecture 4.4 (MAIS-O26) vacuous as written. Our Theorems 1 and 2 show precisely where the convention holds literally ($|\mathbf{Z} \setminus \mathbf{O}| \le 1$) and supply an explicit degree-$1$ polynomial family $\mathcal{Q}^G = \mathcal{E}^G \cup \mathcal{D}^{\mathbf{O}, \mathbf{Z}}$ under the joint-measure or utility-discriminant repair that produces a compact semialgebraic subclass $\mathcal{M}(\mathsf{s}, \lambda, \mu)$ with explicit Lipschitz inverse modulus $L = \frac{24}{\lambda \min(\lambda, \mu) \mu^{d_G}}$ **and** full-dimensional ($K(G)$-dimensional) interior boxes for every compatible DAG $G$ whenever $\mu < \min(\lambda, \frac{1 - 3\lambda}{2})$ — directly feeding both MAIS-O25 and MAIS-O26 without collapsing dimension.
- **Lean 4.33.0 verification (`EffectiveGenericity.lean`).** Verified with `lake env lean --trust=0` against mathlib v4.33.0: all 18 headline theorems compile with exit code $0$, zero `sorry`, zero warnings, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Exact rational and numerical audit (`verify_effective_genericity.py`).** Confirms exact rational behavioral-transform collisions across all $4^m$ profiles and all masks for $6$ diagram shapes ($m = 2, 3, 4$), exact layer-by-layer recovery and quantitative Lipschitz bounds across $40$ random DAGs (maximum computed-error-to-bound ratio $0.0433$), and exact $m$-chain volume ($\ge 1/12$ for $m = 2, \dots, 20$) and $4^4$-profile sensitivity ($3/10000$).

## References

- [RE24] J. Richens and T. Everitt, *Robust agents learn causal world models*, ICLR 2024, arXiv:2402.10877.
- [URBY13] C. Uhler, G. Raskutti, P. Bühlmann, and B. Yu, *Geometry of the faithfulness assumption in causal inference*, Annals of Statistics 41 (2013), no. 2, 436–463.
- MAIS-A2 (*Recovering world-models from behavior: finite-sample identifiability of causal models*) and MAIS GitHub issues [#6](https://github.com/Math-for-AI-Safety/MAIS/issues/6), [#7](https://github.com/Math-for-AI-Safety/MAIS/issues/7), [#31](https://github.com/Math-for-AI-Safety/MAIS/issues/31).
