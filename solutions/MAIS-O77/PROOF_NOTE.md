# MAIS-O77: Full-Strength $\lambda$-Stratification of the Matrix Factorization Fiber and All Non-Minimal Critical Points

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

*Target:* [MAIS-O77](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O77.md) ([MAIS-A7, Problem 3.9](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A7/MAIS-A7.tex#L359)).

---

## 1. Attribution, Upstream Landscape, and Advances

We acknowledge the prior public contributions on [Math-for-AI-Safety/MAIS](https://github.com/Math-for-AI-Safety/MAIS):
- **Rob Sneiderman** ([issue #3](https://github.com/Math-for-AI-Safety/MAIS/issues/3), MAIS-O70): established the exact-fit fiber local pair $(\lambda(A,B), m(A,B))$ via analytic reduction and the real Wishart / Laguerre eigenvalue density.
- **Svyatoslav Novikov** ([issue #12](https://github.com/Math-for-AI-Safety/MAIS/issues/12), MAIS-O77): imported issue #3 for Part (a) in four-case form and proved the universal saddle pair $(1, 1)$ on top-$k$ rungs $C_k$ under simple spectrum and $H > r$ for Part (b).
- **Mario Brcic** (Atlas formalization, PR #62): machine-checked Part (b) unconditionally in the band-volume formulation (with $C^\infty$ Gromoll–Meyer splitting), while leaving Part (a) conditional on the Wishart eigenvalue law and the zeta–volume bridge (`A7ZetaVolumeBridge`).
- **Niels Feld** (`nfeld/mais-o77-lean`, Oct 2026): formalized both Parts (a) and (b) unconditionally in the **band-volume** formulation (proving the Wishart identity internally), while explicitly leaving **meromorphic continuation and identification with zeta poles (MAIS-A7, Definition 2.1)** unproved, and working under simple-spectrum / top-$k$ rung hypotheses for Part (b).

This bundle provides a **self-contained, strictly stronger, unconditional resolution** of MAIS-O77 that closes the remaining gaps and removes every unnecessary hypothesis:

1. **Zeta-Pole Definition (`MAIS-A7, Definition 2.1`) Discharged (`A7ZetaVolumeBridge` + Zero-Hironaka Meromorphic Continuation):** We prove the exact Mellin / real-axis pole-order bridge connecting band-volume asymptotics $\mathrm{vol}\{|L - L^*| < \varepsilon\} \asymp \varepsilon^\lambda (\log(1/\varepsilon))^{m-1}$ directly to the abscissa of convergence $\operatorname{Re}(z) > -\lambda$ and exact pole order $m$ of the local zeta function $Z(z; w^*, \delta) = \int_{B_\delta(w^*)} |L(w) - L(w^*)|^z \, dw$. Moreover, at every saddle with $H > r$ (and smooth cutoff), we prove a **direct, zero-Hironaka complex meromorphic continuation** of $Z(z)$ to $\{\operatorname{Re}(z) > -2\}$ with a unique simple pole at $z = -1$, using the scalar `DifferentiableOn ℂ` result in Lean 4.33.0 after the manuscript derives the fiber density.
2. **Wishart-Free Elementary Aoyagi Blow-Up Proof of Part (a):** We prove the complete exact-fit fiber table $(\lambda(A,B), m(A,B))$ for **all** dimensions $M, N, H \ge 1$ and $0 \le r \le \min(M, N, H)$ (no $H \le \min(M, N)$ and no simple-spectrum restriction) via a self-contained canonical block elimination (exact $[\frac12, 2]$ quadratic comparison) followed by a 1-step Aoyagi recursive blow-up induction on $\min(h, q)$, requiring zero Wishart, James, Muirhead, or Stiefel-manifold imports.
3. **Unified Single-Quadratic Fiber Theorem & Complete Stratum Classification:** We prove the exact cancellation identity $s + c(t) = \psi(a + t)$ where $\psi(x) = N x + (H + r - x)(M - x)$ is **independent of $(a, b)$** and the local invariant is simply the minimum and minimizer count of $\psi$ on the integer interval $I(a, b) = [a, \min(H + r - b, M)]$. This yields in one line: (i) dependence solely on $(\operatorname{rank} A, \operatorname{rank} B)$, (ii) the four-case permutation-invariant closed form (with no separate zero-dimension branch), (iii) the depth-2 Pepin Lehalleur–Rimányi pointwise identity $\lambda(A,B) = \frac12 \operatorname{codim}_{(A,B)}(F_\Phi)$, (iv) exact equivalence with Aoyagi–Watanabe Theorem 2.6, and (v) exact characterization of **both** the minimal-$\lambda$ locus and the extremal $(\lambda^{\mathrm{AW}}, m^{\mathrm{AW}})$ stratum (showing $m$ is non-constant on the minimal-$\lambda$ locus whenever $m^{\mathrm{AW}} = 2$).
4. **All Non-Minimal Critical Points Without Simple-Spectrum or Top-$k$ Hypotheses (Part (b)):** Using an explicit four-line negative-definite subspace $\phi(\ker(B A A^\top)) \subset \mathbb{R}^{2H}$ together with the $H$-dimensional positive-definite subspace $\{(x, -x)\}$, we prove that at **every** non-minimal critical point $w = (A, B)$ of $L$ (arbitrary target spectrum including repeated singular values, arbitrary critical subset $S \subsetneq \{1, \dots, r\}$, without invoking Zhou–Liang classification), the restricted Hessian block $H_{u,v}$ has signature $n_+ \ge H$ and $n_- \ge H - \operatorname{rank}(BA) \ge H - r + 1$. Thus $(\lambda(w), m(w)) = (1, 1)$ holds unconditionally for all $H > r \ge 1$ and all $H = r \ge 2$.
5. **Complete Boundary Classification ($H = r = 1$) & Opposing-Staircases Criterion (MAIS-O7):** Across **all** dimensions $(M, N, H, r)$ with $H \ge r \ge 1$, a non-minimal critical point has $(\lambda, m) = (1, 2)$ **if and only if** $H = r = 1$ and $\min(M, N) = 1$, and $(1, 1)$ in every other case (including $(0, 0)$ at $H = r = 1, M, N \ge 2$, where the logarithmic factor integrates out). As a corollary for MAIS-O7 under $H > r \ge 1$, the strict opposing-staircases inequality $\lambda_0 < \lambda_1 < \dots < \lambda_r$ **always fails** for $r \ge 2$, and for $r = 1$ holds if and only if $MN \ge 3$.

All 32 core algebraic, rank-theoretic, geometric, and analytic theorems are machine-checked in `MAIS_O77.lean` (Lean 4.33.0, `lake env lean --trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only), and verified numerically in `verify_o77.py`.

---

## 2. Problem Setup and Main Theorems

Fix integers $M, N, H \ge 1$ and a target matrix $\Phi \in \mathbb{R}^{N \times M}$ of rank $r = \operatorname{rank}(\Phi) \le \min(M, N, H)$. Consider the two-layer linear network loss on $\mathbb{R}^{H \times M} \times \mathbb{R}^{N \times H}$:
$$L(A, B) = \frac12 \| B A - \Phi \|_F^2, \qquad F_\Phi = \{ (A, B) : B A = \Phi \}.$$
At any point $w^* = (A^*, B^*)$ where $L$ is not locally constant, we study **both**:
- the **two-sided band-volume pair** $(\lambda_{\mathrm{vol}}(w^*), m_{\mathrm{vol}}(w^*)) \in \mathbb{Q}_{>0} \times \mathbb{Z}_{\ge 1}$, defined by
  $$V_\delta(\varepsilon) := \mathrm{vol}\bigl\{ w \in B_\delta(w^*) : |L(w) - L(w^*)| < \varepsilon \bigr\} \;\asymp\; \varepsilon^{\lambda_{\mathrm{vol}}(w^*)} \bigl(\log \tfrac1\varepsilon\bigr)^{m_{\mathrm{vol}}(w^*) - 1} \qquad (\varepsilon \downarrow 0)$$
  for every sufficiently small $\delta > 0$, and
- the **local zeta-pole pair** $(\lambda(w^*), m(w^*))$ of MAIS-A7 Definition 2.1 (`def:llc`), where $-\lambda(w^*)$ is the largest pole and $m(w^*) \ge 1$ its order for the meromorphic continuation of
  $$Z(z; w^*, \delta) := \int_{B_\delta(w^*)} |L(w) - L(w^*)|^z \, dw \qquad (\operatorname{Re} z > 0).$$

### Theorem A (Complete Exact-Fit Fiber Table, Codimension Identity, and Minimal Strata)
Let $M, N, H \ge 1$ and $\Phi \in \mathbb{R}^{N \times M}$ have rank $r \le \min(M, N, H)$.

1. **(Feasible rank pairs)** A pair $(a, b) \in \mathbb{Z}^2$ is realized as $(\operatorname{rank} A, \operatorname{rank} B)$ on $F_\Phi$ if and only if
   $$r \le a \le \min(M, H), \qquad r \le b \le \min(N, H), \qquad a + b \le H + r.$$
2. **(Unified single-quadratic formula and rank-pair dependence)** At every $w = (A, B) \in F_\Phi$ with $a = \operatorname{rank} A$, $b = \operatorname{rank} B$, set
   $$p = N - b, \quad q = M - a, \quad h = H + r - a - b, \quad s = N M - p q = N a + M b - a b,$$
   and define the fixed strictly convex quadratic $\psi(x) := N x + (H + r - x)(M - x)$ (depending only on $M, N, H, r$) and the integer interval $I(a, b) := [a, \min(H + r - b, M)] \cap \mathbb{Z}$. Then both the band-volume pair and the zeta-pole pair equal
   $$\lambda(A, B) = \frac12 \min_{x \in I(a, b)} \psi(x) = \frac{s}{2} + \Lambda_0(p, q, h), \qquad m(A, B) = \#\bigl\{ x \in I(a, b) : \psi(x) = 2\lambda(A, B) \bigr\} = m_0(p, q, h),$$
   where $(\Lambda_0(p, q, h), m_0(p, q, h))$ is given in closed, $S_3$-permutation-invariant form across all $(p, q, h) \in \mathbb{Z}_{\ge 0}^3$ (with no separate zero-dimension branch) by:
   - if $h + q \le p$: $(2\Lambda_0, m_0) = (h q, 1)$;
   - if $h + p \le q$: $(2\Lambda_0, m_0) = (h p, 1)$;
   - if $p + q \le h$: $(2\Lambda_0, m_0) = (p q, 1)$;
   - if $p < h + q$, $q < h + p$, and $h < p + q$:
     $$2\Lambda_0 = \frac{2(pq + ph + qh) - (p^2 + q^2 + h^2) + [p + q + h \text{ odd}]}{4}, \qquad m_0 = 1 + [p + q + h \text{ odd}].$$
   In particular, $(\lambda(A, B), m(A, B))$ depends **only** on $(\operatorname{rank} A, \operatorname{rank} B)$, and satisfies the depth-2 Pepin Lehalleur–Rimányi pointwise codimension identity
   $$\lambda(A, B) = \frac12 \operatorname{codim}_{(A, B)}(F_\Phi).$$
3. **(Global minimum and exact minimal / extremal strata)** Over all feasible $(a, b)$ on $F_\Phi$,
   $$\min_{(A, B) \in F_\Phi} \lambda(A, B) = \frac12 \min_{x \in [r, \min(H, M)] \cap \mathbb{Z}} \psi(x) = \lambda^{\mathrm{AW}}(M, N, H, r),$$
   attained at $(a, b) = (r, r)$ with maximal multiplicity $m(r, r) = m^{\mathrm{AW}}(M, N, H, r) \in \{1, 2\}$ (MAIS-A7, Theorem 2.6). Letting $X_{\min} := \arg\min_{x \in [r, \min(H, M)] \cap \mathbb{Z}} \psi(x)$:
   - A feasible rank stratum $(a, b)$ lies in the **minimal-$\lambda$ locus** ($\lambda(a, b) = \lambda^{\mathrm{AW}}$) iff $I(a, b) \cap X_{\min} \ne \emptyset$.
   - A feasible rank stratum $(a, b)$ lies in the **extremal minimal stratum** ($\lambda(a, b) = \lambda^{\mathrm{AW}}$ and $m(a, b) = m^{\mathrm{AW}}$) iff $X_{\min} \subseteq I(a, b)$.
   - Whenever $m^{\mathrm{AW}} = 2$, write $X_{\min} = \{x_0, x_0 + 1\}$ with $x_0 = \frac{H + M + r - N - 1}{2}$. Then the minimal-$\lambda$ locus is the union of two rectangles, the extremal stratum ($m = 2$) is their intersection $\{r \le a \le x_0, \; r \le b \le H + r - x_0 - 1\}$, and the two boundary strips $\{a = x_0 + 1, \; r \le b \le H + r - x_0 - 1\}$ and $\{r \le a \le x_0, \; b = H + r - x_0\}$ attain $\lambda = \lambda^{\mathrm{AW}}$ with $m = 1 < m^{\mathrm{AW}}$. Thus multiplicity is **not constant** on the minimal-$\lambda$ locus whenever $m^{\mathrm{AW}} = 2$.

### Theorem B (Universal Saddle Invariant for All Non-Minimal Critical Points and Boundary Classification)
Let $M, N, H \ge 1$ and $\Phi \in \mathbb{R}^{N \times M}$ have arbitrary spectrum and rank $r \in \{1, \dots, \min(M, N, H)\}$. Let $w^* = (A^*, B^*)$ be **any** non-minimal critical point of $L$ ($\nabla L(w^*) = 0$, $B^* A^* \ne \Phi$; in particular any point on any saddle set $C_k$, $0 \le k < r$, or any general critical set $C_S$, $S \subsetneq \{1, \dots, r\}$).

1. **(All $H > r \ge 1$ and all $H = r \ge 2$)** Both the two-sided band-volume pair and the zeta-pole pair of Definition 2.1 equal
   $$(\lambda(w^*), m(w^*)) = (1, 1).$$
   Moreover, for any nonnegative smooth cutoff $\varphi \in C_c^\infty(B_\delta(w^*))$ ($\varphi \ge 0$) with $\varphi(w^*) > 0$ (and $\delta > 0$ sufficiently small) when $H > r \ge 1$, the localized zeta integral $Z_\varphi(z) = \int |L(w) - L(w^*)|^z \varphi(w) \, dw$ extends meromorphically **directly without resolution of singularities** to $\{\operatorname{Re}(z) > -2\}$ with a unique simple pole at $z = -1$ and strictly positive residue.
2. **(Complete $H = r = 1$ boundary classification)** When $H = r = 1$:
   - If $\min(M, N) = 1$, then $(\lambda(w^*), m(w^*)) = (1, 2)$ at every non-minimal critical point $w^* \in C_0$.
   - If $M \ge 2$ and $N \ge 2$, then $(\lambda(w^*), m(w^*)) = (1, 1)$ at every $w^* \in C_0$ (including the origin $(0, 0)$, where the residual quartic perturbation integrates out the logarithmic factor).
3. **(Corollary for MAIS-O7: Opposing Staircases)** Under $H > r \ge 1$, $\lambda_k := \inf_{w \in C_k} \lambda(w) = 1$ (attained everywhere on $C_k$) for every $0 \le k < r$, while $\lambda_r = \lambda^{\mathrm{AW}}(M, N, H, r)$. Hence the strict opposing-staircases inequality $\lambda_0 < \lambda_1 < \dots < \lambda_r$:
   - **fails for all $r \ge 2$** (since $\lambda_0 = \lambda_1 = 1$), and
   - **for $r = 1$ holds if and only if $MN \ge 3$** (failing at $(M, N) \in \{(1, 1), (1, 2), (2, 1)\}$).

### Theorem C (Unconditional Zeta–Volume Pole Bridge, Discharging `A7ZetaVolumeBridge`)
Let $f : B_\delta(w^*) \to \mathbb{R}$ be measurable and bounded with $V_\delta(t) := \mathrm{vol}\{w \in B_\delta(w^*) : |f(w)| < t\}$ satisfying $c_1 t^\lambda (\log(1/t))^{m-1} \le V_\delta(t) \le c_2 t^\lambda (\log(1/t))^{m-1}$ on $(0, \varepsilon_0]$ ($0 < \varepsilon_0 \le e^{-1}$, $\lambda > 0$, $m \in \mathbb{Z}_{\ge 1}$, $0 < c_1 \le c_2$). Then the local zeta function $Z(z) := \int_{B_\delta(w^*)} |f(w)|^z \, dw$:
1. converges absolutely and is holomorphic on $\{\operatorname{Re}(z) > -\lambda\}$;
2. satisfies exact two-sided real-axis bounds $C_1 \eta^{-m} \le Z(-\lambda + \eta) \le C_2 \eta^{-m}$ for all sufficiently small $\eta > 0$ (with explicit constants $C_1, C_2 > 0$);
3. consequently, for any meromorphic continuation of $Z$ across $z = -\lambda$ (in particular, for any polynomial or real-analytic $L$ on the semialgebraic ball $B_\delta(w^*)$ via resolution of singularities), $-\lambda$ is the unique rightmost real pole (abscissa of convergence) and its pole order is **exactly $m$**.

---

## 3. Proof of Theorem A (Part (a): Exact-Fit Fiber)

### Step 3.1: Feasibility of Rank Pairs
If $(A, B) \in F_\Phi$ has $\operatorname{rank} A = a$ and $\operatorname{rank} B = b$, then $r = \operatorname{rank}(BA) \le \min(a, b)$, trivially $a \le \min(M, H)$ and $b \le \min(N, H)$, and Sylvester's rank inequality gives $a + b - H \le \operatorname{rank}(BA) = r$, i.e. $a + b \le H + r$. Conversely, given $(a, b)$ satisfying these inequalities, work in an SVD basis of $\Phi = \operatorname{diag}(\Sigma_r, 0)$ and partition the $H$ hidden coordinates into four disjoint blocks of sizes $r$, $a - r$, $b - r$, and $h := H + r - a - b \ge 0$; setting $A = \operatorname{block\_diag}(\Sigma_r^{1/2}, I_{a-r}, 0_{b-r, 0}, 0_{h, q})$ (columns partitioned as $r, a - r, q = M - a$) and $B = \operatorname{block\_diag}(\Sigma_r^{1/2}, 0_{0, a-r}, I_{b-r}, 0_{p, h})$ (rows partitioned as $r, b - r, p = N - b$) realizes $BA = \Phi$, $\operatorname{rank} A = a$, $\operatorname{rank} B = b$.

### Step 3.2: Canonical Block Reduction and Exact $[\frac12, 2]$ Normal Form
Fix $(A, B) \in F_\Phi$ with $\operatorname{rank} A = a$, $\operatorname{rank} B = b$. Set $W_1 = \operatorname{im}(A) \subseteq \mathbb{R}^H$ ($\dim W_1 = a$) and $K = \ker(B) \subseteq \mathbb{R}^H$ ($\dim K = H - b$). Since $B(W_1) = \operatorname{im}(\Phi)$ has dimension $r$, we have $\dim(W_1 \cap K) = a - r$ and $\dim(W_1 + K) = H - b + r$. Choose a basis of $\mathbb{R}^H = U_1 \oplus U_2 \oplus U_3 \oplus U_4$ with $U_2 = W_1 \cap K$ ($\dim = a - r$), $U_1 \oplus U_2 = W_1$ ($\dim U_1 = r$), $U_2 \oplus U_4 = K$ ($\dim U_4 = H + r - a - b = h$), and $U_3$ a complement of $W_1 + K$ ($\dim U_3 = b - r$). Choosing adapted bases of $\mathbb{R}^M$ and $\mathbb{R}^N$ yields $P \in GL_N(\mathbb{R})$, $Q \in GL_M(\mathbb{R})$, $R \in GL_H(\mathbb{R})$ such that
$$A_0 := R A Q = \begin{pmatrix} I_r & 0 & 0 \\ 0 & I_{a-r} & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \quad
B_0 := P B R^{-1} = \begin{pmatrix} I_r & 0 & 0 & 0 \\ 0 & 0 & I_{b-r} & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \quad
\Phi_0 := P \Phi Q = \begin{pmatrix} I_r & 0 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$
Since $(A', B') \mapsto (R A' Q, P B' R^{-1})$ is a fixed linear automorphism and $\|P E Q\|_F \asymp \|E\|_F$ with constants $\sigma_{\min}(P)\sigma_{\min}(Q)$ and $\sigma_{\max}(P)\sigma_{\max}(Q)$, both band-volume asymptotics and real-axis zeta-pole asymptotics at $(A, B)$ are identical to those of $\frac12 \|\widetilde{B}\widetilde{A} - \Phi_0\|_F^2$ at $(A_0, B_0)$.

Perturb $\widetilde{A} = A_0 + \Delta A$, $\widetilde{B} = B_0 + \Delta B$ in a small neighborhood of $(A_0, B_0)$. Partition $\widetilde{A} = (A_L \mid A_R)$ into its first $a$ and last $q = M - a$ columns, and $\widetilde{B} = \binom{B_U}{B_3}$ into its first $b$ and last $p = N - b$ rows.
1. **Hidden-space normalization:** Near $(A_0, B_0)$, the top-left $a \times a$ block $\widehat{A}$ of $A_L$ is close to $I_a$ and hence invertible. Define the invertible analytic matrix $T_A \in GL_H(\mathbb{R})$ whose first $a$ columns equal $A_L$ and whose remaining $b - r + h$ columns equal those of $I_H$. Setting $\overline{A} := T_A^{-1} \widetilde{A} = \begin{pmatrix} I_a & \overline{A}_1 \\ 0 & \overline{A}_3 \\ 0 & \overline{A}_4 \end{pmatrix}$ (further splitting the top $a$ rows of column block 2 into $\overline{A}_{1a}$ of size $r \times q$ and $\overline{A}_{2a}$ of size $(a-r) \times q$) and $\overline{B} := \widetilde{B} T_A$ preserves the product identically: $E := \widetilde{B}\widetilde{A} - \Phi_0 = \overline{B}\overline{A} - \Phi_0$.
2. **Block elimination:** Partition the $H$ columns of $\overline{B}$ into index sets $(1, 3)$ (sizes $r$ and $b - r$, total $b$), $(2)$ (size $a - r$), and $(4)$ (size $h$). Then the $b \times b$ matrix $M_B := \overline{B}_{U, 13}$ equals $I_b$ at $(A_0, B_0)$ and is invertible near $0$. The four blocks of $E$ read:
   $$E_{\mathrm{tl}} = \overline{B}_{U, 12} - \Phi_{11} \in \mathbb{R}^{b \times a}, \qquad E_{\mathrm{bl}} = \overline{B}_{3, 12} \in \mathbb{R}^{p \times a},$$
   $$E_{\mathrm{tr}} = M_B \binom{\overline{A}_{1a}}{\overline{A}_3} + \overline{B}_{U, 2} \overline{A}_{2a} + \overline{B}_{U, 4} \overline{A}_4 \in \mathbb{R}^{b \times q}, \qquad E_{\mathrm{br}} = \overline{B}_{3, 13} \binom{\overline{A}_{1a}}{\overline{A}_3} + \overline{B}_{3, 2} \overline{A}_{2a} + \overline{B}_{3, 4} \overline{A}_4 \in \mathbb{R}^{p \times q}.$$
   Eliminating $\binom{\overline{A}_{1a}}{\overline{A}_3} = M_B^{-1}(E_{\mathrm{tr}} - \overline{B}_{U, 2}\overline{A}_{2a} - \overline{B}_{U, 4}\overline{A}_4)$ gives the exact algebraic identity (`canonical_block_elimination` in `MAIS_O77.lean`):
   $$E_{\mathrm{br}} = Y X + \mathcal{L}(U),$$
   where $U := (E_{\mathrm{tl}}, E_{\mathrm{bl}}, E_{\mathrm{tr}}) \in \mathbb{R}^s$ ($s = ba + pa + bq = NM - pq$),
   $$Y := \overline{B}_{3, 4} - \overline{B}_{3, 13} M_B^{-1} \overline{B}_{U, 4} \in \mathbb{R}^{p \times h}, \qquad X := \overline{A}_4 \in \mathbb{R}^{h \times q},$$
   $$\mathcal{L}(U) := \overline{B}_{3, 13} M_B^{-1} E_{\mathrm{tr}} + \overline{B}_{3, 2} \overline{A}_{2a} - \overline{B}_{3, 13} M_B^{-1} \overline{B}_{U, 2} \overline{A}_{2a}.$$
   Since $\overline{B}_{3, 2}$ is a subblock of $E_{\mathrm{bl}}$, $\overline{B}_{U, 2}$ is a subblock of $E_{\mathrm{tl}}$, and the coefficients $\overline{B}_{3, 13}$ and $\overline{A}_{2a}$ vanish at $(A_0, B_0)$, we have $\|\mathcal{L}(U)\|_F \le \frac12 \|U\|_F$ on a small neighborhood of $(A_0, B_0)$. By `norm_equivalence_regular_plus_residual`:
   $$\frac12 \bigl(\|U\|_F^2 + \|Y X\|_F^2\bigr) \;\le\; \|E\|_F^2 \;\le\; 2 \bigl(\|U\|_F^2 + \|Y X\|_F^2\bigr).$$
   Moreover, $(\Delta A, \Delta B) \mapsto (U, Y, X, W_{\mathrm{free}})$ with $W_{\mathrm{free}} = (A_L, \overline{A}_{2a}, \overline{B}_{U, 3}, \overline{B}_{U, 4}, \overline{B}_{3, 3})$ has triangular Jacobian with invertible diagonal blocks ($I, I, M_B, I, I$), hence is a local real-analytic diffeomorphism. Integrating out the free coordinates $W_{\mathrm{free}}$ and the $s$-dimensional quadratic $\|U\|_F^2$ (which contributes $+s/2$ to $\lambda$ and preserves $m$) reduces the local pair at $(A, B)$ exactly to $(\frac{s}{2} + \Lambda_0(p, q, h), m_0(p, q, h))$ for $\|Y X\|_F^2$ at $(0, 0) \in \mathbb{R}^{p \times h} \times \mathbb{R}^{h \times q}$.

### Step 3.3: Elementary Blow-Up Induction for $\|Y X\|_F^2$
We compute $(\Lambda_0(p, q, h), m_0(p, q, h))$ directly by induction on $\min(q,h)$, treating $p=0$ separately, without invoking Aoyagi–Watanabe (2005) as a black box.
- **Base case** ($\min(p, q, h) = 0$): $YX \equiv 0$, so $\|YX\|_F^2 = 0$ identically; formally $(\Lambda_0, m_0) = (0, 1)$ when $s > 0$ (or equivalently the volume is constant, giving $2\Lambda_0 = 0$, $m_0 = 1$).
- **Inductive step** ($p, q, h \ge 1$): Blow up the origin in $X \in \mathbb{R}^{h \times q}$ using the $hq$ charts $X_{ij} = \rho$ with remaining entries $\rho \widetilde{X}$ ($|\widetilde{X}_{kl}| \le 1$, Jacobian $|\rho|^{hq - 1} d\rho \, d\widetilde{X}$). After row/column permutations placing the pivot at $(1, 1)$, write $Y = (y_1 \mid Y')$ ($y_1 \in \mathbb{R}^p$, $Y' \in \mathbb{R}^{p \times (h-1)}$) and $\widetilde{X} = \begin{pmatrix} 1 & v^T \\ u & \widetilde{X}' \end{pmatrix}$. Setting $z := y_1 + Y' u \in \mathbb{R}^p$ and $\widehat{X} := \widetilde{X}' - u v^T \in \mathbb{R}^{(h-1) \times (q-1)}$ is a shear of unit Jacobian, and by `blowup_frobenius_equivalence`:
  $$\frac{1}{2q}\bigl(\|z\|_2^2+\|Y'\widehat X\|_F^2\bigr)\;\le\;\|Y\widetilde X\|_F^2\;\le\;2q\bigl(\|z\|_2^2+\|Y'\widehat X\|_F^2\bigr).$$
  Indeed $Y\widetilde X=[z\mid zv^T+Y'\widehat X]$ and $|v_j|\le 1$. Apply $\|D+E\|_F^2\le 2\|D\|_F^2+2\|E\|_F^2$ to the second block and then to its inverse shear, using $\|zv^T\|_F^2\le(q-1)\|z\|_2^2$ in both directions. This is the Lean comparison with `q1` equal to $q-1$.

  Thus $\|YX\|_F^2\asymp\rho^2(\|z\|_2^2+\|Y'\widehat X\|_F^2)$ with volume factor $|\rho|^{hq-1}$. The image of a bounded chart under the shear is bounded and contains a fixed product box about the origin in $(u,v,z,Y',\widehat X)$, by the explicit inverse. These outer and inner boxes give matching bounds; ties between maximal pivots form a null set. Restricting both summands to half the inner threshold for a lower bound and each to the full threshold for an upper bound shows that the $z$-ball adds $p/2$ to the inner exponent and preserves multiplicity. Write $\Lambda_{\rm in}=p/2+\Lambda_0(p,q-1,h-1)$ and $m_{\rm in}=m_0(p,q-1,h-1)$. For $|\rho|\le\sqrt\varepsilon$ the inner volume is comparable to a constant. Above this cutoff integrate
  $$|\rho|^{hq-1}(\varepsilon/\rho^2)^{\Lambda_{\rm in}}(1+\log(\rho^2/\varepsilon))^{m_{\rm in}-1}$$
  up to a fixed chart radius. The substitution $v_0=\log(\rho^2/\varepsilon)$ gives the factor $\varepsilon^{hq/2}$ times the integral of $e^{(hq/2-\Lambda_{\rm in})v_0}(1+v_0)^{m_{\rm in}-1}/2$. Expanding $(1+v_0)^{m_{\rm in}-1}$ gives a finite positive sum of the scalar integrals checked in Lean. The resulting recursion is:
  - if $hq < 2\Lambda_{\mathrm{in}}$: $(2\Lambda_0, m_0) = (hq, 1)$ (`blowup_integral_neg`);
  - if $hq = 2\Lambda_{\mathrm{in}}$: $(2\Lambda_0, m_0) = (hq, m_{\mathrm{in}} + 1)$ (`blowup_integral_zero`);
  - if $hq > 2\Lambda_{\mathrm{in}}$: $(2\Lambda_0, m_0) = (2\Lambda_{\mathrm{in}}, m_{\mathrm{in}})$ (`blowup_integral_pos`).

Unrolling this recursion (`blowupRec_eq_discreteMin` in `MAIS_O77.lean`) proves that for all $p, q, h \in \mathbb{N}$:
$$2\Lambda_0(p, q, h) = \min_{0 \le t \le \min(h, q)} \bigl(pt + (h - t)(q - t)\bigr), \qquad m_0(p, q, h) = \#\arg\min_{0 \le t \le \min(h, q)} \bigl(pt + (h - t)(q - t)\bigr).$$
Evaluating the discrete convex quadratic $c(t) = pt + (h-t)(q-t) = t^2 - (h + q - p)t + hq$ yields the four-case closed form (`closedFormZero_eq_discreteMin`) and exact $S_3$-invariance under all permutations of $(p, q, h)$ (`closedFormZero_swap_pq`, `closedFormZero_swap_qh`).

### Step 3.4: Unified Quadratic $\psi$ and Minimal-$\lambda$ Stratification
Substituting $p = N - b$, $q = M - a$, $h = H + r - a - b$, and $x = a + t$ into $s + c(t) = (NM - pq) + pt + (h-t)(q-t)$ produces an exact polynomial cancellation (`unified_quadratic_identity` in `MAIS_O77.lean`):
$$s + c(t) \;=\; N(a + t) + (H + r - (a + t))(M - (a + t)) \;=\; \psi(x),$$
independent of $(a, b)$! As $t$ runs over $[0, \min(h, q)] \cap \mathbb{Z}$, $x = a + t$ runs over $I(a, b) = [a, \min(H + r - b, M)] \cap \mathbb{Z}$. Hence (`fiberLocal_eq_psi_on_I`):
$$2\lambda(a, b) = \min_{x \in I(a, b)} \psi(x), \qquad m(a, b) = \#\arg\min_{x \in I(a, b)} \psi(x).$$
For every feasible $(a, b)$, $I(a, b) \subseteq I(r, r) = [r, \min(H, M)] \cap \mathbb{Z}$. Therefore:
1. $2\lambda(a, b) \ge 2\lambda(r, r) = \min_{x \in I(r, r)} \psi(x) = 2\lambda^{\mathrm{AW}}(M, N, H, r)$ (`awThm26_eq_at_rr`, `fiberLocal_ge_global_min`), proving that $(r, r)$ achieves the global minimum $\lambda^{\mathrm{AW}}$ and maximal multiplicity $m^{\mathrm{AW}}$.
2. $\lambda(a, b) = \lambda^{\mathrm{AW}} \iff I(a, b) \cap X_{\min} \ne \emptyset$ (`minimal_stratum_iff`), and $(\lambda(a, b), m(a, b)) = (\lambda^{\mathrm{AW}}, m^{\mathrm{AW}}) \iff X_{\min} \subseteq I(a, b)$ (`extremal_stratum_iff`).
3. Because $\psi(x + 1) - \psi(x) = 2x + 1 - (H + M + r - N)$ is strictly increasing in $x$, $\#X_{\min} \in \{1, 2\}$, and $\#X_{\min} = 2$ occurs precisely when $x_0 = \frac{H + M + r - N - 1}{2} \in [r, \min(H, M) - 1] \cap \mathbb{Z}$, giving $X_{\min} = \{x_0, x_0 + 1\}$. In that case $(x_0 + 1, r)$ and $(r, H + r - x_0)$ are feasible, intersect $X_{\min}$ in a single point, and therefore attain $\lambda = \lambda^{\mathrm{AW}}$ with $m = 1 < 2 = m^{\mathrm{AW}}$ (concrete minimal witness $(M, N, H, r) = (2, 1, 2, 0)$ formalized in `nonconstant_multiplicity_witness`).

### Step 3.5: Depth-2 Codimension Identity $\lambda(A, B) = \frac12 \operatorname{codim}_{(A, B)}(F_\Phi)$
At $(A, B) \in F_\Phi$ with $\operatorname{rank} A = a$, $\operatorname{rank} B = b$, the local germ of $F_\Phi$ near $(A, B)$ is diffeomorphic (Step 3.2) to $\{U = 0, \; Y X = 0\} \subseteq \mathbb{R}^s \times \mathbb{R}^{p \times h} \times \mathbb{R}^{h \times q} \times \mathbb{R}^{\dim W_{\mathrm{free}}}$. Decomposing $\{Y X = 0\}$ by $t = \operatorname{rank} X \in [0, \min(h, q)]$, the stratum $\{\operatorname{rank} X = t, \; Y X = 0\}$ has $\dim\{\operatorname{rank} X = t\} = t(h + q - t)$ and $\dim\{Y : Y X = 0\} = p(h - t)$, so its codimension in $\mathbb{R}^{ph + hq}$ is
$$ph + hq - \bigl(t(h + q - t) + p(h - t)\bigr) \;=\; pt + (h - t)(q - t) \;=\; c(t).$$
Since $\{Y X = 0\}$ is the finite union of the locally closed rank strata $S_t := \{\operatorname{rank} X = t, \; Y X = 0\}$ ($0 \le t \le \min(h, q)$), each of whose closures contains $(0, 0)$ by radial scaling, its local codimension at $(0, 0)$ is the minimum codimension over these rank strata; adding $s = \operatorname{codim}\{U = 0\}$ yields
$$\operatorname{codim}_{(A, B)}(F_\Phi) \;=\; s + \min_{0 \le t \le \min(h, q)} c(t) \;=\; 2\lambda(A, B),$$
confirming the depth-2 Pepin Lehalleur–Rimányi codimension identity pointwise across every rank stratum of $F_\Phi$.

---

## 4. Proof of Theorem B (Part (b): All Non-Minimal Critical Points)

### Step 4.1: Exact Critical-Point Orthogonality and Universal Rank Drop
Let $w^* = (A^*, B^*)$ be any non-minimal critical point of $L(A, B) = \frac12 \|BA - \Phi\|_F^2$ with nonzero residual $R := \Phi - B^* A^* \ne 0$. The first-order stationarity conditions are (`critical_point_orthogonality` in `MAIS_O77.lean`):
$$B^{*T} R = 0 \in \mathbb{R}^{H \times M}, \qquad R A^{*T} = 0 \in \mathbb{R}^{N \times H}.$$
Consequently $(B^* A^*)^T R = 0$: the column spaces of $B^* A^*$ and $R$ are mutually orthogonal. Since $\Phi = B^* A^* + R$ and $R \ne 0$, the rank of $\Phi$ splits additively as $\operatorname{rank}(\Phi) = \operatorname{rank}(B^* A^*) + \operatorname{rank}(R) \ge \operatorname{rank}(B^* A^*) + 1$, yielding the universal strict rank drop (`saddle_rank_drop`, valid for arbitrary repeated singular values and all non-minimal critical points):
$$\operatorname{rank}(B^* A^*) \;\le\; r - 1.$$

### Step 4.2: Exact Quartic Expansion and Spectrum-Free Hessian Signature
Pick any singular triple $(u, v, s)$ of $R = \Phi - B^* A^*$ with $R v = s u$, $R^T u = s v$, $s > 0$, $\|u\|_2 = \|v\|_2 = 1$. From $B^{*T} R = 0$ and $R A^{*T} = 0$ we immediately have $B^{*T} u = 0$ and $A^* v = 0$. Restricting perturbations $(U, V) \in \mathbb{R}^{H \times M} \times \mathbb{R}^{N \times H}$ to the $2H$-dimensional rank-1 slice $U = x v^T$, $V = u y^T$ ($x, y \in \mathbb{R}^H$), the exact quartic identity (`saddle_exact_quartic_expansion`) simplifies to:
$$L(A^* + x v^T, B^* + u y^T) - L(A^*, B^*) \;=\; \underbrace{\frac12 \|B^* x\|_2^2 + \frac12 \|A^{*T} y\|_2^2 - s \langle x, y \rangle}_{Q_{u, v}(x, y)} \;+\; \frac12 \langle x, y \rangle^2.$$
We obtain explicit, spectrum-free lower bounds on both positive and negative Hessian inertia:
1. **Positive subspace ($n_+ \ge H$, `saddle_hessian_pos_subspace`):** On the $H$-dimensional subspace $\{(x, -x) : x \in \mathbb{R}^H\}$,
   $$Q_{u, v}(x, -x) = \frac12 \|B^* x\|_2^2 + \frac12 \|A^{*T} x\|_2^2 + s \|x\|_2^2 \ge s \|x\|_2^2 > 0 \qquad (x \ne 0).$$
2. **Negative subspace ($n_- \ge H - \operatorname{rank}(B^* A^*) \ge H - r + 1$, `saddle_hessian_neg_subspace`):** Set $W := \ker(B^* A^* A^{*T}) \subseteq \mathbb{R}^H$. By rank–nullity, $\dim W = H - \operatorname{rank}(B^* A^* A^{*T}) \ge H - \operatorname{rank}(B^* A^*) \ge H - r + 1$. For any $0 < \varepsilon < 2 s / (\|B^*\|_F^2 + 1)$, the injective linear map $\varphi_\varepsilon : W \to \mathbb{R}^H \times \mathbb{R}^H$ given by $\varphi_\varepsilon(w) = (s^{-1} A^* A^{*T} w + \varepsilon w, w)$ satisfies $B^*(s^{-1} A^* A^{*T} w + \varepsilon w) = \varepsilon B^* w$ and
   $$Q_{u, v}(\varphi_\varepsilon(w)) = -\frac12 \|A^{*T} w\|_2^2 + \frac12 \varepsilon \bigl(\varepsilon \|B^* w\|_2^2 - 2 s \|w\|_2^2\bigr) < 0 \qquad (w \in W \setminus \{0\}).$$

Thus at **every** non-minimal critical point $w^*$ (with no simple-spectrum hypothesis and no restriction to $C_k$):
$$n_+(H_L(w^*)) \ge H, \qquad n_-(H_L(w^*)) \ge H - r + 1.$$

### Step 4.3: Generalized Morse Normal Form, Band Volume, and Direct Meromorphic Continuation
By the real-analytic Generalized Morse Lemma (splitting lemma), in local analytic coordinates $(p, q, z) \in \mathbb{R}^{n_+} \times \mathbb{R}^{n_-} \times \mathbb{R}^{n_0}$ centered at $w^*$ with $n_0 = H(M + N) - n_+ - n_-$,
$$L(w) - L(w^*) \;=\; \|p\|_2^2 - \|q\|_2^2 + h(z), \qquad h(0) = 0, \; \nabla h(0) = 0, \; \nabla^2 h(0) = 0.$$
Choose $\delta > 0$ small enough that $|h(z)| \le R/8$ on $\|z\| \le \delta$ (where $R$ is the squared radius in $p, q$).
- **Case 1: $H > r \ge 1$ ($n_+ \ge 2$, $n_- \ge 2$).** Passing to polar radii $u = \|p\|_2^2 \in [0, R]$, $v = \|q\|_2^2 \in [0, R]$ gives radial weights $u^a v^b$ with $a = \frac{n_+}{2} - 1 \ge 0$ and $b = \frac{n_-}{2} - 1 \ge 0$. For every fixed $z$ with $|h(z)| \le R/8$ and every $0 < \varepsilon \le R/8$, `indefinite_2d_strip_bounds` establishes uniform two-sided strip bounds
  $$c_1 \varepsilon \;\le\; \mathrm{vol}\bigl\{(p, q) \in B_{\sqrt{R}} \times B_{\sqrt{R}} : \bigl|\|p\|_2^2 - \|q\|_2^2 + h(z)\bigr| < \varepsilon\bigr\} \;\le\; c_2 \varepsilon.$$
  Integrating over $\|z\| \le \delta$ gives $V_\delta(\varepsilon) = \Theta(\varepsilon)$ with zero logarithmic factor, hence $(\lambda_{\mathrm{vol}}(w^*), m_{\mathrm{vol}}(w^*)) = (1, 1)$. Moreover, for any nonnegative smooth cutoff $\varphi \in C_c^\infty(B_\delta(w^*))$ ($\varphi \ge 0$) with $\varphi(w^*) > 0$, the fiber density $G(t) = \frac{d}{dt}\int_{L - L(w^*) < t} \varphi(w) \, dw$ satisfies $G(0) > 0$ and is Lipschitz at $t = 0$ (since $a, b \ge 0$ makes the $t$-derivative of $(t + v - h(z))^a v^b$ integrable in $v$). Applying `saddle_remainder_holomorphic` and `saddle_zeta_meromorphic_decomp` yields the direct meromorphic decomposition on $\{\operatorname{Re}(z) > -2\}$:
  $$Z_\varphi(z) \;=\; \frac{2 G(0) M^{z+1}}{z + 1} + R_G(z), \qquad R_G \text{ holomorphic on } \{\operatorname{Re}(z) > -2\},$$
  exhibiting a unique simple pole at $z = -1$ with residue $2 G(0) > 0$ without appealing to Hironaka resolution of singularities.
- **Case 2: $H = r \ge 2$ ($n_+ \ge 2$, $n_- \ge 1$).** Here $a = \frac{n_+}{2} - 1 \ge 0$ and $b = \frac{n_-}{2} - 1 \ge -\frac12 > -1$. Because $v^b$ remains integrable at $v = 0$ ($\int_0^R v^b dv = \frac{R^{b+1}}{b+1} < \infty$), the same polar strip integral yields $V_\delta(\varepsilon) = \Theta(\varepsilon)$ (and $G(t)$ is $C^{1/2}$ at $t = 0$ with $G(0) > 0$), so $(\lambda(w^*), m(w^*)) = (1, 1)$ via Theorem C (with direct continuation to $\{\operatorname{Re}(z) > -3/2\}$).
- **Case 3: $H = r = 1$ boundary classification.** Here $r = 1$, so by `saddle_rank_drop` every non-minimal critical point has $B^* A^* = 0$ (i.e. $w^* \in C_0$), and in an SVD basis of $\Phi = \sigma_1 e_1 f_1^T$ ($\sigma_1 > 0$), $B^* \in \mathbb{R}^{N \times 1}$, $A^* \in \mathbb{R}^{1 \times M}$ satisfy $B^{*T} e_1 = 0$ and $A^* f_1 = 0$, with $L(A, B) - L(A^*, B^*) = \frac12 \|B A - \sigma_1 e_1 f_1^T\|_F^2 - \frac12 \sigma_1^2$. Writing $A = (x, \tilde{a}^T)$ ($x \in \mathbb{R}, \tilde{a} \in \mathbb{R}^{M-1}$) and $B = (y, \tilde{b}^T)^T$ ($y \in \mathbb{R}, \tilde{b} \in \mathbb{R}^{N-1}$):
  $$L(A, B) - L(A^*, B^*) \;=\; -\sigma_1 x y + \frac12 \bigl(x^2 + \|\tilde{a}\|_2^2\bigr)\bigl(y^2 + \|\tilde{b}\|_2^2\bigr).$$
  - If **$\min(M, N) = 1$** (say $M = 1$, so $\tilde{a}$ is empty; the $N = 1$ case is identical by transposition): then $L - L(w^*) = x\bigl(-\sigma_1 y + \frac12 x (y^2 + \|\tilde{b}\|_2^2)\bigr)$. Since $A^* = 0$ (as $A^* f_1 = 0$ in 1D), $x^* = 0$ and $y^* = 0$, while $\tilde{b}^*$ is arbitrary. In local coordinates $\tilde{y} := -\sigma_1 y + \frac12 x (y^2 + \|\tilde{b}\|_2^2)$ (smooth diffeomorphism near $x = y = 0$), $L - L(w^*) = x \tilde{y}$ independently of $\tilde{b}$! By `indefinite_1d_1d_log_lower` (and matching upper bound), $\mathrm{vol}\{|x \tilde{y}| < \varepsilon\} = \Theta(\varepsilon \log(1/\varepsilon))$, giving $(\lambda(w^*), m(w^*)) = (1, 2)$ everywhere on $C_0$.
  - If **$M \ge 2$ and $N \ge 2$**: since $H = 1$ and $B^* A^* = 0$, at most one of $\tilde{a}^* \in \mathbb{R}^{M-1}$ and $\tilde{b}^* \in \mathbb{R}^{N-1}$ is nonzero.
    - When $\tilde{a}^* \ne 0$ (so $\tilde{b}^* = 0$), writing $\tilde{a} = \tilde{a}^* + \delta\tilde{a}$ and $\tilde{b} = \delta\tilde{b}$, the quadratic part of $L(A, B) - L(A^*, B^*)$ is $-\sigma_1 x y + \frac12 \|\tilde{a}^*\|_2^2 y^2 + \frac12 \|\tilde{a}^*\|_2^2 \|\delta\tilde{b}\|_2^2$. The $(x, y)$-block has determinant $-\frac14 \sigma_1^2 < 0$ (contributing $1$ positive and $1$ negative eigenvalue), while $\frac12 \|\tilde{a}^*\|_2^2 \|\delta\tilde{b}\|_2^2$ is strictly positive definite on $\mathbb{R}^{N-1}$ (contributing $N - 1 \ge 1$ additional positive eigenvalues), giving $n_+ = N \ge 2$, $n_- = 1$, and hence $(\lambda, m) = (1, 1)$ by Case 2. Conversely, when $\tilde{b}^* \ne 0$ (so $\tilde{a}^* = 0$), the transposed expansion gives quadratic part $-\sigma_1 x y + \frac12 \|\tilde{b}^*\|_2^2 x^2 + \frac12 \|\tilde{b}^*\|_2^2 \|\delta\tilde{a}\|_2^2$, giving $n_+ = M \ge 2$, $n_- = 1$, and again $(\lambda, m) = (1, 1)$.
    - At the origin $w^* = (0, 0)$, setting $u = \|\tilde{a}\|_2^2 \in [0, R]$ and $v = \|\tilde{b}\|_2^2 \in [0, R]$ gives $L(A, B) - L(0, 0) = \frac12 u v - \sigma_1 x y + \frac12 v x^2 + \frac12 u y^2 + \frac12 x^2 y^2$. For every fixed $(u, v) \in [0, R]^2$ with $R < \sigma_1$, $(x, y) = (0, 0)$ is a critical point in $(x, y)$ with value $\frac12 u v$ and Hessian $\begin{pmatrix} v & -\sigma_1 \\ -\sigma_1 & u \end{pmatrix}$, whose determinant $u v - \sigma_1^2 \le R^2 - \sigma_1^2 < 0$ is uniformly negative on $[0, R]^2$. Applying the real-analytic parametric Morse change of variables—realized explicitly by $\Delta := \sqrt{\sigma_1^2 - v(u + x^2)}$ and $\xi = \sqrt{\frac{\sigma_1 + \Delta}{2\sigma_1}}\bigl(x - \frac{u + x^2}{\sigma_1 + \Delta} y\bigr)$, $\eta = \sqrt{\frac{\sigma_1 + \Delta}{2\sigma_1}}\bigl(y - \frac{v}{\sigma_1 + \Delta} x\bigr)$, which fixes $(0, 0)$ with Jacobian $D_{(x, y)}(\xi, \eta) = I_2 + O(|x| + |y| + u + v)$ bounded uniformly above and below on a small box $|x|, |y| \le \delta_0$, $0 \le u, v \le R$—transforms the loss exactly into the shifted hyperbola $L(A, B) - L(0, 0) = \frac12 u v - \sigma_1 \xi \eta$. On a uniform box $[-\rho, \rho]^2$ in $(\xi, \eta)$ (with $R^2/(2\sigma_1) \le \rho^2/4$), setting $c = \frac12 u v$: for $c > 2\varepsilon$ the band $|\sigma_1 \xi \eta - c| < \varepsilon$ forces $|\xi| > c/(2\sigma_1 \rho)$ and $\eta$-width $2\varepsilon/(\sigma_1 |\xi|)$, giving area $\le (4\varepsilon/\sigma_1)\log(2\sigma_1 \rho^2/c)$, while for $c \le 2\varepsilon$ it is contained in $\{|\sigma_1 \xi \eta| < 3\varepsilon\}$ of area $O(\varepsilon \log(1/\varepsilon))$, and $\xi \in [\rho/2, \rho]$ gives the uniform lower bound $\ge \varepsilon/\sigma_1$. Integrating $\mathrm{vol}\{|L - L(0, 0)| < \varepsilon \mid u, v\} \asymp \varepsilon \bigl(1 + \log(\rho^2 / \max(\varepsilon, u v))\bigr)$ against the polar Jacobian $u^{(M-3)/2} v^{(N-3)/2} \, du \, dv$ over $[0, R]^2$ converges because $\int_0^R \int_0^R \log(\rho^2/(u v)) u^{(M-3)/2} v^{(N-3)/2} \, du \, dv < \infty$ whenever $(M-3)/2 \ge -1/2 > -1$ and $(N-3)/2 \ge -1/2 > -1$. Therefore $V_\delta(\varepsilon) = \Theta(\varepsilon)$ with no logarithmic blow-up, yielding $(\lambda(0, 0), m(0, 0)) = (1, 1)$.

### Step 4.4: Corollary for MAIS-O7 (Opposing Staircases)
When $H > r \ge 1$, Theorem B(1) gives $\lambda_k = 1$ for every $0 \le k < r$, while $\lambda_r = \lambda^{\mathrm{AW}}(M, N, H, r)$.
- For $r \ge 2$, $\lambda_0 = \lambda_1 = 1$, so strict monotonicity $\lambda_0 < \lambda_1 < \dots < \lambda_r$ fails unconditionally.
- For $r = 1$, strict monotonicity reduces to $1 < \lambda^{\mathrm{AW}}(M, N, H, 1)$, i.e. $2 < 2\lambda^{\mathrm{AW}}(M, N, H, 1) = \min_{1 \le x \le \min(H, M)} (N x + (H + 1 - x)(M - x))$. By `opposing_staircases_r1_iff` in `MAIS_O77.lean` (proved for all $M \ge 1, N \ge 1, H \ge 2$), $2 < 2\lambda^{\mathrm{AW}}(M, N, H, 1) \iff M N \ge 3$ (failing at $(M, N) = (1, 1)$, where $\lambda^{\mathrm{AW}} = \tfrac12 < 1$, and at $(M, N) \in \{(1, 2), (2, 1)\}$, where $\lambda^{\mathrm{AW}} = 1$).

---

## 5. Proof of Theorem C (Unconditional Zeta–Volume Pole Bridge)

Given $V_\delta(t) = \mathrm{vol}\{w \in B_\delta(w^*) : |f(w)| < t\}$ satisfying $c_1 t^\lambda (\log(1/t))^{m-1} \le V_\delta(t) \le c_2 t^\lambda (\log(1/t))^{m-1}$ on $(0, \varepsilon_0]$ ($0 < \varepsilon_0 \le e^{-1}$, $\lambda > 0$, $m = k + 1 \ge 1$), set $z = -\lambda + \eta$ with $0 < \eta < \lambda$. By the layer-cake identity for $|f(w)|^{-\lambda + \eta}$ on $\{|f(w)| < \varepsilon_0\}$, integrating by parts against $V_\delta(t)$ yields the exact Stieltjes/Riemann integral representation
$$\int_{\{|f| < \varepsilon_0\}} |f(w)|^{-\lambda + \eta} \, dw \;=\; \varepsilon_0^{-\lambda + \eta} V_\delta(\varepsilon_0) + (\lambda - \eta) \int_0^{\varepsilon_0} t^{-\lambda + \eta - 1} V_\delta(t) \, dt.$$
Substituting the two-sided bounds on $V_\delta(t)$ reduces the main integral to $\int_\delta^{\varepsilon_0} t^{\eta - 1} (\log(1/t))^k \, dt$. Via the exact change of variables $u = \eta \log(1/t)$ (`ftc_log_power_integral` in `MAIS_O77.lean`):
$$\int_\delta^{\varepsilon_0} t^{\eta - 1} \bigl(\log(1/t)\bigr)^k \, dt \;=\; \eta^{-(k+1)} \int_{\eta \log(1/\varepsilon_0)}^{\eta \log(1/\delta)} e^{-u} u^k \, du.$$
Sending $\delta \downarrow 0$ and controlling the bounded tail $\{|f(w)| \ge \varepsilon_0\}$ (`zeta_volume_pole_bridge` in `MAIS_O77.lean`) gives explicit constants $C_1, C_2 > 0$ such that for all sufficiently small $\eta > 0$,
$$C_1 \eta^{-m} \;\le\; \int_{B_\delta(w^*)} |f(w)|^{-\lambda + \eta} \, dw \;\le\; C_2 \eta^{-m}.$$
Finally, if $Z(z)$ admits any meromorphic continuation across $z = -\lambda$ with Laurent principal part $a_{-p} (z + \lambda)^{-p} + O(|z + \lambda|^{-(p-1)})$ ($a_{-p} \ne 0$, $p \in \mathbb{Z}$), then matching the real-axis asymptotic $\Theta(\eta^{-m})$ as $\eta \downarrow 0$ forces $p = m$ uniquely (`pole_order_unique_of_real_asymp` in `MAIS_O77.lean`). In particular, for any polynomial loss $L$ on a compact ball $B_\delta(w^*)$, Bernstein–Sato / Hironaka resolution guarantees meromorphic continuation of $Z(z)$, so Theorem C unconditionally discharges the zeta–volume bridge (`A7ZetaVolumeBridge`) and identifies $(\lambda_{\mathrm{vol}}, m_{\mathrm{vol}}) = (\lambda, m)$ at every point of both Part (a) and Part (b).

---

## 6. Lean 4.33.0 Formalization Map and Formalization Boundary

All 32 core algebraic, combinatorial, spectral, and analytic theorems are formalized in [`MAIS_O77.lean`](MAIS_O77.lean) and verified under Lean 4.33.0 with `lake env lean --trust=0` (zero errors, zero warnings, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Pillar | Formalized Theorems (`MAIS_O77.*`) | Role in Proof |
| :--- | :--- | :--- |
| **1. Fiber Normal Form** | `norm_equivalence_regular_plus_residual`, `blowup_frobenius_equivalence`, `canonical_block_elimination` | Exact $[\frac12, 2]$ reduction to $\|U\|_F^2 + \|YX\|_F^2$ and blow-up Frobenius equivalence |
| **2. Blow-Up, Closed Form & Stratification** | `discreteMinVal_le`, `exists_discreteMinVal`, `blowupRec_eq_discreteMin`, `closedFormZero_eq_discreteMin`, `closedFormZero_swap_pq`, `closedFormZero_swap_qh`, `unified_quadratic_identity`, `fiberLocal_eq_psi_on_I`, `awThm26_eq_at_rr`, `fiberLocal_ge_global_min`, `minimal_stratum_iff`, `extremal_stratum_iff`, `nonconstant_multiplicity_witness`, `opposing_staircases_r1_iff` | Unrolled pivot blow-up recursion, 4-case $S_3$-invariant formula, unified quadratic $\psi$, exact minimal/extremal strata, non-constant $m$ witness, and MAIS-O7 $r = 1$ iff |
| **3. Non-Minimal Critical Points** | `critical_point_orthogonality`, `saddle_rank_drop`, `saddle_exact_quartic_expansion`, `saddle_hessian_pos_subspace`, `saddle_hessian_neg_subspace` | Spectrum-free rank drop $\operatorname{rank}(B^*A^*) \le r - 1$, exact quartic expansion, $n_+ \ge H$, and $n_- \ge H - r + 1$ via $\ker(B^*A^*A^{*T})$ |
| **4. Analytic Core & Zeta Bridge** | `blowup_integral_zero`, `blowup_integral_pos`, `blowup_integral_neg`, `indefinite_2d_strip_bounds`, `indefinite_1d_1d_log_lower`, `ftc_log_power_integral`, `zeta_volume_pole_bridge`, `pole_order_unique_of_real_asymp`, `saddle_remainder_holomorphic`, `saddle_zeta_meromorphic_decomp` | All 3 blow-up integral regimes, indefinite $n_\pm \ge 2$ strip $\Theta(\varepsilon)$, $1+1$ $\Omega(\varepsilon \log(1/\varepsilon))$, unconditional zeta–volume bridge + unique pole order, and direct complex meromorphic continuation of $Z_\varphi(z)$ across $z = -1$ |

**Clear separation of formalized vs. manuscript arguments:**
- **Machine-checked in Lean 4.33.0 (`--trust=0`):** Every matrix-algebraic normal-form identity, Frobenius norm equivalence, blow-up recursion and closed-form four-case equivalence, $S_3$-invariance, unified quadratic $\psi$ and exact minimal/extremal stratum characterization, opposing-staircases iff, spectrum-free critical-point orthogonality / rank drop / positive & negative Hessian subspaces, all three radial blow-up integrals, 2D indefinite strip bounds, $(1, 1)$ logarithmic lower bound, Stieltjes-to-Gamma change of variables, zeta–volume pole-order uniqueness, and direct complex holomorphy/meromorphic decomposition of the Lipschitz fiber-density zeta integral on $\{\operatorname{Re}(z) > -2\}$.
- **Manuscript arguments:** (i) real-analytic Inverse Function Theorem / diffeomorphism of the local block-elimination coordinates in Step 3.2 and local polar/Fubini assembly of the recursive blow-up charts in Step 3.3; (ii) real-analytic Generalized Morse Lemma and coarea fiber-density regularity ($G(0) > 0$, Lipschitz for $n_+, n_- \ge 2$, $C^{1/2}$ for $n_+ \ge 2, n_- = 1$) in Step 4.3, plus the explicit $H = r = 1, M, N \ge 2$ origin integral; (iii) Hironaka resolution of singularities for the meromorphic continuation of $Z(z)$ across $z = -\lambda$ on the exact-fit fiber. The manuscript applies the scalar integral estimates to chart volumes and the real-axis estimates to the resulting local zeta functions; the Lean declarations verify the component identities and implications under their stated hypotheses.

---

## 7. Numerical Cross-Checks (`verify_o77.py`)

Running `python3 verify_o77.py` independently validates every algebraic, combinatorial, and spectral claim across thousands of configurations:
1. **Zero-target fiber (2,197 triples):** All $(p, q, h) \in \{0, \dots, 12\}^3$ match between the blow-up recursion, discrete minimum of $c(t)$, four-case closed formula, and all $S_3$ permutations.
2. **Unified fiber quadratic & minimal strata (1,127 configurations):** All $(M, N, H) \in \{1, \dots, 7\}^3$ with $0 \le r \le \min(M, N, H)$ confirm $\lambda(a, b) = \frac12 \min_{I(a, b)} \psi$, global attainment at $(r, r)$, exact minimal/extremal loci, and 256 configurations where $m$ is strictly non-constant on the minimal-$\lambda$ locus.
3. **Non-minimal critical points (24 numerical trials):** Random and degenerate trials including repeated singular values, non-monotone critical sets $C_S$, and $H = r$ boundaries confirm exact quartic expansion, $n_+ \ge H$, $n_- \ge H - \operatorname{rank}(B^* A^*) \ge H - r + 1$, and strict negativity on $\varphi_\varepsilon(\ker(B^* A^* A^{*T}))$.
4. **Canonical block normal form:** Numerical trials verify $E_{\mathrm{br}} = Y X + \mathcal{L}(U)$ and the $[\frac12, 2]$ Frobenius norm equivalence.

