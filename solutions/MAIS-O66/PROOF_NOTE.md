# MAIS-O66: Generic Constancy, Sharp Context-Length Dichotomy, and Machine-Checked Normal Form for One-Head Attention Teachers

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Target:** Open Problem MAIS-O66 (`MAIS-A6`, Conjecture 5.3) — prove that for every vocabulary size $v \ge 2$, context length $T \ge 2$, student embedding dimension $e \ge 1$, and teacher embedding dimension $1 \le e_0 < e$, there exists a nonzero real-analytic function $h \colon \mathbb{R}^{d_0} \to \mathbb{R}$ such that the local learning coefficient and multiplicity $\bigl(\lambda(\iota(w^0)),\, m(\iota(w^0))\bigr)$ of the student's population KL loss at the zero-padded teacher $\iota(w^0)$ are constant on $\{w^0 : h(w^0) \neq 0\}$.

**Companion Lean 4.33.0 verification:** `MAIS_O66.lean` (`lake env lean --trust=0`, zero proof holes, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only, 35+ audited theorems).
**Companion numerical verification:** `verify.py`.

---

## Summary of Main Results

Fix integers $v \ge 2$, $T \ge 2$, $e \ge 1$, and $1 \le k < e$, writing $k := e_0$, $r := e - k \ge 1$, $s := v - 1 - k$, $a := v - k = s + 1$, and $d_0 := v k + k^2 + k v$, $d := v e + e^2 + e v$. Let $P := I_v - \frac{1}{v}\mathbf{1}\mathbf{1}^\top \in \mathbb{R}^{v \times v}$ be the orthogonal projection onto $\mathbf{1}^\perp \subset \mathbb{R}^v$, and fix an orthonormal basis $C \in \mathbb{R}^{v \times (v-1)}$ of $\mathbf{1}^\perp$ ($C^\top C = I_{v-1}$, $C C^\top = P$, $C^\top \mathbf{1} = 0$).

For a teacher $\theta = (E^0, Q^0, U^0) \in \mathbb{R}^{d_0}$, write $M^0 := E^0 U^0 C \in \mathbb{R}^{v \times (v-1)}$ for the matrix of centered value logits on constant contexts, and define two polynomial invariants of $\theta$:
$$\mathrm{Sep}(\theta) := \prod_{1 \le i < j \le v} \bigl\|(E^0_i - E^0_j) U^0 P\bigr\|_2^2, \qquad \mathrm{NonConst}(\theta) := \bigl\|P E^0 U^0 P\bigr\|_F^2.$$
Note that $\mathrm{Sep}(\theta) \neq 0$ iff all $v$ rows of $M^0$ are pairwise distinct, whereas $\mathrm{NonConst}(\theta) \neq 0$ iff $M^0$ has at least two distinct rows.

### Theorem 1 (Full Generic Constancy, Simplified 3-Term Normal Form, and Sharpened $T$-Dependent Locus)

Define the explicit nonzero polynomials $h_2, h_{\ge 3} \colon \mathbb{R}^{d_0} \to \mathbb{R}$ by
$$h_2(\theta) := \begin{cases} \mathrm{Sep}(\theta)\,\det\!\bigl((E^0)^\top P E^0\bigr)\,\det\!\bigl(U^0 P (U^0)^\top\bigr), & 1 \le k \le v - 1, \\[4pt] \mathrm{Sep}(\theta)\,\det\!\bigl(E^0 (E^0)^\top\bigr), & k \ge v, \end{cases}$$
$$h_{\ge 3}(\theta) := \begin{cases} \det\!\bigl((E^0)^\top P E^0\bigr)\,\det\!\bigl(U^0 P (U^0)^\top\bigr), & 1 \le k \le v - 1, \\[4pt] \mathrm{NonConst}(\theta)\,\det\!\bigl(E^0 (E^0)^\top\bigr), & k \ge v. \end{cases}$$
Set $h_T := h_2$ for $T = 2$ and $h_T := h_{\ge 3}$ for $T \ge 3$. Then $h_2 \not\equiv 0$, $h_{\ge 3} \not\equiv 0$, and $\{h_2 \neq 0\} \subseteq \{h_{\ge 3} \neq 0\}$ always, with equality when $v = 2$ or $k = v - 1$ (at $k = v - 1$, $\det((E^0)^\top P E^0) \neq 0$ forces the $v$ rows of $E^0$ to be pairwise distinct because $\operatorname{rank}(P E^0) = v - 1$ leaves $\ker((P E^0)^\top) = \mathbb{R}\mathbf{1}$, while $\det(U^0 P (U^0)^\top) \neq 0$ makes $A^0 = U^0 C \in \mathbb{R}^{(v-1)\times(v-1)}$ invertible, so $M^0 = E^0 A^0$ automatically has pairwise distinct rows and $\mathrm{Sep}(\theta) \neq 0$) and strict inclusion $\{h_2 \neq 0\} \subsetneq \{h_{\ge 3} \neq 0\}$ whenever $v \ge 3$ and $k \neq v - 1$. For every teacher $\theta$ with $h_T(\theta) \neq 0$:

1. **Wide-teacher regime ($k \ge v$):** The population loss $K$ is locally two-sided comparable to $\|y\|_2^2$ in analytic coordinates with $\dim y = 2v(v-1)$, and
   $$\bigl(\lambda(\iota(\theta)),\, m(\iota(\theta))\bigr) \;=\; \bigl(v(v-1),\; 1\bigr).$$
2. **Narrow-teacher regime ($1 \le k \le v - 1$):** There exist local analytic coordinates around $\iota(\theta)$ splitting $\mathbb{R}^d$ into a regular block $u \in \mathbb{R}^{k(2v-1)}$, a residual block $(L, W, X, Z) \in \mathbb{R}^{a \times r} \times \mathbb{R}^{r \times (v-1)} \times \mathbb{R}^{k \times r} \times \mathbb{R}^{r \times r}$, and flat coordinates absent from the loss, in which
   $$K \;\asymp\; \|u\|_2^2 + G_{v, e, k}(L, W, X, Z),$$
   where $G_{v, e, k}$ is the teacher- and $T$-independent 3-term polynomial germ
   $$G_{v, e, k}(L, W, X, Z) \;=\; \|L W\|_F^2 + \|X \bar L^\top\|_F^2 + \|L Z \bar L^\top\|_F^2,$$
   with $\bar L \in \mathbb{R}^{s \times r}$ denoting $L$ with its first row deleted (and terms involving $\bar L$ absent when $s = 0$). Writing $(\lambda_G, m_G)$ for the local pair of $G_{v, e, k}$ at the origin,
   $$\bigl(\lambda(\iota(\theta)),\, m(\iota(\theta))\bigr) \;=\; \left(\frac{k(2v - 1)}{2} + \lambda_G,\; m_G\right).$$

In particular, a single value serves the entire principal open set $\{h_T \neq 0\}$ (not merely each connected component), is independent of $T \ge 2$ on $\{h_2 \neq 0\}$ and independent of $T \ge 3$ on $\{h_{\ge 3} \neq 0\}$, and depends only on $(v, e, k)$, settling Conjecture 5.3 of `MAIS-A6` in full strength.

### Theorem 2 (Exact $T = 2$ vs. $T \ge 3$ Collision Dichotomy)

The shrinking of the exceptional locus from $\{h_2 = 0\}$ to $\{h_{\ge 3} = 0\}$ when passing from $T = 2$ to $T \ge 3$ reflects a genuine change in the local learning coefficient on partial-collision strata. Specifically, for $k \ge v$ and any teacher $\theta$ with $\det(E^0 (E^0)^\top) \neq 0$, let
$$c(\theta) := \bigl|\bigl\{\{i, j\} \subset [v] : i < j,\; E^0_i U^0 P = E^0_j U^0 P\bigr\}\bigr| \in \Bigl\{0, 1, \dots, \binom{v}{2}\Bigr\}$$
be the number of unordered colliding value-row pairs. Then:
$$\bigl(\lambda(\iota(\theta)),\, m(\iota(\theta))\bigr) \;=\; \begin{cases} \bigl(v(v-1) - c(\theta),\; 1\bigr), & T = 2 \text{ and any } 0 \le c(\theta) \le \binom{v}{2}, \\[4pt] \bigl(v(v-1),\; 1\bigr), & T \ge 3 \text{ and } 0 \le c(\theta) < \binom{v}{2}, \\[4pt] \bigl(\frac{v(v-1)}{2},\; 1\bigr), & T \ge 3 \text{ and } c(\theta) = \binom{v}{2}. \end{cases}$$
Thus, whenever $v \ge 3$ and $1 \le c(\theta) < \binom{v}{2}$, the local learning coefficient jumps by $+c(\theta)$ between $T = 2$ and $T \ge 3$: pairwise separation $\mathrm{Sep}(\theta) \neq 0$ is **strictly necessary** at $T = 2$ and **strictly unnecessary** at $T \ge 3$.

### Theorem 3 (Exact Codimension-1 Family, Universal Ceiling, and Spectral Determinant Reduction)

1. **Exact closed form for all codimension-1 teachers ($k = v - 1$, all $v \ge 2$, $T \ge 2$, $r = e - (v - 1) \ge 1$):** Here $s = 0$, $a = 1$, and $G_{v, e, v-1}(L, W) = \|L W\|_2^2$ on $\mathbb{R}^{1 \times r} \times \mathbb{R}^{r \times (v-1)}$, yielding
   $$\bigl(\Lambda(v, T, e, v-1),\, M(v, T, e, v-1)\bigr) \;=\; \begin{cases} \left(\dfrac{(v-1)(2v-1) + r}{2},\; 1\right), & 1 \le r < v - 1, \\[8pt] \bigl(v(v-1),\; 2\bigr), & r = v - 1, \\[4pt] \bigl(v(v-1),\; 1\bigr), & r > v - 1. \end{cases}$$
   In particular, for the minimal open instance $(v, T, e, e_0) = (2, T, 2, 1)$ ($r = 1 = v - 1$), $(\Lambda, M) = (2, 2)$ for every $T \ge 2$.
2. **Universal ceiling:** For every $v \ge 2$, $T \ge 2$, and $1 \le k < e$, $\Lambda(v, T, e, k) \le v(v - 1)$.
3. **Conditional spectral determinant reduction:** For general $1 \le k \le v - 1$, integrating $(W, X, Z)$ out of $\exp(-N\, G_{v, e, k}(L, W, X, Z))$ yields the exact spectral product
   $$\det(I_r + N L^\top L)^{-(v-1)/2}\, \det(I_r + N \bar L^\top \bar L)^{-k/2} \prod_{j=1}^{\bar m} \det(I_r + N \bar\sigma_j^2 L^\top L)^{-1/2},$$
   where $\bar\sigma_1 \ge \dots \ge \bar\sigma_{\bar m}$ are the singular values of $\bar L$, and every factor $\det(I_r + \alpha L^\top L)$ evaluates explicitly via the rank-1 Matrix Determinant Lemma (`matrix_det_lemma_diag`):
   $$\det(I_r + \alpha \bar L^\top \bar L + \alpha L_1^\top L_1) \;=\; \left(\prod_{j=1}^{\bar m} (1 + \alpha \bar\sigma_j^2)\right)\left(1 + \alpha\|u_\perp\|_2^2 + \sum_{j=1}^{\bar m} \frac{\alpha u_j^2}{1 + \alpha \bar\sigma_j^2}\right).$$

### Theorem 4 (Complete Stratification of $\mathbb{R}^{d_0}$ for $(v, T, e, e_0) = (2, T, 2, 1)$)

Write $E^0 = (g_1, g_2)^\top \in \mathbb{R}^{2 \times 1}$, $Q^0 = (q_0) \in \mathbb{R}^{1 \times 1}$, and $c := (U^0_{11} - U^0_{12}) / \sqrt{2} \in \mathbb{R}$. For every $T \ge 2$ and every teacher $\theta \in \mathbb{R}^5$,
$$\bigl(\lambda(\iota(\theta)),\, m(\iota(\theta))\bigr) \;=\; \begin{cases} (2,\; 2), & (g_1 - g_2)\,c \neq 0 \quad (\{h_T \neq 0\}), \\[4pt] (1,\; 1), & g_1 = g_2 \text{ and } c \neq 0, \\[4pt] (1,\; 2), & c = 0 \quad (\text{for all } E^0 \in \mathbb{R}^2). \end{cases}$$
In particular, $\{h_T \neq 0\} = \{(g_1 - g_2) c \neq 0\}$ is the exact maximal open subset of $\mathbb{R}^5$ on which the local pair takes the generic value $(2, 2)$.

---

## Relation to Prior Upstream Work

An unscreened candidate proof for MAIS-O66 (GitHub issue #29 on `Math-for-AI-Safety/MAIS`) proposed the two-feature reduction to $(M, S)$, the two-stage $\mathrm{GL}(e)$ gauge reduction, the polynomial $h_2(\theta)$, and the 4-term germ $\|LD\|_F^2 + \|LY\|_F^2 + \|X\bar L^\top\|_F^2 + \|LZ\bar L^\top\|_F^2$, with no formal proof verification and with closed-form evaluation limited to $k \ge v$ and $(2, 2, 2, 1)$. The present work independently verifies and strictly extends that analysis in five respects:

1. **Lean 4.33.0 companion.** The algebraic identities, explicit inverses, scalar integrals and comparison lemmas listed in the verification map are checked in `MAIS_O66.lean`.
2. **Sharper generic locus for $T \ge 3$** ($h_{\ge 3}$, dropping $\mathrm{Sep}(\theta)$ from the polynomial for $k \le v - 1$ and weakening it to $\mathrm{NonConst}(\theta)$ for $k \ge v$ via explicit closed-form rational-log inversion on three-token contexts; $\{h_2 \neq 0\} \subseteq \{h_{\ge 3} \neq 0\}$ holds with equality at $v = 2$ or $k = v - 1$ and is strict whenever $v \ge 3$ and $k \neq v - 1$).
3. **Exact $T = 2$ vs. $T \ge 3$ collision dichotomy** (Theorem 2), proving that $\mathrm{Sep}(\theta)$ is genuinely required at $T = 2$ (where colliding value rows drop $\lambda$ by $c(\theta)$) and genuinely redundant at $T \ge 3$.
4. **Simplified 3-term universal germ** $G_{v, e, k}(L, W, X, Z)$ merging $W = [D \mid Y] \in \mathbb{R}^{r \times (v-1)}$, together with the exact closed form for the entire codimension-1 family $k = v - 1$ (all $v \ge 2$, $T \ge 2$, $r \ge 1$) and the rank-1 Matrix Determinant Lemma reduction.
5. **Complete stratification of $\mathbb{R}^5$** for $(v, T, e, e_0) = (2, T, 2, 1)$, proving sharpness of $\{h_T \neq 0\}$.

---

## Proof of Theorem 1

### Step 1: Centering Split and Reduction of Population KL to $(M, S)$

Because $P = I_v - \frac{1}{v}\mathbf{1}\mathbf{1}^\top$ is self-adjoint and idempotent with $P\mathbf{1} = 0$ (`centeringProj_transpose`, `centeringProj_idempotent`, `centeringProj_mul_ones`) and $C \in \mathbb{R}^{v \times (v-1)}$ satisfies $C^\top C = I_{v-1}$, $C C^\top = P$, $C^\top \mathbf{1} = 0$, the map
$$U \;\longmapsto\; (A, b) := \bigl(U C,\; \tfrac{1}{v} U \mathbf{1}\bigr)$$
is a linear isomorphism with explicit inverse $U = A C^\top + b \mathbf{1}^\top$ (`U_split_reconstruct`). Define the polynomial feature matrices
$$M := E A = E U C \in \mathbb{R}^{v \times (v-1)}, \qquad H := E Q E^\top \in \mathbb{R}^{v \times v}, \qquad S := H C = E Q E^\top C \in \mathbb{R}^{v \times (v-1)},$$
with teacher values $M^0, H^0, S^0$ at $\iota(\theta)$. For any context $x = (x_1, \dots, x_T) \in [v]^T$, the centered logit is $\hat\ell_w(x) := \ell_w(x) C = \sum_{t=1}^T \alpha_t(x)\, M_{x_t}$ and satisfies $\|\ell_w(x) P\|_2^2 = \|\hat\ell_w(x)\|_2^2$ (`centered_logit_norm_eq`).

**From KL divergence to centered logits.** For each fixed $x \in [v]^T$, the map $\delta \mapsto \mathrm{KL}(\mathrm{softmax}(\ell^0(x)) \,\|\, \mathrm{softmax}(\ell^0(x) + \delta))$ on $\mathbf{1}^\perp$ is real-analytic, nonnegative, vanishes to second order at $\delta = 0$, and has Hessian equal to the covariance (Fisher information) matrix of $p = \mathrm{softmax}(\ell^0(x))$, which has strictly positive entries (`softmaxVec_pos`, `softmaxVec_sum_one`). By `categorical_fisher_pos_def`, for every nonzero $u \in \mathbf{1}^\perp$,
$$\sum_{i=1}^v p_i u_i^2 - \left(\sum_{i=1}^v p_i u_i\right)^2 = \sum_{i=1}^v p_i (u_i - \bar u_p)^2 > 0.$$
Hence this Hessian is strictly positive definite on $\mathbf{1}^\perp$. Summing over the finite input set $[v]^T$ yields, near $\iota(\theta)$,
$$K(w) \;\asymp\; \sum_{x \in [v]^T} \bigl\|\hat\ell_w(x) - \hat\ell_{\iota(\theta)}(x)\bigr\|_2^2.$$

**From score differences to $S$.** Set $\rho_{ji} := H_{ji} - H_{jj}$. By `score_feature_from_diffs` and `score_diffs_from_feature`,
$$S_{j, m} = \sum_{i=1}^v \rho_{ji}\, C_{i, m}, \qquad \rho_{ji} = \sum_{m=1}^{v-1} S_{j, m} (C_{i, m} - C_{j, m}),$$
and by `score_diffs_frob_equiv` (via the rowwise variance identity $\sum_i (h_i - h_j)^2 = \|h P\|_2^2 + v(h_j - \bar h)^2$),
$$\|S - S^0\|_F^2 \;\le\; \sum_{j=1}^v \sum_{i=1}^v (\rho_{ji} - \rho^0_{ji})^2 \;\le\; (v + 1)\, \|S - S^0\|_F^2.$$

**Exact analytic equivalence of residual and feature ideals.**
- *Direction $(\hat\ell_w - \hat\ell_{\iota(\theta)}) \subseteq (M - M^0, S - S^0)$:* By shift invariance of softmax (`softmaxVec_shift_inv`), $\alpha(x)$ depends on $H$ solely through $(\rho_{x_T, i})_i$, hence analytically on $S$ alone. Therefore each $\hat\ell_w(x) = \sum_{t=1}^T \alpha_t(x) M_{x_t}$ is a real-analytic function of $(M, S)$, so $\hat\ell_w(x) - \hat\ell_{\iota(\theta)}(x)$ lies in the analytic ideal generated by $(M - M^0, S - S^0)$ at $\iota(\theta)$ by Taylor's theorem with integral remainder.
- *Direction $(M - M^0, S - S^0) \subseteq (\hat\ell_w - \hat\ell_{\iota(\theta)})$:*
  1. On every constant context $x = (i, \dots, i)$, `constant_context_recovers_M` gives $\hat\ell_w(x) = M_i$ identically, so $M - M^0$ lies directly in the residual tuple.
  2. Fix any ordered pair $(j, i)$ with $i \neq j$. If $M^0_i \neq M^0_j$, consider the two-token context $x = (i, \dots, i, j)$. By `two_token_context_formula`,
     $$\hat\ell_w(x) = M_j + \sigma_T(\rho_{ji})(M_i - M_j), \qquad \sigma_T(\tau) := \frac{(T - 1) e^\tau}{1 + (T - 1) e^\tau}.$$
     Choose a linear functional $\eta_{ji}$ on $\mathbb{R}^{1 \times (v-1)}$ with $\eta_{ji}(M^0_i - M^0_j) = 1$. Near $\iota(\theta)$, $\eta_{ji}(M_i - M_j) \neq 0$ and $y := \frac{\eta_{ji}(\hat\ell_w(x) - M_j)}{\eta_{ji}(M_i - M_j)} = \sigma_T(\rho_{ji}) \in (0, 1)$ (`sigmaT_pos`, `sigmaT_lt_one`, `sigmaT_hasDerivAt`). By `sigmaT_explicit_inv`,
     $$\rho_{ji} = \log\!\left(\frac{y}{(T - 1)(1 - y)}\right)$$
     is an explicit real-analytic function of $(\hat\ell_w(x), M_i, M_j)$ near $\iota(\theta)$, so $\rho_{ji} - \rho^0_{ji}$ lies in the residual ideal. When $\mathrm{Sep}(\theta) \neq 0$ (in particular whenever $h_2(\theta) \neq 0$), this covers every pair $i \neq j$ for all $T \ge 2$.
  3. Now suppose $T \ge 3$ and $\mathrm{NonConst}(\theta) \neq 0$, and suppose $M^0_i = M^0_j$ for some $i \neq j$. Since $M^0$ is not row-constant, there exists $m \in [v]$ with $M^0_m \neq M^0_j = M^0_i$. By (2), $\rho_{jm} - \rho^0_{jm}$ is already in the residual ideal. Consider the three-token context $x = (i, \dots, i, m, j)$ ($T - 2 \ge 1$ copies of $i$, one $m$, and query token $j$). By `three_token_context_formula`,
     $$\hat\ell_w(x) - M_j = \frac{(T - 2) e^{\rho_{ji}} (M_i - M_j) + e^{\rho_{jm}} (M_m - M_j)}{(T - 2) e^{\rho_{ji}} + e^{\rho_{jm}} + 1}.$$
     Choose a linear functional $\eta$ with $\eta(M^0_m - M^0_j) = 1$, and set $g := \eta(\hat\ell_w(x) - M_j)$, $a := \eta(M_i - M_j)$, $b := \eta(M_m - M_j)$. At $\iota(\theta)$, $a^0 = 0$, $b^0 = 1$, and `three_token_teacher_signs` proves that both $(T - 2)(g^0 - a^0) > 0$ and $(b^0 - g^0)e^{\rho^0_{jm}} - g^0 > 0$. By `three_token_explicit_inv`,
     $$\rho_{ji} = \log\!\left(\frac{(b - g) e^{\rho_{jm}} - g}{(T - 2)(g - a)}\right)$$
     is an explicit real-analytic function of $(\hat\ell_w(x), M_i, M_j, M_m, \rho_{jm})$ near $\iota(\theta)$, so $\rho_{ji} - \rho^0_{ji}$ lies in the residual ideal.
  4. For $1 \le k \le v - 1$ and $T \ge 3$, `nonconst_from_rank_conditions` proves that $\det((E^0)^\top P E^0) \det(U^0 P (U^0)^\top) \neq 0$ automatically implies $P E^0 U^0 P \neq 0$, i.e. $\mathrm{NonConst}(\theta) \neq 0$.

Consequently, whenever $h_T(\theta) \neq 0$, the residual tuple and the entries of $(M - M^0, S - S^0)$ generate the same analytic ideal at $\iota(\theta)$, giving the polynomial feature comparison
$$K(w) \;\asymp\; \|M - M^0\|_F^2 + \|S - S^0\|_F^2 \qquad \text{near } \iota(\theta).$$

### Step 2: Comparison Normal Form in the Narrow-Teacher Regime ($1 \le k \le v - 1$)

Assume $h_T(\theta) \neq 0$ with $1 \le k \le v - 1$. Then $\det((E^0)^\top P E^0) = \det((C^\top E^0)^\top (C^\top E^0)) \neq 0$ and $\det(U^0 P (U^0)^\top) = \det(A^0 (A^0)^\top) \neq 0$, where $A^0 = U^0 C \in \mathbb{R}^{k \times (v-1)}$. Thus $\operatorname{rank}((E^0)^\top C) = k$ and $\operatorname{rank}(A^0) = k$.

1. **Normalizing $A^0$.** Pick $R_0 \in \mathrm{GL}(v - 1)$ with $A^0 R_0 = [I_k, 0]$. Replacing $A$ by $A R_0$ is a linear isomorphism that replaces $M - M^0$ by $(M - M^0) R_0$ (preserving $\|\cdot\|_F$ up to constants) and leaves $S$ unchanged. We therefore assume $A^0 = [I_k, 0]$.
2. **Exact $\mathrm{GL}(e)$ gauge invariance.** By `gauge_invariance_M` and `gauge_invariance_S`, for every $\Gamma \in \mathrm{GL}(e)$, $(E, A, Q) \mapsto (E \Gamma, \Gamma^{-1} A, \Gamma^{-1} Q \Gamma^{-\top})$ preserves both $M$ and $S$ identically.
3. **First gauge reduction ($\Gamma_1$).** Split $A = [A_1, A_2]$ ($A_1 \in \mathbb{R}^{e \times k}$, $A_2 \in \mathbb{R}^{e \times s}$) and $A_1 = \begin{pmatrix} A_{11} \\ A_{21} \end{pmatrix}$ ($A_{11} \in \mathbb{R}^{k \times k}$, $A_{21} \in \mathbb{R}^{r \times k}$). Near $\iota(\theta)$, $A_{11}$ is near $I_k$, hence invertible. By `gamma1_mul_inv`, `gamma1_inv_mul`, and `gamma1_normalizes_A1`, the block matrix $\Gamma_1 = \begin{pmatrix} A_{11} & 0 \\ A_{21} & I_r \end{pmatrix}$ has explicit analytic inverse $\Gamma_1^{-1} = \begin{pmatrix} A_{11}^{-1} & 0 \\ -A_{21} A_{11}^{-1} & I_r \end{pmatrix}$ satisfying $\Gamma_1^{-1} A_1 = \begin{pmatrix} I_k \\ 0 \end{pmatrix}$. Passing to coordinates $(E\Gamma_1, A_1, \Gamma_1^{-1} A_2, \Gamma_1^{-1} Q \Gamma_1^{-\top}, b)$ is a local analytic diffeomorphism (with explicit inverse since $\Gamma_1$ depends only on $A_1$) in which $(M, S)$ no longer depends on $(A_1, b)$, and $A = \begin{pmatrix} I_k & B \\ 0 & D \end{pmatrix}$ with $B \in \mathbb{R}^{k \times s}$, $D \in \mathbb{R}^{r \times s}$ vanishing at $\iota(\theta)$.
4. **Adapted complement.** Since $\varrho(z) := z^\top C$ has kernel $\mathbb{R}\mathbf{1}$ and is injective on $\operatorname{col}(E^0)$, pick a complement $W' \subseteq \mathbb{R}^{1 \times (v-1)}$ of $\varrho(\operatorname{col}(E^0))$ ($\dim W' = s$) and put $W := (\varrho|_{\mathbf{1}^\perp})^{-1}(W') \subseteq \mathbf{1}^\perp$. Then $\mathbb{R}^v = \operatorname{col}(E^0) \oplus \mathbb{R}\mathbf{1} \oplus W$. Let $J = [j_0, J_W] \in \mathbb{R}^{v \times (1 + s)}$ where $j_0 = \mathbf{1}$ and the columns of $J_W$ form a basis of $W$. Then $[E^0, J] \in \mathrm{GL}(v)$, so $R_{\mathrm{tok}} := [E^0, J]^{-1} \in \mathrm{GL}(v)$ exists, and the rows of $(E^0)^\top C$ and $J_W^\top C$ form a basis of $\mathbb{R}^{1 \times (v-1)}$, so $R_{\mathrm{ctr}} := \begin{pmatrix} (E^0)^\top C \\ J_W^\top C \end{pmatrix}^{-1} \in \mathrm{GL}(v-1)$ satisfies $(E^0)^\top C R_{\mathrm{ctr}} = [I_k, 0]$ and $J^\top C R_{\mathrm{ctr}} = \begin{pmatrix} 0 & 0 \\ 0 & I_s \end{pmatrix}$.
5. **Second gauge reduction ($\Gamma_2$).** Write $E = [E_1, E_2]$ ($E_1 \in \mathbb{R}^{v \times k}$, $E_2 \in \mathbb{R}^{v \times r}$). Near $E_1 = E^0$, $[E_1, J]$ stays invertible, so $E_2 = E_1 \Xi + J L$ uniquely and analytically with $\Xi \in \mathbb{R}^{k \times r}$, $L \in \mathbb{R}^{a \times r}$ vanishing at $\iota(\theta)$. By `gamma2_mul_inv`, `gamma2_inv_mul`, `gamma2_action_E`, and `gamma2_action_A`, $\Gamma_2 = \begin{pmatrix} I_k & -\Xi \\ 0 & I_r \end{pmatrix}$ sends $[E_1, E_1 \Xi + J L] \mapsto [E_1, J L]$ and $\begin{pmatrix} I_k & B \\ 0 & D \end{pmatrix} \mapsto \begin{pmatrix} I_k & B + \Xi D \\ 0 & D \end{pmatrix}$. Retaining $\Xi$ and renaming $B + \Xi D$ to $B$ gives an analytic diffeomorphism with coordinates $(E_1, B, Q_{11};\; L, D, X, Y, Z;\; A_1, \Xi, b)$, where $Q = \begin{pmatrix} Q_{11} & X \\ Y & Z \end{pmatrix}$ and $(A_1, \Xi, b)$ is absent from $(M, S)$. The total coordinate count matches $d = ve + e^2 + ev$ (`dim_total_parameter`).
6. **Exact normal form and Hadamard elimination.** By `normal_form_M_general`,
   $$M - M^0 = \bigl[E_1 - E^0,\;\; (E_1 - E^0) B + E^0 B + J L D\bigr],$$
   and at $E_1 = E^0$, `normal_form_M_at_E0` and `normal_form_S_at_E0` give the exact block identities
   $$R_{\mathrm{tok}} (E^0 B + J L D) = \begin{pmatrix} B \\ L D \end{pmatrix}, \qquad R_{\mathrm{tok}} \bigl(S|_{E_1 = E^0} - S^0\bigr) R_{\mathrm{ctr}} = \begin{pmatrix} Q_{11} - Q^0 & X \bar L^\top \\ L Y & L Z \bar L^\top \end{pmatrix}.$$
   Because $S(E_1) - S(E^0) = [E_1 - E^0, 0] Q [E_1, JL]^\top C + [E^0, JL] Q [E_1 - E^0, 0]^\top C$ and $(E_1 - E^0) B$ are both linear in $E_1 - E^0$ with coefficients bounded on a compact neighborhood of $\iota(\theta)$, `hadamard_comparison_bounds` yields explicit two-sided comparison constants $\frac{1}{2(1 + C^2)}$ and $2(1 + C^2)$ replacing $E_1$ by $E^0$ in the second block of $M$ and in $S$. Merging $W := [D \mid Y] \in \mathbb{R}^{r \times (v-1)}$ via `germ_four_to_three_terms` ($\|LD\|_F^2 + \|LY\|_F^2 = \|LW\|_F^2$) and setting $u := (E_1 - E^0, B, Q_{11} - Q^0)$ of dimension $vk + k(v-1-k) + k^2 = k(2v - 1)$ (`dim_regular_block`), we obtain
   $$K \;\asymp\; \|u\|_2^2 + G_{v, e, k}(L, W, X, Z).$$
7. **Transfer of the local pair.** Two-sided comparability and analytic diffeomorphisms preserve the sublevel-volume asymptotics and hence the local pair (`asymp_pair_unique`), flat coordinates $(A_1, \Xi, b)$ scale the sublevel volume by a positive constant, and adding $\|u\|_2^2$ on $\mathbb{R}^{k(2v-1)}$ shifts $\lambda$ by $\frac{k(2v-1)}{2}$ while preserving $m$ (`regular_block_convolve_bounds`, proving MAIS-A6 Lemma 2.4(i) with explicit two-sided bounds). Because $G_{v, e, k}$ is nonnegative, vanishes at $0$, and is nonzero (as $a, r, v - 1 \ge 1$ makes $\|LW\|_F^2 \not\equiv 0$), we conclude $(\lambda(\iota(\theta)), m(\iota(\theta))) = \bigl(\frac{k(2v-1)}{2} + \lambda_G, m_G\bigr)$.

### Step 3: Wide-Teacher Submersion Regime ($k \ge v$)

Assume $h_T(\theta) \neq 0$ with $k \ge v$. Since $\det(E^0 (E^0)^\top) \neq 0$, $E^0 \in \mathbb{R}^{v \times k}$ has a right inverse $R_E \in \mathbb{R}^{k \times v}$ ($E^0 R_E = I_v$), and $(E^0)^\top C \in \mathbb{R}^{k \times (v-1)}$ has full column rank $v - 1$, hence a left inverse $R_Q \in \mathbb{R}^{(v-1) \times k}$ ($R_Q (E^0)^\top C = I_{v-1}$). By `submersion_right_inverse_k_ge_v`, the differential of $\Phi(E, Q, A) = (M, S)$ at $\iota(\theta)$, restricted to $(\delta A_{\mathrm{top}}, \delta Q_{11})$ with $\delta E = 0$, maps $(R_E W_1, R_E W_2 R_Q) \mapsto (W_1, W_2)$ for every $(W_1, W_2) \in \mathbb{R}^{v \times (v-1)} \times \mathbb{R}^{v \times (v-1)}$. Thus $\Phi$ is a submersion at $\iota(\theta)$ onto $\mathbb{R}^{2v(v-1)}$. By the rank theorem, $K \asymp \|y\|_2^2$ with $\dim y = 2v(v-1)$, yielding $(\lambda(\iota(\theta)), m(\iota(\theta))) = (v(v-1), 1)$.

### Step 4: Non-Vanishing of $h_2$ and $h_{\ge 3}$

For every $v \ge 2$ and $1 \le k \le v - 1$, `witness_le_h_pos` exhibits an explicit teacher $(E^0_*, U^0_*)$ — with $E^0_*$ having rows $0 \dots k - 1$ equal to $I_k$ and rows $k \dots v - 1$ equal to $(i - k + 2, 0, \dots, 0)$, and $U^0_* = [I_k \mid 0]$ — and proves strictly positive definiteness of $(E^0_*)^\top P E^0_*$ (`witness_le_E_gram_det_pos`), strictly positive definiteness of $U^0_* P (U^0_*)^\top$ (`witness_le_U_gram_det_pos`), and $\mathrm{Sep}(E^0_*, U^0_*) > 0$ (`witness_le_sep_pos`), hence $h_2(\theta_*) > 0$ and $h_{\ge 3}(\theta_*) > 0$. For every $v \ge 2$ and $k \ge v$, `witness_ge_h_pos` exhibits $E^0_* = [I_v \mid 0]$ and $(U^0_*)_{i, m} = i\,\delta_{m, 0}$, proving $E^0_* (E^0_*)^\top = I_v$ and $\mathrm{Sep}(E^0_*, U^0_*) > 0$, hence $h_2(\theta_*) > 0$ and $h_{\ge 3}(\theta_*) > 0$. This completes the proof of Theorem 1. $\square$

---

## Proof of Theorem 2 ($T = 2$ vs. $T \ge 3$ Collision Dichotomy)

Fix $k \ge v$ and $\theta$ with $\det(E^0 (E^0)^\top) \neq 0$, and let $R_E \in \mathbb{R}^{k \times v}$ satisfy $E^0 R_E = I_v$.

- **Case $T \ge 3$:** If $c(\theta) < \binom{v}{2}$, then $M^0$ is not row-constant, so $h_{\ge 3}(\theta) \neq 0$ and Theorem 1 gives $(v(v-1), 1)$. If $c(\theta) = \binom{v}{2}$, then all rows of $M^0$ coincide ($M^0_i = \bar m$ for all $i$). For every context $x \in [v]^T$, $\hat\ell_w(x) - \hat\ell_{\iota(\theta)}(x) = \sum_{t=1}^T \alpha_t(x)(M_{x_t} - \bar m)$ is a convex combination of $\{M_i - \bar m\}$, so $K \asymp \|M - M^0\|_F^2$. Since $M = E A$ is a submersion onto $\mathbb{R}^{v \times (v-1)}$ at $\iota(\theta)$ (via $\delta A_{\mathrm{top}} = R_E W_1$), the codimension is $v(v - 1)$, giving $(\frac{v(v-1)}{2}, 1)$.
- **Case $T = 2$:** Partition the $v^2$ contexts of length $2$ into:
  1. the $v$ constant contexts $(i, i)$, which recover $M - M^0$;
  2. the $v(v-1) - 2c(\theta)$ non-colliding two-token contexts $(i, j)$ ($i \neq j$, $M^0_i \neq M^0_j$), which by Step 1 recover the $v(v-1) - 2c(\theta)$ score differences $\rho_{ji} - \rho^0_{ji}$ analytically;
  3. the $2c(\theta)$ colliding two-token contexts $(i, j)$ ($i \neq j$, $M^0_i = M^0_j$). By `collision_T2_ideal_bound`, for every such pair and every $\rho_{ji} \in \mathbb{R}$,
     $$\|\hat\ell_w(i, j) - \hat\ell_{\iota(\theta)}(i, j)\|_2^2 \;\le\; \|M_i - M^0_i\|_2^2 + \|M_j - M^0_j\|_2^2,$$
     so these $2c(\theta)$ residuals are completely absorbed into $\|M - M^0\|_F^2$ with zero dependence on the corresponding $2c(\theta)$ score differences.

  Hence near $\iota(\theta)$,
  $$K(w) \;\asymp\; \|M - M^0\|_F^2 + \sum_{\substack{i \neq j \\ M^0_i \neq M^0_j}} (\rho_{ji} - \rho^0_{ji})^2.$$
  By `collision_score_submersion_T2`, the map $\delta Q_{11} \mapsto \bigl((E^0 \delta Q_{11} (E^0)^\top)_{ji} - (E^0 \delta Q_{11} (E^0)^\top)_{jj}\bigr)_{i \neq j}$ is surjective onto all $v(v-1)$ off-diagonal differences simultaneously, hence surjective onto the $v(v-1) - 2c(\theta)$ non-colliding differences, independently of $\delta A_{\mathrm{top}} \mapsto E^0 \delta A_{\mathrm{top}}$. The surviving feature map is therefore a submersion of codimension $v(v-1) + \bigl(v(v-1) - 2c(\theta)\bigr) = 2v(v-1) - 2c(\theta)$, yielding $(\lambda, m) = (v(v-1) - c(\theta), 1)$. $\square$

---

## Proof of Theorem 3 (Codimension-1 Family, Ceiling, and Spectral Reduction)

1. **Codimension-1 teachers ($k = v - 1$, $s = 0$, $a = 1$):** Here $L \in \mathbb{R}^{1 \times r}$ is a single row vector and $W \in \mathbb{R}^{r \times k}$ ($k = v - 1$), with $G_{v, e, v-1}(L, W) = \|L W\|_2^2$. Work on the product of unit Euclidean balls $B_1^r \times B_1^{rk}$. For each nonzero $L$ with $\rho := \|L\|_2 \in (0, 1]$, orthogonal invariance of $B_1^{rk}$ under right multiplication of $L$ (left multiplication of $W$) gives $\|L W\|_2 = \rho \|w_1\|_2$, where $w_1 \in \mathbb{R}^k$ is the first row of $W$. Hence the slice $\{W \in B_1^{rk} : \rho^2 \|w_1\|_2^2 \le t\}$ has volume comparable to $\min(1, \sqrt{t} / \rho)^k$. Integrating against the radial Jacobian $\rho^{r - 1}\, d\rho$ on $[0, 1]$ yields
   $$\mathrm{vol}\{(L, W) \in B_1^r \times B_1^{rk} : \|L W\|_2^2 \le t\} \;\asymp\; \int_0^{\sqrt{t}} \rho^{r-1}\, d\rho + t^{k/2} \int_{\sqrt{t}}^1 \rho^{r - k - 1}\, d\rho.$$
   By `codim1_radial_integral_lt`, `codim1_radial_integral_eq`, and `codim1_radial_integral_gt`, for all $t \in (0, 1]$:
   - $1 \le r < k$: equals $\frac{k}{r(k-r)} t^{r/2} - \frac{1}{k-r} t^{k/2} \asymp t^{r/2}$, so $(\lambda_G, m_G) = (r/2, 1)$;
   - $r = k$: equals $\frac{1}{2} t^{k/2} \log(1/t) + \frac{1}{k} t^{k/2} \asymp t^{k/2} \log(1/t)$, so $(\lambda_G, m_G) = (k/2, 2)$;
   - $r > k$: equals $\frac{1}{r-k} t^{k/2} - \frac{k}{r(r-k)} t^{r/2} \asymp t^{k/2}$, so $(\lambda_G, m_G) = (k/2, 1)$.

   Adding $\frac{k(2v-1)}{2} = \frac{(v-1)(2v-1)}{2}$ yields the claimed closed form for all $v \ge 2$, $T \ge 2$, $r \ge 1$. At $(v, T, e, e_0) = (2, T, 2, 1)$, `smallest_instance_exact_volume` gives the exact cube volume $\mathrm{vol}\{(L, Y) \in [-1, 1]^2 : L^2 Y^2 \le t\} = 2\sqrt{t}\log(1/t) + 4\sqrt{t}$, confirming $(\lambda_G, m_G) = (1/2, 2)$ and $(\Lambda, M) = (2, 2)$.

2. **Universal ceiling $\Lambda(v, T, e, k) \le v(v-1)$:** For $k \ge v$, $\Lambda = v(v-1)$. For $1 \le k \le v - 1$: if $r \ge a = v - k$, pick any $L_0 \in \mathbb{R}^{a \times r}$ of full row rank $a$ (hence $\bar L_0 \in \mathbb{R}^{s \times r}$ has full row rank $s$); then $(W, X, Z) \mapsto (L_0 W, X \bar L_0^\top, L_0 Z \bar L_0^\top)$ is a surjective linear map onto $\mathbb{R}^{a \times (v-1)} \times \mathbb{R}^{k \times s} \times \mathbb{R}^{a \times s}$, so near $(L_0, 0, 0, 0)$ (which can be scaled arbitrarily close to $0$), the zero set of $G_{v, e, k}$ contains a smooth manifold of codimension $a(v-1) + ks + as$. By lower semicontinuity of $\lambda$ and `universal_ceiling_dim`,
   $$\Lambda(v, T, e, k) \;\le\; \frac{k(2v-1) + (v-k)(v-1) + k(v-1-k) + (v-k)(v-1-k)}{2} \;=\; v(v-1).$$
   If $r < a$, setting $L = 0$ makes $G_{v, e, k} \equiv 0$ on a linear subspace of codimension $a r < a^2 \le a(v-1) + ks + as$, so $\lambda_G \le ar/2$ and again $\Lambda \le v(v-1)$.

3. **Conditional spectral determinant reduction:** For fixed $L$, $G_{v, e, k}(L, W, X, Z)$ is a sum of three independent quadratic forms in $W$, $X$, and $Z$. Integrating $\exp(-N G_{v,e,k})$ over $\|W\|_F, \|X\|_F, \|Z\|_F \le 1$ gives a product comparable to $\det(I_r + N L^\top L)^{-(v-1)/2} \det(I_r + N \bar L^\top \bar L)^{-k/2} \det(I_{r^2} + N (\bar L^\top \bar L) \otimes (L^\top L))^{-1/2}$. Rotating $L$ on the right by the right singular vectors of $\bar L$ diagonalizes $\bar L^\top \bar L = \operatorname{diag}(\bar\sigma_1^2, \dots, \bar\sigma_{\bar m}^2, 0, \dots, 0)$ and splits $L_1$ into $(u_1, \dots, u_{\bar m}, u_\perp)$, after which `matrix_det_lemma_diag` yields the stated identity verbatim. $\square$

---

## Proof of Theorem 4 (Complete Stratification of $(2, T, 2, 1)$)

Here $v = 2$, $e = 2$, $k = 1$, $T \ge 2$, $C = \frac{1}{\sqrt{2}}(1, -1)^\top$, $E^0 = (g_1, g_2)^\top$, $A^0 = U^0 C = (c)$ with $c = (U^0_{11} - U^0_{12})/\sqrt{2}$, and $M^0 = (g_1 c, g_2 c)^\top$.

1. **$(g_1 - g_2) c \neq 0$:** Here $h_T(\theta) \neq 0$, so Theorem 3(1) gives $(\lambda, m) = (2, 2)$.
2. **$g_1 = g_2$ and $c \neq 0$:** Both rows of $M^0$ equal $g_1 c$, so $K \asymp \|E A - E^0 A^0\|_F^2$ with $E \in \mathbb{R}^{2 \times 2}$, $A \in \mathbb{R}^{2 \times 1}$. At $E = [E^0, 0]$ and $A = (c, 0)^\top$, varying the first column $\delta E_1 \in \mathbb{R}^2$ gives $\delta(E A) = c\,\delta E_1$, which is surjective onto $\mathbb{R}^2$ since $c \neq 0$. Thus $E A$ is a submersion of codimension $2$, yielding $(\lambda, m) = (1, 1)$.
3. **$c = 0$:** Here $M^0 = 0$ (uniform truth), so by Remark 5.2 of `MAIS-A6`, $K \asymp \|E A\|_F^2$ on $\mathbb{R}^{2 \times 2} \times \mathbb{R}^{2 \times 1}$.
   - If $E^0 = 0$: Aoyagi–Watanabe (`MAIS-A6`, Remark 5.2) for $(M, N, H, r) = (2, 1, 2, 0)$ gives $(\lambda, m) = \bigl(\frac{2\cdot 2\cdot 3 - 4}{8}, 2\bigr) = (1, 2)$.
   - If $E^0 \neq 0$: by an orthogonal change of basis on $\mathbb{R}^2$, assume $E^0 = (\|E^0\|_2, 0)^\top$ with $e_{11} \approx \|E^0\|_2 \neq 0$. Writing $E = \begin{pmatrix} e_{11} & e_{12} \\ e_{21} & e_{22} \end{pmatrix}$ and $A = (a_1, a_2)^\top$, set $u_1 := e_{11} a_1 + e_{12} a_2$ and $\tilde e_{22} := e_{22} - e_{21} e_{11}^{-1} e_{12}$ (an analytic coordinate change near $\iota(\theta)$). Then $(E A)_1 = u_1$ and $(E A)_2 = e_{21} e_{11}^{-1} u_1 + \tilde e_{22} a_2$, so by `hadamard_comparison_bounds`, $\|E A\|_F^2 \asymp u_1^2 + \tilde e_{22}^2 a_2^2$. Since $u_1^2$ has pair $(1/2, 1)$ and $\tilde e_{22}^2 a_2^2$ has pair $(1/2, 2)$, `regular_block_convolve_bounds` gives $(\lambda, m) = (1/2 + 1/2, 2) = (1, 2)$. $\square$

---

## Lean 4.33.0 Verification Map (`MAIS_O66.lean`)

The note supplies the analytic coordinate inversion on neighborhoods, the comparison of local volumes (including bounded Jacobians), and existence of an asymptotic pair by real-analytic resolution. Given such pairs, two positive constant bounds preserve the exponent and logarithmic multiplicity: different powers of the sublevel parameter dominate every power of its logarithm, and at equal exponents different log powers have unbounded ratio in one direction. These bounds do not identify a leading coefficient. Lean checks the indicated algebra and uniqueness implications, including `asymp_pair_unique`.

Every theorem below is verified by `lake env lean --trust=0 MAIS_O66.lean` with zero proof holes, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Pillar | Key Lean Theorems |
|---|---|
| Centering & score-diff isomorphism | `centeringProj_transpose`, `centeringProj_idempotent`, `centeringProj_mul_ones`, `U_split_reconstruct`, `centered_logit_norm_eq`, `score_feature_from_diffs`, `score_diffs_from_feature`, `score_diffs_frob_equiv` |
| Softmax contexts & Fisher positivity | `softmaxVec_pos`, `softmaxVec_sum_one`, `softmaxVec_shift_inv`, `categorical_fisher_pos_def`, `constant_context_recovers_M`, `two_token_context_formula`, `sigmaT_hasDerivAt`, `sigmaT_explicit_inv`, `three_token_context_formula`, `three_token_explicit_inv`, `three_token_teacher_signs`, `collision_T2_ideal_bound` |
| $\mathrm{GL}(e)$ gauge reductions | `gauge_invariance_M`, `gauge_invariance_S`, `gamma1_mul_inv`, `gamma1_inv_mul`, `gamma1_normalizes_A1`, `gamma2_mul_inv`, `gamma2_inv_mul`, `gamma2_action_E`, `gamma2_action_A` |
| Normal form, 3-term germ & Hadamard | `normal_form_M_general`, `normal_form_M_at_E0`, `normal_form_S_at_E0`, `germ_four_to_three_terms`, `hadamard_comparison_bounds`, `dim_regular_block`, `dim_total_parameter`, `universal_ceiling_dim` |
| Submersion & collision dichotomy | `submersion_right_inverse_k_ge_v`, `collision_score_submersion_T2` |
| Non-vanishing witnesses & $T \ge 3$ | `witness_le_E_gram_det_pos`, `witness_le_U_gram_det_pos`, `witness_le_sep_pos`, `witness_le_h_pos`, `witness_ge_h_pos`, `nonconst_from_rank_conditions` |
| Spectral determinant & codim-1 family | `det_one_add_vecMulVec`, `matrix_det_lemma_diag`, `smallest_instance_exact_volume`, `codim1_radial_integral_eq`, `codim1_radial_integral_lt`, `codim1_radial_integral_gt` |
| Volume uniqueness & regular-block shift | `asymp_pair_unique`, `rpow_mul_one_add_log_le`, `regular_block_convolve_bounds` |

---

## References

- [AW05] M. Aoyagi and S. Watanabe, *Stochastic complexities of reduced rank regression in Bayesian estimation*, Neural Networks 18 (2005), no. 7, 924–933.
- [A70] M. F. Atiyah, *Resolution of singularities and division of distributions*, Comm. Pure Appl. Math. 23 (1970), no. 2, 145–150.
- [LFWMW23] E. Lau, Z. Furman, G. Wang, D. Murfet, and S. Wei, *The local learning coefficient: a singularity-aware complexity measure*, arXiv:2308.12108, 2023.
- [MAIS-A6] L. Levine (ed.), *Math for AI Safety*, Research Agenda MAIS-A6 and Open Problem MAIS-O66.
- [W09] S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*, Cambridge University Press, 2009.
