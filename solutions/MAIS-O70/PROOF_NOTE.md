# MAIS-O70: Complete Local Learning Coefficient Table and Minimizing Strata for Reduced-Rank Regression

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Target:** Open Problem **MAIS-O70** (MAIS-A6, Problem 6.3):
1. Prove that for reduced-rank regression with parameters $(N, M, H, r)$, the local pair $(\lambda(w^*), m(w^*))$ at any exact factorization $w^* = (A^*, B^*) \in W_0 = \{(A, B) : BA = C\}$ depends only on $(\mathrm{rank}(A^*), \mathrm{rank}(B^*))$.
2. Compute the complete local table $(\lambda(w^*), m(w^*))$ in closed form across all feasible rank strata.
3. Characterize all rank strata attaining the Aoyagi–Watanabe global minimum $\lambda_{\mathrm{AW}}(N, M, H, r)$ (and, finer still, all strata attaining both $\lambda_{\mathrm{AW}}$ and the global multiplicity $m_{\mathrm{AW}}$).

**Methodological strength over prior candidate solution (GitHub issue #3):**
The proof below is completely self-contained and unconditional. It requires neither the Wishart / Laguerre eigenvalue Jacobian nor any unproved volume-to-zeta transfer hypothesis. Instead, an explicit rational unit-determinant block gauge transformation decouples the germ locally into $q = Ma + bN - ab$ regular quadratic coordinates plus a homogeneous residual matrix-product germ $\|YX\|_F^2$ of dimensions $(p, n, h) = (M - b,\, N - a,\, H + r - a - b)$, and an elementary inductive Schur-complement matrix blow-up directly computes both the real-zeta pole asymptotic $\zeta_{w^*}(s) \asymp (s + \lambda)^{-m}$ (pinning down the meromorphic pole of Definition 2.3 directly via Atiyah's continuation) and the sublevel-volume asymptotic $\mathrm{vol}\{w \in B_\varepsilon(w^*) : K(w) \le t\} \asymp t^{\lambda}(\log(1/t))^{m-1}$ from first principles. Furthermore, we give the direct four-case closed form in $(N, M, H, r, a, b)$ generalizing the Aoyagi–Watanabe theorem line by line, prove the universal quadratic shift identity $q + c_t = F_{N,M,H,r}(a - r + t)$, establish the local codimension and top-component identities, and completely characterize both the $\lambda$-minimizing strata $\mathcal{S}_\lambda$ and the $(\lambda, m)$-attaining strata $\mathcal{S}_{\lambda, m}$.

**Verification scope.** `ReducedRankLocalRLCT.lean` checks rank and gauge identities, scalar integrals, comparisons, the table arithmetic and the characterization of minimizing strata. In particular `localPair_eq_fourCase` compares two formulas for the defined pair. `HasZetaPole` expresses two-sided growth for real $s\downarrow-\lambda$. The proof below identifies these formulas with the actual regression germ; the analytic continuation and the interpretation as a complex pole of order $m$ use the analytic zeta theorem in prose. `verify_o70.py` cross-checks the table and gauge by exact arithmetic.

---

## 1. Setup and Main Theorems

Fix positive integers $N, M, H \ge 1$ and target rank $0 \le r \le \min(M, N, H)$. Parameterize $w = (A, B) \in \mathbb{R}^{H \times N} \times \mathbb{R}^{M \times H}$ and fix a realizable truth $C = B_0 A_0 \in \mathbb{R}^{M \times N}$ with $\mathrm{rank}(C) = r$. Under $x \sim \mathcal{N}(0, I_N)$ and $y \mid x, w \sim \mathcal{N}(BAx, I_M)$, the population KL divergence is
$$K(A, B) \;=\; \frac{1}{2}\,\mathbb{E}_{x \sim \mathcal{N}(0, I_N)}\bigl\|(BA - C)x\bigr\|_2^2 \;=\; \frac{1}{2}\,\|BA - C\|_F^2,$$
with exact-fit fiber $W_0 = \{(A, B) : BA = C\}$. At $w^* = (A^*, B^*) \in W_0$, write $a := \mathrm{rank}(A^*)$ and $b := \mathrm{rank}(B^*)$, and define the regular count and residual dimensions
$$q := Ma + bN - ab, \qquad p := M - b, \qquad n := N - a, \qquad h := H + r - a - b.$$

### Theorem 1 (Exact Feasibility and Stratum Invariance)
1. **Exact feasibility (`feasible_of_mul_eq`, `canonicalB_mul_canonicalA`, `rank_canonicalA/B/C`).** A pair $(a, b) \in \mathbb{Z}_{\ge 0}^2$ occurs as $(\mathrm{rank}(A^*), \mathrm{rank}(B^*))$ for some $(A^*, B^*) \in W_0$ if and only if
   $$r \le a \le \min(N, H), \qquad r \le b \le \min(M, H), \qquad a + b \le H + r.$$
2. **Stratum invariance (`exists_gl_equiv_canonical`).** Every $(A^*, B^*) \in W_0$ with $\mathrm{rank}(A^*) = a$ and $\mathrm{rank}(B^*) = b$ lies in the same $GL_M(\mathbb{R}) \times GL_H(\mathbb{R}) \times GL_N(\mathbb{R})$ orbit as the canonical block pair $(A_{\mathrm{can}}, B_{\mathrm{can}})$. Consequently, the local learning pair $(\lambda(w^*), m(w^*))$ depends only on $(a, b)$ (for fixed $N, M, H, r$).

### Theorem 2 (Complete Local Learning Coefficient Table — Two Equivalent Forms)
For every $(N, M, H, r)$ and every $w^* = (A^*, B^*) \in W_0$ with $(a, b) = (\mathrm{rank}(A^*), \mathrm{rank}(B^*))$, the local learning pair $(\lambda(w^*), m(w^*))$ is given by the following two unconditionally equivalent formulas (`localPair_eq_fourCase`, `blowupPair_eq_min`):

**(A) Direct four-case closed form in $(N, M, H, r, a, b)$ (generalizing Theorem 3.1 of MAIS-A6 verbatim at $a = b = r$):**
The three boundary inequalities below are pairwise mutually exclusive (`fourCase_disjoint`):
1. **Interior / balanced regime** ($M + 2a \le N + H + r$, $N + 2b \le M + H + r$, and $H + r \le M + N$):
   - **(1a)** if $M + N + H + r$ is even, then $m(w^*) = 1$ and
     $$\lambda(w^*) \;=\; \frac{2(H + r)(M + N) - (M - N)^2 - (H + r)^2}{8};$$
   - **(1b)** if $M + N + H + r$ is odd, then $m(w^*) = 2$ and
     $$\lambda(w^*) \;=\; \frac{2(H + r)(M + N) - (M - N)^2 - (H + r)^2 + 1}{8}.$$
2. **$A$-dominant regime** ($N + H + r < M + 2a$): then $m(w^*) = 1$ and
   $$\lambda(w^*) \;=\; \frac{HN + Nr + a(a - H - N + M - r)}{2}.$$
3. **$B$-dominant regime** ($M + H + r < N + 2b$): then $m(w^*) = 1$ and
   $$\lambda(w^*) \;=\; \frac{HM + Mr + b(b - H - M + N - r)}{2}.$$
4. **Over-wide / saturated regime** ($M + N < H + r$): then $m(w^*) = 1$ and
   $$\lambda(w^*) \;=\; \frac{MN}{2}.$$

**(B) Minimization / universal quadratic restriction form:**
With $c_t(p, n, h) := (h - t)(n - t) + p t = h n + t(p - h - n) + t^2$ for $0 \le t \le \min(h, n)$, and the stratum-independent global quadratic
$$F_{N,M,H,r}(k) \;:=\; r(M + N - r) + (H - r - k)(N - r - k) + (M - r)k,$$
we have the exact shift identity $q + c_t(p, n, h) = F_{N,M,H,r}(a - r + t)$ (`ct_shift_identity`) and
$$\lambda(w^*) \;=\; \frac{1}{2}\Bigl(q + \min_{0 \le t \le \min(h, n)} c_t(p, n, h)\Bigr) \;=\; \frac{1}{2} \min_{\substack{k \in \mathbb{Z} \\ a - r \le k \le \min(H - b,\, N - r)}} F_{N,M,H,r}(k),$$
$$m(w^*) \;=\; \#\arg\min_{0 \le t \le \min(h, n)} c_t(p, n, h) \;=\; \#\arg\min_{\substack{k \in \mathbb{Z} \\ a - r \le k \le \min(H - b,\, N - r)}} F_{N,M,H,r}(k) \;\in\; \{1, 2\}.$$

**Corollary 2.1 (Structural Consequences):**
- **Transpose duality (`localPair_transpose`):** $(\lambda_{N,M,H,r}(a, b),\, m_{N,M,H,r}(a, b)) = (\lambda_{M,N,H,r}(b, a),\, m_{M,N,H,r}(b, a))$.
- **Stratum parity invariance (`parity_invariance`, `even_sum_mult_eq_one`):** $p + n + h = (M + N + H + r) - 2(a + b) \equiv M + N + H + r \pmod 2$. In particular, whenever $M + N + H + r$ is even, $m(w^*) = 1$ at **every** point $w^* \in W_0$.
- **Pointwise fiber codimension and top components:** At every $w^* \in W_0$, $\lambda(w^*) = \frac{1}{2}\,\mathrm{codim}_{w^*}(W_0)$ (resolving the depth-two pointwise question of Pepin Lehalleur–Rimányi), and $m(w^*) \in \{1, 2\}$ equals the number of maximal-dimension irreducible components of the local germ $(W_0, w^*)$.

### Theorem 3 (Complete Characterization of Minimizing Strata)
Let $(\lambda_{\mathrm{AW}}, m_{\mathrm{AW}})$ be the global pair of Theorem 3.1 of MAIS-A6. Across all feasible strata $(a, b)$:
$$\min_{(a, b)\text{ feasible}} \lambda(a, b) \;=\; \lambda(r, r) \;=\; \lambda_{\mathrm{AW}}, \qquad \max_{\lambda(a, b) = \lambda_{\mathrm{AW}}} m(a, b) \;=\; m(r, r) \;=\; m_{\mathrm{AW}}$$
(`localLambda_ge_aw`, `localPair_at_rr_eq_aw`, `localMult_le_aw_of_eq`). Moreover:

1. **Exact characterization of all $\lambda$-minimizing strata $\mathcal{S}_\lambda = \{(a, b)\text{ feasible} : \lambda(a, b) = \lambda_{\mathrm{AW}}\}$ (`mem_lambdaMinStrata_iff`):**
   - **Case 1a** ($M+r \le N+H$, $N+r \le M+H$, $H+r \le M+N$, $M+N+H+r$ even):
     $$r \le a \le \frac{H + N - M + r}{2} \quad \text{and} \quad r \le b \le \frac{H + M - N + r}{2}.$$
   - **Case 1b** ($M+r \le N+H$, $N+r \le M+H$, $H+r \le M+N$, $M+N+H+r$ odd):
     $$r \le a \le \frac{H + N - M + r + 1}{2}, \qquad r \le b \le \frac{H + M - N + r + 1}{2}, \qquad a + b \le H + r$$
     *(a Cartesian rectangle with only its infeasible upper-right corner removed).*
   - **Case 2** ($N + H < M + r$): $a = r$ and $r \le b \le H$ (note $H < M$ strictly here).
   - **Case 3** ($M + H < N + r$): $r \le a \le H$ and $b = r$ (note $H < N$ strictly here).
   - **Case 4** ($M + N < H + r$): **every** feasible stratum ($r \le a \le N$, $r \le b \le M$; feasibility $a + b \le H + r$ is automatic).

2. **Exact characterization of all $(\lambda, m)$-attaining strata $\mathcal{S}_{\lambda, m} = \{(a, b) \in \mathcal{S}_\lambda : m(a, b) = m_{\mathrm{AW}}\}$ (`mem_fullMinStrata_iff`):**
   - In **Cases 1a, 2, 3, 4**, $m_{\mathrm{AW}} = 1$ and $\mathcal{S}_{\lambda, m} = \mathcal{S}_\lambda$.
   - In **Case 1b** ($m_{\mathrm{AW}} = 2$), $\mathcal{S}_{\lambda, m}$ is the strict inner rectangle
     $$r \le a \le \frac{H + N - M + r - 1}{2} \quad \text{and} \quad r \le b \le \frac{H + M - N + r - 1}{2},$$
     whereas on the two boundary strips
     $$\Bigl\{a = \tfrac{H+N-M+r+1}{2},\; r \le b \le \tfrac{H+M-N+r-1}{2}\Bigr\} \;\cup\; \Bigl\{r \le a \le \tfrac{H+N-M+r-1}{2},\; b = \tfrac{H+M-N+r+1}{2}\Bigr\},$$
     we have $\lambda(a, b) = \lambda_{\mathrm{AW}}$ while **$m(a, b) = 1 < 2 = m_{\mathrm{AW}}$**.

**Remark (Support condition for Remark 1.1 / Theorem 3.1 of MAIS-A6):**
The boundary-strip phenomenon in Case 1b shows that a compact domain $W$ containing a neighborhood of a point in $\mathcal{S}_\lambda \setminus \mathcal{S}_{\lambda, m}$ (and disjoint from $\mathcal{S}_{\lambda, m}$) attains the Aoyagi–Watanabe threshold $\lambda_{\mathrm{AW}}$ but yields multiplicity $1$ instead of $2$. The smallest witnesses are $(N, M, H, r) = (1, 1, 1, 0)$ at $(a, b) = (0, 1)$ (where $\lambda = \frac{1}{2} = \lambda_{\mathrm{AW}}$ and $m = 1 < 2$) and $(N, M, H, r) = (2, 2, 2, 1)$ at $(a, b) = (1, 2)$ (where $\lambda = 2 = \lambda_{\mathrm{AW}}$ and $m = 1 < 2$), both verified in `boundary_strip_mult_drop`. A sufficient condition for recovering **both** $\lambda_{\mathrm{AW}}$ and $m_{\mathrm{AW}}$ is that $W$ contain a neighborhood of a factorization in $\mathcal{S}_{\lambda,m}$, e.g. at $(a,b)=(r,r)$. Indeed a finite cover of the compact exact-fit set in $W$ gives the upper growth estimate, and that neighborhood gives the matching lower estimate. Boundary support can also suffice: for $N=M=H=1$, $r=0$, the domain $[0,1]\times[-1,1]$ contains $(1/2,0)$ in its interior but the unique full-pair point $(0,0)$ on its boundary. Reflection in the first coordinate preserves $(AB)^2/2$, so every sublevel volume is half that of $[-1,1]^2$, giving the same pair $(1/2,2)$.

---

## 2. Complete Starter Tables for $N = M = H = 2$

Machine-checked in `table_2x2x2_r0`, `table_2x2x2_r1`, `table_2x2x2_r2`:

### $r = 0$ (Aoyagi–Watanabe Case 1a: $\lambda_{\mathrm{AW}} = \frac{3}{2}$, $m_{\mathrm{AW}} = 1$)
| Stratum $(a, b)$ | $(p, n, h)$ | $q$ | $(\lambda, m)$ | Regime | Minimizes $\lambda$? | Attains $(\lambda_{\mathrm{AW}}, m_{\mathrm{AW}})$? |
|---|---|---|---|---|---|---|
| $(0, 0)$ | $(2, 2, 2)$ | $0$ | $(3/2,\, 1)$ | Case 1a | Yes | Yes |
| $(0, 1)$ | $(1, 2, 1)$ | $2$ | $(3/2,\, 1)$ | Case 1a | Yes | Yes |
| $(1, 0)$ | $(2, 1, 1)$ | $2$ | $(3/2,\, 1)$ | Case 1a | Yes | Yes |
| $(1, 1)$ | $(1, 1, 0)$ | $3$ | $(3/2,\, 1)$ | Case 1a | Yes | Yes |
| $(0, 2)$ | $(0, 2, 0)$ | $4$ | $(2,\, 1)$ | Case 3 (smooth) | No | No |
| $(2, 0)$ *(e.g. $(I_2, 0)$)* | $(2, 0, 0)$ | $4$ | $(2,\, 1)$ | Case 2 (smooth) | No | No |

In particular, at $w^* = (I_2, 0)$ we have $(a, b) = (2, 0)$, giving $(\lambda, m) = (2, 1)$ vs. $\lambda_{\mathrm{AW}} = \frac{3}{2}$, matching the anchor in Problem 6.3.

### $r = 1$ (Aoyagi–Watanabe Case 1b: $\lambda_{\mathrm{AW}} = 2$, $m_{\mathrm{AW}} = 2$)
| Stratum $(a, b)$ | $(p, n, h)$ | $q$ | $(\lambda, m)$ | Regime | Minimizes $\lambda$? | Attains $(\lambda_{\mathrm{AW}}, m_{\mathrm{AW}})$? |
|---|---|---|---|---|---|---|
| $(1, 1)$ | $(1, 1, 1)$ | $3$ | $(2,\, 2)$ | Case 1b | Yes | Yes |
| $(1, 2)$ | $(0, 1, 0)$ | $4$ | $(2,\, 1)$ | Case 3 (boundary strip) | Yes | **No** ($m=1<2$) |
| $(2, 1)$ | $(1, 0, 0)$ | $4$ | $(2,\, 1)$ | Case 2 (boundary strip) | Yes | **No** ($m=1<2$) |

### $r = 2$ (Aoyagi–Watanabe Case 1a: $\lambda_{\mathrm{AW}} = 2$, $m_{\mathrm{AW}} = 1$)
| Stratum $(a, b)$ | $(p, n, h)$ | $q$ | $(\lambda, m)$ | Regime | Minimizes $\lambda$? | Attains $(\lambda_{\mathrm{AW}}, m_{\mathrm{AW}})$? |
|---|---|---|---|---|---|---|
| $(2, 2)$ | $(0, 0, 0)$ | $4$ | $(2,\, 1)$ | Case 1a (smooth) | Yes | Yes |

---

## 3. Complete Self-Contained Proof

### Step 1: Feasibility, Canonical Form, and $GL$-Orbit Transitivity (Theorem 1)

Given $B^* A^* = C$ with ranks $a = \mathrm{rank}(A^*)$, $b = \mathrm{rank}(B^*)$, $r = \mathrm{rank}(C)$, the inequalities $r \le a \le \min(N, H)$ and $r \le b \le \min(M, H)$ are immediate from matrix multiplication bounds. Applying rank–nullity to $B^*|_{\mathrm{im}(A^*)}$ gives
$$\dim\bigl(\mathrm{im}(A^*) \cap \ker(B^*)\bigr) \;=\; a - r \;\le\; \dim \ker(B^*) \;=\; H - b,$$
yielding Sylvester's rank inequality $a + b \le H + r$ (`sylvester_rank_ineq`, `feasible_of_mul_eq`).

Conversely, set $a' := a - r$, $b' := b - r$, $h := H + r - a - b$, $n := N - a$, $p := M - b$ (all $\ge 0$). Decompose the hidden space $\mathbb{R}^H = V_1 \oplus V_2 \oplus V_3 \oplus V_4$ by setting $V_2 := \mathrm{im}(A^*) \cap \ker(B^*)$ ($\dim = a'$), choosing complements $V_1$ of $V_2$ in $\mathrm{im}(A^*)$ ($\dim = r$, with $B^*|_{V_1}$ injective onto $\mathrm{im}(C)$), $V_4$ of $V_2$ in $\ker(B^*)$ ($\dim = h$), and $V_3$ of $V_1 \oplus V_2 \oplus V_4$ in $\mathbb{R}^H$ ($\dim = b'$). Choosing bases adapted to this decomposition, a complement of $\ker(A^*)$ in $\mathbb{R}^N$, and a complement of $\mathrm{im}(B^*)$ in $\mathbb{R}^M$ produces invertible matrices $P \in GL_M(\mathbb{R})$, $Q \in GL_H(\mathbb{R})$, $R \in GL_N(\mathbb{R})$ (`exists_gl_equiv_canonical`) such that
$$Q A^* R \;=\; A_{\mathrm{can}} \;=\; \begin{pmatrix} I_r & 0 & 0 \\ 0 & I_{a'} & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad
P B^* Q^{-1} \;=\; B_{\mathrm{can}} \;=\; \begin{pmatrix} I_r & 0 & 0 & 0 \\ 0 & 0 & I_{b'} & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \qquad
P C R \;=\; C_{\mathrm{can}} \;=\; \begin{pmatrix} I_r & 0 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}.$$

The linear isomorphism $\Phi(A, B) := (QAR,\, PBQ^{-1})$ maps $w^* = (A^*, B^*) \mapsto w_{\mathrm{can}} = (A_{\mathrm{can}}, B_{\mathrm{can}})$ with constant nonzero Jacobian, maps small Euclidean balls to ellipsoids sandwiched between Euclidean balls around $w_{\mathrm{can}}$, and satisfies $P(BA - C)R = (PBQ^{-1})(QAR) - C_{\mathrm{can}}$. Writing $E=BA-C$, apply Frobenius submultiplicativity to $PER$ and to $P^{-1}(PER)R^{-1}$ (`frobNormSq_sandwich`):
$$\frac{\|PER\|_F^2}{\|P\|_F^2\|R\|_F^2}\;\le\;\|E\|_F^2\;\le\;\|P^{-1}\|_F^2\|R^{-1}\|_F^2\,\|PER\|_F^2.$$
Both the real-zeta pole $(\lambda, m)$ and sublevel-volume pair are invariant under linear diffeomorphisms and two-sided comparability (`hasZetaPole_congr_bounds`, `hasVolAsymp_unique`), proving Theorem 1 and reducing the computation to $(A_{\mathrm{can}}, B_{\mathrm{can}})$.

---

### Step 2: Explicit Rational Block Gauge Reduction at $(A_{\mathrm{can}}, B_{\mathrm{can}})$

Partition $\mathbb{R}^H = \mathbb{R}^a \oplus \mathbb{R}^{b'} \oplus \mathbb{R}^h$ (merging $a = r + a'$), $\mathbb{R}^N = \mathbb{R}^a \oplus \mathbb{R}^n$, and $\mathbb{R}^M = \mathbb{R}^r \oplus \mathbb{R}^{b'} \oplus \mathbb{R}^p$. Near $(A_{\mathrm{can}}, B_{\mathrm{can}})$, write
$$A \;=\; \begin{pmatrix} U_A & A_{\mathrm{top},3} \\ A_{3L} & A_{33} \\ A_{4L} & A_{43} \end{pmatrix},$$
where $U_A = I_a + \Delta_A \in GL_a(\mathbb{R})$ is invertible on the open chart $\Omega_0 = \{\|\Delta_A\|_{\mathrm{op}} < \frac{1}{2}\}$. Define the lower-triangular unit-determinant hidden-space gauge matrix (`det_G_A`)
$$G_A \;:=\; \begin{pmatrix} I_a & 0 & 0 \\ -A_{3L} U_A^{-1} & I_{b'} & 0 \\ -A_{4L} U_A^{-1} & 0 & I_h \end{pmatrix} \in SL_H(\mathbb{R}), \qquad \widetilde{A} \;:=\; G_A A \;=\; \begin{pmatrix} U_A & A_{\mathrm{top},3} \\ 0 & \widetilde{A}_{33} \\ 0 & X \end{pmatrix},$$
where $W := U_A^{-1} A_{\mathrm{top},3} = \binom{W_1}{W_2}$ ($W_1 \in \mathbb{R}^{r \times n}$, $W_2 \in \mathbb{R}^{a' \times n}$), $\widetilde{A}_{33} := A_{33} - A_{3L} W$, and $X := A_{43} - A_{4L} W \in \mathbb{R}^{h \times n}$. Set $\widetilde{B} := B G_A^{-1}$ (so $BA = \widetilde{B}\widetilde{A}$ identically and $(A, B) \mapsto (A, \widetilde{B})$ has unit Jacobian), and partition
$$\widetilde{B} \;=\; \begin{pmatrix} \widetilde{B}_{1L} & \widetilde{B}_{13} & \widetilde{B}_{14} \\ \widetilde{B}_{2L} & V_B & \widetilde{B}_{24} \\ \widetilde{B}_{3L} & \widetilde{B}_{33} & \widetilde{B}_{34} \end{pmatrix},$$
where $V_B = I_{b'} + \Delta_B \in GL_{b'}(\mathbb{R})$ on the open neighborhood $\Omega = \{\|\Delta_A\|_{\mathrm{op}} < \frac{1}{2},\; \|\Delta_B\|_{\mathrm{op}} < \frac{1}{2}\}$. Define the unit-determinant column and row elimination matrices (`det_R_E`, `det_P_E`)
$$R_E \;:=\; \begin{pmatrix} I_a & -W \\ 0 & I_n \end{pmatrix} \in SL_N(\mathbb{R}), \qquad P_E \;:=\; \begin{pmatrix} I_r & 0 & 0 \\ 0 & I_{b'} & 0 \\ 0 & -\widetilde{B}_{33} V_B^{-1} & I_p \end{pmatrix} \in SL_M(\mathbb{R}).$$

**Exact Block Identity (`block_gauge_reduction_exact`):** Defining the explicit rational coordinates
$$\begin{aligned}
U_{11} &:= \widetilde{B}_{1L} U_A - (I_r \mid 0) \in \mathbb{R}^{r \times a}, &
U_{21} &:= \widetilde{B}_{2L} U_A \in \mathbb{R}^{b' \times a}, &
U_{31} &:= \widetilde{B}_{3L} U_A - \widetilde{B}_{33} V_B^{-1} U_{21} \in \mathbb{R}^{p \times a}, \\
U_{12} &:= W_1 + \widetilde{B}_{13}\widetilde{A}_{33} + \widetilde{B}_{14} X \in \mathbb{R}^{r \times n}, &
U_{22} &:= V_B \widetilde{A}_{33} + \widetilde{B}_{24} X \in \mathbb{R}^{b' \times n}, &
Y &:= \widetilde{B}_{34} - \widetilde{B}_{33} V_B^{-1} \widetilde{B}_{24} \in \mathbb{R}^{p \times h},
\end{aligned}$$
together with the remaining free blocks $Z_{\mathrm{free}} := (U_A, W_2, A_{3L}, A_{4L}, \widetilde{B}_{13}, V_B, \widetilde{B}_{33}, \widetilde{B}_{14}, \widetilde{B}_{24})$, we have the exact matrix identity
$$P_E \bigl(B A - C_{\mathrm{can}}\bigr) R_E \;=\; \begin{pmatrix} U_{11} & U_{12} \\ U_{21} & U_{22} \\ U_{31} & Y X \end{pmatrix}.$$

The coordinate map $\Psi : (A, B) \mapsto (U, Y, X, Z_{\mathrm{free}})$ is an explicit triangular composition of invertible linear maps and shears on $\Omega$, with explicit rational inverse $\Psi^{-1}$ (`gauge_chart_left_inv`, `gauge_chart_right_inv`) and strictly positive Jacobian $|\det D\Psi| = |\det U_A|^{M - n} |\det V_B|^n$. The number of scalar coordinates in $U = (U_{11}, U_{21}, U_{31}, U_{12}, U_{22})$ is exactly (`regular_coord_count`)
$$q \;=\; ra + b'a + pa + rn + b'n \;=\; Ma + bN - ab.$$
Since $P_E$ and $R_E$ are smooth and equal to the identity at $(A_{\mathrm{can}}, B_{\mathrm{can}})$, shrinking to a compact neighborhood $\bar B_{\varepsilon_0}(w_{\mathrm{can}}) \subset \Omega$ where $\|P_E - I_M\|_{\mathrm{op}} \le \frac{1}{2}$ and $\|R_E - I_N\|_{\mathrm{op}} \le \frac{1}{2}$ gives $\|P_E\|_{\mathrm{op}}, \|R_E\|_{\mathrm{op}} \le \frac{3}{2}$ and $\|P_E^{-1}\|_{\mathrm{op}}, \|R_E^{-1}\|_{\mathrm{op}} \le 2$, hence $\frac{16}{81}(\|U\|_F^2 + \|Y X\|_F^2) \le \|BA - C_{\mathrm{can}}\|_F^2 \le 16(\|U\|_F^2 + \|Y X\|_F^2)$. Since $K_{\mathrm{can}}(A, B) = \frac{1}{2}\|BA - C_{\mathrm{can}}\|_F^2$, this yields uniform constants $0 < c_- \le c_+ < \infty$ (explicitly $c_- = \frac{8}{81}$ and $c_+ = 8$) and $0 < J_- \le |\det D\Psi| \le J_+ < \infty$ such that (`frobNormSq_reducedError`, `frobNormSq_sandwich`)
$$c_- \bigl(\|U\|_F^2 + \|Y X\|_F^2\bigr) \;\le\; K_{\mathrm{can}}(A, B) \;\le\; c_+ \bigl(\|U\|_F^2 + \|Y X\|_F^2\bigr).$$
Moreover, at $w_{\mathrm{can}} = (A_{\mathrm{can}}, B_{\mathrm{can}})$ we have $\Psi(w_{\mathrm{can}}) = \bigl(0, 0, 0, Z_{\mathrm{free}}(w_{\mathrm{can}})\bigr)$ with $Z_{\mathrm{free}}(w_{\mathrm{can}}) = (I_a, 0, 0, 0, 0, I_{b'}, 0, 0, 0)$. Hence for every sufficiently small $\varepsilon > 0$, $\Psi(\Phi(B_\varepsilon(w^*)))$ is sandwiched between product boxes $Q(r_-) \subseteq \Psi(\Phi(B_\varepsilon(w^*))) \subseteq Q(r_+)$ centered at $\Psi(w_{\mathrm{can}})$, where
$$Q(R) := \bigl\{(U, Y, X, Z_{\mathrm{free}}) : \|U\|_2 \le R,\; \|Y\|_\infty \le R,\; \|X\|_\infty \le R,\; \|Z_{\mathrm{free}} - Z_{\mathrm{free}}(w_{\mathrm{can}})\|_\infty \le R\bigr\}.$$

**Degenerate / Smooth Case ($\min(p, n, h) = 0$):**
When $p = 0$, $n = 0$, or $h = 0$, the product $YX$ is identically zero. Notice that $q = Ma + b(N - a) = 0$ would force $a = b = 0$, hence $r = 0$ and $(p, n, h) = (M, N, H) \ge (1, 1, 1)$; therefore $\min(p, n, h) = 0$ always implies $q \ge 1$. On $Q(R)$, $K_{\mathrm{red}} = \|U\|_2^2$ is a nondegenerate quadratic form in $q \ge 1$ variables, so directly
$$\int_{Q(R)} \|U\|_2^{2s} \, d\mu \;=\; (2R)^{d - q}\omega_{q-1} \frac{R^{2s + q}}{2s + q}, \qquad \mathrm{vol}\{Q(R) : \|U\|_2^2 \le t\} \;=\; (2R)^{d - q}\frac{\pi^{q/2}}{\Gamma(q/2 + 1)}\,t^{q/2},$$
giving $(\lambda, m) = (q/2, 1)$. On the other hand, when $h = 0$ or $n = 0$ we have $\min(h, n) = 0$ and $c_0 = 0$ uniquely; when $p = 0$ and $h, n \ge 1$ we have $c_t = (h - t)(n - t)$, uniquely minimized at $t = \min(h, n)$ with value $0$. Thus the universal formula $(\frac{1}{2}(q + \min_t c_t),\, \#\arg\min_t c_t)$ holds identically when $\min(p, n, h) = 0$.

---

### Step 3: Elementary Inductive Blow-Up of the Residual Germ $\|Y X\|_F^2$

Assume now $p, n, h \ge 1$. We prove by induction on $\min(h, n) \ge 1$ that for every scale $R > 0$, the local real zeta integral
$$Z_{p,n,h,R}(s) \;:=\; \int_{\|Y\|_\infty \le R,\, \|X\|_\infty \le R} \|Y X\|_F^{2s}\,dY\,dX$$
is finite if and only if $s > -\lambda_0(p, n, h)$ and satisfies the exact two-sided pole asymptotic
$$Z_{p,n,h,R}(s) \;\asymp_{p,n,h,R}\; \frac{1}{\bigl(s + \lambda_0(p, n, h)\bigr)^{m_0(p, n, h)}} \qquad \bigl(s \downarrow -\lambda_0(p, n, h)\bigr),$$
with $\lambda_0(p, n, h) = \frac{1}{2}\min_{0 \le t \le \min(h, n)} c_t(p, n, h) \ge \frac{1}{2}$ and $m_0(p, n, h) = \#\arg\min_{0 \le t \le \min(h, n)} c_t(p, n, h)$.

By homogeneity of $\|YX\|_F^2$, rescaling $(Y, X) = (R_Y \hat Y, R_X \hat X)$ yields
$$Z_{p,n,h,(R_Y, R_X)}(s) \;=\; R_Y^{2s + ph} R_X^{2s + hn}\, Z_{p,n,h,1}(s),$$
so changing positive box radii multiplies $Z$ by a smooth strictly positive factor for all $s \in \mathbb{R}$. It therefore suffices to analyze $R = 1$.

**Polar-Coordinate Addition Lemma.** Let $d \ge 0$, $q \ge 1$, and let $g \ge 0$ be a bounded measurable function on a bounded box $D \subset \mathbb{R}^d$ with $G_{\max} := \sup_D g < \infty$, such that $Z_g(u) := \int_D g(w)^u\,dw$ is finite iff $u > -\lambda_g$ (where $\lambda_g > 0$) and satisfies $Z_g(u) \asymp (u + \lambda_g)^{-m_g}$ as $u \downarrow -\lambda_g$. Consider
$$J_q(s) \;:=\; \int_{\|y\|_2 \le R} \int_D \bigl(\|y\|_2^2 + g(w)\bigr)^s\,dw\,dy.$$
1. *For $s < -q/2$:* integrating $y = \rho\theta$ in polar coordinates ($\rho \in [0, R]$) and substituting $\rho = \sqrt{g(w)}\,\tau$ gives
   $$\int_{\|y\|_2 \le R} \bigl(\|y\|_2^2 + g\bigr)^s\,dy \;=\; \omega_{q-1}\, g^{s + q/2} \int_0^{R/\sqrt{g}} (\tau^2 + 1)^s \tau^{q - 1}\,d\tau.$$
   Since $R/\sqrt{g(w)} \ge T_0 := R/\sqrt{G_{\max}} > 0$ on $D$, for all $s < -q/2$ we have
   $$\omega_{q-1}\,c_-(s)\,Z_g\!\left(s + \frac{q}{2}\right) \;\le\; J_q(s) \;\le\; \omega_{q-1}\,c_+(s)\,Z_g\!\left(s + \frac{q}{2}\right),$$
   where $c_-(s) = \int_0^{T_0}(\tau^2 + 1)^s \tau^{q-1}\,d\tau > 0$ and $c_+(s) = \int_0^\infty (\tau^2 + 1)^s \tau^{q-1}\,d\tau = \frac{\Gamma(q/2)\Gamma(-s - q/2)}{2\Gamma(-s)} > 0$ are continuous and strictly positive on $(-\infty, -q/2)$. Because $\lambda_g > 0$, $-\frac{q}{2} - \lambda_g < -\frac{q}{2}$, so $J_q(s) < \infty \iff s > -(\frac{q}{2} + \lambda_g)$, and $J_q(s) \asymp (s + \frac{q}{2} + \lambda_g)^{-m_g}$ as $s \downarrow -(\frac{q}{2} + \lambda_g)$.
2. *For $s \in [-q/2, 0]$:* choosing $\theta := \min(\frac{1}{2}, \frac{\lambda_g}{q}) \in (0, 1)$, Young's inequality $\|y\|_2^2 + g \ge \|y\|_2^{2(1-\theta)} g^\theta$ gives
   $$J_q(s) \;\le\; \left(\omega_{q-1}\frac{R^{2s(1-\theta) + q}}{2s(1-\theta) + q}\right) \cdot Z_g(s\theta) \;<\; \infty$$
   uniformly on $[-q/2, 0]$ (since $2s(1-\theta) + q \ge q\theta > 0$ and $s\theta \ge -\frac{q\theta}{2} \ge -\frac{\lambda_g}{2} > -\lambda_g$), while $J_q(s) \ge \mathrm{vol}(B_R)\,\mathrm{vol}(D)\,(R^2 + G_{\max})^s > 0$. Hence $J_q(s)$ stays bounded between strictly positive constants on every compact subset of $(-\frac{q}{2} - \lambda_g,\, 0]$.

**Principal-Sector Matrix Blow-Up.** Partition $\{0 < \|X\|_\infty \le 1\}$ up to measure zero into $hn$ congruent sectors $S_{i_0, j_0} = \{|X_{i_0, j_0}| = \|X\|_\infty \in (0, 1],\; \|Y\|_\infty \le 1\}$. By permutation invariance of $\|YX\|_F$, $Z_{p,n,h,1}(s) = h n \int_{S_{1,1}} \|YX\|_F^{2s}\,dY\,dX$. On $S_{1,1}$, write $x := X_{11} \in [-1, 1] \setminus \{0\}$ and factor
$$X \;=\; x \begin{pmatrix} 1 & u^\top \\ v & \widetilde{X} \end{pmatrix}, \qquad u \in [-1, 1]^{n-1},\; v \in [-1, 1]^{h-1},\; \widetilde{X} \in [-1, 1]^{(h-1)\times(n-1)},$$
with Jacobian $dX = |x|^{hn - 1}\,dx\,du\,dv\,d\widetilde{X}$. Partition $Y = (y_1 \mid Y_2)$ with $y_1 \in \mathbb{R}^p$, $Y_2 \in \mathbb{R}^{p \times (h-1)}$, and make the unit-Jacobian translation change of variables
$$y_1' \;:=\; y_1 + Y_2 v \;\in\; \mathbb{R}^p, \qquad X' \;:=\; \widetilde{X} - v u^\top \;\in\; \mathbb{R}^{(h-1) \times (n-1)}.$$
By the exact Schur-complement factorization (`blowup_matrix_identity`),
$$Y X \;=\; x \bigl(\, y_1' \;\big|\; Y_2 X' \,\bigr) \begin{pmatrix} 1 & u^\top \\ 0 & I_{n-1} \end{pmatrix}.$$
Since $\|u\|_\infty \le 1$, the elementary norm bound (`blowup_frobNormSq_bounds`) holds uniformly on $S_{1,1}$:
$$\frac{1}{2n}\, x^2 \bigl(\|y_1'\|_2^2 + \|Y_2 X'\|_F^2\bigr) \;\le\; \|Y X\|_F^2 \;\le\; 2n\, x^2 \bigl(\|y_1'\|_2^2 + \|Y_2 X'\|_F^2\bigr).$$
Furthermore, the image of $S_{1,1}$ under $(Y, X) \mapsto (x, u, v, y_1', Y_2, X')$ satisfies the two-sided product-box inclusions:
- **Outer box (upper bound):** $|x| \le 1$, $\|u\|_\infty \le 1$, $\|v\|_\infty \le 1$, $\|y_1'\|_\infty \le h$, $\|Y_2\|_\infty \le 1$, $\|X'\|_\infty \le 2$.
- **Inner box (lower bound):** $|x| \le 1$, $\|u\|_\infty \le \frac{1}{2}$, $\|v\|_\infty \le \frac{1}{2}$, $\|y_1'\|_\infty \le \frac{1}{2}$, $\|Y_2\|_\infty \le \frac{1}{2h}$, $\|X'\|_\infty \le \frac{1}{2}$ (indeed, $\|Y_2 v\|_\infty \le \frac{h-1}{4h} < \frac{1}{4}$ and $\|v u^\top\|_\infty \le \frac{1}{4}$, so $\|y_1\|_\infty \le \frac{3}{4} \le 1$ and $\|\widetilde{X}\|_\infty \le \frac{3}{4} \le 1$, hence $\|X\|_\infty = |x|$).

Integrating over $u, v$ and applying Fubini's theorem yields, for every $s \in (-\lambda_0, 0)$,
$$Z_{p,n,h,1}(s) \;\asymp\; \left(\int_0^1 x^{2s + hn - 1}\,dx\right) \cdot \int_{\text{box}} \bigl(\|y_1'\|_2^2 + \|Y_2 X'\|_F^2\bigr)^s\,dy_1'\,dY_2\,dX'.$$
By `blowup_integral_1d`, the first factor equals $\frac{1}{2s + hn} = \frac{1}{2(s + hn/2)}$ for $s > -\frac{hn}{2}$ and diverges for $s \le -\frac{hn}{2}$.

- **Base case $\min(h, n) = 1$:** Then $Y_2 X' \equiv 0$, so the second factor is $\asymp \int_{\|y_1'\|_2 \le 1} \|y_1'\|_2^{2s}\,dy_1' = \frac{\omega_{p-1}}{2(s + p/2)}$ (simple pole at $-\frac{p}{2}$). By the pole-multiplication rule (`hasZetaPole_mul_simple_pole`), the product has threshold $\min(\frac{hn}{2}, \frac{p}{2}) = \frac{1}{2}\min(c_0, c_1)$ and multiplicity $1 + \mathbf{1}_{hn = p}$.
- **Inductive step $\min(h, n) \ge 2$:** By the induction hypothesis on $(p, n-1, h-1)$ (where $\lambda_2 := \lambda_0(p, n-1, h-1) \ge \frac{1}{2} > 0$) and the Polar-Coordinate Addition Lemma, the second factor $J(s)$ has threshold $\frac{p}{2} + \lambda_2$, multiplicity $m_2 := m_0(p, n-1, h-1)$, and stays bounded between positive constants on every compact subinterval of $(-\frac{p}{2} - \lambda_2,\, 0]$. By `hasZetaPole_mul_simple_pole`, multiplying by $\frac{1}{2(s + hn/2)}$ yields exact threshold $\min(\frac{hn}{2},\; \frac{p}{2} + \lambda_2)$ and multiplicity $1$ (if $\frac{hn}{2} < \frac{p}{2} + \lambda_2$), $m_2$ (if $\frac{hn}{2} > \frac{p}{2} + \lambda_2$), or $1 + m_2$ (if $\frac{hn}{2} = \frac{p}{2} + \lambda_2$).

By the shift identity $c_{t+1}(p, n, h) = p + c_t(p, n-1, h-1)$ (`ct_succ_shift`) and `blowupPair_eq_min`, this recursion produces $(\lambda_0(p, n, h),\, m_0(p, n, h)) = \bigl(\frac{1}{2}\min_{0 \le t \le \min(h, n)} c_t,\; \#\arg\min_{0 \le t \le \min(h, n)} c_t\bigr)$ for all $p, n, h \ge 1$.

**Adding the $q$ regular coordinates and identifying the local pair of Definition 2.3:**
Applying the Polar-Coordinate Addition Lemma once more to $\int_{Q(R)} (\|U\|_2^2 + \|YX\|_F^2)^s\,d\mu$ (or directly for $q = 0$) proves unconditionally that for all sufficiently small $\varepsilon > 0$, the local zeta function $\zeta_{w^*}(s) = \int_{B_\varepsilon(w^*)} K(w)^s\,dw$ is finite iff $s > -\lambda$ and satisfies $\zeta_{w^*}(s) \asymp (s + \lambda)^{-m}$ as $s \downarrow -\lambda$, where $\lambda = \frac{1}{2}(q + \min_t c_t)$ and $m = \#\arg\min_t c_t$. Since $K$ is a nonnegative polynomial, Atiyah's meromorphic continuation (Theorem 2.2 of MAIS-A6) gives $\zeta_{w^*}(s) \sim C (s + \lambda(w^*))^{-m(w^*)}$ with $C > 0$ as $s \downarrow -\lambda(w^*)$. Comparing the two real asymptotics (`hasZetaPole_order_unique`) forces $\lambda(w^*) = \lambda$ and $m(w^*) = m$.

*(Independent sublevel-volume verification.)* Running the exact same inductive blow-up directly on sublevel sets $\{x^2(\|y_1'\|_2^2 + \|Y_2 X'\|_F^2) \le t\}$ via Fubini and the elementary inclusion $\{K_1 \le t/2\} \times \{K_2 \le t/2\} \subseteq \{K_1 + K_2 \le t\} \subseteq \{K_1 \le t\} \times \{K_2 \le t\}$ (`hasVolAsymp_sum_rule`, `hasVolAsymp_unique`) independently establishes $\mathrm{vol}\{w \in B_\varepsilon(w^*) : K(w) \le t\} \asymp t^{\lambda}(\log(1/t))^{m-1}$ as $t \downarrow 0$ without invoking resolution of singularities at all.

---

### Step 4: Four-Case Closed Form, Universal Shift, and Minimizing Strata (Theorems 2 & 3)

Completing the square in $t$ (`four_mul_ct_eq_sq`) gives, for all $0 \le t \le \min(h, n)$,
$$4 c_t(p, n, h) \;=\; \bigl(2(hp + hn + pn) - h^2 - n^2 - p^2\bigr) + \bigl(2t - (h + n - p)\bigr)^2.$$
Clamping the real minimizer $t_* = \frac{h + n - p}{2}$ to $[0, \min(h, n)]$ yields the exact four-case evaluation of $(\min_t c_t / 2,\, \#\arg\min_t c_t)$ (`residualMin_eq_fourCase`). Substituting $p = M - b$, $n = N - a$, $h = H + r - a - b$, and $q = Ma + bN - ab$ simplifies the three boundary conditions remarkably:
- $h + n < p \iff N + H + r < M + 2a$, where $q + hn = HN + Nr + a(a - H - N + M - r)$ (independent of $b$!);
- $h + p < n \iff M + H + r < N + 2b$, where $q + ph = HM + Mr + b(b - H - M + N - r)$ (independent of $a$!);
- $n + p < h \iff M + N < H + r$, where $q + pn = MN$ (independent of both $a$ and $b$!);
- $p + n + h = (M + N + H + r) - 2(a + b) \equiv M + N + H + r \pmod 2$ (`parity_invariance`).

This proves the exact equivalence of Forms (A) and (B) in Theorem 2 (`localPair_eq_fourCase`). Moreover, substituting $k = a - r + t$ gives the exact polynomial identity (`ct_shift_identity`)
$$q + c_t(p, n, h) \;=\; r(M + N - r) + (H - r - k)(N - r - k) + (M - r)k \;=\; F_{N,M,H,r}(k),$$
with $k$ ranging over the sub-interval $I(a, b) = [a - r,\, \min(H - b,\, N - r)] \subseteq [0,\, \min(H - r,\, N - r)] = I(r, r)$. Because $F_{N,M,H,r}(k)$ is a strictly convex quadratic with leading coefficient $+1$, its global minimizer set $K^* := \arg\min_{k \in I(r,r)\cap\mathbb{Z}} F_{N,M,H,r}(k)$ has cardinality $m_{\mathrm{AW}} \in \{1, 2\}$, and for every feasible $(a, b)$:
- $\lambda(a, b) \ge \lambda(r, r) = \lambda_{\mathrm{AW}}$ (`localLambda_ge_aw`, `localPair_at_rr_eq_aw`),
- $\lambda(a, b) = \lambda_{\mathrm{AW}} \iff I(a, b) \cap K^* \neq \emptyset$ (`mem_lambdaMinStrata_iff`),
- $(\lambda(a, b), m(a, b)) = (\lambda_{\mathrm{AW}}, m_{\mathrm{AW}}) \iff K^* \subseteq I(a, b)$ (`mem_fullMinStrata_iff`).

Equivalently, via the exact squared-excess identities (`case2_excess_sq`, `case3_excess_sq`),
$$\lambda_{\text{Case 2}} \;=\; \frac{2(H+r)(M+N) - (M-N)^2 - (H+r)^2 + \Delta_a^2}{8}, \qquad \Delta_a := 2a - (H + N - M + r) > 0,$$
and analogously for Case 3 with $\Delta_b := 2b - (H + M - N + r) > 0$. In Case 1b ($M+N+H+r$ odd), setting $\Delta_a = 1$ (or $\Delta_b = 1$) yields $\Delta_a^2 = 1$, matching the $+1$ numerator of $\lambda_{\mathrm{AW, 1b}}$ while strictly entering Case 2 (or Case 3) where $m(a, b) = 1 < 2$. For $\Delta_a \ge 2$ we have $\Delta_a^2 \ge 4 > 1$, so $\lambda(a, b) > \lambda_{\mathrm{AW}}$ strictly. This yields Theorem 3 in full.

**Proof of the Pointwise Codimension & Top-Component Identity (Corollary 2.1):**
Under the local analytic diffeomorphism $\Psi \circ \Phi$, the germ $(W_0, w^*)$ is isomorphic to $\{U = 0\} \times V_{p,n,h} \times \mathbb{R}^{d_{\mathrm{free}}}$, where $V_{p,n,h} = \{(Y, X) \in \mathbb{R}^{p \times h} \times \mathbb{R}^{h \times n} : YX = 0\}$. Decomposing $V_{p,n,h}$ by $t = \mathrm{rank}(X) \in \{0, \dots, \min(h, n)\}$, the locus $\{(Y, X) : \mathrm{rank}(X) = t,\; YX = 0\}$ is a smooth bundle over the determinantal stratum $\{\mathrm{rank}(X) = t\}$ (dimension $t(h + n - t)$) with linear fiber $\{Y : YX = 0\}$ of dimension $p(h - t)$, hence total dimension $t(h + n - t) + p(h - t) = (ph + hn) - c_t(p, n, h)$ and codimension $c_t(p, n, h)$ in $\mathbb{R}^{ph + hn}$. Adding the $q$ regular equations $U = 0$ gives
$$\mathrm{codim}_{w^*}(W_0) \;=\; q + \min_{0 \le t \le \min(h, n)} c_t(p, n, h) \;=\; 2\lambda(w^*).$$
When $m(w^*) = 2$, the two minimizers $t^*$ and $t^* + 1$ satisfy $p + 2t^* + 1 = h + n$ and $t^* + 1 \le \min(h, n)$, so $h - t^* = p - (n - t^* - 1) \le p$. Hence the closures $Z_{t^*} = \{\mathrm{rank}(X) \le t^*,\, \mathrm{rank}(Y) \le h - t^*,\, YX = 0\}$ and $Z_{t^* + 1} = \{\mathrm{rank}(X) \le t^* + 1,\, \mathrm{rank}(Y) \le h - t^* - 1,\, YX = 0\}$ are distinct top-dimensional irreducible components of $(V_{p,n,h}, 0)$, so the number of maximal-dimension irreducible components of $(W_0, w^*)$ equals $m(w^*)$. $\square$
