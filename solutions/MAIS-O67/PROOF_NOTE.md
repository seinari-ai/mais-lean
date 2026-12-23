# Exact Generic Learning Coefficient and Multiplicity of One-Head Softmax Attention (MAIS-O67)

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## 1. Introduction and Main Theorems

Let $v \ge 2$ be the vocabulary size, $T \ge 2$ the context length, and $e \ge 1$ the embedding dimension of the one-head softmax attention network of [MAIS-A6]. A parameter is a triple $w = (E, Q, U) \in \mathbb{R}^{v \times e} \times \mathbb{R}^{e \times e} \times \mathbb{R}^{e \times v}$, where row $E_a \in \mathbb{R}^e$ is the embedding of token $a \in [v] = \{1,\dots,v\}$. On an input string $x = (x_1,\dots,x_T) \in [v]^T$ drawn uniformly from $[v]^T$, the model forms attention scores, weights, logits, and next-token probabilities:
$$s_t(x; w) = E_{x_T} Q E_{x_t}^\top, \qquad \alpha(x; w) = \mathrm{softmax}(s(x; w)), \qquad \ell(x; w) = \sum_{t=1}^T \alpha_t(x; w)\, E_{x_t} U, \qquad p(\cdot \mid x; w) = \mathrm{softmax}(\ell(x; w)).$$
A teacher is a parameter $w^0 = (E^0, Q^0, U^0)$ at smaller embedding dimension $k := e_0 < e$, realized in the student parameter space via zero-padding $\iota(w^0) = ([E^0, 0], \mathrm{diag}(Q^0, 0), [U^0; 0])$. The student's population Kullback–Leibler divergence is
$$K(w) = \frac{1}{v^T} \sum_{x \in [v]^T} D_{\mathrm{KL}}\!\big(p(\cdot \mid x; w^0) \,\big\|\, p(\cdot \mid x; w)\big).$$
By Watanabe's singular learning theory [W09], the local learning coefficient $\lambda(\iota(w^0))$ and multiplicity $m(\iota(w^0))$ govern the near-fit volume $\mathrm{vol}\{w \text{ near } \iota(w^0) : K(w) \le \varepsilon\} \asymp \varepsilon^{\lambda} (\log(1/\varepsilon))^{m-1}$ as $\varepsilon \to 0^+$, equivalently the largest pole $(-\lambda, m)$ of the local zeta function $\zeta(z) = \int_{\mathcal{N}} K(w)^z \varphi(w)\,dw$.

Throughout, set
$$k := e_0 \ge 1, \qquad r := e - e_0 \ge 1, \qquad n := v - 1 \ge 1, \qquad s := n - k = v - 1 - k, \qquad H := e + e_0 = r + 2k,$$
and let $P := I_v - \tfrac{1}{v}\mathbf{1}\mathbf{1}^\top$ denote the rank-$n$ orthogonal projection onto centered vectors in $\mathbb{R}^v$. Use the polynomial
$$h(w^0) := \begin{cases} \mathrm{Sep}(w^0)\, \det\!\big(E^0 (E^0)^\top\big), & k \ge v, \\ \mathrm{Sep}(w^0)\, \det\!\big((E^0)^\top P E^0\big)\, \det\!\big(U^0 P (U^0)^\top\big), & 1 \le k \le v - 1, \end{cases}$$
where $\mathrm{Sep}(w^0) := \prod_{1 \le b < c \le v} \|(E_b^0 - E_c^0) U^0 P\|_2^2$. Each Gram determinant is a nonzero polynomial by full-rank examples, and each separation factor is nonzero as a polynomial by taking distinct scalar rows in the first embedding coordinate and a nonconstant first row of the readout. Thus $h(w^0)$ is a nonzero polynomial in $(E^0, Q^0, U^0)$ (independent of $Q^0$), so $\mathcal{U}_{v,k} := \{w^0 : h(w^0) \neq 0\}$ is Zariski-open and dense of full Lebesgue measure.

### Theorem 1 (Generic Constancy and $T$-Independence — Resolution of MAIS-O66 / Conjecture 5.3)
*For every $v \ge 2$, $T \ge 2$, and $1 \le k < e$, the local pair $(\lambda(\iota(w^0)), m(\iota(w^0)))$ is constant on the nonempty Zariski-open set $\mathcal{U}_{v,k} = \{h(w^0) \neq 0\}$ and independent of the context length $T \ge 2$:*
1. *(Wide teachers, $k \ge v$)* On $\mathcal{U}_{v,k}$, the model is locally regular at $\iota(w^0)$ with codimension $2v(v - 1)$, giving $(\Lambda, M) = (v(v - 1), 1)$.
2. *(Narrow teachers, $1 \le k \le v - 1$)* On $\mathcal{U}_{v,k}$, there exists a local real-analytic diffeomorphism separating $k(2v - 1)$ regular coordinates $u$ from residual coordinates $B=\binom{B_1}{b_0^\top}\in\mathbb R^{(s+1)\times r}$, $M_1\in\mathbb R^{r\times n}$, $M_2\in\mathbb R^{k\times r}$, $R\in\mathbb R^{r\times r}$ and $k^2+2kr+e$ free coordinates. Here $B_1$ has $s$ rows, and near the padded teacher
$$K(w) \asymp \|u\|^2+G_{v,e,k}(B,M_1,M_2,R),\qquad G_{v,e,k}=\|BM_1\|_F^2+\|M_2 B_1^\top\|_F^2+\|B R B_1^\top\|_F^2.$$
In particular, $\Lambda(v, T, e, k) = \tfrac{1}{2}k(2v - 1) + \lambda(G_{v,e,k})$ and $M(v, T, e, k) = m(G_{v,e,k})$, both independent of $w^0 \in \mathcal{U}_{v,k}$ and $T \ge 2$.

### Theorem 2 (Exact Aoyagi–Watanabe Formula for One-Head Softmax Attention — Resolution of MAIS-O67)
*For every $v \ge 2$, $T \ge 2$, $1 \le k < e$ (with $r = e - k$, $n = v - 1$, $s = n - k$, $p = \min(s, r)$, $H = r + 2k$), the generic local learning coefficient $\Lambda(v, T, e, k)$ and multiplicity $M(v, T, e, k)$ on $\mathcal{U}_{v,k}$ are given in closed form by:*

- **Wide teacher ($k \ge v$):** $\Lambda = v(v - 1)$, $M = 1$.
- **Codimension-1 narrow teacher ($k = v - 1$, so $s = 0$):**
  $$(\Lambda, M) = \begin{cases} \big(\tfrac{1}{2}(n(2v - 1) + r),\; 1\big), & 1 \le r < n, \\ \big(v(v - 1),\; 2\big), & r = n, \\ \big(v(v - 1),\; 1\big), & r > n. \end{cases}$$
- **General narrow teacher ($1 \le k \le v - 2$, so $s \ge 1$):** Set the phase-transition threshold $r_* := \max(n, 2s)$. Then $(\Lambda, M)$ falls into six regimes:
  1. **Regime 1a** ($r \le 2k - 1$ and $r < r_*$):
     $$\Lambda = \frac{k(2v - 1) + r(v - k)}{2}, \qquad M = 1.$$
  2. **Regime 1b** ($2k \le r < 2s$, occurring iff $s > k$, i.e. $2k < v - 1$):
     $$\Lambda = \frac{8vH - (H + 1)^2 + \mathbf{1}_{H\text{ even}}}{16}, \qquad M = \begin{cases} 1 + \left\lfloor \dfrac{H + 1 - 4k}{4} \right\rfloor, & H \text{ odd}, \\[6pt] \dfrac{H + 4 - 4k}{2}, & H \text{ even}. \end{cases}$$
  3. **Regime T (Phase Transition, $r = r_*$):**
     $$(\Lambda, M) = \begin{cases} \left(\dfrac{v(v - 1 + k)}{2},\; 2\right), & s < k \text{ (i.e. } r_* = n\text{)}, \\[8pt] \left(\dfrac{3}{4}v(v - 1),\; 2v - 4k + 1\right), & s \ge k \text{ (i.e. } r_* = 2s,\; H = 2n\text{)}. \end{cases}$$
  4. **Regime 2a** ($r_* < r \le 2k + 1$, occurring iff $s \le k$):
     $$\Lambda = \frac{k(2v - 1) + rs + n}{2}, \qquad M = 1.$$
  5. **Regime 2b** ($\max(2k + 2, 2s + 1) \le r \le 4s + 2k$, with upper endpoint $H=4n$):
     $$\Lambda = v(v - 1) - \frac{(4v - 3 - H)^2 - \mathbf{1}_{H\text{ even}}}{16}, \qquad M = \begin{cases} 1 + \left\lfloor \dfrac{\min(H - 4k - 1,\; 4v - 3 - H)}{4} \right\rfloor, & H \text{ odd}, \\[8pt] 1 + \min\!\left(\dfrac{H - 4k}{2},\; \dfrac{4v - 2 - H}{2}\right), & H \text{ even}. \end{cases}$$
  6. **Regime 2c (Saturated, $r \ge 4s + 2k + 1$, equivalently $H \ge 4n + 1$):**
     $$\Lambda = v(v - 1), \qquad M = 1.$$

Equivalently, across all narrow teachers $1 \le k \le v - 1$, $\Lambda = \frac{1}{2}(k(2v - 1) + f_{\mathrm{opt}})$ where $f_{\mathrm{opt}}$ is the minimum of two discrete parabolas:
$$f_{\mathrm{opt}} = \min\!\big(f_1,\; f_2\big), \qquad f_1 = \min_{0 \le m \le 2p} \left[r(s + 1) + \frac{m(m + 2k - 1 - r)}{2}\right], \qquad f_2 = \begin{cases} \displaystyle\min_{0 \le m \le 2s} \left[rs + n + \frac{m(m + 2k + 1 - r)}{2}\right], & r > s, \\ +\infty, & r \le s. \end{cases}$$

### Theorem 3 (Exact Quarter-Integer Phenomenon)
*For every $v \ge 2$, $T \ge 2$, and $1 \le k < e$, $4\Lambda(v, T, e, k) \in \mathbb{Z}_{>0}$. Moreover, $\Lambda(v, T, e, k) \notin \tfrac{1}{2}\mathbb{Z}$ if and only if $1 \le k \le v - 2$ and either:*
- *$2k \le r < 2s$ with $H = r + 2k \equiv 1 \pmod 4$, or*
- *$\max(2k + 2, 2s + 1) \le r \le 4s + 2k$ with $H = r + 2k \equiv 3 \pmod 4$.*

The smallest genuine quarter-integer learning coefficient occurs at $(v, T, e, k) = (4, T, 4, 1)$ ($r = 3, s = 2, H = 5$), where $\Lambda = 31/4$ and $M = 1$.

### Theorem 4 (Phase Transition and Saturation)
1. *(Phase Transition)* Whenever $1 \le 2k \le v - 1$ ($s \ge k$), the two branches $f_1$ and $f_2$ collide at $r_* = 2s$ ($e = 2v - 2 - k$), where $\Lambda = \tfrac{3}{4}v(v - 1)$ (independent of $k$) and the multiplicity jumps to $M = 2v - 4k + 1$.
2. *(Saturation)* For $1 \le k \le v - 2$, let $r_{\mathrm{sat}} = 4s + 2k$ ($H = 4(v - 1)$). Then $\Lambda < v(v - 1)$ for all $r < r_{\mathrm{sat}}$, $\Lambda = v(v - 1)$ with $M = 2$ at $r = r_{\mathrm{sat}}$, and $(\Lambda, M) = (v(v - 1), 1)$ for all $r > r_{\mathrm{sat}}$.

### Representative Values (Independent of $T \ge 2$)

| $(v, e, e_0)$ | $(s, r, H)$ | Regime | $\Lambda(v, T, e, e_0)$ | $M(v, T, e, e_0)$ | Notes |
| :---: | :---: | :---: | :---: | :---: | :--- |
| $(2, 2, 1)$ | $(0, 1, 3)$ | $s=0, r=n$ | $2$ | $2$ | Starter case of [MAIS-A6, Problem 5.4] |
| $(2, 3, 1)$ | $(0, 2, 4)$ | $s=0, r>n$ | $2$ | $1$ | Saturated ($v(v-1) = 2$) |
| $(3, 2, 1)$ | $(1, 1, 3)$ | 1a | $7/2$ | $1$ | Narrow linear ramp |
| $(3, 3, 1)$ | $(1, 2, 4)$ | T ($s=k$) | $9/2$ | $3$ | Phase transition $\tfrac{3}{4}v(v-1)$ |
| $(3, 4, 1)$ | $(1, 3, 5)$ | 2a | $5$ | $1$ | Flat ramp after transition |
| $(3, 5, 1)$ | $(1, 4, 6)$ | 2b ($H=6$) | $11/2$ | $2$ | Second parabola (even $H$) |
| $(3, 6, 1)$ | $(1, 5, 7)$ | 2b ($H=7$) | $23/4$ | $1$ | Quarter-integer ($H \equiv 3 \pmod 4$) |
| $(3, 7, 1)$ | $(1, 6, 8)$ | 2b ($H=8$) | $6$ | $2$ | Saturation boundary ($r = r_{\mathrm{sat}}$) |
| $(3, 8, 1)$ | $(1, 7, 9)$ | 2c | $6$ | $1$ | Saturated ($v(v-1) = 6$) |
| $(4, 3, 1)$ | $(2, 2, 4)$ | 1b ($H=4$) | $13/2$ | $2$ | First parabola (even $H$) |
| $(4, 4, 1)$ | $(2, 3, 5)$ | 1b ($H=5$) | $31/4$ | $1$ | Smallest quarter-integer RLCT ($H \equiv 1 \pmod 4$) |
| $(4, 5, 1)$ | $(2, 4, 6)$ | T ($s>k$) | $9$ | $5$ | Phase transition $\tfrac{3}{4}v(v-1)$, $M = 2v-4k+1$ |
| $(4, 6, 1)$ | $(2, 5, 7)$ | 2b ($H=7$) | $39/4$ | $1$ | Quarter-integer ($H \equiv 3 \pmod 4$) |
| $(4, 11, 1)$ | $(2, 10, 12)$ | 2b ($H=12$) | $12$ | $2$ | Saturation boundary ($r = 4s + 2k$) |
| $(5, 7, 1)$ | $(3, 6, 8)$ | T ($s>k$) | $15$ | $7$ | Phase transition $\tfrac{3}{4}v(v-1)$, $M = 7$ |

---

## 2. Algebraic Reduction and Generic Constancy (Proof of Theorem 1 / MAIS-O66)

### 2.1. Bi-Lipschitz Equivalence of Population KL and Centered Matrix Discrepancy

For any parameter $w = (E, Q, U)$, write the centered value matrix and centered score matrix as
$$V_c(w) := E U P \in \mathbb{R}^{v \times v}, \qquad S_c(w) := (E Q E^\top) P \in \mathbb{R}^{v \times v},$$
where $P = I_v - \tfrac{1}{v}\mathbf{1}\mathbf{1}^\top$ projects each row onto the $(v-1)$-dimensional zero-sum subspace $\mathbf{1}^\perp \subset \mathbb{R}^v$. Define the algebraic discrepancy
$$K_{\mathrm{alg}}(w) := \|V_c(w) - V_c(w^0)\|_F^2 + \|S_c(w) - S_c(w^0)\|_F^2.$$

**Proposition 2.1 (Bi-Lipschitz KL Equivalence for All $T \ge 2$).**
*Fix $v \ge 2$, $T \ge 2$, and a teacher $w^0 = (E^0, Q^0, U^0)$ satisfying the open algebraic condition $\mathrm{Sep}(w^0) > 0$, specifically:*
*For every pair of distinct tokens $b \ne c$ in $[v]$, $\|(E_b^0 - E_c^0) U^0 P\|_2 > 0$ (distinct centered value rows).*
For every context $x \in [v]^T$, the output probability vector $p^0(\cdot \mid x)$ has strictly positive entries bounded away from $0$ by a constant depending on the fixed teacher and context length. This follows directly from softmax positivity on a finite set.

*Then there exist a neighborhood $\mathcal{N}$ of $\iota(w^0)$ and constants $0 < c_1 \le c_2 < \infty$ (depending on $v, T, w^0$) such that for all $w \in \mathcal{N}$,*
$$c_1\, K_{\mathrm{alg}}(w) \;\le\; K(w) \;\le\; c_2\, K_{\mathrm{alg}}(w).$$

*Proof.*
For any context $x = (x_1, \dots, x_T) \in [v]^T$, the next-token distribution $p(\cdot \mid x; w) = \mathrm{softmax}(\ell(x; w))$ depends on $\ell(x; w)$ only through the centered logit $\ell_c(x; w) := \ell(x; w) P = \sum_{t=1}^T \alpha_t(x; w)\, (V_c(w))_{x_t}$. Since the Hessian of the log-sum-exp function $u \mapsto \log \sum_{j=1}^v e^{u_j}$ on $\mathbf{1}^\perp$ is $\mathrm{Cov}_{p}(e_j) \succeq c_{\mathrm{sm}} P$ uniformly on compact neighborhoods of $\ell_c(x; w^0)$, Taylor's theorem gives
$$K(w) \;\asymp\; \sum_{x \in [v]^T} \|\ell_c(x; w) - \ell_c(x; w^0)\|_2^2$$
uniformly on a small neighborhood $\mathcal{N}$ of $\iota(w^0)$.

For the **upper bound**, each attention weight vector $\alpha(x; w) = \mathrm{softmax}(s(x; w))$ depends only on differences $s_t(x; w) - s_{t'}(x; w) = (S_c(w))_{x_T, x_t} - (S_c(w))_{x_T, x_{t'}}$, and the softmax map is locally Lipschitz. Hence $\|\ell_c(x; w) - \ell_c(x; w^0)\|_2 \le C(\|V_c(w) - V_c(w^0)\|_F + \|S_c(w) - S_c(w^0)\|_F)$, giving $K(w) \le c_2 K_{\mathrm{alg}}(w)$.

For the **lower bound**, restrict the sum over $x \in [v]^T$ to two families of contexts:
1. **Constant contexts** $x = (a, a, \dots, a)$ for each $a \in [v]$. Here $\sum_{t=1}^T \alpha_t = 1$ identically, so $\ell_c(x; w) = (V_c(w))_a$ is independent of $Q$. Summing over $a \in [v]$ yields
   $$\sum_{a=1}^v \|\ell_c((a,\dots,a); w) - \ell_c((a,\dots,a); w^0)\|_2^2 = \|V_c(w) - V_c(w^0)\|_F^2.$$
2. **Two-token contexts** $x^{(a,b)} := (b, b, \dots, b, a)$ for every ordered pair $(a, b) \in [v]^2$ with $b \ne a$ (consisting of $T - 1 \ge 1$ copies of $b$ followed by query token $a$). Let $\Delta_{ab}(w) := (S_c(w))_{a,b} - (S_c(w))_{a,a} = S_{a,b}(w) - S_{a,a}(w)$. The total attention mass placed on the $T - 1$ positions holding token $b$ is the strictly increasing smooth scalar function
   $$\beta_{ab}(w) := \frac{(T - 1) e^{\Delta_{ab}(w)}}{(T - 1) e^{\Delta_{ab}(w)} + 1} = \sigma\!\big(\Delta_{ab}(w) + \log(T - 1)\big),$$
   whose derivative $\sigma'(\cdot) = \beta_{ab}(1 - \beta_{ab})$ is bounded below by $c_0 > 0$ on $\mathcal{N}$. The centered logit on $x^{(a,b)}$ is
   $$\ell_c(x^{(a,b)}; w) = (V_c(w))_a + \beta_{ab}(w)\,\big((V_c(w))_b - (V_c(w))_a\big).$$
   By the two-token separation inequality (formalized in Lean as `two_token_separation_bound`): for any scalars $\delta = \beta_{ab}(w) - \beta_{ab}(w^0)$ and vectors $d_0 = (V_c(w^0))_b - (V_c(w^0))_a$ and $\eta = (V_c(w) - V_c(w^0))_a + \beta_{ab}(w)((V_c(w) - V_c(w^0))_b - (V_c(w) - V_c(w^0))_a)$,
   $$\|\delta d_0 + \eta\|_2^2 \;\ge\; \frac{1}{2}\,\delta^2 \|d_0\|_2^2 - \|\eta\|_2^2.$$
   Since $\|d_0\|_2^2 \ge c_{\mathrm{sep}} > 0$ by $\mathrm{Sep}(w^0) > 0$, $|\eta|_2^2 \le 4\|V_c(w) - V_c(w^0)\|_F^2$, and $|\beta_{ab}(w) - \beta_{ab}(w^0)| \ge \tfrac{1}{2} c_0 |\Delta_{ab}(w) - \Delta_{ab}(w^0)|$ on a small neighborhood $\mathcal{N}$, adding a large multiple of the constant-context bound absorbs the $\|\eta\|_2^2$ term and gives
   $$K(w) \;\ge\; c' \left(\|V_c(w) - V_c(w^0)\|_F^2 + \sum_{a=1}^v \sum_{b=1}^v \big((\delta S)_{a,b} - (\delta S)_{a,a}\big)^2\right),$$
   where $\delta S := S_c(w) - S_c(w^0)$. Finally, for every row $u \in \mathbf{1}^\perp \subset \mathbb{R}^v$ (zero-sum vector), the score-centering identity (formalized as `score_centering_two_sided`) states
   $$\sum_{b=1}^v (u_b - u_a)^2 = \sum_{b=1}^v u_b^2 + v u_a^2 \ge \sum_{b=1}^v u_b^2.$$
   Summing over $a \in [v]$ yields $\sum_{a,b} ((\delta S)_{a,b} - (\delta S)_{a,a})^2 \ge \|\delta S\|_F^2 = \|S_c(w) - S_c(w^0)\|_F^2$. Combining both bounds proves $K(w) \ge c_1 K_{\mathrm{alg}}(w)$. $\square$

Since bi-Lipschitz equivalence preserves the local zeta function's largest pole $(-\lambda, m)$ identically, $(\lambda(\iota(w^0)), m(\iota(w^0)))$ equals the RLCT and multiplicity of $K_{\mathrm{alg}}(w)$ at $\iota(w^0)$ for **every** $T \ge 2$. In particular, both $\Lambda$ and $M$ are strictly independent of $T \ge 2$.

---

### 2.2. Wide Teachers ($k \ge v$): Full-Rank Regularity

Suppose $k \ge v$ and $w^0 \in \mathcal{U}_{v,k}$, where $\mathcal{U}_{v,k}$ requires $\mathrm{Sep}(w^0) > 0$ and $\mathrm{rank}(E^0) = v$ (a non-empty Zariski-open condition when $k \ge v$). Consider the smooth map $\Phi(E, Q, U) = (E U P, (E Q E^\top) P) \in (\mathbb{R}^{v \times v} P)^2$, whose target space is a real vector space of dimension $2 v (v - 1)$.

Holding $E = E^0$ fixed (which has full row rank $v$, hence a right inverse $(E^0)^+$ with $E^0 (E^0)^+ = I_v$), the partial differential $D_{(Q, U)} \Phi(E^0, Q^0, U^0)$ maps $(\delta Q, \delta U) \mapsto (E^0 \delta U P,\; E^0 \delta Q (E^0)^\top P)$. For any target pair $(A, B) \in (\mathbb{R}^{v \times v} P)^2$, setting $\delta U = (E^0)^+ A$ and $\delta Q = (E^0)^+ B ((E^0)^+)^\top$ hits $(A, B)$ exactly. Thus $D\Phi(\iota(w^0))$ is surjective onto a space of dimension $2 v(v - 1)$, so $K_{\mathrm{alg}}(w) = \|\Phi(w) - \Phi(\iota(w^0))\|_F^2$ is locally a non-degenerate sum of $2v(v-1)$ squares in smooth coordinates. Consequently:
$$\Lambda(v, T, e, k) = \frac{2v(v-1)}{2} = v(v - 1), \qquad M(v, T, e, k) = 1 \qquad (\forall\, k \ge v).$$

---

### 2.3. Narrow Teachers ($1 \le k \le v - 1$): Triangular Absorption and Exact Normal Form

Let $1\le k\le n$ and $h(w^0)\ne0$. We give the coordinates explicitly. Choose a fixed invertible $L$ with $LE^0=\binom{I_k}{0}$ and $L\mathbf1=e_v$, possible because $PE^0$ has rank $k$. Write $L_n$ for its first $n$ rows. Choose a fixed $v\times n$ matrix $C$ whose columns are a basis of $\mathbf1^\perp$ and $U^0 C=[I_k,0]$, using the rank of $U^0P$. The two discrepancies may be computed, up to uniform norm constants, from
$$\bar E\bar U=LEUC,\qquad \bar E Q\bar E_{1:n}^\top=LEQE^\top L_n^\top,\qquad \bar E=LE,\quad \bar U=UC.$$
Indeed both $C$ and $L_n^\top$ are bases of the centered space. Keep $U\mathbf1$ as $e$ free coordinates. At the teacher, the two transformed outputs have top-left $k\times k$ blocks $I_k,Q^0$, respectively, all other blocks zero.

**Exact analytic coordinates.** For each invertible $J$, the replacements $(\bar E,\bar U,Q)\mapsto(\bar E J,J^{-1}\bar U,J^{-1}QJ^{-\top})$ leave both outputs unchanged. Write $[A,X]$ for the first $k$ rows of $\bar E$, and retain $(A-I_k,X)$ as coordinates. First use
$$J=\begin{pmatrix}A^{-1}&-A^{-1}X\\0&I_r\end{pmatrix}$$
to make these rows $[I_k,0]$. If the first $k$ columns of the resulting readout are $\binom{P_0}{D_0}$, retain $Y=D_0P_0^{-1}$ and next use $J=\left(\begin{smallmatrix}I_k&0\\Y&I_r\end{smallmatrix}\right)$. The matrices now have the form
$$E'=\begin{pmatrix}I_k&0\\D&B\end{pmatrix},\qquad U'=\begin{pmatrix}P_0&Z\\0&F\end{pmatrix},\qquad Q'=\begin{pmatrix}Q^0+W&M_2\\N&R\end{pmatrix}.$$
Both pivot blocks equal the identity at the teacher. The inverse applies the two retained changes in reverse order and restores $U$ from $(UC,U\mathbf1)$; thus this is a local analytic diffeomorphism with Jacobian bounded above and away from zero. All listed variables vanish at the teacher after centering $P_0$ at $I_k$.

**Absorption.** Write $D_1,B_1$ for the first $s$ rows of $D,B$ and $Q_c=Q^0+W$. The two exact discrepancies are
$$\begin{pmatrix}P_0-I_k&Z\\DP_0&DZ+BF\end{pmatrix},\quad
\begin{pmatrix}W&Q_cD_1^\top+M_2 B_1^\top\\DQ_c+BN&(DQ_c+BN)D_1^\top+(DM_2+BR)B_1^\top\end{pmatrix}.$$
The first three blocks of the value discrepancy and the first score block control $u=(P_0-I_k,Z,D,W)$ in norm both ways because $P_0^{-1}$ stays bounded. In the other four blocks, subtract terms containing $D$ or $D_1$: their combined norm is at most $C'\|u\|$ on a bounded neighborhood. The triangle inequality in both directions now gives
$$K_{\rm alg}\asymp\|u\|^2+\|BM_1\|_F^2+\|M_2 B_1^\top\|_F^2+\|BRB_1^\top\|_F^2,\qquad M_1=[F,N].$$
The regular, residual and free dimensions add up as follows (the arithmetic is `regular_and_total_dimension_count`):
$$\underbrace{kn+(v-k)k+k^2}_{k(2v-1)}+\underbrace{(s+1)r+rn+kr+r^2}_{B,M_1,M_2,R}+\underbrace{k^2+2kr+e}_{A,X,Y,U\mathbf1}=2ve+e^2.$$
The free coordinates contribute bounded positive volume factors by sandwiching the neighborhood between product boxes. The same argument permits fixed product domains for the regular and residual factors. Since $\|u\|_2^2$ contributes $\tfrac{1}{2} d_{\mathrm{reg}} = \tfrac{1}{2} k(2v - 1)$ to the learning coefficient and $0$ to the multiplicity shift (the Gaussian integral of $e^{-N\|u\|^2}$ scales as $N^{-d_{\mathrm{reg}}/2}$), we obtain
$$\Lambda(v, T, e, k) = \frac{k(2v - 1)}{2} + \lambda(G_{v,e,k}), \qquad M(v, T, e, k) = m(G_{v,e,k}),$$
completing the proof of **Theorem 1** (and resolving **MAIS-O66**). $\square$

---

## 3. Conditional-Determinant Laplace Reduction to the Piecewise-Linear Problem $F_{k,s,r}$

We now evaluate $(\lambda(G_{v,e,k}), m(G_{v,e,k}))$ for all $k \ge 1$, $s \ge 0$, $r \ge 1$.
Recall $n = s + k$, $p := \min(s, r)$, and
$$G_{v,e,k}(B, M_1, M_2, R) = \|B M_1\|_F^2 + \|M_2 B_1^\top\|_F^2 + \|B R B_1^\top\|_F^2,$$
where $B = \begin{pmatrix} B_1 \\ b_0^\top \end{pmatrix} \in \mathbb{R}^{(s+1) \times r}$, $B_1 \in \mathbb{R}^{s \times r}$, $b_0 \in \mathbb{R}^r$, $M_1 \in \mathbb{R}^{r \times n}$, $M_2 \in \mathbb{R}^{k \times r}$, $R \in \mathbb{R}^{r \times r}$.

By Watanabe's Laplace-asymptotic characterization of the RLCT and multiplicity [W09],
$$Z(N) := \int_{[-1,1]^D} \exp\!\big(-N\, G_{v,e,k}(B, M_1, M_2, R)\big)\, dB\, dM_1\, dM_2\, dR \;\asymp\; N^{-\lambda(G_{v,e,k})} (\log N)^{m(G_{v,e,k}) - 1}$$
as $N\to\infty$. Here $D=(s+1)r+rn+kr+r^2$. Fixed smaller boxes and products of balls give comparable integrals: contracting all coordinates reduces each nonnegative squared term and costs a fixed volume factor. Accordingly we may use $\sigma_1\le1$ and the product bounds $|c_m|\le1$, $\|c_\perp\|\le1$ below, which lie between two fixed balls in the original coordinates.

**Boundary check.** If $s=0$, only $\|b_0^\top M_1\|^2$ survives. Conditional integration in each column of $M_1$ gives the radial integral $\int_0^1 t^{r-1}(1+Nt^2)^{-n/2}dt$. Splitting at $N^{-1/2}$ gives order $N^{-\min(r,n)/2}$ times $\log N$ exactly at $r=n$. In particular $(v,k,e)=(2,1,2)$ gives $b_0^2 M_1^2$: the residual sublevel area on the unit square with both signs is $4\sqrt\varepsilon(1+\log(1/\sqrt\varepsilon))$. Three regular coordinates then give $(\Lambda,M)=(2,2)$. For $s>0$ the three blocks below have precisely $n,k,p$ nontrivial conditional factors, respectively, giving the same objective used in every branch.

### 3.1. Exact Singular-Value Coordinates for $B_1$ and Rank-One Decomposition of $B^\top B$

Perform the real singular value decomposition of $B_1 \in \mathbb{R}^{s \times r}$:
$$B_1 = U \Sigma V^\top, \qquad U \in O(s),\quad V \in O(r),\quad \Sigma = \mathrm{diag}(\sigma_1, \dots, \sigma_p) \in \mathbb{R}^{s \times r},$$
with $\sigma_1 \ge \sigma_2 \ge \cdots \ge \sigma_p \ge 0$ and $p = \min(s, r)$. The Jacobian of the SVD map is proportional to
$$J_{\mathrm{SVD}}(\sigma) = \prod_{i=1}^p \sigma_i^{|s - r|} \prod_{1 \le i < j \le p} (\sigma_i^2 - \sigma_j^2).$$
Write the extra row $b_0^\top$ in the right singular basis $V$: set $c := V^\top b_0 \in \mathbb{R}^r$, and split $c = (c_1, \dots, c_p, c_\perp)$ where $c_\perp \in \mathbb{R}^{r - p}$ is present iff $p < r$ (i.e., $s < r$). By orthogonal invariance of the Frobenius norm, rotating $M_1 \mapsto V M_1$, $M_2 \mapsto M_2 V^\top$, $R \mapsto V R V^\top$ leaves the Lebesgue measure and compact truncation region invariant up to constants and transforms $G_{v,e,k}$ into:
$$G = \sum_{l=1}^n \Big(\sum_{i=1}^p \sigma_i^2 (M_1)_{i,l}^2 + \big(c^\top (M_1)_{\cdot, l}\big)^2\Big) + \sum_{l=1}^k \sum_{i=1}^p \sigma_i^2 (M_2)_{l,i}^2 + \sum_{j=1}^p \sigma_j^2 \Big(\sum_{i=1}^p \sigma_i^2 R_{i,j}^2 + \big(c^\top R_{\cdot, j}\big)^2\Big).$$

Observe the remarkable structural feature of this expression: **conditioned on $(\sigma, c)$, $G$ is a pure positive-semidefinite quadratic form in $(M_1, M_2, R)$ that decouples completely across the columns of $M_1$, the rows of $M_2$, and the columns of $R$!**

Let $A_0 := \Sigma^\top \Sigma + c c^\top \in \mathbb{R}^{r \times r}$. Writing $S_\sigma := \mathrm{diag}(\sigma_1^2, \dots, \sigma_p^2, 0, \dots, 0) \in \mathbb{R}^{r \times r}$, we have $A_0 = S_\sigma + c c^\top$, and:
- Each of the $n$ columns of $M_1$ has quadratic form $v^\top (S_\sigma + c c^\top) v$.
- Each of the $k$ rows of $M_2$ has diagonal quadratic form $\sum_{i=1}^p \sigma_i^2 v_i^2$.
- Each column $j \in \{1, \dots, p\}$ of $R$ has quadratic form $\sigma_j^2 \cdot v^\top (S_\sigma + c c^\top) v$.
- Columns $j > p$ of $R$ do not appear at all and integrate to a constant.

### 3.2. Exact Conditional Gaussian Integration and Rank-One Determinant Identity

For any positive-semidefinite $r \times r$ matrix $Q_N$, the truncated Gaussian integral over $[-1, 1]^r$ satisfies the exact two-sided bound
$$\int_{[-1,1]^r} e^{-N\, v^\top Q_N v}\, dv \;\asymp\; \det(I_r + N\, Q_N)^{-1/2},$$
uniformly over all $Q_N \succeq 0$ (as follows immediately by diagonalizing $Q_N$ and using $\int_{-1}^1 e^{-a x^2} dx \asymp (1 + a)^{-1/2}$).

Integrating out $(M_1, M_2, R)$ conditioned on $(\sigma, c)$ therefore yields the **exact** asymptotic reduction
$$Z(N) \;\asymp\; \int_{1\ge\sigma_1 \ge \cdots \ge \sigma_p \ge 0} \int_{\|c\| \le 1} J_{\mathrm{SVD}}(\sigma)\; \det(I_r + N A_0)^{-n/2} \left(\prod_{i=1}^p (1 + N \sigma_i^2)^{-k/2}\right) \left(\prod_{j=1}^p \det(I_r + N \sigma_j^2 A_0)^{-1/2}\right) dc\, d\sigma.$$

Now apply the **Rank-One Determinant Expansion** (formalized in Lean as `rank_one_det_expansion`): for any positive diagonal entries $d_1, \dots, d_p > 0$ and vector $c = (c_1, \dots, c_p, c_\perp) \in \mathbb{R}^r$, letting $c_*^2 := \|c_\perp\|_2^2 = \sum_{m=p+1}^r c_m^2$, we have the exact identity
$$\det\!\Big(I_r + \mathrm{diag}(d_1, \dots, d_p, 0, \dots, 0) + \lambda\, c c^\top\Big) = \left(\prod_{i=1}^p (1 + d_i)\right) \left(1 + \lambda\, c_*^2 + \sum_{m=1}^p \frac{\lambda\, c_m^2}{1 + d_m}\right).$$
Applying this with $(\lambda, d_i) = (N, N \sigma_i^2)$ for $M_1$, and with $(\lambda, d_i) = (N \sigma_j^2, N \sigma_j^2 \sigma_i^2)$ for column $j$ of $R$, every determinant becomes a **sum of manifestly non-negative monomials** in $(\sigma_1^2, \dots, \sigma_p^2, c_1^2, \dots, c_p^2, c_*^2)$!

### 3.3. Logarithmic Coordinates, Dyadic Vandermonde Gap, and Piecewise-Linear Exponent $F_{k,s,r}$

Pass to polar coordinates on $c_\perp \in \mathbb{R}^{r - p}$ (contributing volume element $c_*^{r - p - 1} dc_*$ when $p < r$), and introduce logarithmic scale coordinates at scale $R_N := \tfrac{1}{2} \log N \to \infty$:
$$\sigma_i = N^{-A_i / 2} = e^{-R_N A_i} \quad (1 \le i \le p), \qquad |c_m| = N^{-B_m / 2} = e^{-R_N B_m} \quad (1 \le m \le p), \qquad c_* = N^{-B_* / 2} = e^{-R_N B_*},$$
with $0 \le A_1 \le A_2 \le \cdots \le A_p$ and $B_m \ge 0$, $B_* \ge 0$.

Check every factor's exponent in $N^{-(\cdots)/2}$:
1. **Measure / SVD Jacobian:**
   - $d\sigma_i = R_N N^{-A_i/2} dA_i$, $|dc_m| = R_N N^{-B_m/2} dB_m$, and (when $p < r$) $c_*^{r-p-1} dc_* = R_N N^{-(r-p) B_*/2} dB_*$.
   - For an upper bound replace each $\sigma_i^2-\sigma_j^2$, $i<j$, by $\sigma_i^2$. For the reverse integral comparison contract $\sigma_i\mapsto 2^{-i}\sigma_i$ in the ordered domain. On the image each gap is at least $3/4$ times the larger squared value (`vandermonde_dyadic_gap`), and the Jacobian and monomial factors change by fixed positive constants. The determinant penalties can only increase the integrand under contraction, by the nonnegative monomial expansions. Thus the two **integrals** are comparable even when equalities are forced on a minimizing face. This comparison precedes the logarithmic change of variables.
   - Combining $\sigma_i^{|s - r|} d\sigma_i$ with $\prod_{j > i} \sigma_i^2 = \sigma_i^{2(p - 1 - i)}$ gives the exact weight on $A_i$:
     $$w_i := |s - r| + 1 + 2(p - 1 - i) = s + r - 1 - 2i \qquad (i = 0, \dots, p - 1, \text{ 0-indexed}).$$
2. **Determinant exponents:**
   Since $\log_N(1 + N^{\gamma_1} + \cdots + N^{\gamma_m}) = \max(0, \gamma_1, \dots, \gamma_m) + O(1 / \log N)$ uniformly, the negative $\tfrac{1}{2}\log_N$-exponents of the three determinant blocks are:
   - From $\det(I_r + N A_0)^{-n/2}$:
     $$n \cdot D(1), \qquad \text{where } D(x) := \max\Bigg(\sum_{i=0}^{p-1} (x - A_i)_+,\; \max_{0 \le m < p}\Big(x - B_m + \sum_{i \ne m} (x - A_i)_+\Big),\; \mathbf{1}_{p < r}\Big(x - B_* + \sum_{i=0}^{p-1} (x - A_i)_+\Big)\Bigg).$$
   - From $\prod_{i=0}^{p-1} (1 + N \sigma_i^2)^{-k/2}$:
     $$k \sum_{i=0}^{p-1} (1 - A_i)_+.$$
   - From $\prod_{j=0}^{p-1} \det(I_r + N \sigma_j^2 A_0)^{-1/2}$:
     $$\sum_{j=0}^{p-1} D(1 - A_j),$$
     because $N \sigma_j^2 \sigma_i^2 = N^{1 - A_j - A_i}$ and $N \sigma_j^2 c_m^2 = N^{1 - A_j - B_m}$.

Summing all measure and determinant exponents gives the exact piecewise-linear objective (formalized as `F_obj` in `MAIS_O67.lean`):
$$F_{k,s,r}(A, B, B_*) := \sum_{i=0}^{p-1} w_i A_i + \sum_{m=0}^{p-1} B_m + \mathbf{1}_{p < r} (r - p) B_* + n\, D(1) + k \sum_{i=0}^{p-1} (1 - A_i)_+ + \sum_{j=0}^{p-1} D(1 - A_j).$$

### 3.4. Domain Reduction to $0 \le A_0 \le \cdots \le A_{p-1} \le 1$ and Exact Multiplicity Formula

By `F_truncation_le` and `minimizer_bounds` (verified in Lean):
- Replacing $A_i$ by $\min(A_i, 1)$ never increases $F_{k,s,r}$ and strictly decreases it whenever $A_i > 1$ (since $w_i \ge 1 > 0$). Thus every minimizer satisfies $A_i \in [0, 1]$ for all $i$.
- Replacing $B_m$ by $\min(B_m, A_m)$ leaves $D(1)$ and every $D(1 - A_j)$ unchanged (for $B_m > A_m$, the $m$-th branch of $D(x)$ is strictly dominated by the $0$-th branch since $x - B_m < x - A_m \le (x - A_m)_+$) while strictly decreasing the measure term $B_m$. Thus every minimizer satisfies $0 \le B_m \le A_m \le 1$.
- When $p < r$, replacing $B_*$ by $\min(B_*, 1)$ leaves $D(x)$ unchanged (for $B_* > 1$, $x - B_* < 0$ for all $x \le 1$) while strictly decreasing $(r - p) B_*$. Thus every minimizer satisfies $0 \le B_* \le 1$.

Therefore the set of global minimizers
$$\mathcal{F}_{\mathrm{opt}} := \operatorname*{arg\,min}_{\substack{0 \le A_0 \le \cdots \le A_{p-1} \le 1 \\ B_m \ge 0,\; B_* \ge 0}} F_{k,s,r}(A, B, B_*)$$
is a compact convex polytope: $F$ is a maximum of finitely many affine functions and dominates the sum of its nonnegative coordinates. Drop the $B_*$ coordinate when $p=r$ and set $d=2p+\mathbf1_{p<r}$, $d_0=\dim\mathcal F_{\rm opt}$. On the original unbounded ordered cone $\mathcal P$, sublevel volume satisfies
$$|\{F\le f_{\rm opt}+z\}|\asymp z^{d-d_0}\qquad(0<z\le1).$$
For the upper bound take a fixed constraint matrix for these polytopes. Each candidate vertex obtained from $d$ independent tight rows is affine in $z$. Those feasible arbitrarily close to zero have intercept in $\mathcal F_{\rm opt}$ by continuity, and all others disappear for sufficiently small $z$. Thus the polytope lies in an $O(z)$ tube about the optimum. Conversely it contains $(1-z)\mathcal F_{\rm opt}+z\{F\le f_{\rm opt}+1\}$ by convexity; the second set has an interior ball in $\mathbb R^d$. For $z\ge1$ there is polynomial growth by coercivity. Layer integration with density $R_N e^{-R_Nz}$ now gives
$$Z(N)\asymp R_N^d\int_{\mathcal P}e^{-R_N F}\asymp e^{-R_N f_{\rm opt}}R_N^{d_0}=N^{-f_{\rm opt}/2}(\tfrac12\log N)^{d_0}.$$
  Equating exponents of $N$ and $\log N$ against $Z(N) \asymp N^{-\lambda} (\log N)^{M - 1}$ yields the exact **Tropical / Polytope Identity**:
  $$\lambda(G_{v,e,k}) = \frac{f_{\mathrm{opt}}}{2}, \qquad M(v, T, e, k) = m(G_{v,e,k}) = \dim(\mathcal{F}_{\mathrm{opt}}) + 1.$$
(Equivalently, $\mathcal{F}_{\mathrm{opt}}$ is a compact union of convex faces of a piecewise-linear function on $\mathbb{R}^{d_{\mathrm{var}}}$, so the multiplicity $M$ equals $1$ plus the maximum affine dimension of a face contained in $\mathcal{F}_{\mathrm{opt}}$.)

---

## 4. Universal Anti-Diagonal Duality, Optimal-Face Classification, and Proof of Theorems 2–4

Fix $k \ge 1$, $s \ge 0$, $r \ge 1$, with $n = s + k$ and $p = \min(s, r)$. Define the discrete parabola minimum
$$\mathrm{parabolaMin}(C, t, L) := \begin{cases} C, & t \le 0, \\ C + L(L - t)/2, & t \ge 2L, \\ C - t^2 / 8, & 0 < t < 2L \text{ and } t \text{ even}, \\ C - (t^2 - 1) / 8, & 0 < t < 2L \text{ and } t \text{ odd}, \end{cases}$$
and set the two branch functions
$$f_1 := \mathrm{parabolaMin}\big(r(s+1),\; r + 1 - 2k,\; 2p\big), \qquad f_2 := \mathrm{parabolaMin}\big(rs + n,\; r - 1 - 2k,\; 2p\big), \qquad f_{\mathrm{opt}} := \min(f_1, f_2).$$
Here for $r\le s$ the auxiliary second parabola has minimum at least $f_1$: its value at each index exceeds the first by $n-r+m$. Thus replacing it by $+\infty$ as in Theorem 2 gives the same minimum.

### 4.1. Master Dual Inequality (`F_ge_of_dual`) and Complementary Slackness (`F_ge_of_dual_slack`)

Use $\alpha_{\rm base},\beta_{{\rm base},j}$ for the unmodified determinant branches (distinct from the coordinate with index zero). To prove $F_{k,s,r}(A, B, B_*) \ge f_{\mathrm{opt}}$ universally — and simultaneously extract the **exact linear equations** satisfied by every point $(A, B, B_*) \in \mathcal{F}_{\mathrm{opt}}$ — we construct a family of explicit LP dual certificates $(\alpha_{\rm base}, \alpha_m, \alpha_*, \beta_0, \beta_{j,m}, \beta_{*,j}, \mu_{j,i})$ satisfying:
1. **Non-negativity:** $\alpha_{\rm base}, \alpha_m, \alpha_*, \beta_{{\rm base},j}, \beta_{j,m}, \beta_{*,j}, \mu_{j,i} \ge 0$ (with $\alpha_* = \beta_{*,j} = 0$ if $p = r$).
2. **Convex decomposition of $n D(1)$:** $\alpha_{\rm base} + \sum_{m=0}^{p-1} \alpha_m + \alpha_* = n$.
3. **Convex decomposition of $D(1 - A_j)$ for each $j$:** $\beta_{{\rm base},j} + \sum_{m=0}^{p-1} \beta_{j,m} + \beta_{*,j} = 1$.
4. **Weight caps on $B_m$ and $B_*$:** $\alpha_m + \sum_{j=0}^{p-1} \beta_{j,m} \le 1$ for all $m$, and $\alpha_* + \sum_{j=0}^{p-1} \beta_{*,j} \le r - p$ when $p < r$.
5. **Pairwise hinge cap:** $0 \le \mu_{j,i} \le 1 - \beta_{j,i}$ for all $j, i \in \{0, \dots, p-1\}$.

**Lemma 4.1 (Master Dual Inequality & Complementary Slackness — `F_ge_of_dual` & `F_ge_of_dual_slack`).**
*For any feasible $(A, B, B_*)$ with $A_i \in [0, 1]$ and $B_m, B_* \ge 0$, and any dual certificate satisfying (1)–(5),*
$$F_{k,s,r}(A, B, B_*) \;\ge\; C_{\mathrm{dual}} + \sum_{i=0}^{p-1} \min(0, c_i),$$
*where*
$$C_{\mathrm{dual}} := \sum_{m=0}^{p-1} \alpha_m + \alpha_* + \sum_{i=0}^{p-1} (k + n - \alpha_i) + \sum_{j=0}^{p-1}\!\Big(\sum_{m=0}^{p-1} \beta_{j,m} + \beta_{*,j}\Big) + \sum_{j,i=0}^{p-1} \mu_{j,i},$$
$$c_i := w_i - (k + n - \alpha_i) - \Big(\sum_{m=0}^{p-1} \beta_{i,m} + \beta_{*,i}\Big) - \sum_{j=0}^{p-1} (\mu_{i,j} + \mu_{j,i}).$$
*Moreover, equality holds if and only if all of the following complementary slackness conditions hold simultaneously:*
- **(CS0)** Each branch given positive weight in a determinant maximum attains that maximum.
- **(CS1)** For every $i$: if $c_i > 0$ then $A_i = 0$; if $c_i < 0$ then $A_i = 1$.
- **(CS2)** For every $m$: if $\alpha_m + \sum_j \beta_{j,m} < 1$ then $B_m = 0$.
- **(CS3)** If $p < r$ and $\alpha_* + \sum_j \beta_{*,j} < r - p$, then $B_* = 0$.
- **(CS4)** If $\alpha_{\rm base} > 0$, then $D(1) = \sum_i (1 - A_i)$, hence $B_m \ge A_m$ (so $B_m = A_m$ for minimizers) for all $m$, and $B_* \ge 1$ (so $B_* = 1$ for minimizers) when $p < r$.
- **(CS5)** If $p < r$, $\alpha_* > 0$, and $\alpha_m > 0$, then $B_m = B_* + A_m - 1$.
- **(CS6)** For every $(j, i)$: if $\mu_{j,i} > 0$ then $A_j + A_i \le 1$; if $\mu_{j,i} < 1 - \beta_{j,i}$ then $A_j + A_i \ge 1$. In particular, if $0 < \mu_{j,i} < 1 - \beta_{j,i}$, then $A_j + A_i = 1$.

*Proof.*
Substitute $D(1) \ge \text{convex combination weighted by } (\alpha_{\rm base}, \alpha_m, \alpha_*)$, $D(1 - A_j) \ge \text{convex combination weighted by } (\beta_{{\rm base},j}, \beta_{j,m}, \beta_{*,j})$, and $(1-\beta_{j,i})(1-A_j-A_i)_+\ge\mu_{j,i}(1-A_j-A_i)$ for each term with coefficient $(1 - \beta_{j,i})$. Collecting coefficients of $A_i$, $B_m$, $B_*$ and the constant term gives the exact nonnegative-slack decomposition of $F_{k,s,r}(A, B, B_*) - \big(C_{\mathrm{dual}} + \sum_i \min(0, c_i)\big)$ into seven nonnegative sums; each vanishes iff its corresponding condition (CS0)–(CS6) holds. Both `F_ge_of_dual` and `F_ge_of_dual_slack` are machine-verified in Lean. $\square$

### 4.2. The Canonical Anti-Diagonal Weight Matrix $\mu_{p,t}$ (`master_muWeight_identity`)

Define the $p \times p$ weight matrix $\mu_{p,t}(j, i) \in \{0, \tfrac{1}{2}, 1\}$ for $t \in \mathbb{Z}$ by:
- $\mu_{p,t}(j, i) = 0$ if $t \le 0$; $\mu_{p,t}(j, i) = 1$ if $t \ge 4p$;
- if $0 < t < 4p$ and $t = 2m + 1$ is odd: $\mu_{p,t}(j, i) = \mathbf{1}_{i + j < m}$;
- if $0 < t < 4p$ and $t = 2m$ is even: $\mu_{p,t}(j, i) = 1$ for $i + j < m - 1$, $\tfrac{1}{2}$ for $i + j = m - 1$, and $0$ for $i + j > m - 1$.

**Lemma 4.2 (`master_muWeight_identity`).**
*For every $p \in \mathbb{N}$ and $t \in \mathbb{Z}$,*
$$\sum_{j=0}^{p-1}\sum_{i=0}^{p-1} \mu_{p,t}(j, i) + \sum_{i=0}^{p-1} \min\!\Big(0,\; t - 1 - 2i - 2\sum_{j=0}^{p-1} \mu_{p,t}(i, j)\Big) \;=\; p(t - p) + \mathrm{parabolaMin}(0, t, 2p).$$

*Proof.* Verified algebraically across all four cases ($t \le 0$, $t \ge 4p$, $t = 2m + 1$ odd split at $m \le p$ vs $m > p$, and $t = 2m$ even split at $m \le p$ vs $m > p$) in `MAIS_O67.lean` (`master_muWeight_identity`). $\square$

### 4.3. Exact Lower Bound ($F \ge f_{\mathrm{opt}}$) and Exact Attainment ($F = f_{\mathrm{opt}}$)

The parameter space $(k, s, r)$ splits naturally into three exhaustive regions matching the phase transition $r_* = \max(n, 2s)$:

1. **Case 1 ($r \le n$, i.e. $r \le s + k$):** Here $f_{\mathrm{opt}} = f_1$.
   - *Dual certificate:* $\alpha_{\rm base} = n - r \ge 0$, $\alpha_m = 1$, $\alpha_* = r - p$, $\beta_{{\rm base},j} = 1$, $\beta_{j,m} = \beta_{*,j} = 0$, $\mu = \mu_{p, t_1}$ where $t_1 = r + 1 - 2k$. By Lemma 4.2, $C_{\mathrm{dual}} + \sum_i \min(0, c_i) = f_1$.
   - *Strict Branch-1 Forcing (when $r < n$):* Here $\alpha_{\rm base} = n - r > 0$, so **(CS4)** immediately forces $B_m = A_m$ for all $m$ and $B_* = 1$ (when $p < r$) on the **entire** optimal face $\mathcal{F}_{\mathrm{opt}}$ (verified in Lean as `strict_branch1_forced_case1`).

2. **Case 2 ($n \le r \le 2s$, occurring iff $s \ge k$):** Here $p = s < r$, $q := r - n \in \{0, \dots, s - k\}$, and $f_{\mathrm{opt}} = f_1$ (with equality $f_1 = f_2$ at the phase transition $r = 2s$).
   - *Pure anti-diagonal dual certificate* (used at $r = 2s$ and for $F \ge f_1$): $\alpha_{\rm base} = 0$, $\alpha_m = \mathbf{1}_{m \ge q}$, $\alpha_* = r - s$, $\beta_{j,m} = \mathbf{1}_{j < q \wedge m = q - 1 - j}$, $\beta_{{\rm base},j} = \mathbf{1}_{j \ge q}$, $\beta_{*,j} = 0$, and $\mu_{j,i} = \mu_{s, t_1}(j, i) - \beta_{j,i}$. Since $t_1 = r + 1 - 2k = q + 1 + (s - k) \ge 2q + 1$, every entry with $j + i = q - 1$ has $\mu_{s, t_1}(j, i) = 1$, so $\mu \ge 0$. By Lemma 4.2, this achieves the exact bound $f_1$.
   - *Strict Branch-1 Forcing (when $n \le r < 2s$):* In this strict interior, $q = r - n \le s - k - 1$ and $t_1 = r + 1 - 2k = q + (s - k) + 1 \ge 2q + 2$, so $\mu_{s,t_1}$ is one on the $q-1$ anti-diagonal and at least $1/2$ on the $q$ anti-diagonal. Average the displayed $\alpha_m,\beta$ prescriptions for cutoffs $q,q+1$, retain $\alpha_*=r-s$, and take $\alpha_{\rm base}=1/2$, $\mu=\mu_{s,t_1}-\beta$. This satisfies the hinge cap even when the latter anti-diagonal has weight $1/2$. The row and column sums of $\beta_{j,i}$ are the same indicators (averaged), equal to $1-\alpha_i$. Hence the change of the linear coefficient from removing $\alpha_i$ and adding a row weight is canceled by subtracting the row and column from $\mu$; the constant also stays unchanged. This yields the same bound $f_1$. Hence **(CS4)** again forces $B_m = A_m$ and $B_* = 1$ on the entire optimal face $\mathcal{F}_{\mathrm{opt}}$ for **all** $r < 2s$.

3. **Case 3 ($r > r_* = \max(n, 2s)$):** Here $p = s < r$, $f_{\mathrm{opt}} = f_2$, and $t_2 = r - 1 - 2k$.
   - *Anti-diagonal dual certificate for $f_2$:* For any integer $S \in \{0, \dots, 2s\}$, set $q(S) = \min(s, S)$ and $t_*(S) = \max(0, S - s)$, and define the pure dual $(\alpha^{(S)}, \beta^{(S)})$ by $\alpha_{\rm base} = 0$, $\alpha_m = \mathbf{1}_{m \ge q}$, $\alpha_* = k + q$, $\beta_{j,m} = \mathbf{1}_{t_* \le j < q \wedge m = t_* + q - 1 - j}$, $\beta_{*,j} = \mathbf{1}_{j < t_*}$, $\beta_{{\rm base},j} = \mathbf{1}_{j \ge q}$.
     - If $t_2 \le 0$, use $S = 0$; if $t_2 \ge 4s$, use $S = 2s$.
     - If $0 < t_2 < 4s$ is odd ($t_2 = 2m + 1$), use $S = m + 1$.
     - If $0 < t_2 < 4s$ is even ($t_2 = 2m$), take the $\tfrac{1}{2}$–$\tfrac{1}{2}$ average of $S = m$ and $S = m + 1$.
     In every subcase, $\alpha_* + \sum_j \beta_{*,j} = k + q + t_* = k + S$ (or $k + m + \tfrac{1}{2}$), and one checks directly that
     $$(r - s) - \Big(\alpha_* + \sum_{j=0}^{s-1} \beta_{*,j}\Big) > 0$$
     strictly across **all** $r > \max(n, 2s)$ (for $t_2 \le 0$: $r - s - k = r - n > 0$; for $t_2 \ge 4s$: $r - s - (k + 2s) = r - (3s + k) \ge s + k > 0$; for $0 < t_2 < 4s$: $r - s - k - (t_2 + 1)/2 = (r - 2s)/2 > 0$). Furthermore $\mu := \mu_{s, t_2}$ satisfies $0 \le \mu_{j,i} \le 1 - \beta_{j,i}$ everywhere (since $\beta_{j,i}$ is supported on $i + j = S - 1$, where $\mu_{s, t_2} = 0$ for odd $t_2$ and $\mu_{s, t_2} \le \tfrac{1}{2}$ with $\beta_{j,i} \le \tfrac{1}{2}$ for even $t_2$). By Lemma 4.2, the dual value equals $f_2$ identically!
   - *Strict Branch-2 Forcing (for all $r > r_*$):* Because $(r - s) - (\alpha_* + \sum_j \beta_{*,j}) > 0$ strictly in every subcase of Case 3, **(CS3)** forces $B_* = 0$ on the **entire** optimal face $\mathcal{F}_{\mathrm{opt}}$! By `Bstar_zero_implies_F_splits`, setting $B_* = 0$ forces $D(x) = x + \sum_i (x - A_i)_+$ identically for all $0\le x \le 1$, eliminating $B_m$ from $D$ so that $B_m = 0$ is also forced for every $m$!

**Primal Attainment (`F_attains_f_opt`).**
Minimize $m(m-t)/2$ over $0\le m\le2p$ integral by taking $m=\max(0,\min(2p,\lfloor t/2\rfloor))$. Use `A_witness` with $a=0$: $A^*_i=0$ for $i<\max(m-p,0)$, $A^*_i=1/2$ for $\max(m-p,0)\le i<\min(p,m)$, and $A^*_i=1$ afterwards.
Direct evaluation (verified in `MAIS_O67.lean` as `F_attains_f_opt`) shows that:
- $(A^*(p, t_1), A^*(p, t_1), 1)$ attains $F_{k,s,r} = f_1$ identically;
- when $p < r$, $(A^*(p, t_2), 0, 0)$ attains $F_{k,s,r} = f_2$ identically.

This proves $F_{\mathrm{opt}} = \min(f_1, f_2)$ universally (`F_ge_f_opt` and `F_attains_f_opt`), and `awLambda_eq_f_opt` verifies that $\tfrac{1}{2}(k(2v-1) + f_{\mathrm{opt}})$ equals the explicit 8-regime closed form of **Theorem 2**.

---

### 4.4. Exact Determination of the Optimal-Face Dimension and Multiplicity $M$

By the Tropical Identity of Section 3.4, $M(v, T, e, k) = \dim(\mathcal{F}_{\mathrm{opt}}) + 1$. We now determine $\dim(\mathcal{F}_{\mathrm{opt}})$ in every regime directly from the complementary-slackness equations (CS1)–(CS6).

#### A. Reduced Single-Branch Problem $\mathcal{F}_A(p, t)$

On **Branch 1** ($B_m = A_m$, $B_* = 1$, forced whenever $r < r_*$) and on **Branch 2** ($B_m = 0$, $B_* = 0$, forced whenever $r > r_*$), the variables $B$ and $B_*$ are uniquely determined by $A$, and up to an additive constant the reduced objective on $0 \le A_0 \le \cdots \le A_{p-1} \le 1$ is
$$F_A(A; p, t) := \sum_{i=0}^{p-1} (t - 1 - 2i) A_i + \sum_{i,j=0}^{p-1} (1 - A_i - A_j)_+,$$
with $t = t_1 = r + 1 - 2k$ on Branch 1 and $t = t_2 = r - 1 - 2k$ on Branch 2.

Let $\mathcal{F}_A(p, t) \subseteq [0, 1]^p$ be the optimal face of $F_A(\cdot; p, t)$. Applying (CS1) and (CS6) to $\mu = \mu_{p,t}$ yields an exact, complete description of $\mathcal{F}_A(p, t)$:

1. **$t \le 0$:** For all $i$, $c_i = t - 1 - 2i \le -1 < 0$, so (CS1) forces $A_i = 1$ for all $i$. Hence $\mathcal{F}_A(p, t) = \{(1, \dots, 1)\}$, $\dim = 0$, and $M = 1$.
2. **$t \ge 4p$:** For all $i$, $\mu_{p,t} \equiv 1$ gives $c_i = t - 1 - 2i - 2p \ge 2p - 1 - 2i \ge 1 > 0$, so (CS1) forces $A_i = 0$ for all $i$. Hence $\mathcal{F}_A(p, t) = \{(0, \dots, 0)\}$, $\dim = 0$, and $M = 1$. (In particular, at the saturation boundary $r = 4s + 2k$, equivalently $H = 4n$, one has $t_2 = 4s - 1 = 4p - 1 < 4p$, which falls into the odd-interior case below: $c_{s-1} = 0$ with $A_0 = \cdots = A_{s-2} = 0$ and $A_{s-1} \in [0, \tfrac{1}{2}]$ free, giving $\dim = 1$ and $M = 2$; for $r \ge 4s + 2k + 1$, $t_2 \ge 4s = 4p$, forcing $A = 0$ and $M = 1$.)
3. **Interior Even $t = 2m$ ($1 \le m \le 2p - 1$):**
   Let $L := \max(0, m - p)$ and $R := \min(p - 1, m - 1)$. Then:
   - For $i < L$: $\sum_j \mu(i, j) = p$ and $c_i = 2m - 1 - 2i - 2p > 0$, forcing $A_i = 0$.
   - For $i > R$: $\sum_j \mu(i, j) = 0$ and $c_i = 2m - 1 - 2i < 0$, forcing $A_i = 1$.
   - For $L \le i \le R$: $\sum_j \mu(i, j) = (m - 1 - i) + \tfrac{1}{2}$, so $c_i = 2m - 1 - 2i - 2(m - i - \tfrac{1}{2}) = 0$ identically!
   - The anti-diagonal $i + j = m - 1$ has $\mu(i, j) = \tfrac{1}{2} \in (0, 1)$, so **(CS6)** forces
     $$A_i + A_{m - 1 - i} = 1 \qquad \forall\, L \le i \le R.$$
   - Conversely, for any non-decreasing tuple $(A_L, \dots, A_R) \in [0, 1]^{R - L + 1}$ satisfying $A_i + A_{m-1-i} = 1$, every pair $(i, j)$ with $i + j < m - 1$ automatically has $A_i + A_j \le A_i + A_{m-1-i} = 1$, and every pair with $i + j > m - 1$ has $A_i + A_j \ge 1$.
   - The number of paired indices $\{i, m - 1 - i\}$ in $[L, R]$ is $R - L + 1 = \min(m, 2p - m)$. If this count is odd, the middle index $i = (m - 1)/2$ is fixed at $A_i = \tfrac{1}{2}$; each complementary pair $\{i, m - 1 - i\}$ with $i < m - 1 - i$ contributes **one** independent free parameter $A_i \in [0, \tfrac{1}{2}]$ (ordered as $0 \le A_L \le \cdots \le A_{\lfloor (m-2)/2 \rfloor} \le \tfrac{1}{2}$).
   - Thus the exact affine dimension of $\mathcal{F}_A(p, 2m)$ is
     $$\dim \mathcal{F}_A(p, 2m) = \left\lfloor \frac{\min(m, 2p - m)}{2} \right\rfloor.$$
   - **Check against Theorem 2:**
     - On Branch 1 ($t_1 = r + 1 - 2k = H + 1 - 4k$): $t_1$ is **even** iff $H$ is **odd**! Here $m = (H + 1 - 4k)/2$ and $r < 2s \implies m < p$, so $\min(m, 2p - m) = m$, giving
       $$M = 1 + \left\lfloor \frac{m}{2} \right\rfloor = 1 + \left\lfloor \frac{H + 1 - 4k}{4} \right\rfloor \qquad (\text{Regime 1b, } H \text{ odd}).$$
     - On Branch 2 ($t_2 = r - 1 - 2k = H - 1 - 4k$, $p = s$): $t_2$ is **even** iff $H$ is **odd**! Here $m = (H - 1 - 4k)/2$ and $2p - m = 2s - m = (4v - 3 - H)/2$, giving
       $$M = 1 + \left\lfloor \frac{\min(H - 1 - 4k,\; 4v - 3 - H)}{4} \right\rfloor \qquad (\text{Regime 2b, } H \text{ odd}).$$
4. **Interior Odd $t = 2m + 1$ ($0 \le m \le 2p - 1$):**
   Set $L' := \max(0, m - p)$ and $R' := \min(p - 1, m)$. Here $\mu(i, j) = \mathbf{1}_{i + j < m} \in \{0, 1\}$.
   - For $i < L'$: $\sum_j \mu(i, j) = p$ and $c_i = 2m - 2i - 2p > 0$, forcing $A_i = 0$.
   - For $i > R'$: $\sum_j \mu(i, j) = 0$ and $c_i = 2m - 2i < 0$, forcing $A_i = 1$.
   - For $L' \le i \le R'$: $\sum_j \mu(i, j) = \min(p, m - i) = m - i$ (including the boundary indices $i = m - p$ where $\sum_j \mu = p = m - (m - p)$ and $i = m$ where $\sum_j \mu = 0$), so $c_i = 2m - 2i - 2(m - i) = 0$ identically across all $R' - L' + 1 = \min(m + 1, 2p - m)$ indices.
   - On $[L', R']$, there are no fractional $\mu$-entries forcing linear equalities — only the strict-interior-admitting inequalities $A_i + A_j \le 1$ for $i + j < m$ and $A_i + A_j \ge 1$ for $i + j \ge m$. Indeed, perturbing $A_i = \tfrac{1}{2} - \varepsilon(m - 2i - \tfrac{1}{2})$ for small $\varepsilon > 0$ gives $A_i + A_j = 1 - \varepsilon(2m - 2(i+j) - 1)$, which is strictly $< 1$ iff $i + j < m$ and strictly $> 1$ iff $i + j \ge m$, so a full-dimensional ball in $\mathbb{R}^{R' - L' + 1}$ lies in $\mathcal{F}_A(p, 2m + 1)$.
   - Therefore the exact affine dimension of $\mathcal{F}_A(p, 2m + 1)$ is
     $$\dim \mathcal{F}_A(p, 2m + 1) = \min(m + 1, 2p - m).$$
   - **Check against Theorem 2:**
     - On Branch 1 ($t_1 = H + 1 - 4k$): $t_1$ is **odd** iff $H$ is **even**! Here $m = (H - 4k)/2$ and $r < 2s \implies m + 1 \le 2p - m$, giving
       $$M = 1 + (m + 1) = m + 2 = \frac{H + 4 - 4k}{2} \qquad (\text{Regime 1b, } H \text{ even}).$$
     - On Branch 2 ($t_2 = H - 1 - 4k$, $p = s$): $t_2$ is **odd** iff $H$ is **even**! Here $m = (H - 2 - 4k)/2$, so $m + 1 = (H - 4k)/2$ and $2p - m = 2s - (H - 2 - 4k)/2 = (4v - 2 - H)/2$, giving
       $$M = 1 + \min\!\left(\frac{H - 4k}{2},\; \frac{4v - 2 - H}{2}\right) \qquad (\text{Regime 2b, } H \text{ even}).$$
       In particular, at the saturation boundary $H = 4n = 4v - 4$ ($r = 4s + 2k$), $(4v - 2 - H)/2 = 1$, giving $M = 2$!

#### B. The Phase Transition $r = r_* = \max(n, 2s)$ (Regime T)

At $r = r_*$, the two branches meet ($f_1 = f_2$), and neither $\alpha_{\rm base} > 0$ nor $(r - s) - (\alpha_* + \sum \beta_*) > 0$ holds: $B_*$ can slide continuously between $0$ and $1$!

1. **Subcase $s = 0$ ($k = v - 1$, $r = n$):** Here $p = 0$, the only variable is $B_* \in [0, 1]$, and $F_{n, 0, n}(B_*) = n B_* + n (1 - B_*) = n$ identically on $[0, 1]$. Thus $\dim(\mathcal{F}_{\mathrm{opt}}) = 1$, giving $\Lambda = v(v-1)$ and $M = 2$.
2. **Subcase $1 \le s < k$ ($r_* = n$, $p = s < r$):** Here $t_1 = s + 1 - k \le 0$, so $A_i = 1$ for all $i$, and the dual has $\alpha_{\rm base} = 0$, $\alpha_m = 1$, $\alpha_* = k$, $\beta_{{\rm base},j} = 1$, $\mu = 0$. Checking the objective at $A_i = 1$ gives $F_{k,s,n}(\mathbf{1}, B, B_*) = \sum_m B_m + k B_* + n \max(0, \max_m (1 - B_m), 1 - B_*) + \text{const}$, whose minimum is attained along the **1-dimensional ray** $B_0 = \cdots = B_{s-1} = B_* = t \in [0, 1]$. Thus $\dim(\mathcal{F}_{\mathrm{opt}}) = 1$, giving $\Lambda = \tfrac{1}{2}v(v - 1 + k)$ and $M = 2$.
3. **Subcase $s \ge k \ge 1$ ($r_* = 2s$, $H = 2n$, $p = s < r$, $q = s - k$):**
   Applying the pure anti-diagonal dual certificate from Case 2 (`transition_forced_eqs_s_ge_k` in Lean) with $t_1 = 2s + 1 - 2k = 2q + 1$:
   - For $i > q$ (i.e. $q + 1 \le i < s$): $c_i < 0$ forces $A_i = 1$.
   - For $m \ge q$: $\alpha_* = s > 0$ and $\alpha_m = 1 > 0$ force $B_m = B_* + A_m - 1$ by **(CS5)** (so $B_m = B_*$ for $m > q$, and $B_q = B_* + A_q - 1$).
   - The remaining $2q + 2$ coordinates are $A_0, \dots, A_q$ ($q + 1$ variables), $B_0, \dots, B_{q-1}$ ($q$ variables), and $B_*$ ($1$ variable). To attain that dimension take $A_j=1/2-\varepsilon(q-2j-1/2)$ for $0\le j\le q$ with small $\varepsilon>0$, and $A_j=1$ for $j>q$. The sums $A_i+A_j$ are below $1$ for $i+j<q$ and above $1$ for $i+j\ge q$ by gaps at least $\varepsilon$. Choose
     $$0<d_0<\cdots<d_q<\varepsilon/2,\qquad B_*=1-d_q,\qquad B_i=A_i-d_{\min(i,q)}.$$
     At $x=1$ the gains above the base branch are $d_{\min(i,q)}$ and $d_q$ for the star, as required. At $x=1-A_j$ the star gain is negative; branch $i$ gains $d_{\min(i,q)}-(A_i+A_j-1)_+$. Thus for $j<q$ the winner is $q-1-j$, and for $j\ge q$ it is the base. All hinge signs meet (CS6). The strict inequalities persist on an open set of the $2q+2$ displayed parameters, also for $q=0$. This proves the lower dimension bound.
   - Since $q = s - k = v - 1 - 2k$, we obtain the exact phase-transition multiplicity spike:
     $$\dim(\mathcal{F}_{\mathrm{opt}}) = 2q + 2 = 2v - 4k, \qquad M = \dim(\mathcal{F}_{\mathrm{opt}}) + 1 = 2v - 4k + 1,$$
     together with $\Lambda = \tfrac{3}{4} v(v - 1)$ (`phase_transition_exact`). At the transition $r = 2s$, the coordinates $B_0, \dots, B_{q-1}$ detach simultaneously from both $A_m$ (Branch 1) and $0$ (Branch 2), adding $q$ degrees of freedom on top of the $(q + 1)$ free $A$-coordinates and $B_*$.

---

### 4.5. Proof of Theorems 3 and 4 (Quarter-Integer Classification and Saturation)

- **Quarter-Integer Classification (Theorem 3):** From Theorem 2, $4\Lambda \in \mathbb{Z}$ holds universally (`four_mul_awLambda_int`), and $\Lambda \notin \tfrac{1}{2}\mathbb{Z}$ occurs precisely in the two interior parabolic regimes when the numerator is odd mod $2$, namely:
  - Regime 1b ($2k \le r < 2s$) with $H$ odd and $(H + 1)/2$ odd, i.e., $H \equiv 1 \pmod 4$;
  - Regime 2b ($\max(2k + 2, 2s + 1) \le r \le 4s + 2k$) with $H$ odd and $(4v - 3 - H)/2$ odd, i.e., $H \equiv 3 \pmod 4$.
  This exact iff characterization is formally proved in `MAIS_O67.lean` as `awLambda_not_half_int_iff`. In particular, $\Lambda = \tfrac{31}{4}$ at $(v, e, e_0) = (4, 4, 1)$ ($s = 2, r = 3, H = 5 \equiv 1 \pmod 4$) is the minimal-dimension genuine quarter-integer RLCT for one-head softmax attention.
- **Exact Saturation Threshold (Theorem 4):** From `saturation_exact`, $\Lambda = v(v - 1)$ holds iff $r \ge r_{\mathrm{sat}}$, where $r_{\mathrm{sat}} = v - 1$ for $k = v - 1$ ($s = 0$) and $r_{\mathrm{sat}} = 4s + 2k = 4v - 4 - 2k$ for $1 \le k \le v - 2$ ($s \ge 1$), with $M = 2$ at $r = r_{\mathrm{sat}}$ and $M = 1$ for all $r > r_{\mathrm{sat}}$.

---

## 5. Formal Verification (Lean 4.33.0) and Independent Numerical Checks

### 5.1. Lean 4.33.0 Formalization (`MAIS_O67.lean`)

The coordinate map, integral comparisons and complete face-dimension argument are proved in prose. The following component results are formalized in `MAIS_O67.lean` and checked under `lake env lean --trust=0` with **zero `sorry`**, **zero warnings**, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Pillar | Key Formalized Theorems |
| :--- | :--- |
| KL & Algebraic Reduction | `score_centering_two_sided`, `two_token_separation_bound`, `triangular_absorption_bounds`, `regular_and_total_dimension_count` |
| Conditional-Determinant Reduction | `vandermonde_dyadic_gap`, `rank_one_det_expansion`, `F_truncation_le`, `minimizer_bounds` |
| Universal Duality & Exact Optimum | `F_ge_of_dual`, `F_ge_of_dual_slack`, `master_muWeight_identity`, `F_ge_f_opt`, `F_attains_f_opt` |
| Closed Form & Structural Theorems | `awLambda_eq_f_opt`, `four_mul_awLambda_int`, `awLambda_not_half_int_iff`, `phase_transition_exact`, `saturation_exact` |
| Complementary-Slackness Face Equations | `Bstar_zero_implies_F_splits`, `strict_branch1_forced_case1`, `transition_forced_eqs_s_ge_k` |

### 5.2. Independent Verification Suite (`verify_o67.py`)

Running `python3 verify_o67.py` independently validates four end-to-end layers:
1. **Direct Population Softmax-Attention KL vs Algebraic Discrepancy:** Verified $c_1 K_{\mathrm{alg}}(w) \le K(w) \le c_2 K_{\mathrm{alg}}(w)$ across $v \in \{2, 3, 4\}$, $T \in \{2, 3, 4\}$, narrow and wide teachers ($k = 1, 3$).
2. **Closed-Form $(\Lambda, M)$ vs Numerical LP:** Verified both $\Lambda$ and $M = \dim(\mathcal{F}_{\mathrm{opt}}) + 1$ (estimated via floating-point LP and sampled affine rank) across all **294** tuples with $v \in \{2, \dots, 7\}$, $1 \le k \le v - 1$, and $r$ running past saturation: **0 $\Lambda$ mismatches, 0 $M$ mismatches**.
3. **Quarter-Integer Characterization:** Verified across **3,150** tuples ($v \in \{2, \dots, 15\}$, $1 \le k \le v - 1$, $r$ past saturation): **0 failures** (identifying 476 genuine quarter-integer instances).
4. **Direct Conditional-Determinant Laplace Integral Quadrature:** Importance-sampled the exact conditional-determinant integral $Z(N)$ across $\log_{10} N \in \{500, 1000, 2000, 4000\}$ and extracted $(\hat{\lambda}_G, \hat{M})$ by log-linear regression:
   - Quarter-integer case $(v = 4, k = 1, r = 3)$: predicted $(\lambda_G = 4.25, M = 1)$, measured $(\hat{\lambda}_G = 4.25000, \hat{M} = 1.027)$.
   - Phase-transition spike $(v = 4, k = 1, r = 4)$: predicted $(\lambda_G = 5.50, M = 5)$, measured $(\hat{\lambda}_G = 5.50000, \hat{M} = 4.948)$.

---

## 6. Relation to Prior Work

- **[MAIS-A6] (Problem 5.4 / Conjecture 5.3):** Posed the generic constancy of $(\lambda, m)$ (MAIS-O66) and the evaluation of $(\Lambda, M)$ for one-head softmax attention (MAIS-O67), highlighting $(v, e, e_0) = (2, 2, 1)$ as the starter case and asking whether $\Lambda$ can be a non-half-integer rational. Our Theorems 1–4 resolve both problems completely for all $v \ge 2, T \ge 2, 1 \le e_0 < e$, confirming $(2, 2, 1) \mapsto (\Lambda = 2, M = 2)$ and proving the exact quarter-integer classification.
- **Upstream MAIS Issues #29 and #50:** Issue #29 studied the $(2, 2, 1)$ starter case and observed the reduction to a coupled quadratic/quartic normal form. Issue #50 established the generic polynomial normal form $G_{v,e,k}$ and reduced $\Lambda$ to an LP over singular-value scales, leaving the closed-form solution of the LP, the full multiplicity formula $M(v, T, e, e_0)$, and machine-checked verification open. The present work surpasses both by: (i) proving the exact two-parabola closed-form Aoyagi–Watanabe theorem for **both** $\Lambda$ and $M$ across all eight regimes (including the $M = 2v - 4k + 1$ phase-transition spike and exact saturation multiplicity $M = 2$ at $r = r_{\mathrm{sat}}$), (ii) proving the universal quarter-integer iff theorem, and (iii) providing a zero-`sorry`, zero-warning Lean 4.33.0 formalization (`--trust=0`) of the components listed in §5.1.
- **[W09] S. Watanabe**, *Algebraic Geometry and Statistical Learning Theory*, Cambridge University Press (2009); **[A09] M. Aoyagi**, *Learning coefficient of reduced-rank regression and three-layer neural networks* (inspiration for the piecewise-parabolic phase structure).

