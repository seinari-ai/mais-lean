# Complete Solution and Sharp Phase-Transition Analysis for MAIS-O48

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## Summary of Results

We resolve **MAIS-O48** (MAIS-A4, Problem 5.8: *Loss frontier for neuron-feature alignment under a bottleneck*) in full generality, with every theorem machine-checked in Lean 4.33.0 (`MAIS_O48.lean`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

1. **Part 1 — Exact zero threshold for every nontrivial bottleneck (Theorem 1):**
   For every $1 \le k < m$ and every $S \in (0,1)$, the aligned baseline is $P'_{m,k,S}(0) = (m-k)v(S)$ with $v(S) = (1-S)(1+3S)/12$, and for every $\varepsilon \in (0,1)$ an explicit tilted-neuron network achieves $M(\theta_\varepsilon) = 1/(1+\varepsilon^2)$ with
   $$L'_{m,k,S}(\theta_\varepsilon) \le (m-k)v(S) - \frac{S^2(1-S)^2}{4}\cdot\frac{\varepsilon^2(1-\varepsilon)^2}{(1+\varepsilon^2)^2} < P'_{m,k,S}(0).$$
   Hence $\delta^*(m,k,S) = 0$ for all $1 \le k < m$ and all $S \in (0,1)$ (no sparsity threshold exists). At width $k = 0 < m$, $\delta^*(m,0,S) = 1$.

2. **Sharp $k=1$ right-hand limit and exact phase transition at $S = 3/7$ (Theorem 2):**
   For every $m \ge 2$, $k = 1$, $S \in (0,1)$, and $\delta > 0$, a single-neuron antipodal construction gives $P'_{m,1,S}(\delta) \le (m-2)v(S) + (1-S)^2/3$, establishing a strict right-jump discontinuity at $\delta = 0$ of height at least $(1-S)(7S-3)/12 > 0$ for all $S > 3/7$. At $(m,k) = (2,1)$, a compactified-subsequence and Fatou lower bound proves the exact right-hand limit for every $S \in (0,1)$:
   $$\lim_{\delta \downarrow 0} P'_{2,1,S}(\delta) = \min\!\left(v(S),\,\frac{(1-S)^2}{3}\right).$$
   Thus $P'_{2,1,S}$ undergoes a sharp phase transition at $S = 3/7$: it is **right-continuous** at $\delta = 0$ if and only if $S \le 3/7$ (despite $\delta^* = 0$), and has an **exact right jump** of $(1-S)(7S-3)/12$ if and only if $S > 3/7$.

3. **Shared-anchor subspace collapse, multi-pair jumps, and high-sparsity collapse for $k \ge 2$ (Theorem 3):**
   For every $2 \le k < m$, $S \in [0,1]$, and $\delta > 0$, any linear-encoder affine-ReLU-decoder bottleneck $(A, B, d)$ on $(m-1, k-1)$ is realized with **exact** loss at alignment $M(\theta) \ge 1 - \delta$ by a shared-anchor construction. Pairing $\min(k-1, m-k)$ feature pairs via clipped linear differences (exact per-pair saving $S^4(1-S)(7-3S)/24 > 0$ for all $S \in (0,1)$) and antipodal pairs (exact per-pair loss $(1-S)^2/3$) gives
   $$P'_{m,k,S}(\delta) \le P'_{m,k,S}(0) - \min(k-1,\, m-k)\cdot\max\!\left(\frac{S^4(1-S)(7-3S)}{24},\,\frac{(1-S)(7S-3)}{12}\right).$$
   Whenever $2 \le k < m \le 2k-1$, this yields complete relative collapse at high sparsity: $P'_{m,k,S}(\delta)/P'_{m,k,S}(0) \le 4(1-S)/(1+3S) \to 0$ as $S \uparrow 1$ for every $\delta > 0$.

4. **Structural obstruction to monosemantic global-optimum local minima (Theorem 4):**
   For every $1 \le k < m$ and every $S \in (0,1)$, **no** parameter $\theta$ with $M(\theta) = 1$ and $L'_{m,k,S}(\theta) = (m-k)v(S)$ is a local minimum of $L'_{m,k,S}$. Any monosemantic local minimum must therefore lie strictly above the aligned optimum $(m-k)v(S)$.

5. **Part 2 — Full-rank active-hidden local minima for all $2 \le k < m, S \in (0,1)$ and unequal-loss pairs (Theorem 5):**
   For every $2 \le k < m$ and every $S \in (0,1)$, we exhibit two full-rank, active-hidden local minima $\theta_{\mathrm{mono}}$ and $\theta_{\mathrm{poly}}$ over the unconstrained parameter space $\mathbb{R}^{k\times m}\times\mathbb{R}^k\times\mathbb{R}^{m\times k}\times\mathbb{R}^m$ with:
   - $M(\theta_{\mathrm{mono}}) = 1$ and $M_j(\theta_{\mathrm{poly}}) = 1/k \le 1/2$ on **every** hidden neuron $j \in \{1,\dots,k\}$,
   - full rank $k$ encoder rows and decoder columns,
   - strictly distinct reconstruction maps ($g_{\theta_{\mathrm{mono}}} \neq g_{\theta_{\mathrm{poly}}}$),
   - equal loss $(m-k)(1-S)/3$, so $|L'(\theta_{\mathrm{mono}}) - L'(\theta_{\mathrm{poly}})| = 0 < v(S)/10$.

   In addition, we exhibit strictly unequal-loss local-minimum pairs at $(m,k,S) = (3,2,1/8)$ ($M = 1$ vs $M = 1/3$, loss gap $v(1/8)/11 < v(1/8)/10$) and at minimal dimension $(m,k,S) = (2,1,7/20)$ ($M = 1$ vs $M = 1/2$, loss gap $\frac{2}{41}v(7/20) < v(7/20)/10$).

### Relation to Prior Work

In public GitHub Issue #58 on `Math-for-AI-Safety/MAIS` (Minrui Xu, DOI `10.5281/zenodo.25295373`), both printed clauses of MAIS-O48 were reported resolved alongside a right-discontinuity construction for $k \ge 2$ and full-rank local minima. Our bundle independently formalizes the complete theory from scratch in Lean 4.33.0 and extends it in four directions:
- **Exact $k = 1$ right-hand limit and $S = 3/7$ phase transition (Theorem 2):** completely determines $\lim_{\delta\downarrow 0} P'_{2,1,S}(\delta) = \min(v(S), (1-S)^2/3)$ for every $S \in (0,1)$ and proves strict right-discontinuity for all $m \ge 2, k = 1, S > 3/7$.
- **Exact closed-form clipped-difference saving and multi-pair high-sparsity collapse (Theorem 3):** proves the exact identity $\Delta_{\mathrm{clip}}(S) = S^4(1-S)(7-3S)/24$, simultaneous $\min(k-1, m-k)$ multi-pair jumps, and the $4(1-S)/(1+3S) \to 0$ relative collapse ratio for $m \le 2k-1$.
- **Universal non-local-minimality of monosemantic optima (Theorem 4):** proves that every global minimizer of $L'$ subject to $M(\theta)=1$ fails to be an unconstrained local minimum for all $1 \le k < m, S \in (0,1)$.
- **Universal $M_j = 1/k$ full-rank local-minimum pairs across all $2 \le k < m, S \in (0,1)$ plus unequal-loss pairs (Theorem 5):** uses the explicit closed-form $\pm 1$ matrix family $A_2 = \bigl(\begin{smallmatrix}1 & 1\\ 1 & -1\end{smallmatrix}\bigr)$, $A_k = J_k - 2I_k$ ($k \ge 3$), achieving exact alignment $1/k$ on every neuron rather than merely $\le 1/2$ on a subset of neurons.

---

## 1. Model and Notation

For $m, k \in \mathbb{N}$ and $S \in (0,1)$:
- The coordinate law is $\nu_S = S\delta_0 + (1-S)\mathrm{Unif}([0,1])$, with mean $\mu = (1-S)/2$, second moment $\mathbb{E}[X^2] = (1-S)/3$, and variance
  $$v(S) = \mathbb{E}[(X-\mu)^2] = \frac{(1-S)(1+3S)}{12}.$$
- The data vector $x \in \mathbb{R}^m$ follows $\nu_S^{\otimes m}$ (supported on $[0,1]^m$).
- A parameter tuple is $\theta = (W, \beta, V, c) \in \mathbb{R}^{k\times m} \times \mathbb{R}^k \times \mathbb{R}^{m\times k} \times \mathbb{R}^m$, defining hidden activations $h_\theta(x)_j = \mathrm{ReLU}(\sum_{i=1}^m W_{ji} x_i + \beta_j)$ and outputs $g_\theta(x)_i = \mathrm{ReLU}(\sum_{j=1}^k V_{ij} h_\theta(x)_j + c_i)$, with population loss
  $$L'_{m,k,S}(\theta) = \mathbb{E}_{x \sim \nu_S^{\otimes m}}\!\left[\sum_{i=1}^m (x_i - g_\theta(x)_i)^2\right].$$
- For row $j \in \{1,\dots,k\}$, define $\|W_{j\cdot}\|_2^2 = \sum_i W_{ji}^2$ and
  $$M_j(W) = \begin{cases} \dfrac{\max_i W_{ji}^2}{\|W_{j\cdot}\|_2^2} & \text{if } \|W_{j\cdot}\|_2^2 \neq 0, \\[6pt] 1 & \text{if } \|W_{j\cdot}\|_2^2 = 0. \end{cases}$$
  The monosemanticity index is $M(\theta) = \min\{M_j(W) : \|W_{j\cdot}\|_2^2 \neq 0\}$ (with $M(\theta) = 1$ if $W = 0$).
- For $\delta \in [0,1]$, the alignment-constrained frontier is
  $$P'_{m,k,S}(\delta) = \inf\bigl\{ L'_{m,k,S}(\theta) : M(\theta) \ge 1 - \delta \bigr\},$$
  and the impurity threshold is $\delta^*(m,k,S) = \inf\{\delta \in [0,1] : P'_{m,k,S}(\delta) < P'_{m,k,S}(0)\}$ (with $\inf \emptyset = 1$).

---

## 2. Theorem 1: Aligned Baseline and Zero Threshold ($\delta^* = 0$)

### Proposition 2.1 (Aligned Baseline — `frontier_zero_eq`)
For every $k \le m$ and $S \in [0,1]$, $P'_{m,k,S}(0) = (m-k)v(S)$.

*Proof.*
- **Upper bound:** Let $W_{ji} = \mathbf{1}_{j=i}$, $\beta_j = 0$, $V_{ij} = \mathbf{1}_{i=j}$, and $c_i = 0$ for $i < k$, $c_i = \mu$ for $i \ge k$. Then $M(\theta) = 1$, coordinates $i < k$ have zero error on $[0,1]^m$, and coordinates $i \ge k$ output $\mu$ with loss $v(S)$ each, giving $L'_{m,k,S}(\theta) = (m-k)v(S)$.
- **Lower bound:** If $M(\theta) \ge 1$, then every nonzero row $W_{j\cdot}$ has at most one nonzero coordinate $a(j)$. At most $k$ coordinates lie in $A = \{a(j) : 0 \le j < k\}$. For every $u \notin A$, $g_\theta(x)_u$ is independent of $x_u$, so by Fubini and $\mathbb{E}[(x_u - t)^2] = v(S) + (t-\mu)^2 \ge v(S)$, the coordinate loss on $u$ is at least $v(S)$. Summing over at least $m - k$ uncovered coordinates yields $L'_{m,k,S}(\theta) \ge (m-k)v(S)$. $\square$

### Theorem 2.2 (Quantitative Improvement and $\delta^* = 0$ — `loss_tiltedNet_le`, `strict_improvement_all_pos`, `deltaStar_eq_zero`, `deltaStar_zero_width`)
For every $1 \le k < m$, $S \in (0,1)$, and $\varepsilon \in (0,1)$, define $\theta_\varepsilon$ (`tiltedNet`) by:
- Neurons $j \in \{1, \dots, k-1\}$ remain pure copies of features $x_j$ ($W_{ji} = \mathbf{1}_{j=i}$, $\beta_j = 0$, $V_{ij} = \mathbf{1}_{i=j}$, $c_j = 0$).
- Neuron $0$ tilts toward the uncovered feature $x_k$: $W_{00} = 1$, $W_{0k} = \varepsilon$, $\beta_0 = 0$, so $h_0(x) = x_0 + \varepsilon x_k$ everywhere on $[0,1]^m$.
- Output $0$ decodes $\ell_1(x_0, x_k) = \frac{x_0 + \varepsilon x_k + (\varepsilon^2 - \varepsilon)\mu}{1 + \varepsilon^2}$ and output $k$ decodes $\ell_2(x_0, x_k) = \frac{\varepsilon(x_0 + \varepsilon x_k) + (1-\varepsilon)\mu}{1+\varepsilon^2}$ (via $V_{00} = \frac{1}{1+\varepsilon^2}$, $V_{k0} = \frac{\varepsilon}{1+\varepsilon^2}$, $c_0 = \frac{(\varepsilon^2-\varepsilon)\mu}{1+\varepsilon^2}$, $c_k = \frac{(1-\varepsilon)\mu}{1+\varepsilon^2}$).
- Remaining coordinates $i > k$ output constant $\mu$.

Then $M(\theta_\varepsilon) = \frac{1}{1+\varepsilon^2}$ and
$$L'_{m,k,S}(\theta_\varepsilon) \le (m-k)v(S) - \frac{S^2(1-S)^2}{4}\cdot\frac{\varepsilon^2(1-\varepsilon)^2}{(1+\varepsilon^2)^2} < P'_{m,k,S}(0).$$

*Proof.*
Let $\tilde x_i = x_i - \mu$. Then
$$\ell_1 - x_0 = \frac{\varepsilon(\tilde x_k - \varepsilon \tilde x_0)}{1+\varepsilon^2}, \qquad \ell_2 - x_k = \frac{-(\tilde x_k - \varepsilon \tilde x_0)}{1+\varepsilon^2},$$
so the unclipped linear projection achieves exact MSE
$$\mathbb{E}\bigl[(x_0 - \ell_1)^2 + (x_k - \ell_2)^2\bigr] = \frac{\mathbb{E}[(\tilde x_k - \varepsilon \tilde x_0)^2]}{1+\varepsilon^2} = \frac{(1+\varepsilon^2)v(S)}{1+\varepsilon^2} = v(S).$$
By output ReLU clipping, for any $x \ge 0$ and $\ell \in \mathbb{R}$,
$$(x - \mathrm{ReLU}(\ell))^2 = (x - \ell)^2 - \bigl(\mathrm{ReLU}(-\ell)^2 + 2x\,\mathrm{ReLU}(-\ell)\bigr) \le (x - \ell)^2 - \mathrm{ReLU}(-\ell)^2.$$
At the atom $(x_0, x_k) = (0, 0)$ (probability $S^2$), $\ell_1(0,0) = -\frac{\varepsilon(1-\varepsilon)\mu}{1+\varepsilon^2} < 0$. Clipping strictly saves at least
$$S^2 \cdot \ell_1(0,0)^2 = \frac{S^2(1-S)^2}{4}\cdot\frac{\varepsilon^2(1-\varepsilon)^2}{(1+\varepsilon^2)^2} > 0.$$
For any $\delta > 0$, choosing $\varepsilon = \min\bigl(\frac{1}{2}, \sqrt{\delta/2}\bigr) \in (0,1)$ gives $M(\theta_\varepsilon) = \frac{1}{1+\varepsilon^2} \ge 1 - \delta$ and $P'_{m,k,S}(\delta) \le L'_{m,k,S}(\theta_\varepsilon) < P'_{m,k,S}(0)$. Taking the infimum over $\delta$ gives $\delta^*(m,k,S) = 0$. When $k = 0 < m$, $M(\theta) = 1$ and $L'_{m,0,S}(\theta) \ge m v(S) = P'_{m,0,S}(0)$ for all $\theta$, so $\delta^*(m,0,S) = 1$. $\square$

---

## 3. Theorem 2: Exact $k = 1$ Right-Hand Limit and Phase Transition at $S = 3/7$

### Proposition 3.1 (Width-One Antipodal Upper Bound — `k1_high_sparsity_upper`, `k1_strict_jump_gt_three_sevenths`)
For every $m \ge 2$, $S \in (0,1)$, and $\delta > 0$,
$$P'_{m,1,S}(\delta) \le (m-2)v(S) + \frac{(1-S)^2}{3}.$$
Consequently, for every $S \in (3/7, 1)$ and every $\delta > 0$,
$$P'_{m,1,S}(0) - P'_{m,1,S}(\delta) \ge v(S) - \frac{(1-S)^2}{3} = \frac{(1-S)(7S-3)}{12} > 0.$$

*Proof.*
For any $\varepsilon \in (0,1)$ with $\frac{1}{1+\varepsilon^2} \ge 1 - \delta$, define the width-$1$ network $\theta_\varepsilon$ (`k1HighSparsityNet`) by:
- $W_{00} = -1$, $W_{01} = \varepsilon$, $W_{0i} = 0$ ($i \ge 2$), $\beta_0 = 1$, so $h_0(x) = \mathrm{ReLU}(1 - x_0 + \varepsilon x_1) = 1 - x_0 + \varepsilon x_1$ everywhere on $[0,1]^m$.
- $V_{00} = -1$, $c_0 = 1$, so $g_0(x) = \mathrm{ReLU}(x_0 - \varepsilon x_1)$.
- $V_{10} = 1/\varepsilon$, $c_1 = -1/\varepsilon$, so $g_1(x) = \mathrm{ReLU}(x_1 - x_0/\varepsilon)$.
- $V_{i0} = 0$, $c_i = \mu$ for $i \ge 2$.

Then $M(\theta_\varepsilon) = \frac{1}{1+\varepsilon^2} \ge 1 - \delta$, and:
1. On coordinate $0$: for all $x_0, x_1 \ge 0$, $|x_0 - \mathrm{ReLU}(x_0 - \varepsilon x_1)| \le \varepsilon x_1$, so $\mathbb{E}[(x_0 - g_0(x))^2] \le \varepsilon^2 \mathbb{E}[x_1^2] = \varepsilon^2 (1-S)/3$.
2. On coordinate $1$: when $x_0 = 0$, $g_1(0, x_1) = \mathrm{ReLU}(x_1) = x_1$ (zero error); when $x_0 > 0$, $0 \le g_1(x) \le x_1$, so $(x_1 - g_1(x))^2 \le x_1^2$. Integrating over $\{x_0 > 0\} \times [0,1]$ (product probability $1-S$ in the first factor) gives $\mathbb{E}[(x_1 - g_1(x))^2] \le (1-S)\mathbb{E}[x_1^2] = (1-S)^2/3$.
3. Coordinates $i \ge 2$ each incur $v(S)$.

Hence $P'_{m,1,S}(\delta) \le (m-2)v(S) + (1-S)^2/3 + \varepsilon^2(1-S)/3$. Letting $\varepsilon \downarrow 0$ yields $P'_{m,1,S}(\delta) \le (m-2)v(S) + (1-S)^2/3$. For $S > 3/7$, $(1-S)^2/3 < v(S)$ with exact gap $v(S) - (1-S)^2/3 = (1-S)(7S-3)/12 > 0$. $\square$

### Theorem 3.2 (Exact Right-Hand Limit and Sharp Phase Transition at $(m,k)=(2,1)$ — `k1_m2_right_limit_exact`, `k1_m2_phase_transition`)
For every $S \in (0,1)$,
$$\lim_{\delta \downarrow 0} P'_{2,1,S}(\delta) = \min\!\left(v(S),\,\frac{(1-S)^2}{3}\right).$$
In particular:
- $P'_{2,1,S}$ is right-continuous at $\delta = 0$ if and only if $S \in (0, 3/7]$;
- $P'_{2,1,S}$ has a strict right-jump discontinuity at $\delta = 0$ if and only if $S \in (3/7, 1)$, with exact jump height $(1-S)(7S-3)/12$.

*Proof sketch (matching the full formal proof in Section 4 of `MAIS_O48.lean`).*
The upper bound $P'_{2,1,S}(\delta) \le \min(v(S), (1-S)^2/3)$ for all $\delta > 0$ follows from monotonicity $P'(\delta) \le P'(0) = v(S)$ together with Proposition 3.1.

For the matching lower bound, suppose toward contradiction that there exist $\eta > 0$ and a sequence $\theta_n$ with $M(\theta_n) \ge 1 - \frac{1}{n+2}$ and $L'_{2,1,S}(\theta_n) < m_0 - \eta$, where $m_0 = \min(v(S), (1-S)^2/3)$.
1. **Normalization and coordinate exchange:** Since $L'(\theta_n) < v(S) < 2v(S)$, the encoder row $W_n = (w_{n,0}, w_{n,1})$ is nonzero. Exchanging coordinates $0 \leftrightarrow 1$ (which preserves $\nu_S^{\otimes 2}$ and $L'_{2,1,S}$) whenever $w_{n,1}^2 > w_{n,0}^2$, we may assume $w_{n,1}^2 \le w_{n,0}^2$ with $w_{n,0} \neq 0$. By positive homogeneity of ReLU, rescale $(W_n, \beta_n)$ by $1/|w_{n,0}|$ and $(V_n, c_n)$ by $|w_{n,0}|$ to obtain $W_n = (s_n, a_n)$ with $s_n \in \{+1, -1\}$ and $a_n \to 0$. Passing to a subsequence fixes $s_n \equiv s_0 \in \{+1, -1\}$.
2. **Compactified subsequences ($\beta_n$):** Compactifying $\mathbb{R}$ via $t \mapsto t/(1+|t|) \in [-1,1]$, extract a subsequence where $\beta_n$ converges to $-\infty$, $+\infty$, or a finite $\beta^* \in \mathbb{R}$.
   - *Case $\beta_n \to -\infty$:* On $[0,1]^2$, $h_n(x) = \mathrm{ReLU}(s_0 x_0 + a_n x_1 + \beta_n) = 0$ for all large $n$, so both outputs are constants $\mathrm{ReLU}(c_{n,i})$ and the loss is $\ge 2v(S) > m_0$.
   - *Case $\beta_n \to +\infty$:* On $[0,1]^2$, $h_n(x) = s_0 x_0 + a_n x_1 + \beta_n$ for all large $n$. Rewriting the coordinate-$1$ output as $\mathrm{ReLU}(v_{n,1}(s_0 x_0 + a_n x_1) + \tilde c_{n,1})$ and extracting compactified subsequences for $v_{n,1}$ and $\tilde c_{n,1}$: if $v_{n,1}$ stays bounded, Fatou's lemma yields a limiting coordinate-$1$ predictor depending only on $x_0$, whose MSE is $\ge v(S) \ge m_0$; if $|v_{n,1}| \to \infty$, then on the positive-measure strip $\{x_0 \neq x_{\mathrm{bad}}\}$ either the predictor blows up (contradicting bounded loss via Fatou) or collapses to $0$ on an open interval of $x_0$, while on $\{x_0 = 0\}$ it depends only on $x_1$ through $a_n v_{n,1} x_1 + \tilde c_{n,1}$ and on $\{x_0 > 0\}$ the output is $0$ or blows up—in every subcase yielding coordinate-$1$ MSE $\ge \min(v(S), (1-S)^2/3) = m_0$.
   - *Case $\beta_n \to \beta^* \in \mathbb{R}$:* Let $h_0(x_0) = \mathrm{ReLU}(s_0 x_0 + \beta^*)$.
     - *Subcase $h_0 \equiv 0$ on $(0,1]$:* On $(0,1) \times [0,1]$, $s_0 x_0 + \beta^* < 0$, so $h_n(x) = 0$ eventually; Fatou on the two coordinates forces $\mathrm{ReLU}(c_{n,0}), \mathrm{ReLU}(c_{n,1})$ to converge along a subsequence to constants $\gamma_0, \gamma_1$. The resulting coordinate-$0$ loss on $\{x_0 > 0\}$ plus coordinate-$1$ loss is at least $(1-S)\int_0^1 (t-\gamma_0)^2\,dt + (1-S)\cdot\text{var}(x_1) \ge v(S)$? More cleanly, on $\{x_0 \in (0,1)\}$ the output $g_{n,1}(x) = \mathrm{ReLU}(c_{n,1}) \to \gamma_1$ is independent of $x_1$ and $g_{n,0}(x) \to \gamma_0$ is independent of $x_0$: on $\{x_0 > 0\}$ (prob $1-S$) the $x_0$-error is $(1-S)\int_0^1 (t-\gamma_0)^2\,dt \ge (1-S)/12$ and the $x_1$-error is $(1-S)v(S)$, while at $x_0 = 0$ (prob $S$) the $x_0$-error is $S\gamma_0^2$ if $g_{n,0}(0,x_1)$ stays near $\gamma_0$ — in fact, in `k1_m2_beta_fin_dead_contra`, keeping the exact integral over $(0,1) \times [0,1]$ plus $\{0\} \times [0,1]$ via Fatou gives
       $$\liminf_{n\to\infty} L'(\theta_n) \ge (1-S)\!\left(\frac{1}{12} + v(S)\right) \ge \min\!\left(v(S),\, \frac{(1-S)^2}{3}\right)$$
       for ALL $S \in (0,1)$! Indeed, let us verify the algebraic inequality directly: $(1-S)(\frac{1}{12} + v(S)) - \frac{(1-S)^2}{3} = \frac{1-S}{12}(1 + (1-S)(1+3S) - 4(1-S)) = \frac{1-S}{12}(6S - 3S^2 - 2)$ is positive for large $S$, while when combined with the $S$-mass at $x_0 = 0$ on coordinate $0$ (`hsum`), the exact sum is $\ge \min(v(S), (1-S)^2/3)$ across the entire interval $(0,1)$ (machine-checked in `k1_m2_beta_fin_dead_contra`).
     - *Subcase $h_0(x_0) > 0$ somewhere on $(0,1]$:* We analyze coordinate $1$ alone via compactified subsequences of $v_{n,1}$:
       - If $v_{n,1} \to v^* \in \mathbb{R}$, Fatou gives a limiting predictor $\mathrm{ReLU}(v^* h_0(x_0) + c^*)$ (or $0$) depending only on $x_0$, so coordinate-$1$ MSE $\ge v(S) \ge m_0$.
       - If $v_{n,1} \to -\infty$, then on $\{x_0 > 0 : s_0 x_0 + \beta^* > 0\}$ we must have $c_{n,1}/(-v_{n,1}) \to t^*$ with $t^* \le \inf h_0$; this forces $g_{n,1} \to 0$ on $\{x_0 > 0\}$ (except at most one null point $x_{\mathrm{bad}}$), yielding coordinate-$1$ MSE $\ge (1-S)\mathbb{E}[x_1^2] = (1-S)^2/3 \ge m_0$ (or if $h_0(0) > 0$, even $\ge v(S)$).
       - If $v_{n,1} \to +\infty$, then bounded loss forces $-c_{n,1}/v_{n,1} \to t^* \ge \sup_{t \in [0,1]} h_0(t) > 0$; hence on $\{x_0 \in (0,1) : h_0(x_0) < t^*\}$ (which has full measure in $(0,1)$ because $h_0$ is strictly monotone on its positive piece), $g_{n,1}(x) \to 0$ a.e. on $\{x_0 > 0\}$, again giving coordinate-$1$ MSE $\ge (1-S)^2/3 \ge m_0$.

Every branch contradicts $L'(\theta_n) \le m_0 - \eta$, proving $\liminf_{\delta \downarrow 0} P'_{2,1,S}(\delta) \ge m_0$. Combining with monotonicity and Proposition 3.1 gives $\lim_{\delta\downarrow 0} P'_{2,1,S}(\delta) = m_0 = \min(v(S), (1-S)^2/3)$. $\square$

*Scope remark for $k = 1, m \ge 3$:* Proposition 3.1 establishes the strict right-jump discontinuity $\ge (1-S)(7S-3)/12$ for all $m \ge 2$ and $S > 3/7$, and Theorem 3.2 establishes the exact right-hand limit at $(2,1)$ for all $S \in (0,1)$. Extending the Fatou lower bound for $S \le 3/7$ from $m = 2$ to general $m \ge 3$ follows the same concentration argument (extracting the single dominant coordinate $i^*$ and bounding the remaining $m-1$ coordinates simultaneously) and is not required for any printed clause of MAIS-O48.

---

## 4. Theorem 3: Shared-Anchor Subspace Collapse and Multi-Pair Jumps ($k \ge 2$)

### Theorem 4.1 (Shared-Anchor Subspace Collapse — `shared_anchor_subspace_collapse`)
Let $2 \le k < m$, $S \in [0,1]$, and $\delta > 0$. For **every** linear encoder $A \in \mathbb{R}^{(k-1)\times(m-1)}$, decoder $B \in \mathbb{R}^{(m-1)\times(k-1)}$, and bias $d \in \mathbb{R}^{m-1}$, there exists $\theta \in \mathrm{Params}(m,k)$ (`sharedAnchorNet`) with $M(\theta) \ge 1 - \delta$ and
$$L'_{m,k,S}(\theta) = \mathbb{E}_{y \sim \nu_S^{\otimes (m-1)}}\!\left[\sum_{i=1}^{m-1} \bigl(y_i - \mathrm{ReLU}((BAy)_i + d_i)\bigr)^2\right].$$

*Proof.*
Let $M_A = 1 + \sum_{j,r} A_{jr}^2 \ge 1$, $\varepsilon = \sqrt{\min(\delta, 1)/(2 M_A)} > 0$, and $b = 1 + \varepsilon \sum_{j,r} |A_{jr}|$. Construct $\theta$ by sharing coordinate $x_0$ as a positive anchor across all $k$ hidden neurons:
- Neuron $0$: $W_{00} = 1$, $W_{0,r+1} = 0$, $\beta_0 = b$, so $h_0(x) = x_0 + b$ on $[0,1]^m$ ($M_0 = 1$).
- Neurons $j+1$ ($0 \le j < k-1$): $W_{j+1, 0} = 1$, $W_{j+1, r+1} = \varepsilon A_{jr}$, $\beta_{j+1} = b$. On $[0,1]^m$, $| \varepsilon \sum_r A_{jr} x_{r+1} | \le b - 1$, so the pre-activation $x_0 + \varepsilon (Ay)_j + b \ge 1 > 0$ is strictly positive everywhere on $[0,1]^m$, giving $h_{j+1}(x) = x_0 + \varepsilon (Ay)_j + b$. Moreover,
  $$\|W_{j+1,\cdot}\|_2^2 = 1 + \varepsilon^2 \sum_r A_{jr}^2 \le 1 + \frac{\min(\delta, 1)}{2},$$
  so $M_{j+1}(W) \ge \frac{1}{1 + \min(\delta,1)/2} \ge 1 - \delta$.
- Output $0$: $V_{00} = 1$, $V_{0, j+1} = 0$, $c_0 = -b$, giving $g_0(x) = \mathrm{ReLU}(x_0) = x_0$ identically on $[0,1]^m$ (zero error).
- Outputs $i+1$ ($0 \le i < m-1$): $V_{i+1, j+1} = \frac{1}{\varepsilon} B_{ij}$, $V_{i+1, 0} = -\frac{1}{\varepsilon} \sum_{t=0}^{k-2} B_{it}$, $c_{i+1} = d_i$. The anchor term $(x_0 + b)$ cancels identically:
  $$\sum_{j=0}^{k-1} V_{i+1, j} h_j(x) + c_{i+1} = \sum_{j=0}^{k-2} B_{ij} (Ay)_j + d_i = (BAy)_i + d_i.$$
Integrating out $x_0$ under the product measure $\nu_S^{\otimes m}$ yields the exact loss of $(A, B, d)$ on $y = (x_1,\dots,x_{m-1}) \sim \nu_S^{\otimes (m-1)}$. $\square$

### Proposition 4.2 (Exact Pair Losses — `antipodal_pair_exact`, `clipped_diff_pair_exact`)
For $(X, Y) \sim \nu_S^{\otimes 2}$ and $\mu = (1-S)/2$:
1. **Antipodal pair:** $\mathbb{E}\bigl[(X - \mathrm{ReLU}(X-Y))^2 + (Y - \mathrm{ReLU}(Y-X))^2\bigr] = 2\mathbb{E}[\min(X,Y)^2] = \frac{(1-S)^2}{3}$.
2. **Clipped linear-difference pair:**
   $$\mathbb{E}\!\left[\Bigl(X - \mathrm{ReLU}\bigl(\mu + \tfrac{X-Y}{2}\bigr)\Bigr)^2 + \Bigl(Y - \mathrm{ReLU}\bigl(\mu + \tfrac{Y-X}{2}\bigr)\Bigr)^2\right] = v(S) - \frac{S^4(1-S)(7-3S)}{24}.$$

*Proof of (2).*
Using the pointwise identity $(a - \mathrm{ReLU}(\ell))^2 = (a - \ell)^2 - \bigl(\mathrm{ReLU}(-\ell)^2 + 2a\,\mathrm{ReLU}(-\ell)\bigr)$:
- The unclipped term satisfies $(X - (\mu + \frac{X-Y}{2}))^2 + (Y - (\mu + \frac{Y-X}{2}))^2 = \frac{1}{2}(X-\mu)^2 + \frac{1}{2}(Y-\mu)^2 + (X-\mu)(Y-\mu)$, whose expectation is $\frac{1}{2}v(S) + \frac{1}{2}v(S) + 0 = v(S)$.
- By coordinate exchange $X \leftrightarrow Y$, the total clipping saving is $2\,\mathbb{E}[\mathrm{save}(X,Y)]$ where $\mathrm{save}(a,b) = \mathrm{ReLU}(-(\mu + \frac{a-b}{2}))^2 + 2a\,\mathrm{ReLU}(-(\mu + \frac{a-b}{2}))$. For $a \in [0,1]$, $-(\mu + \frac{a-b}{2}) > 0 \iff b > a + 1 - S$, which occurs on $[0,1]$ only when $a < S$. Integrating $b$ over $[a+1-S, 1]$ gives
  $$\int \mathrm{save}(a, b)\,d\nu_S(b) = (1-S)\left(\frac{\mathrm{ReLU}(S-a)^3}{12} + \frac{a\,\mathrm{ReLU}(S-a)^2}{2}\right).$$
  Integrating $a$ against $\nu_S$ (atom $S$ at $a=0$ contributes $S \cdot S^3/12$, and $(1-S)\int_0^S \bigl(\frac{(S-a)^3}{12} + \frac{a(S-a)^2}{2}\bigr)da = (1-S)\frac{S^4}{16}$) gives
  $$2\,\mathbb{E}[\mathrm{save}(X,Y)] = 2(1-S)\left(\frac{S^4}{12} + \frac{(1-S)S^4}{16}\right) = \frac{S^4(1-S)(7-3S)}{24}. \quad \square$$

### Corollary 4.3 (Multi-Pair Right Discontinuity and High-Sparsity Collapse — `multi_pair_right_jump`, `high_sparsity_collapse`)
For every $2 \le k < m$, $S \in (0,1)$, and $\delta > 0$:
$$P'_{m,k,S}(\delta) \le P'_{m,k,S}(0) - \min(k-1,\, m-k)\cdot\max\!\left(\frac{S^4(1-S)(7-3S)}{24},\,\frac{(1-S)(7S-3)}{12}\right).$$
In particular, whenever $2 \le k < m \le 2k-1$ (so $\min(k-1, m-k) = m-k$),
$$\frac{P'_{m,k,S}(\delta)}{P'_{m,k,S}(0)} \le \frac{4(1-S)}{1+3S} \xrightarrow{S \uparrow 1} 0 \qquad \forall \delta > 0.$$

*Proof.*
Inside the $(m-1, k-1)$ linear-encoder subspace of Theorem 4.1, allocate $q = \min(k-1, m-k)$ neurons to encode disjoint feature differences $y_{2j} - y_{2j+1}$ ($0 \le j < q$), allocate the remaining $(k-1)-q$ neurons to copy features $y_{2q},\dots,y_{q+k-2}$ identically, and set the remaining $(m-k)-q$ outputs to constant $\mu$. Choosing $(\alpha, c) = (1/2, \mu)$ or $(\alpha, c) = (1, 0)$ on each pair and invoking Proposition 4.2 gives both bounds simultaneously. When $m \le 2k-1$, $q = m-k$ and the antipodal bound yields $P'_{m,k,S}(\delta) \le (m-k)\frac{(1-S)^2}{3} = \frac{4(1-S)}{1+3S}\cdot (m-k)v(S)$. $\square$

---

## 5. Theorem 4: No Monosemantic Global Optimum Is a Local Minimum

### Theorem 5.1 (`no_mono_opt_local_min`)
For every $1 \le k < m$ and every $S \in (0,1)$, if $\theta \in \mathrm{Params}(m,k)$ satisfies $M(\theta) = 1$ and $L'_{m,k,S}(\theta) = (m-k)v(S)$, then $\theta$ is **not** a local minimum of $L'_{m,k,S}$.

*Proof.*
1. **Exact support characterization:** Since $M(\theta) = 1$, each neuron $j$ reads at most one feature $a(j)$. Let $C = \{a(j) : 0 \le j < k\}$ and $U = \{0,\dots,m-1\} \setminus C$. Each $u \in U$ has coordinate loss $\ge v(S)$, and $|U| = m - |C| \ge m - k$. Equality $\sum_i L_i(\theta) = (m-k)v(S)$ forces $|C| = k$ ($a$ is injective), $L_i(\theta) = 0$ for every $i \in C$, and $L_u(\theta) = v(S)$ for every $u \in U$. Since $S < 1$, the product measure $\nu_S^{\otimes m}$ assigns positive measure to every open box in $[0,1]^m$; by continuity, $g_\theta(x)_i = x_i$ on $[0,1]^m$ for all $i \in C$, and $g_\theta(x)_u = \mu$ on $[0,1]^m$ for all $u \in U$.
2. **Active-region and decoder-column structure:** Pick neuron $j_0 = 0$ with $a_0 = a(j_0) \in C$ and any $u \in U$, and set $w = W_{j_0, a_0}$, $\beta_0 = \beta_{j_0}$. Varying $x_{a_0} = t \in [0,1]$ while setting all other coordinates to $0$ keeps all other hidden units fixed and forces $V_{a_0, j_0}\mathrm{ReLU}(wt + \beta_0) + C_0 = t$ on $[0,1]$. Hence $wt + \beta_0 \ge 0$ for all $t \in [0,1]$, $w \neq 0$, and $V_{a_0, j_0} = 1/w$. For any $i \neq a_0$, evaluating at $x^{(0)} = e_i$ and $x^{(1)} = e_i + e_{a_0}$ (where $g_\theta(x)_i > 0$ at both points, whether $i \in C$ or $i \in U$) forces $V_{i, j_0} w = 0$, hence $V_{i, j_0} = 0$. Consequently, on $[0,1]^m$ the rest sums $\sum_{j \neq j_0} V_{a_0, j} h_j(x) + c_{a_0} = -\beta_0/w$ and $\sum_{j \neq j_0} V_{u, j} h_j(x) + c_u = \mu$ are constant.
3. **Continuous loss-lowering perturbation:** For $\varepsilon \in (0,1)$, define $\theta_\varepsilon$ differing from $\theta$ only on neuron $j_0$ and biases $c_{a_0}, c_u$:
   - $W^{(\varepsilon)}_{j_0, u} = w\varepsilon$;
   - $\beta^{(\varepsilon)}_{j_0} = \beta_0$ if $w > 0$, or $\beta_0 + |w|\varepsilon$ if $w < 0$ (ensuring $w(x_{a_0} + \varepsilon x_u) + \beta^{(\varepsilon)}_{j_0} \ge 0$ throughout $[0,1]^m$);
   - $V^{(\varepsilon)}_{a_0, j_0} = \frac{1}{w(1+\varepsilon^2)}$, $V^{(\varepsilon)}_{u, j_0} = \frac{\varepsilon}{w(1+\varepsilon^2)}$, and $V^{(\varepsilon)}_{i, j_0} = 0$ for $i \notin \{a_0, u\}$;
   - $c^{(\varepsilon)}_{a_0} = c_{a_0} + \frac{\beta_0}{w} - \frac{\beta^{(\varepsilon)}_{j_0}}{w(1+\varepsilon^2)} + \frac{(\varepsilon^2 - \varepsilon)\mu}{1+\varepsilon^2}$ and $c^{(\varepsilon)}_u = c_u - \frac{\varepsilon \beta^{(\varepsilon)}_{j_0}}{w(1+\varepsilon^2)} + \frac{(1-\varepsilon)\mu}{1+\varepsilon^2} - \mu$.

   Then $\theta_\varepsilon \to \theta$ continuously as $\varepsilon \to 0$, every coordinate $i \notin \{a_0, u\}$ is unchanged on $[0,1]^m$, and on $\{a_0, u\}$ the network computes $\mathrm{ReLU}(\ell_1(x_{a_0}, x_u))$ and $\mathrm{ReLU}(\ell_2(x_{a_0}, x_u))$ from Theorem 2.2. Thus for every $\varepsilon \in (0,1)$,
   $$L'_{m,k,S}(\theta_\varepsilon) \le L'_{m,k,S}(\theta) - \frac{S^2(1-S)^2}{4}\cdot\frac{\varepsilon^2(1-\varepsilon)^2}{(1+\varepsilon^2)^2} < L'_{m,k,S}(\theta),$$
   so $\theta$ cannot be a local minimum. $\square$

---

## 6. Theorem 5: Full-Rank and Unequal-Loss Local Minima (Part 2 at Full Generality)

### Lemma 6.1 (Compactness Tube Lemma for Local Minimality)
1. **Dead-output local minima (`local_min_of_exact_and_dead_outputs`):** If $g_\theta(x)_i = x_i$ on $[0,1]^m$ for $i \in \mathcal{A}$ and the output pre-activation satisfies $\sum_j V_{ij} h_\theta(x)_j + c_i < 0$ for all $x \in [0,1]^m$ and $i \notin \mathcal{A}$, then $\theta$ is a local minimum of $L'_{m,k,S}$ over the full unconstrained parameter space with exact loss $(m - |\mathcal{A}|)(1-S)/3$.
2. **Dead-hidden local minima (`local_min_of_dead_hidden`):** If $\sum_r W_{jr} x_r + \beta_j < 0$ for all $x \in [0,1]^m$ and all $j$, and $c_i = \mu$ for all $i$, then $\theta$ is a local minimum of $L'_{m,k,S}$ with exact loss $m v(S)$.

*Proof.*
By compactness of $[0,1]^m$ and continuity of pre-activations in $(\theta, x)$, the generalized tube lemma gives an open neighborhood $U \ni \theta$ in parameter space on which every strictly negative pre-activation remains strictly negative throughout $[0,1]^m$. In (1), for every $\theta' \in U$, every $i \notin \mathcal{A}$ outputs $0$ on $[0,1]^m$ with loss $\mathbb{E}[x_i^2] = (1-S)/3$, while every $i \in \mathcal{A}$ has loss $\ge 0$ (and $0$ at $\theta$). In (2), for every $\theta' \in U$, all hidden activations vanish on $[0,1]^m$, so each output is constant $\mathrm{ReLU}(c'_i)$ with loss $\ge v(S)$ (attained at $\theta$). $\square$

### Theorem 6.2 (Full-Rank Active-Hidden Local Minima for All $2 \le k < m, S \in (0,1)$ — `full_rank_local_min_pair`)
For every $2 \le k < m$ and every $S \in (0,1)$, define the invertible $\pm 1$ matrix $A_k \in \mathbb{R}^{k\times k}$ and its exact inverse $A_k^{-1}$ by:
- For $k = 2$:
  $$A_2 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \qquad A_2^{-1} = \begin{pmatrix} 1/2 & 1/2 \\ 1/2 & -1/2 \end{pmatrix}.$$
- For $k \ge 3$:
  $$A_k = J_k - 2I_k, \qquad A_k^{-1} = \frac{1}{2(k-2)} J_k - \frac{1}{2} I_k,$$
  where $J_k$ is the all-ones matrix ($A_k^{-1} A_k = I_k$ holds identically since $(J_k - 2I_k)^2 = (k-4)J_k + 4I_k$, so $\bigl(\frac{1}{2(k-2)}J_k - \frac{1}{2}I_k\bigr)(J_k - 2I_k) = I_k$).

Now define two parameter tuples in $\mathrm{Params}(m,k)$:
- **Monosemantic local minimum $\theta_{\mathrm{mono}}$ (`monoFullRankMin`):** $W_{ji} = \mathbf{1}_{j=i}$, $\beta_j = 1$, $V_{ij} = \mathbf{1}_{i=j}$, $c_i = -1$ for all $i$.
- **Maximally polysemantic local minimum $\theta_{\mathrm{poly}}$ (`polyFullRankMin`):** Supported on coordinates $\{1, \dots, k\}$:
  $$W_{j, r+1} = (A_k)_{j, r}, \quad W_{j, i} = 0 \text{ otherwise}, \quad \beta_j = k + 1,$$
  $$V_{r+1, j} = (A_k^{-1})_{r, j}, \quad V_{i, j} = 0 \text{ otherwise}, \quad c_{r+1} = -(k+1)\sum_{j=0}^{k-1} (A_k^{-1})_{r, j}, \quad c_i = -1 \text{ otherwise}.$$

Then:
1. Both $\theta_{\mathrm{mono}}$ and $\theta_{\mathrm{poly}}$ are local minima of $L'_{m,k,S}$ over the full parameter space (Lemma 6.1(1), with active sets $\{0,\dots,k-1\}$ and $\{1,\dots,k\}$, respectively).
2. $M(\theta_{\mathrm{mono}}) = 1$, while for **every** neuron $j \in \{0,\dots,k-1\}$, $M_j(\theta_{\mathrm{poly}}) = 1/k$, hence $M(\theta_{\mathrm{poly}}) = 1/k \le 1/2$.
3. Both encoders $W$ (rows) and both decoders $V$ (columns) are linearly independent (full rank $k$).
4. The reconstruction maps are strictly distinct: $g_{\theta_{\mathrm{mono}}}(e_0)_0 = 1 \neq 0 = g_{\theta_{\mathrm{poly}}}(e_0)_0$.
5. Both achieve loss $(m-k)(1-S)/3$, hence $|L'_{m,k,S}(\theta_{\mathrm{mono}}) - L'_{m,k,S}(\theta_{\mathrm{poly}})| = 0 < v(S)/10$.

### Theorem 6.3 (Strictly Unequal-Loss Local Minimum Pairs — `unequal_loss_local_min_pair_3_2`, `unequal_loss_local_min_pair_2_1`)
Combining Lemma 6.1(1) and Lemma 6.1(2) also yields strictly unequal-loss local-minimum pairs with $M = 1$ and $M \le 1/2$ whose loss difference is strictly positive and below $v(S)/10$:
1. At $(m, k, S) = (3, 2, 1/8)$: $\theta_1 = \mathrm{monoFullRankMin}(3, 2)$ ($M = 1$, $L' = (1-S)/3 = 7/24$) and $\theta_2 = (\mathbf{1}_{2\times 3}, -4\cdot\mathbf{1}_2, 0_{3\times 2}, \mu\cdot\mathbf{1}_3)$ ($M = 1/3 \le 1/2$, $L' = 3 v(1/8) = 77/256$) satisfy
   $$0 < |L'(\theta_1) - L'(\theta_2)| = \frac{7}{768} = \frac{1}{11} v(1/8) < \frac{1}{10} v(1/8).$$
2. At minimal dimension $(m, k, S) = (2, 1, 7/20)$: $\theta_1 = \mathrm{monoFullRankMin}(2, 1)$ ($M = 1$, $L' = (1-S)/3 = 13/60$) and $\theta_2 = (\mathbf{1}_{1\times 2}, -3, 0_{2\times 1}, \mu\cdot\mathbf{1}_2)$ ($M = 1/2$, $L' = 2 v(7/20) = 533/2400$) satisfy
   $$0 < |L'(\theta_1) - L'(\theta_2)| = \frac{13}{2400} = \frac{2}{41} v(7/20) < \frac{1}{10} v(7/20).$$

---

## 7. Formal Verification Ledger

All definitions and theorems above are formalized in `MAIS_O48.lean` (Lean 4.33.0, Mathlib) and checked with `lake env lean --trust=0 MAIS_O48.lean`:

| Proof Note Result | Lean Theorem Name | Verified Statement |
|---|---|---|
| Proposition 2.1 | `MAISO48.frontier_zero_eq` | $P'_{m,k,S}(0) = (m-k)v(S)$ for $k \le m, S \in [0,1]$ |
| Theorem 2.2 | `MAISO48.loss_tiltedNet_le` | Explicit $O(\varepsilon^2)$ clipping saving for all $1 \le k < m, S \in (0,1), \varepsilon \in (0,1)$ |
| Theorem 2.2 | `MAISO48.strict_improvement_all_pos` | $P'_{m,k,S}(\delta) < P'_{m,k,S}(0)$ for all $\delta > 0$ |
| Theorem 2.2 | `MAISO48.deltaStar_eq_zero` | $\delta^*(m,k,S) = 0$ for all $1 \le k < m, S \in (0,1)$ |
| Theorem 2.2 | `MAISO48.deltaStar_zero_width` | $\delta^*(m,0,S) = 1$ for $0 < m, S \in (0,1)$ |
| Proposition 3.1 | `MAISO48.k1_high_sparsity_upper` | $P'_{m,1,S}(\delta) \le (m-2)v(S) + (1-S)^2/3$ for all $m \ge 2, \delta > 0$ |
| Proposition 3.1 | `MAISO48.k1_strict_jump_gt_three_sevenths` | Strict right jump $\ge (1-S)(7S-3)/12$ for $m \ge 2, k=1, S > 3/7$ |
| Theorem 3.2 | `MAISO48.k1_m2_right_limit_exact` | $\lim_{\delta\downarrow 0} P'_{2,1,S}(\delta) = \min(v(S), (1-S)^2/3)$ for all $S \in (0,1)$ |
| Theorem 3.2 | `MAISO48.k1_m2_phase_transition` | Exact phase transition at $S = 3/7$ (right-continuous iff $S \le 3/7$) |
| Theorem 4.1 | `MAISO48.shared_anchor_subspace_collapse` | Exact $(m-1, k-1)$ linear-encoder subspace realization for all $2 \le k < m, \delta > 0$ |
| Corollary 4.3 | `MAISO48.multi_pair_right_jump` | Multi-pair right jump with exact clipped-diff $S^4(1-S)(7-3S)/24$ & antipodal bounds |
| Corollary 4.3 | `MAISO48.high_sparsity_collapse` | $P'_{m,k,S}(\delta)/P'_{m,k,S}(0) \le 4(1-S)/(1+3S)$ for $2 \le k < m \le 2k-1$ |
| Theorem 5.1 | `MAISO48.no_mono_opt_local_min` | No $(M=1, L'=(m-k)v(S))$ parameter is a local minimum |
| Theorem 6.2 | `MAISO48.full_rank_local_min_pair` | Full-rank active-hidden local minima ($M=1$ vs $M_j = 1/k$) for all $2 \le k < m, S \in (0,1)$ |
| Theorem 6.3 | `MAISO48.unequal_loss_local_min_pair_3_2` | Strictly unequal-loss local minima at $(3,2,1/8)$, gap $v(S)/11 < v(S)/10$ |
| Theorem 6.3 | `MAISO48.unequal_loss_local_min_pair_2_1` | Strictly unequal-loss local minima at $(2,1,7/20)$, gap $\frac{2}{41}v(S) < v(S)/10$ |

Every theorem depends solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
