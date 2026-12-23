# MAIS-O46 · Lower coherence does not imply better dictionary recovery

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Question 5.6 of MAIS-A4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O46.md) asks whether there exist parameters $(n, m, d, \alpha, \varepsilon)$, a sparsity $S \in (0, 1)$, and unit-norm column dictionaries $W, W' \in \mathbb{R}^{n \times m}$ such that
$$\mu(W) < \mu(W'), \qquad \mathrm{REC}_S(W; d, \alpha, \varepsilon) = 0, \qquad \mathrm{REC}_S(W'; d, \alpha, \varepsilon) = 1.$$

The answer is **yes**, across every structural regime of interest: minimal dimension $(2, 2, 2)$ with $\mu(W) = 0$ and macroscopic tolerance $\varepsilon = \frac{1}{25}$ for every $S \in (0, 1)$; arbitrary overparameterization $d \ge 2$ for every $S \in (0, 1)$; strictly overcomplete $n < m$ with arbitrary overparameterization $d \ge m$ at every fixed penalty $\alpha \in (0, 2)$; and simultaneous reversal of both unsigned coherence $\mu$ and signed coherence $\mu_+$ in the minimal dimension $(3, 4)$ where $\mu_+ < 0$ is achievable for four unit vectors. Moreover, we provide a **complete end-to-end Lean 4.33.0 formalization** (`MAIS_O46.lean`, verified with `lake env lean --trust=0`, zero `sorry`, zero warnings, standard axioms only) defining the literal product probability measure $\mathcal{D}_{m, S}$, the exact nonnegative $\ell^1$ minimization $f_\alpha(y; D)$, the population objective $J_{W, S, \alpha}(D)$, coherence $\mu(W)$, signed coherence $\mu_+(W)$, and the all-minimizers predicate $\mathrm{REC}_S(W; d, \alpha, \varepsilon)$, and kernel-checking Theorems 1, 2, 3, and the core theorems of Theorems 4 and 5 end to end.

**Prior work.** Rob Sneiderman and GPT-5.6 Sol ([Issue #20](https://github.com/Math-for-AI-Safety/MAIS/issues/20)) gave an initial candidate affirmative solution at $(n, m, d, S, \alpha, \varepsilon) = (2, 4, 4, 4999/5000, 1, 1/50)$ comparing the antipodal cross $W' = [\pm e_1, \pm e_2]$ ($\mu = 1$) with a $10^{-13}$-perturbation of $(e_1, e_1, e_2, e_2)$ ($\mu = 1 - O(10^{-26})$). A subsequent comment on Issue #20 by Taylor Dupuy's group gave five strengthenings (minimal $(2, 2, 2)$ at $d = 2$, strictly overcomplete $d = 2n$ at small $\varepsilon$, $(2, 3, 3)$ via Mercedes-Benz perturbation, a $(3, 4, 4)$ signed-coherence refutation with $\mu = 3/5, \mu_+ = -1/5$ at $S = 1 - 10^{-5}$, and failure regimes of the 2D cross), while leaving two major fronts open: (i) **overparameterized dictionaries $d > m$**, and (ii) **end-to-end Lean 4 formalization** of the population objective $J_{W, S, \alpha}$ and the recovery predicate $\mathrm{REC}_S$ itself (their Lean file formalized only finitary algebraic helper lemmas). Our bundle closes both fronts completely and tightens the signed-coherence witness to $\mu = 1/2$, $\mu_+ = -1/8$ at $S = 999/1000$.

---

## 1. Setup and Exact Fenchel Quadratic Identity

Fix integers $n, m, d \ge 1$, sparsity $S \in (0, 1)$, and penalty $\alpha > 0$. Let $\mathcal{D}_{m, S} = \mu_S^{\otimes m}$ on $\mathbb{R}^m$, where $\mu_S = S \delta_0 + (1 - S) \mathrm{Unif}[0, 1]$. For $W \in \mathbb{R}^{n \times m}$ with columns $W_1, \dots, W_m \in \mathbb{R}^n$ satisfying $\|W_i\|_2 = 1$, and $D \in \mathcal{B}_{n, d} := \{D \in \mathbb{R}^{n \times d} : \|D_j\|_2 \le 1\;\forall j\}$, define
$$f_\alpha(y; D) := \min_{a \in \mathbb{R}^d_{\ge 0}} \Bigl(\|y - D a\|_2^2 + \alpha \sum_{j=1}^d a_j\Bigr), \qquad J_{W, S, \alpha}(D) := \mathbb{E}_{x \sim \mathcal{D}_{m, S}}\bigl[f_\alpha(W x; D)\bigr].$$
Coherence and signed coherence are $\mu(W) = \max_{i \ne j} |\langle W_i, W_j \rangle|$ and $\mu_+(W) = \max_{i \ne j} \langle W_i, W_j \rangle$. For $\varepsilon \in (0, 1)$, $D \in \mathcal{B}_{n, d}$ $\varepsilon$-recovers $W$ iff there exists an injective map $\pi : \{1, \dots, m\} \to \{1, \dots, d\}$ with $D_{\pi(i)} \ne 0$ and $\langle W_i, \widehat{D}_{\pi(i)} \rangle \ge 1 - \varepsilon$ for all $i$. Finally, $\mathrm{REC}_S(W; d, \alpha, \varepsilon) = 1$ iff every global minimizer of $J_{W, S, \alpha}$ over $\mathcal{B}_{n, d}$ $\varepsilon$-recovers $W$.

**Lemma 1.1 (Exact Fenchel Quadratic Identity).** *For every $y, u \in \mathbb{R}^n$, $D \in \mathbb{R}^{n \times d}$, $\alpha > 0$, and $a \in \mathbb{R}^d$,*
$$\Bigl(\|y - D a\|_2^2 + \alpha \sum_{j=1}^d a_j\Bigr) - \bigl(\|y\|_2^2 - \|y - u\|_2^2\bigr) = \|(y - D a) - u\|_2^2 + 2 \sum_{j=1}^d a_j \Bigl(\frac{\alpha}{2} - \langle u, D_j \rangle\Bigr).$$
*In particular, for every $u \in C_\alpha(D) := \{u \in \mathbb{R}^n : \langle u, D_j \rangle \le \alpha/2\;\forall j\}$,*
$$\|y\|_2^2 - \|y - u\|_2^2 \;\le\; f_\alpha(y; D).$$

*Proof.* Expand $\|y - Da - u\|_2^2 = \|y - Da\|_2^2 - 2\langle y, u \rangle + 2\langle Da, u \rangle + \|u\|_2^2$; adding $2\sum_j a_j (\alpha/2 - \langle u, D_j \rangle) = \alpha \sum_j a_j - 2\langle Da, u \rangle$ cancels $2\langle Da, u \rangle$ identically, leaving $\|y - Da\|_2^2 + \alpha \sum_j a_j - (2\langle y, u \rangle - \|u\|_2^2)$. Since $a \ge 0$ and $u \in C_\alpha(D)$, the right-hand side is nonnegative. $\square$

**Lemma 1.2 (Universal Ball Lower Bound and 1D Ray Deficit).** *Define $\ell_{\mathrm{ball}}(\alpha, r) := r^2 - (r - \alpha/2)_+^2$ (equal to $r^2$ for $r \le \alpha/2$ and $\alpha r - \alpha^2/4$ for $r \ge \alpha/2$). For every $D \in \mathcal{B}_{n, d}$ and $\alpha > 0$:*
1. *(Universal lower bound)* $\ell_{\mathrm{ball}}(\alpha, \|y\|_2) \le f_\alpha(y; D)$ for every $y \in \mathbb{R}^n$.
2. *(Exact ray attainment)* If $D_{j_0} = v$ with $\|v\|_2 = 1$, then $f_\alpha(t v; D) = \ell_{\mathrm{ball}}(\alpha, t)$ for all $t \ge 0$.
3. *(Strict ray deficit)* If $\|v\|_2 = 1$ and $\langle D_j, v \rangle \le c$ for all $j$ with $c \in (0, 1]$, then for every $t \ge \alpha/2$,
   $$f_\alpha(t v; D) - \ell_{\mathrm{ball}}(\alpha, t) \;\ge\; \Bigl(t - \frac{\alpha}{2}\Bigr)^2 - \Bigl(t - \frac{\alpha}{2c}\Bigr)_+^2.$$
   If instead $\langle D_j, v \rangle \le 0$ for all $j$, then $f_\alpha(t v; D) = t^2$ for all $t \ge 0$.

*Proof.* (1) Take $u = \min(1, \frac{\alpha}{2\|y\|_2}) y$; since $\|u\|_2 \le \alpha/2$ and $\|D_j\|_2 \le 1$, Cauchy-Schwarz gives $u \in C_\alpha(D)$, and Lemma 1.1 yields $\ell_{\mathrm{ball}}(\alpha, \|y\|_2) \le f_\alpha(y; D)$. (2) For $t > \alpha/2$, the 1-sparse code $a_{j_0} = t - \alpha/2$ achieves $\alpha t - \alpha^2/4 = \ell_{\mathrm{ball}}(\alpha, t)$. (3) Take $u = \min(t, \frac{\alpha}{2c}) v \in C_\alpha(D)$ (or $u = t v$ when $c \le 0$) in Lemma 1.1. $\square$

**Lemma 1.3 (Attainment, Continuity, and Existence of Global Minimizers).** *For every $W \in \mathbb{R}^{n \times m}$, $S \in [0, 1]$, and $\alpha > 0$: (a) $f_\alpha(y; D)$ is attained by some $a \ge 0$ with $\|a\|_1 \le \|y\|_2^2 / \alpha$; (b) $y \mapsto f_\alpha(y; D)$ is continuous; (c) $D \mapsto J_{W, S, \alpha}(D)$ is Lipschitz continuous on the compact set $\mathcal{B}_{n, d}$, so $\operatorname{argmin}_{D \in \mathcal{B}_{n, d}} J_{W, S, \alpha}(D) \ne \emptyset$. Consequently, if every $\varepsilon$-recovering $D \in \mathcal{B}_{n, d}$ admits a strictly better competitor $D' \in \mathcal{B}_{n, d}$, then $\mathrm{REC}_S(W; d, \alpha, \varepsilon) = 0$.*

---

## 2. Main Theorems

### Theorem 1 (Universal Exact $0$-Recovery of the Antipodal Pair)
*For every $n \ge 1$, every $d \ge 2$, every $S \in (0, 1)$, every $\alpha \in (0, 2)$, and every $\varepsilon \in (0, 1)$, let $W' = [e_1, -e_1] \in \mathbb{R}^{n \times 2}$. Then $W'$ has unit-norm columns, $\mu(W') = 1$, and every global minimizer $D \in \mathcal{B}_{n, d}$ of $J_{W', S, \alpha}$ contains both $e_1$ and $-e_1$ identically as columns. In particular,*
$$\mathrm{REC}_S(W'; d, \alpha, \varepsilon) = 1.$$

*Proof.* Every activation is $W' x = (x_1 - x_2) e_1$. The feasible dictionary $D^* = [e_1, -e_1, 0, \dots, 0] \in \mathcal{B}_{n, d}$ achieves the universal lower bound $f_\alpha(W' x; D^*) = \ell_{\mathrm{ball}}(\alpha, |x_1 - x_2|)$ pointwise for all $x \in \mathbb{R}^2$ by Lemma 1.2(2). For any $D \in \mathcal{B}_{n, d}$, $f_\alpha(W' x; D) - f_\alpha(W' x; D^*) \ge 0$ everywhere by Lemma 1.2(1). If $e_1 \notin \{D_1, \dots, D_d\}$, then since $\|D_j\|_2 \le 1$, we have $c := \max(\frac{1}{2}, \max_j \langle D_j, e_1 \rangle) < 1$. On the single-feature event $\{x_1 \in [m, 1], x_2 = 0\}$ with $m = \frac{1 + \alpha/2}{2} \in (\alpha/2, 1)$, Lemma 1.2(3) gives a strictly positive constant lower bound $\delta_0 = (m - \alpha/2)^2 - (m - \frac{\alpha}{2c})_+^2 > 0$, whence
$$J_{W', S, \alpha}(D) - J_{W', S, \alpha}(D^*) \;\ge\; S(1 - S)(1 - m)\delta_0 \;>\; 0,$$
contradicting global optimality of $D$. The identical argument on $\{x_1 = 0, x_2 \in [m, 1]\}$ forces $-e_1 \in \{D_1, \dots, D_d\}$. $\square$

---

### Theorem 2 (Minimal $(2, 2, 2)$ Macroscopic Reversal for All $S \in (0, 1)$)
*Let $W = [e_1, e_2]$ and $W' = [e_1, -e_1]$ in $\mathbb{R}^{2 \times 2}$. Both have unit-norm columns and $\mu(W) = 0 < 1 = \mu(W')$. For every $S \in (0, 1)$, set*
$$\delta := \min\!\Bigl(\frac{1}{1000},\; \frac{1 - S}{100}\Bigr), \qquad \alpha := 2 - \delta \in (0, 2), \qquad \varepsilon := \frac{1}{25}.$$
*Then $\mathrm{REC}_S(W; 2, \alpha, \frac{1}{25}) = 0$ and $\mathrm{REC}_S(W'; 2, \alpha, \frac{1}{25}) = 1$.*

*Proof.* Recovery of $W'$ is immediate from Theorem 1. For $W$, suppose $D \in \mathcal{B}_{2, 2}$ $\frac{1}{25}$-recovers $W$, so each column $D_j = (a, b)$ satisfies $a^2 + b^2 \le 1$ and aligns with $e_1$ or $e_2$ with inner product at least $\frac{24}{25} \sqrt{a^2 + b^2}$. Writing $r = \sqrt{a^2 + b^2} \le 1$, for $a \ge \frac{24}{25} r$ and $b > 0$ we have $a^2 b^2 = \frac{r^4}{4} - (a^2 - \frac{r^2}{2})^2 \le (\frac{168}{625} r^2)^2$, hence $(a + b)^2 \le (\frac{31}{25} r)^2$, giving $\max(D_{j,1}, 0) + \max(D_{j,2}, 0) \le \frac{31}{25}$ for both $j \in \{1, 2\}$.

Set $r_* := \frac{25\alpha}{62} \in (0, 1)$. For every $y = (t, s) \in [0, 1]^2$, the clamped vector $u(y) = (\min(t, r_*), \min(s, r_*))$ satisfies $\langle u(y), D_j \rangle \le r_* \cdot \frac{31}{25} = \frac{\alpha}{2}$ for both $j$, so $u(y) \in C_\alpha(D)$. By Lemma 1.1,
$$\|y\|_2^2 - f_\alpha(y; D) \;\le\; (t - r_*)_+^2 + (s - r_*)_+^2.$$
Integrating over $[0, 1]^2$ gives $\iint_{[0,1]^2} (\|y\|_2^2 - f_\alpha(y; D))\, dt\, ds \le \frac{2}{3}(1 - r_*)^3$.

Compare against the purely rational feasible competitor $C = [v_C, 0] \in \mathcal{B}_{2, 2}$ where $v_C = (\frac{70}{99}, \frac{70}{99})$ satisfies $\|v_C\|_2^2 = \frac{9800}{9801} < 1$. Using the 1-sparse code $a_1 = \frac{99}{140} (t + s - \frac{99}{70})_+ \ge 0$ and $\alpha < 2$ gives
$$f_\alpha((t, s); C) \;\le\; t^2 + s^2 - \frac{1}{2}\Bigl(t + s - \frac{99}{70}\Bigr)_+^2.$$
Integrating over $[0, 1]^2$ yields the exact rational value
$$\frac{1}{2} \int_0^1 \int_0^1 \Bigl(t + s - \frac{99}{70}\Bigr)_+^2 ds\, dt = \frac{1}{2} \int_{29/70}^1 \frac{(t - 29/70)^3}{3}\, dt = \frac{(41/70)^4}{24} = \frac{2825761}{576240000} \approx 0.00490379.$$
On each single-feature event, Lemma 1.2(1) gives $f_\alpha(t e_i; D) - f_\alpha(t e_i; C) \ge -(t - \alpha/2)_+^2$, whose integral over $[0, 1]$ is $-\frac{(1 - \alpha/2)^3}{3} = -\frac{\delta^3}{24}$. Combining all four events of $\mathcal{D}_{2, S}$:
$$J_{W, S, \alpha}(D) - J_{W, S, \alpha}(C) \;\ge\; (1 - S)^2\Bigl(\frac{(41/70)^4}{24} - \frac{2}{3}(1 - r_*)^3\Bigr) - S(1 - S)\frac{\delta^3}{12}.$$
Since $\delta \le \frac{1}{1000}$, we have $1 - r_* = \frac{6}{31} + \frac{25\delta}{62} \le \frac{6}{31} + \frac{25}{62000}$, so $\frac{(41/70)^4}{24} - \frac{2}{3}(1 - r_*)^3 > 3.98 \times 10^{-5} > \frac{1}{30000}$. Meanwhile $\delta \le \frac{1-S}{100}$ implies $S(1-S)\frac{\delta^3}{12} \le \frac{(1-S)^2}{10^6}$. Hence $J_{W, S, \alpha}(C) < J_{W, S, \alpha}(D)$ strictly for every $\frac{1}{25}$-recovering $D$, and Lemma 1.3 gives $\mathrm{REC}_S(W; 2, \alpha, \frac{1}{25}) = 0$. $\square$

*(Sharpness remark: at $\alpha = 2$, direct optimization over $[0, 1]^2 \setminus B(0, 1)$ places the two optimal atoms at $39.45^\circ$ and $50.55^\circ$, so $d = 2$ recovery fails all the way up to $\varepsilon \approx 0.2278$.)*

---

### Theorem 3 (Overparameterized Reversal for ALL $d \ge 2$ and ALL $S \in (0, 1)$)
*Let $W = [e_1, e_2]$ ($\mu = 0$) and $W' = [e_1, -e_1]$ ($\mu = 1$) in $\mathbb{R}^{2 \times 2}$. For every integer $d \ge 2$ and every $S \in (0, 1)$, define*
$$c(d) := \frac{1}{256\,(24 d)^8}, \qquad \varepsilon := \min\!\Bigl(\frac{1}{8},\; \frac{c(d)}{64}\Bigr), \qquad \delta := \min\!\Bigl(1,\; \frac{(1 - S)^2 c(d)}{8}\Bigr), \qquad \alpha := 2 - \delta.$$
*Then $\mathrm{REC}_S(W; d, \alpha, \varepsilon) = 0$ and $\mathrm{REC}_S(W'; d, \alpha, \varepsilon) = 1$.*

*Proof.* Theorem 1 immediately yields $\mathrm{REC}_S(W'; d, \alpha, \varepsilon) = 1$ for every $d \ge 2$. For $W = [e_1, e_2]$, let $D \in \mathcal{B}_{2, d}$ $\varepsilon$-recover $W$, so some column $j_1$ satisfies $D_{j_1} \ne 0$ and $\langle e_1, \widehat{D}_{j_1} \rangle \ge 1 - \varepsilon$. We construct a strictly better $D_{\mathrm{new}} \in \mathcal{B}_{2, d}$ in four elementary steps.

1. **Quadrant Reduction at $\alpha = 2$.** Define $D^+_j := D_j$ if $D_{j, 1} > 0$ and $D_{j, 2} > 0$, and $D^+_j := 0$ otherwise. We claim $f_2(y; D) = f_2(y; D^+)$ for every $y \in [0, 1]^2$. Clearly $f_2(y; D) \le f_2(y; D^+)$. Conversely, let $a \ge 0$ attain $f_2(y; D^+)$ with $a_j = 0$ whenever $D^+_j = 0$, and set $r = y - D^+ a$. By first-order KKT optimality, $\langle r, D^+_j \rangle \le 1$ for all $j$, with equality whenever $a_j > 0$. Since $a_j \ge 0$ and $D^+_j \ge 0$, we have $r_1 \le y_1 \le 1$ and $r_2 \le y_2 \le 1$. If $r_1 < 0$, then for every active $j$ (where $D_{j, 1} > 0$ and $0 < D_{j, 2} \le 1$), $\langle r, D^+_j \rangle = r_1 D_{j, 1} + r_2 D_{j, 2} < 0 + 1 = 1$, forcing $a \equiv 0$ and $r_1 = y_1 \ge 0$, contradiction; similarly $r_2 \ge 0$. Thus $r \in [0, 1]^2$. Hence for every column $j$ with $D_{j, 1} \le 0$ or $D_{j, 2} \le 0$, $\langle r, D_j \rangle \le \max(r_1, r_2) \le 1$. Therefore $r \in C_2(D)$, and complementary slackness in Lemma 1.1 yields $f_2(y; D^+) = \|y\|_2^2 - \|y - r\|_2^2 \le f_2(y; D)$.

2. **Boundary-Cap Drop Bound at $\alpha = 2$.** Form $D_{\mathrm{drop}}$ by setting column $j_1$ of $D^+$ to $0$. If $D^+_{j_1} = 0$, then $D_{\mathrm{drop}} = D^+$. Otherwise $D_{j_1, 1} > 0, D_{j_1, 2} > 0$, and alignment with $e_1$ gives $D_{j_1, 2}^2 \le (1 - (1-\varepsilon)^2)\|D_{j_1}\|_2^2 \le 2\varepsilon$, so $D_{j_1, 2} \le \sqrt{2\varepsilon} \le \frac{1}{2}$. For any $y \in [0, 1]^2$ and optimal code $a$ of $D^+$ with residual $r = y - D^+ a$, zeroing $a_{j_1}$ yields
   $$f_2(y; D_{\mathrm{drop}}) - f_2(y; D^+) \;\le\; a_{j_1}^2 \|D_{j_1}\|_2^2 + 2 a_{j_1}(\langle r, D_{j_1} \rangle - 1) \;\le\; a_{j_1}^2.$$
   If $a_{j_1} > 0$, then KKT gives $1 = \langle r, D_{j_1} \rangle \le (y_1 - a_{j_1} D_{j_1, 1}) D_{j_1, 1} + D_{j_1, 2}$. From this we read off $D_{j_1, 1} \ge 1 - D_{j_1, 2} \ge \frac{1}{2}$ and $a_{j_1} D_{j_1, 1}^2 \le D_{j_1, 2} \le \sqrt{2\varepsilon}$, hence $a_{j_1} \le 4\sqrt{2\varepsilon}$ and $a_{j_1}^2 \le 32\varepsilon$. Integrating over $[0, 1]^2$ gives
   $$\iint_{[0, 1]^2} \bigl(f_2(y; D_{\mathrm{drop}}) - f_2(y; D)\bigr)\, dy \;\le\; 32\varepsilon \;\le\; \frac{c(d)}{2}.$$

3. **Rational-Slope Pigeonhole Gap Insertion at $\alpha = 2$.** Partition the slope interval $[\frac{1}{2}, 1]$ into $d$ bins of width $w = \frac{1}{2d}$. Since $D_{\mathrm{drop}}$ has at most $d - 1$ nonzero columns, by the pigeonhole principle some bin $k_0 \in \{0, \dots, d-1\}$ with midpoint $m = \frac{1}{2} + (k_0 + \frac{1}{2})w \in (\frac{1}{2}, 1)$ contains no slope $q = D_{\mathrm{drop}, j, 2} / D_{\mathrm{drop}, j, 1}$, so $|q - m| \ge \frac{w}{2}$ for every nonzero column. Set $v = \frac{(1, m)}{\sqrt{1 + m^2}}$ and $\eta := \frac{w}{12} = \frac{1}{24 d}$. By Lagrange's identity $(a + mb)^2 + (b - ma)^2 = (1 + m^2)(a^2 + b^2)$ and $\frac{|q - m|}{\sqrt{1 + q^2}} \ge \frac{w}{6}$ (checking $q \le 2$ and $q > 2$ separately), every column of $D_{\mathrm{drop}}$ satisfies $\langle v, D_{\mathrm{drop}, j} \rangle \le 1 - \eta^2$.

   Define $D_{\mathrm{new}}$ by inserting $v$ into slot $j_1$, and consider the axis-aligned square $Q = [y_{0,1} - \rho, y_{0,1} + \rho] \times [y_{0,2} - \rho, y_{0,2} + \rho]$ around $y_0 = (1 + \frac{\eta^2}{2}) v$ with $\rho = \frac{\eta^2}{8}$. Since $m \in (\frac{1}{2}, 1)$, we have $Q \subseteq [0, 1]^2$. For every $y \in Q$:
   - $\langle y, D_{\mathrm{drop}, j} \rangle \le (1 + \frac{\eta^2}{2})(1 - \eta^2) + 2\rho \le 1 - \frac{\eta^2}{4} < 1$, so $f_2(y; D_{\mathrm{drop}}) = \|y\|_2^2$ by Lemma 1.1;
   - $\langle y, v \rangle \ge (1 + \frac{\eta^2}{2}) - 2\rho = 1 + \frac{\eta^2}{4}$, so testing $a_{j_1} = \frac{\eta^2}{4}$ gives $f_2(y; D_{\mathrm{new}}) \le \|y\|_2^2 - \frac{\eta^4}{16}$.

   Since $f_2(y; D_{\mathrm{new}}) \le f_2(y; D_{\mathrm{drop}})$ everywhere, integrating over $Q$ (area $(2\rho)^2 = \frac{\eta^4}{16}$) yields
   $$\iint_{[0, 1]^2} \bigl(f_2(y; D_{\mathrm{drop}}) - f_2(y; D_{\mathrm{new}})\bigr)\, dy \;\ge\; \frac{\eta^8}{256} = c(d).$$
   Because every single-feature activation has $\|y\|_2 \le 1$, $f_2(y; D) = f_2(y; D_{\mathrm{new}}) = \|y\|_2^2$ on all single-feature events, whence $J_{W, S, 2}(D) - J_{W, S, 2}(D_{\mathrm{new}}) \ge (1 - S)^2 (c(d) - \frac{c(d)}{2}) = \frac{1}{2}(1 - S)^2 c(d)$.

4. **Transfer from $\alpha = 2$ to $\alpha = 2 - \delta$.** For any $D' \in \mathcal{B}_{2, d}$ and $y \in [0, 1]^2$, monotonicity gives $f_{2-\delta}(y; D') \le f_2(y; D')$, while evaluating an optimal code $a$ of $f_{2-\delta}$ (with $\|a\|_1 \le \frac{\|y\|_2^2}{2-\delta} \le 2$) at $\alpha = 2$ gives $f_2(y; D') - f_{2-\delta}(y; D') \le 2\delta$. Hence
   $$J_{W, S, \alpha}(D) - J_{W, S, \alpha}(D_{\mathrm{new}}) \;\ge\; J_{W, S, 2}(D) - J_{W, S, 2}(D_{\mathrm{new}}) - 2\delta \;\ge\; \frac{1}{2}(1 - S)^2 c(d) - \frac{1}{4}(1 - S)^2 c(d) \;>\; 0.$$
   By Lemma 1.3, $\mathrm{REC}_S(W; d, \alpha, \varepsilon) = 0$. $\square$

---

### Theorem 4 (Strictly Overcomplete $n < m$ and Arbitrary Overparameterization $d \ge m$ at ANY Fixed $\alpha \in (0, 2)$)

Define the $n$-dimensional antipodal cross $W'^{(n)} := [e_1, -e_1, \dots, e_n, -e_n] \in \mathbb{R}^{n \times 2n}$ (unit-norm columns, $\mu(W'^{(n)}) = 1$, $\mu_+(W'^{(n)}) = 0$), and define the 1D cap-miss deficit integral
$$\Delta_{\mathrm{1D}}(\alpha, \varepsilon) := \int_{\alpha/2}^1 \Bigl[\Bigl(t - \frac{\alpha}{2}\Bigr)^2 - \Bigl(t - \frac{\alpha}{2(1-\varepsilon)}\Bigr)_+^2\Bigr]\, dt \;=\; \frac{(1 - \alpha/2)^3}{3} - \frac{\bigl(1 - \frac{\alpha}{2(1-\varepsilon)}\bigr)_+^3}{3} \;>\; 0.$$

**Part (a) (Universal $d$-Independent Recovery of $W'^{(n)}$).** *For every $n \ge 1$, every $d \ge 2n$, every $\alpha \in (0, 2)$, every $\varepsilon \in (0, 1 - 1/\sqrt{2})$, and every $S \in (0, 1)$ satisfying*
$$1 - S \;<\; \frac{S^{2n-1}\,\Delta_{\mathrm{1D}}(\alpha, \varepsilon)}{n^2(2n - 1)},$$
*we have $\mathrm{REC}_S(W'^{(n)}; d, \alpha, \varepsilon) = 1$. The same bound holds when $W'^{(n)}$ is embedded into $\mathbb{R}^{N \times 2n}$ for any $N \ge n$ (e.g., $W'_{\mathrm{cross},3,4} = [\pm e_1, \pm e_2] \in \mathbb{R}^{3 \times 4}$).*

*Proof.* Since $1 - \varepsilon > 1/\sqrt{2}$ and distinct columns of $W'^{(n)}$ satisfy $\langle W'_i, W'_j \rangle \le 0$, the $2n$ spherical caps $\{u \in \mathbb{S}^{n-1} : \langle u, W'_i \rangle \ge 1 - \varepsilon\}$ are pairwise disjoint (if $\langle u, v_1 \rangle, \langle u, v_2 \rangle > 1/\sqrt{2}$ with $\langle v_1, v_2 \rangle \le 0$, then $1 = \|u\|_2^2 \ge \langle u, v_1 \rangle^2 + \langle u, v_2 \rangle^2 > 1$, contradiction). Hence any $D \in \mathcal{B}_{n, d}$ failing to $\varepsilon$-recover $W'^{(n)}$ misses at least one cap, say $e_1$: $\max_j \langle D_j, e_1 \rangle \le 1 - \varepsilon$. Compare $D$ to the feasible competitor $D^* = [W'^{(n)}, 0, \dots, 0] \in \mathcal{B}_{n, d}$.
- On all single-feature events, $D^*$ achieves $\ell_{\mathrm{ball}}(\alpha, t)$ pointwise by Lemma 1.2(2), while $D$ is $\ge \ell_{\mathrm{ball}}(\alpha, t)$ everywhere and pays deficit at least $\Delta_{\mathrm{1D}}(\alpha, \varepsilon)$ on the solo event $\{x_1 > 0, x_i = 0\;\forall i \ne 1\}$ (probability $S^{2n-1}(1 - S)$) by Lemma 1.2(3).
- On every multi-feature event ($|\operatorname{supp}(x)| \ge 2$, total probability $1 - S^{2n} - 2n S^{2n-1}(1 - S) \le \binom{2n}{2}(1-S)^2 = n(2n-1)(1-S)^2$), we have $f_\alpha(W'^{(n)} x; D^*) \le \|W'^{(n)} x\|_2^2 \le n$ and $f_\alpha(W'^{(n)} x; D) \ge 0$, so $f_\alpha(W'^{(n)} x; D^*) - f_\alpha(W'^{(n)} x; D) \le n \le n^2$.

Therefore $J_{W'^{(n)}, S, \alpha}(D) - J_{W'^{(n)}, S, \alpha}(D^*) \ge S^{2n-1}(1 - S)\Delta_{\mathrm{1D}}(\alpha, \varepsilon) - n^2(2n-1)(1-S)^2 > 0$, proving $\mathrm{REC}_S(W'^{(n)}; d, \alpha, \varepsilon) = 1$. When $W'^{(n)}$ is embedded in $\mathbb{R}^{N \times 2n}$ ($N \ge n$), the exact same inequalities hold verbatim since $\langle D_j, W'_i \rangle$ and $\|W'^{(n)} x\|_2$ are unchanged. $\square$

**Part (b) (Strictly Overcomplete + Arbitrarily Overparameterized Reversal at Any Fixed $\alpha \in (0, 2)$).** *Fix $n = 2 < m = 4$, any $d \ge 4$, and any fixed $\alpha \in (0, 2)$. There exist explicit $\varepsilon = \varepsilon(d, \alpha) \in (0, 1 - 1/\sqrt{2})$, $S \in (0, 1)$, and $t > 0$ such that the unit-norm dictionary $W_t = [(\cos t, -\sin t), (\cos t, \sin t), (\sin t, \cos t), (-\sin t, \cos t)] \in \mathbb{R}^{2 \times 4}$ satisfies $\mu(W_t) = \cos(2t) < 1 = \mu(W'^{(2)})$, $\mathrm{REC}_S(W_t; d, \alpha, \varepsilon) = 0$, and $\mathrm{REC}_S(W'^{(2)}; d, \alpha, \varepsilon) = 1$.*

*Proof.* First consider the duplicate limit $W_0 = [e_1, e_1, e_2, e_2]$ and any $D \in \mathcal{B}_{2, d}$ that $\varepsilon$-recovers $W_0$. Rescaling every nonzero column of $D$ outward to unit length gives $D^{\mathrm{u}} \in \mathcal{B}_{2, d}$ with $f_\alpha(y; D^{\mathrm{u}}) \le f_\alpha(y; D)$ everywhere (replacing $a_j$ by $\|D_j\|_2 a_j$ preserves $D a$ and shrinks $\alpha \|a\|_1$). Because $D^{\mathrm{u}}$ $\varepsilon$-recovers $W_0$, there exist four distinct indices $j_1, j_2, j_3, j_4$ with $\|D^{\mathrm{u}}_{j_1} - e_1\|_2, \|D^{\mathrm{u}}_{j_2} - e_1\|_2, \|D^{\mathrm{u}}_{j_3} - e_2\|_2 \le \sqrt{2\varepsilon}$.

Form $D^{\mathrm{mid}}$ by replacing column $j_1$ with $e_1$, column $j_3$ with $e_2$, and zeroing column $j_2$. Then:
- On every single-axis event ($x_3 = x_4 = 0$ or $x_1 = x_2 = 0$), $W_0 x$ lies along $\mathbb{R}_{\ge 0} e_1$ or $\mathbb{R}_{\ge 0} e_2$, where $D^{\mathrm{mid}}$ contains $e_1, e_2$ and hence attains the universal lower bound $\ell_{\mathrm{ball}}(\alpha, \|W_0 x\|_2) \le f_\alpha(W_0 x; D^{\mathrm{u}})$ — **zero penalty on all axis events**.
- On every cross-axis event ($x_1 + x_2 > 0$ and $x_3 + x_4 > 0$, total probability $(1 - S^2)^2$), transferring optimal code weights $(a^*_{j_1} + a^*_{j_2}) \mapsto e_1$ and $a^*_{j_3} \mapsto e_2$ keeps $\|a\|_1$ unchanged and perturbs $D^{\mathrm{u}} a^*$ by at most $\|a^*\|_1 \sqrt{2\varepsilon} \le \frac{8}{\alpha}\sqrt{2\varepsilon}$ (since $\|W_0 x\|_2^2 \le 8$), yielding $f_\alpha(W_0 x; D^{\mathrm{mid}}) - f_\alpha(W_0 x; D^{\mathrm{u}}) \le C(\alpha)\sqrt{\varepsilon}$ pointwise for an explicit $C(\alpha) = \frac{16\sqrt{2}}{\alpha}(2\sqrt{2} + \frac{8}{\alpha})$.

Next, by the rational-slope pigeonhole construction of Theorem 3 applied to the $d - 1$ remaining columns of $D^{\mathrm{mid}}$ on $[\frac{1}{2}, 1]$, there is a unit vector $v_{\mathrm{new}}$ separated from all $d - 1$ columns by $\langle v_{\mathrm{new}}, D^{\mathrm{mid}}_j \rangle \le 1 - \eta^2$ ($\eta = \frac{1}{24 d}$). Insert $v_{\mathrm{new}}$ into the zeroed slot $j_2$ to obtain $D_{\mathrm{new}} \in \mathcal{B}_{2, d}$. On the 2-active cross event $\{x_1 > 0, x_3 > 0, x_2 = x_4 = 0\}$ (probability $S^2(1-S)^2 \ge \frac{S^2}{4}(1-S^2)^2$), the square box of half-width $\rho = \frac{\alpha \eta^2}{16}$ around $y_0 = \frac{\alpha}{2}(1 + \frac{\eta^2}{2}) v_{\mathrm{new}}$ lies completely inside $[0, 1]^2$ (since $\frac{\alpha}{2} < 1$ and $v_{\mathrm{new}, k} < 0.90$), yielding a decrease in $J_{W_0, S, \alpha}$ of at least $S^2(1-S)^2 c_\alpha d^{-8}$ with $c_\alpha = \frac{\alpha^4}{16 \cdot 256 \cdot 24^8} > 0$.

Notice that $(1 - S^2)^2$ cancels completely: for any $S \ge \frac{1}{2}$, choosing $\varepsilon = \varepsilon(d, \alpha) > 0$ so that $C(\alpha)\sqrt{\varepsilon} \le \frac{1}{32} c_\alpha d^{-8}$ (independent of $S$!) gives
$$J_{W_0, S, \alpha}(D) - J_{W_0, S, \alpha}(D_{\mathrm{new}}) \;\ge\; \frac{1}{32}(1 - S^2)^2 c_\alpha d^{-8}.$$
Now choose $S \in [\frac{1}{2}, 1)$ satisfying Part (a) so that $\mathrm{REC}_S(W'^{(2)}; d, \alpha, \varepsilon) = 1$. Finally, since $f_\alpha(y; D)$ is uniformly Lipschitz in $y$ over $D \in \mathcal{B}_{2, d}$ on $\|y\|_2 \le 2\sqrt{2}$, taking $t > 0$ sufficiently small makes $|J_{W_t, S, \alpha}(D') - J_{W_0, S, \alpha}(D')| < \frac{1}{128}(1 - S^2)^2 c_\alpha d^{-8}$ uniformly over $D' \in \mathcal{B}_{2, d}$, yielding $J_{W_t, S, \alpha}(D_{\mathrm{new}}) < J_{W_t, S, \alpha}(D)$ and hence $\mathrm{REC}_S(W_t; d, \alpha, \varepsilon) = 0$. $\square$

---

### Theorem 5 (Simultaneous Refutation of Coherence $\mu$ and Signed Coherence $\mu_+$ in $(3, 4, 4)$)
*In $\mathbb{R}^{3 \times 4}$ (the minimal dimension where four unit vectors can have strictly negative signed coherence $\mu_+ < 0$), define the 3-fold rotationally balanced deformed tetrahedron*
$$W_{\mathrm{sim}} = \begin{pmatrix} 0 & \frac{\sqrt{3}}{2} & -\frac{\sqrt{3}}{4} & -\frac{\sqrt{3}}{4} \\ 0 & 0 & \frac{3}{4} & -\frac{3}{4} \\ 1 & -\frac{1}{2} & -\frac{1}{2} & -\frac{1}{2} \end{pmatrix}, \qquad W' = \begin{pmatrix} 1 & -1 & 0 & 0 \\ 0 & 0 & 1 & -1 \\ 0 & 0 & 0 & 0 \end{pmatrix}.$$
*Then:*
1. *Both $W_{\mathrm{sim}}$ and $W'$ have unit-norm columns, with strictly lower unsigned AND signed coherence:*
   $$\mu(W_{\mathrm{sim}}) = \frac{1}{2} < 1 = \mu(W'), \qquad \mu_+(W_{\mathrm{sim}}) = -\frac{1}{8} < 0 = \mu_+(W').$$
2. *At $\alpha = 1$ and $S = \frac{999}{1000}$, $W_{\mathrm{sim}}$ is strictly not a global minimizer of $J_{W_{\mathrm{sim}}, S, 1}$ over $\mathcal{B}_{3, 4}$. Consequently, for all sufficiently small $\varepsilon > 0$ (explicitly, any $\varepsilon$ below the distance from $\operatorname{argmin} J_{W_{\mathrm{sim}}, S, 1}$ to the finite permutation orbit of $W_{\mathrm{sim}}$),*
   $$\mathrm{REC}_{999/1000}(W_{\mathrm{sim}}; 4, 1, \varepsilon) = 0 \qquad \text{and} \qquad \mathrm{REC}_{999/1000}(W'; 4, 1, \varepsilon) = 1.$$

*Proof.*
1. **Gram matrix and exact norm identity.** Direct multiplication gives $\langle W_1, W_j \rangle = -\frac{1}{2}$ for $j \in \{2, 3, 4\}$ and $\langle W_j, W_k \rangle = -\frac{1}{8}$ for $2 \le j < k \le 4$. Thus $\mu(W_{\mathrm{sim}}) = \frac{1}{2}$ and $\mu_+(W_{\mathrm{sim}}) = -\frac{1}{8}$. Setting $y = W_{\mathrm{sim}} x$, its third coordinate is $y_3 = x_1 - \frac{1}{2}(x_2 + x_3 + x_4)$, and direct expansion yields the exact identity
   $$\|W_{\mathrm{sim}} x\|_2^2 \;=\; y_3^2 + \frac{3}{8}\bigl((x_2 - x_3)^2 + (x_2 - x_4)^2 + (x_3 - x_4)^2\bigr).$$
   In particular, for every $x \in [0, 1]^4$, $4(x_2^2 + x_3^2 + x_4^2) - (x_2 x_3 + x_2 x_4 + x_3 x_4) \le 9$ (attained at $(0, 1, 1, 1)$), giving $\|W_{\mathrm{sim}} x\|_2 \le \frac{3}{2}$ everywhere on $[0, 1]^4$ (and $\|W_{\mathrm{sim}} x\|_2 \le 1$ whenever $y_3 \ge 0$).

2. **Finite-angle rotational perturbation of $W_2$.** Let $v_{\mathrm{down}} = (-\frac{1}{2}, 0, -\frac{\sqrt{3}}{2})^\top$, which satisfies $\|v_{\mathrm{down}}\|_2 = 1$ and $\langle W_2, v_{\mathrm{down}} \rangle = 0$. Define $D(\theta) \in \mathcal{B}_{3, 4}$ by replacing column $W_2$ with $\cos\theta\, W_2 + \sin\theta\, v_{\mathrm{down}}$ and keeping the other three columns fixed. Testing the optimal code $a^*(W_{\mathrm{sim}} x)$ of $W_{\mathrm{sim}}$ in $D(\theta)$ with residual $r^*(x) = W_{\mathrm{sim}} x - W_{\mathrm{sim}} a^*(x)$ gives
   $$J_{W_{\mathrm{sim}}, S, 1}(D(\theta)) - J_{W_{\mathrm{sim}}, S, 1}(W_{\mathrm{sim}}) \;\le\; -2 A \sin\theta + B(1 - \cos\theta),$$
   where $A = \mathbb{E}[a^*_2(x)\langle r^*(x), v_{\mathrm{down}} \rangle]$ and $B = 2\mathbb{E}[a^*_2(x)\langle r^*(x), W_2 \rangle + a^*_2(x)^2] < \infty$. Thus $A > 0$ implies $J(D(\theta)) < J(W_{\mathrm{sim}})$ for all sufficiently small $\theta > 0$.

3. **Exact 2-sparse force evaluation.** On single-feature events, $r^*(x)$ is parallel to the single active column, so $a^*_2(x)\langle r^*(x), v_{\mathrm{down}} \rangle = 0$. On any 2-feature event $\{2, k\}$ ($k \in \{1, 3, 4\}$) with inner product $\rho = \langle W_2, W_k \rangle < 0$, let $(a^*_2, a^*_k)$ be the optimal 2-atom code for $y = x_2 W_2 + x_k W_k$ at $\alpha = 1$. Because $x_2 - a^*_2 \ge 0$ and $x_k - a^*_k \ge 0$ everywhere and all off-diagonal entries of $W_{\mathrm{sim}}^\top W_{\mathrm{sim}}$ are negative, $\langle (x_2 - a^*_2) W_2 + (x_k - a^*_k) W_k, W_j \rangle \le 0 < \frac{1}{2}$ for both $j \notin \{2, k\}$, so by KKT the 2-atom code is globally optimal for all four columns of $W_{\mathrm{sim}}$. Moreover $\langle r^*, v_{\mathrm{down}} \rangle = (x_k - a^*_k)\langle W_k, v_{\mathrm{down}} \rangle$, so the conditional expectation on event $\{2, k\}$ is $\langle W_k, v_{\mathrm{down}} \rangle\,\gamma(1, \rho)$, where
   $$\gamma(1, \rho) := \iint_{[0,1]^2} a^*_2(u, v)\,(v - a^*_k(u, v))\, du\, dv.$$
   The 2-active threshold is $c(\rho) = \frac{1}{2(1 + \rho)}$. Exact polynomial integration over the 1-active region $\{v \le \min(1, c(\rho)),\; u \ge \frac{1}{2} - \rho v\}$ and the 2-active square $[c(\rho), 1]^2$ yields
   $$\gamma\!\Bigl(1, -\frac{1}{2}\Bigr) = \frac{1}{96}, \qquad \gamma\!\Bigl(1, -\frac{1}{8}\Bigr) = \frac{241}{14406} + \frac{54}{2401} = \frac{565}{14406}.$$
   Since $\langle W_1, v_{\mathrm{down}} \rangle = -\frac{\sqrt{3}}{2}$ and $\langle W_3, v_{\mathrm{down}} \rangle = \langle W_4, v_{\mathrm{down}} \rangle = \frac{3\sqrt{3}}{8}$, the total 2-sparse force coefficient is
   $$F_{\mathrm{down}} = -\frac{\sqrt{3}}{2}\cdot\frac{1}{96} + 2\cdot\frac{3\sqrt{3}}{8}\cdot\frac{565}{14406} = \frac{11159\sqrt{3}}{460992} \approx 0.04192688 > 0.$$

4. **Remainder bound and exact $0$-recovery of $W'$.** On every 3- or 4-feature event (combined probability $4 S(1-S)^3 + (1-S)^4 \le 4(1-S)^3$), $\|W_{\mathrm{sim}} x\|_2 \le \frac{3}{2}$ implies $\|r^*(x)\|_2 \le \frac{3}{2}$ and $a^*_2(x) \le \|a^*(x)\|_1 \le \|W_{\mathrm{sim}} x\|_2^2 \le \frac{9}{4}$, so $|a^*_2(x)\langle r^*(x), v_{\mathrm{down}} \rangle| \le \frac{27}{8}$. Hence
   $$A \;\ge\; S^2(1 - S)^2 F_{\mathrm{down}} - 4(1 - S)^3 \cdot \frac{27}{8} \;=\; S^2(1 - S)^2 \frac{11159\sqrt{3}}{460992} - \frac{27}{2}(1 - S)^3.$$
   At $S = \frac{999}{1000}$, the main term exceeds $4.18 \times 10^{-8}$ while the remainder is $1.35 \times 10^{-8}$, giving $A > 2.83 \times 10^{-8} > 0$. Therefore $W_{\mathrm{sim}} \notin \operatorname{argmin} J_{W_{\mathrm{sim}}, S, 1}$. By compactness of $\mathcal{B}_{3, 4}$, continuity of $J$, and the fact that any column of norm $< 1$ can be scaled outward without increasing $J$ (with columns of norm $\le \frac{1}{2}$ strictly suboptimal on solo events), $\operatorname{argmin} J_{W_{\mathrm{sim}}, S, 1}$ is bounded away from the finite permutation orbit of $W_{\mathrm{sim}}$, so $\mathrm{REC}_{999/1000}(W_{\mathrm{sim}}; 4, 1, \varepsilon) = 0$ for all sufficiently small $\varepsilon > 0$.

   Finally, we prove that $W' = [\pm e_1, \pm e_2] \in \mathbb{R}^{3 \times 4}$ has **exact $0$-recovery** at $(S, \alpha) = (\frac{999}{1000}, 1)$, so $\mathrm{REC}_{999/1000}(W'; 4, 1, \varepsilon) = 1$ for every $\varepsilon \in (0, 1)$. Let $D \in \mathcal{B}_{3, 4}$ be a global minimizer of $J_{W', S, 1}$. By Theorem 4(a) at $\varepsilon_0 = \frac{1}{8}$ (where $\Delta_{\mathrm{1D}}(1, \frac{1}{8}) = \frac{127}{8232}$ and $1 - S = \frac{1}{1000} < \frac{S^3 \Delta_{\mathrm{1D}}(1, 1/8)}{12} \approx 0.001282$), after permuting columns we have $\langle D_i, W'_i \rangle \ge \frac{7}{8}$ for all $i \in \{1, 2, 3, 4\}$. Projecting each $D_i$ onto $\operatorname{span}(e_1, e_2)$ and scaling to unit norm cannot increase $f_1(W' x; D)$ anywhere and strictly reduces $J$ on solo events whenever $D_{i, 3} \ne 0$ or $\|D_i\|_2 < 1$; thus $D_1 = (\cos\theta_1, \sin\theta_1, 0)^\top$, $D_2 = (-\cos\theta_2, \sin\theta_2, 0)^\top$, $D_3 = (\sin\theta_3, \cos\theta_3, 0)^\top$, $D_4 = (\sin\theta_4, -\cos\theta_4, 0)^\top$ with $|\theta_i| \le \arccos\frac{7}{8}$ and $e_i := 1 - \cos\theta_i \in [0, \frac{1}{8}]$. On every axis event ($t = 0$ or $s = 0$ where $t = x_1 - x_2$, $s = x_3 - x_4$), $W'$ attains $\ell_{\mathrm{ball}}(1, \|y\|_2)$ pointwise, and on each solo event $\{x_i > 0, x_{j \ne i} = 0\}$ (probability $S^3(1 - S)$), $D$ pays deficit at least $\Delta_{\mathrm{1D}}(1, e_i) \ge \frac{1}{24}(1 - (1 - e_i)^3) \ge \frac{7}{64} e_i$. On the four open quadrants ($t \ne 0, s \ne 0$, each of probability $\frac{1}{4}(1 - S^2)^2 \le (1 - S)^2$ with identical marginal law under sign flips $(t, s) \mapsto (\pm t, \pm s)$), say Quadrant I ($t, s \in (0, 1]$), the opposite atoms $D_2, D_4$ satisfy $\langle y, D_2 \rangle, \langle y, D_4 \rangle \le \frac{\sqrt{15}}{8} < \frac{1}{2}$, so only $D_1, D_3$ can be active. Set $B = \bigl(\begin{smallmatrix}\cos\theta_1 & \sin\theta_1 \\ \sin\theta_3 & \cos\theta_3\end{smallmatrix}\bigr) = I + E$, which has $\det B = \cos(\theta_1 + \theta_3) \ge 2(\frac{7}{8})^2 - 1 = \frac{17}{32} > \frac{1}{2}$, $\|B^{-1}\|_2 \le \frac{\|B\|_F}{\det B} < 3$, and $\|E\|_F^2 = 2(e_1 + e_3)$. Taking $u = B^{-1} u_0 \in C_1(D_1, D_3)$ where $u_0 = (\min(t, \frac{1}{2}), \min(s, \frac{1}{2}))^\top$ in Lemma 1.1 and expanding $B^{-1} - I = -E + E^2 B^{-1}$ yields
   $$f_1(y; W') - f_1(y; D) \;\le\; 2\langle y - u_0, E u_0 \rangle - 2\langle y - u_0, E^2 B^{-1} u_0 \rangle + \|(B^{-1} - I) u_0\|_2^2.$$
   Averaging over the four sign-flipped quadrants cancels every off-diagonal $\sin\theta_i$ term in $2\langle y - u_0, E u_0 \rangle$ identically pointwise, while the diagonal $(\cos\theta_i - 1)$ terms are nonpositive. Since $\|u_0\|_2, \|y - u_0\|_2 \le \frac{1}{\sqrt{2}}$, the remaining quadratic terms satisfy $2|\langle y - u_0, E^2 B^{-1} u_0 \rangle| + \|(B^{-1} - I) u_0\|_2^2 \le (3 + \frac{9}{2})\|E\|_F^2 = 15(e_1 + e_3)$. Summing over all four quadrants (each atom appears in two quadrants) gives
   $$J_{W', S, 1}(D) - J_{W', S, 1}(W') \;\ge\; \Bigl(\frac{7}{64} S^3(1 - S) - 30(1 - S)^2\Bigr)\sum_{i=1}^4 (1 - \cos\theta_i).$$
   At $S = \frac{999}{1000}$, $\frac{7}{64} S^3(1 - S) > 1.09 \times 10^{-4} > 3.0 \times 10^{-5} = 30(1 - S)^2$, forcing $\theta_1 = \theta_2 = \theta_3 = \theta_4 = 0$ identically. $\square$

---

## 3. Summary of Lean 4.33.0 Kernel Verification and Remaining Open Frontier

| Result | Parameters | Witness Pair ($W$ vs. $W'$) | Coherence Comparison | Verification |
| --- | --- | --- | --- | --- |
| **Theorem 1** | All $n \ge 1, d \ge 2, S \in (0,1), \alpha \in (0,2), \varepsilon \in (0,1)$ | $W' = [e_1, -e_1]$ | $\mu(W') = 1$ (exact $0$-recovery) | End-to-end Lean 4.33.0 (`REC_antipodal_pair`) |
| **Theorem 2** | $(2, 2, 2)$, all $S \in (0,1)$, $\varepsilon = \frac{1}{25}$, $\alpha = 2 - \delta(S)$ | $[e_1, e_2]$ vs. $[e_1, -e_1]$ | $\mu = 0 < 1$ | End-to-end Lean 4.33.0 (`mais_o46_minimal_macroscopic`, `mais_o46_affirmative`) |
| **Theorem 3** | $(2, 2, d)$, **all $d \ge 2$**, all $S \in (0,1)$, explicit $\varepsilon(d), \alpha(d, S)$ | $[e_1, e_2]$ vs. $[e_1, -e_1]$ | $\mu = 0 < 1$ | End-to-end Lean 4.33.0 (`mais_o46_all_overparameterized`) |
| **Theorem 4(a)** | All $n \ge 1, m = 2n$, **all $d \ge 2n$**, all $\alpha \in (0,2), \varepsilon \in (0, 1 - 1/\sqrt{2})$ | $W'^{(n)} = [\pm e_1, \dots, \pm e_n]$ | $\mu = 1, \mu_+ = 0$ | End-to-end Lean 4.33.0 for $m = 4$, all $n \ge 2, d \ge 4$ (`REC_antipodal_cross_all_d`) + prose proof for all $n$ |
| **Theorem 4(b)** | $(2, 4, d)$, **all $d \ge 4$**, **any fixed $\alpha \in (0, 2)$** | $W_t$ vs. $[\pm e_1, \pm e_2]$ | $\mu = \cos(2t) < 1$ | Prose proof + `verify_o46.py` |
| **Theorem 5** | $(3, 4, 4)$, $S = \frac{999}{1000}$, $\alpha = 1$, small $\varepsilon > 0$ | $W_{\mathrm{sim}}$ vs. $[\pm e_1, \pm e_2]$ | $\mu = \frac{1}{2} < 1$, $\mu_+ = -\frac{1}{8} < 0$ | Lean 4.33.0 algebraic/integral core (`W_sim_*`) + prose proof + `verify_o46.py` |

**Honest open frontier.** Two extensions remain open for future work:
1. Proving a macroscopic-$\varepsilon$ reversal in strictly overcomplete $n < m$ at a fixed small penalty $\alpha$ (far from $\alpha \uparrow 2$) with a Welch-optimal low-coherence witness such as $W_{\mathrm{fan4}} = [u_0, u_{\pi/4}, u_{\pi/2}, u_{3\pi/4}]$ ($\mu = 1/\sqrt{2}$). Numerical optimization confirms a $13.9^\circ$ deflection ($\varepsilon \approx 0.0294$) at $(S, \alpha) = (0.5, 0.5)$ and $13.1^\circ$ ($\varepsilon \approx 0.0262$) at $(S, \alpha) = (0.7, 1.0)$ while $W' = [\pm e_1, \pm e_2]$ retains exact $0$-recovery; a rigorous proof would require an exact moderate-$S$ global optimality certificate for $W'$ (closely tied to MAIS-O45(1)).
2. Amortized-encoder (ReLU affine encoder) variants of $\mathrm{REC}_S$.
