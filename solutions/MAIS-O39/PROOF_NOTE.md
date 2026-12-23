# MAIS-O39: Complete Resolution of the Amortized Dictionary Gap

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Problem.** [MAIS-O39](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O39.md) (Problem 4.9 of MAIS-A3): Compare the exact-coding minimizer set $\mathcal{M}_F = \operatorname{argmin}_{U_{n,M}} F_\lambda$ with the amortized-coding limit-minimizer set $\mathcal{A}_G$ (dictionaries $\Psi \in U_{n,M}$ realized as limits of minimizing sequences $(\Psi_r, W_r, b_r)$ of $G_\lambda$), settle attainment of $G_\lambda$, decide whether $(C'\lambda)$-recovery holds for $\mathcal{A}_G$ under the hypotheses of Conjecture 4.4 (`MAIS-O36`), and determine whether amortization can create a live $(\varepsilon,\delta)$-merge absent from $\mathcal{M}_F$.

---

## Summary of Main Results

All three clauses of Problem 4.9 are resolved unconditionally, with machine-checked Lean 4.33.0 verification (`MAIS_O39.lean`, `lake env lean --trust=0`, zero proof holes, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only) and independent symbolic/numerical checks (`verify.py`).

1. **Attainment dichotomy — including non-attainment for compactly supported $\nu = \mathrm{Unif}[1, 2]$ (Theorems 1–2):**
   - **Positive (Theorem 1):** $G_\lambda$ attains its global infimum on $U_{n,M} \times \mathbb{R}^{M \times n} \times \mathbb{R}^M$ (and every $\Psi \in \mathcal{A}_G$ admits a finite attaining encoder) whenever (a) $M = 1$, where $g_\lambda = F_\lambda$ and $\mathcal{A}_G = \mathcal{M}_F$; (b) no closed half-space has probability $1$ (in particular, for every noisy superposition model $\sigma > 0$); or (c) $\sigma = 0$ and $\operatorname{supp}(\nu)$ is finite (via Minkowski–Weyl closedness of linear images of polyhedral cones).
   - **Negative even for $\nu = \mathrm{Unif}[1, 2]$ bounded away from zero (Theorem 2):** On an explicit 3-dimensional model ($n = 3, m = 4, M = 2, \lambda = \tfrac{1}{2}, \sigma = 0, \nu = \mathrm{Unif}[1, 2]$), $\mathcal{M}_F = \mathcal{A}_G = \{[v_1, v_2]\}$ uniquely up to column permutation with $F_{1/2}([v_1, v_2]) = \frac{75007}{120000}$ and $\inf G_{1/2} = \min F_{1/2}$, witnessed by an explicit encoder sequence with exact $O(r^{-2})$ excess vanishing as $r \to \infty$, yet **no** finite $(\Psi, W, b)$ attains $\inf G_{1/2}$. In particular, compact support of $\nu$ strictly bounded away from $0$ does not guarantee attainment.

2. **Negative resolution of Part (1) with $\Omega(\sqrt{n})$ first-order blowup for all $d \ge 4$ (Theorem 3):**
   - The answer to Part (1) is **No**, uniformly over all constants $c, C' > 0$. For every $c > 0$ and every $d \ge d_0(c) \ge 4$, the block-diagonal superposition model ($n = d^2$, $m = M = d^2 + d > n$, $\mu(\Phi) = d^{-1/2}$, $p = d^{-2}$, $\nu = \mathrm{Unif}[1, 2]$, $\sigma = 0$) satisfies all hypotheses of Conjecture 4.4 (`MAIS-O36`).
   - Summing the two-branch ReLU obstruction across all $d + 1$ disjoint solo events of a regular $d$-simplex block yields the sharp lower bound
     $$\mathbb{E}\big[\|c^{(0)}(y^{(0)})\|_1\big] \;\ge\; \min\!\left(d,\; \left(\frac{3}{4}d^2 + d\right)(d+1)\,p(1-p)^d\right),$$
     which exceeds the exact-reconstruction signed-coordinate upper bound $\mathbb{E}[\|y\|_1] \le \frac{3}{2} + \frac{3}{\sqrt{d}} - \frac{3}{2d}$ for **every $d \ge 4$** and produces an $\Omega(\sqrt{n})$ multiplicative blowup as $d \to \infty$. The gap persists at the density scale $p = c_1 / (d\sqrt{\log d})$ outside the joint hypotheses, as quantified below.
   - Consequently, for every $d \ge d_0(c)$ there exist $\varepsilon_*(d) > 0$ and $\lambda_0(d) \in (0, c)$ such that for all $\lambda \in (0, \lambda_0(d))$, **no** $\Psi \in \mathcal{A}_{G_\lambda}$ even $\varepsilon_*(d)$-recovers $\Phi$.

3. **Positive resolution of Part (2) at explicit finite $\lambda$, with non-degenerate bisector merge and noise stability (Theorem 4):**
   - On an explicit 5-dimensional, 6-feature, 11-point superposition model ($n = 5$, $m = M = 6$, $\nu = \delta_1$, $\sigma = 0$), for **every** $\lambda \in (0, 10^{-8}]$ (explicit threshold, no compactness limit):
     - $G_\lambda$ attains its global minimum;
     - **No** $\Psi \in \mathcal{M}_{F_\lambda}$ contains a $(0.10, 0.20)$-merge of any pair of features (every $\Psi \in \mathcal{M}_{F_\lambda}$ pins five atoms within $30\tau$ of $e_1, \dots, e_5$ and the sixth within $0.20$ of $v_4$, staying distance $> 0.35$ from every non-containing two-feature plane);
     - **Every** $\Psi \in \mathcal{A}_{G_\lambda}$ contains a **live** (under exact coding $F_\lambda$) $(0.02, 0.20)$-merge — hence $(0.10, 0.20)$-merge — of features $(v_5, v_6)$, pinned within $0.014$ of the exact pair bisector $w_{56} = (e_4 + e_5)/\sqrt{2}$, with liveness gap $> 0.25\,\lambda\tau$.
   - **Noise stability (Corollary 4.1):** For every fixed $\lambda \in (0, 10^{-8}]$, the strict separation persists for all sufficiently small positive noise levels $\sigma \in (0, \sigma_0(\lambda))$, where attainment of $G_\lambda$ holds unconditionally by Theorem 1.

---

## 1. Definitions and Notation

We adopt the exact notation of MAIS-A3 (Definitions 2.1, 2.2, 4.1, 4.2 and Section 2.4).
- $U_{n,M} = \{\Psi = [u_1, \dots, u_M] \in \mathbb{R}^{n \times M} : \|u_j\| = 1\;\forall j \in [M]\}$ is the compact manifold of unit-column dictionaries. The coherence of $\Phi = [v_1, \dots, v_m] \in U_{n,m}$ is $\mu(\Phi) = \max_{1 \le i < j \le m} |\langle v_i, v_j \rangle|$.
- A superposition model $\mathcal{S} = (\Phi, \pi, \nu, \sigma)$ generates $y = \sum_{i \in S} x_i v_i + \xi$, with $S \sim \pi$ on $2^{[m]}$, independent $x_i \sim \nu$ on $(0, \infty)$ with finite second moment, and independent $\xi \sim \mathcal{N}(0, \sigma^2 I_n)$.
- For $\lambda > 0$ and $\Psi \in U_{n,M}$:
  $$\ell_\lambda(y, \Psi) = \min_{z \in \mathbb{R}_{\ge 0}^M} \left[\frac{1}{2}\|y - \Psi z\|^2 + \lambda\|z\|_1\right], \qquad F_\lambda(\Psi) = \mathbb{E}[\ell_\lambda(y, \Psi)],$$
  $$G_\lambda(\Psi, W, b) = \mathbb{E}\left[\frac{1}{2}\|y - \Psi\,c(y)\|^2 + \lambda\|c(y)\|_1\right], \qquad c(y) = \mathrm{ReLU}(Wy + b),$$
  $$g_\lambda(\Psi) = \inf_{W \in \mathbb{R}^{M \times n},\, b \in \mathbb{R}^M} G_\lambda(\Psi, W, b).$$
- $\mathcal{M}_F = \operatorname{argmin}_{U_{n,M}} F_\lambda$, and $\mathcal{A}_G$ is the set of $\Psi \in U_{n,M}$ for which some minimizing sequence $(\Psi_r, W_r, b_r)$ of $G_\lambda$ has $\Psi_r \to \Psi$. Always $F_\lambda(\Psi) \le g_\lambda(\Psi)$ and $\min F_\lambda \le \inf G_\lambda$.
- $\Psi$ **$\varepsilon$-recovers** $\Phi$ if some injection $\tau : [m] \to [M]$ satisfies $\langle u_{\tau(i)}, v_i \rangle \ge 1 - \varepsilon$ for all $i \in [m]$.
- Atom $u_j$ of $\Psi$ is **live** if $\mathbb{P}(z_j > 0 \text{ for some minimizer } z \text{ of } \ell_\lambda(y, \Psi)) > 0$ (judged by exact coding for all $\Psi$). A live atom $u_j$ is an **$(\varepsilon, \delta)$-merge** of $i \neq i'$ if there exist $\alpha, \beta \ge \delta$ with $\|u_j - \alpha v_i - \beta v_{i'}\| \le \varepsilon$ while $\langle u_j, v_i \rangle \le 1 - \delta$ and $\langle u_j, v_{i'} \rangle \le 1 - \delta$.
- **Prior work:** Issue #48 of `Math-for-AI-Safety/MAIS` contains a Lean-checked 2D six-point hexagon example for Part (2) (where the merge is realized as a tilt because the three features positively span $\mathbb{R}^2$) and a subsequent candidate comment covering attainment with $\nu = \mathrm{Unif}(0, 2]$, a Part (1) refutation at $d \ge 25$ (prose only), and a 5D Part (2) construction (prose only for the separation, non-constructive $\lambda \to 0^+$). We strictly strengthen all three pillars: compactly supported $\nu = \mathrm{Unif}[1, 2]$ non-attainment with $O(r^{-2})$ excess; a $(d+1)\times$ stronger simplex lower bound giving $\Omega(\sqrt{n})$ blowup for all $d \ge 4$ and reaching the high-density boundary $p = c_1 / (d\sqrt{\log d})$; an explicit finite-$\lambda$ ($\lambda \in (0, 10^{-8}]$) proof of the 5D non-degenerate bisector merge with tiny-noise stability; and Lean 4.33.0 formalization covering all three pillars.
- **Bibliographic note:** OpenReview confirms that the ICLR 2026 paper *The Price of Amortized Inference in Sparse Autoencoders* is authored by Wenjie Sun, Di Wang, and Lijie Hu.

---

## 2. Pillar 1: Attainment Dichotomy and Non-Attainment for $\nu = \mathrm{Unif}[1, 2]$

### Lemma 2.1 (Positive-$\lambda$ radial and LP-duality lower bounds)
Let $\Psi = [u_1, \dots, u_M] \in U_{n,M}$, $y \in \mathbb{R}^n$, $z \in \mathbb{R}_{\ge 0}^M$, and $\lambda > 0$.
1. *(Dual bound.)* For any $h \in \mathbb{R}^n$ with $\langle h, u_j \rangle \le 1$ for all $j \in [M]$,
   $$\frac{1}{2}\|y - \Psi z\|^2 + \lambda\|z\|_1 \;\ge\; \lambda\langle h, y \rangle - \frac{1}{2}\lambda^2\|h\|^2.$$
2. *(Radial $\rho$-bound.)* Write $y = x\hat{y}$ with $\|\hat{y}\| = 1$, $x \ge 0$, and let $\rho = \max_{j} \langle \hat{y}, u_j \rangle$. Set $\psi_\mu(x) = \frac{1}{2}x^2$ if $x \le \mu$ and $\mu x - \frac{1}{2}\mu^2$ if $x > \mu$. Then $\ell_\lambda(x\hat{y}, \Psi) \ge \frac{1}{2}x^2$ if $\rho \le 0$, and $\ell_\lambda(x\hat{y}, \Psi) \ge \psi_{\lambda/\rho}(x)$ if $\rho > 0$. In particular, for $\lambda = \frac{1}{2}$ and every $x \in [1, 2]$,
   $$\ell_{1/2}(x\hat{y}, \Psi) - \left(\frac{1}{2}x - \frac{1}{8}\right) \;\ge\; \frac{1}{8}\min(1, 1 - \rho).$$

*Proof.*
(1) Setting $r = y - \Psi z$, we have $\|z\|_1 \ge \langle h, \Psi z \rangle = \langle h, y \rangle - \langle h, r \rangle$, hence $\frac{1}{2}\|r\|^2 + \lambda\|z\|_1 \ge \lambda\langle h, y \rangle + \frac{1}{2}\|r - \lambda h\|^2 - \frac{1}{2}\lambda^2\|h\|^2 \ge \lambda\langle h, y \rangle - \frac{1}{2}\lambda^2\|h\|^2$.
(2) Let $t = \|z\|_1 \ge 0$ and $s = \langle \hat{y}, \Psi z \rangle \le \rho t$. Then $\frac{1}{2}\|x\hat{y} - \Psi z\|^2 + \lambda t \ge \frac{1}{2}(x - s)^2 + \lambda t$. Whenever $s \le 0$ (which holds automatically if $\rho \le 0$), since $x \ge 0$ and $\lambda t \ge 0$ we get $\frac{1}{2}(x - s)^2 + \lambda t \ge \frac{1}{2}x^2$, and for $\rho > 0$ we have $\frac{1}{2}x^2 \ge \psi_{\lambda/\rho}(x)$ because $\frac{1}{2}x^2 - \psi_\mu(x) = \frac{1}{2}\max(0, x - \mu)^2 \ge 0$. When $\rho > 0$ and $s \ge 0$, we have $t \ge s/\rho$, hence $\frac{1}{2}(x - s)^2 + \lambda t \ge \frac{1}{2}(x - s)^2 + (\lambda/\rho)s \ge \min_{u \ge 0}\!\left[\frac{1}{2}(x - u)^2 + (\lambda/\rho)u\right] = \psi_{\lambda/\rho}(x)$ (attained at $u = \max(0, x - \lambda/\rho)$). At $\lambda = \frac{1}{2}$ and $x \in [1, 2]$, checking $\rho \le 0$, $0 < \rho \le \frac{1}{2}$, and $\frac{1}{2} < \rho \le 1$ (where $1/\rho - 1 \ge 1 - \rho$ and $x - \frac{1}{4}(1/\rho + 1) \ge \frac{1}{4}$) yields the $\frac{1}{8}\min(1, 1 - \rho)$ gap. (Verified in Lean: `pos_lambda_dual_bound`, `radial_rho_lower_bound`, `radial_gap_half`.) $\square$

### Theorem 1 (Attainment regimes for $G_\lambda$)
Let $\mathcal{S} = (\Phi, \pi, \nu, \sigma)$ be a superposition model, $M \ge 1$, and $\lambda > 0$. Then $G_\lambda$ attains its global minimum on $U_{n,M} \times \mathbb{R}^{M \times n} \times \mathbb{R}^M$ (and every $\Psi^* \in \mathcal{A}_G$ admits a finite attaining $(W^*, b^*)$) in each of the following cases:
1. $M = 1$ (in which case $g_\lambda = F_\lambda$ identically and $\mathcal{A}_G = \mathcal{M}_F$).
2. No closed half-space has probability $1$, i.e., $\mathbb{P}(\hat{w}^\top y + \hat{b} > 0) > 0$ for all $(\hat{w}, \hat{b}) \in \mathbb{R}^n \times \mathbb{R}$ with $\hat{w} \neq 0$ (which holds for every model with $\sigma > 0$).
3. $\sigma = 0$ and $\operatorname{supp}(\nu)$ is finite (hence $\operatorname{supp}(y) = \{y_1, \dots, y_K\}$ is finite).

*Proof.*
(1) For $M = 1$ and $\|u_1\| = 1$, $\frac{1}{2}\|y - z u_1\|^2 + \lambda z$ is uniquely minimized over $z \ge 0$ by $z^*(y) = \mathrm{ReLU}(u_1^\top y - \lambda)$ (`softThreshold_isMin`, `softThreshold_value`), realized by $W = u_1^\top, b = -\lambda$. Compactness of $U_{n,1}$ and continuity of $F_\lambda$ give attainment.

(2) Let $(\Psi_r, W_r, b_r)$ be a minimizing sequence with $\Psi_r \to \Psi^*$ and $G_\lambda(\Psi_r, W_r, b_r) \le K < \infty$ (finite since $G_\lambda(\Psi^*, 0, 0) = \frac{1}{2}\mathbb{E}\|y\|^2 < \infty$). For each $j \in [M]$, $\mathbb{E}[\mathrm{ReLU}(w_{r,j}^\top y + b_{r,j})] \le K/\lambda$. Pass to a subsequence so that for each $j$, either $s_{r,j} := \sqrt{\|w_{r,j}\|^2 + b_{r,j}^2}$ stays bounded with $(w_{r,j}, b_{r,j}) \to (w_j^*, b_j^*)$, or $s_{r,j} \to \infty$ with $(w_{r,j}, b_{r,j})/s_{r,j} \to (\hat{w}_j, \hat{b}_j)$ on the unit sphere. In the diverging case, Fatou's lemma and positive homogeneity of $\mathrm{ReLU}$ yield
$$0 \le \mathbb{E}[\mathrm{ReLU}(\hat{w}_j^\top y + \hat{b}_j)] \le \liminf_{r \to \infty} \frac{K}{\lambda s_{r,j}} = 0,$$
so $\hat{w}_j^\top y + \hat{b}_j \le 0$ a.s. By hypothesis, $\hat{w}_j = 0$, hence $\hat{b}_j = -1$, so $w_{r,j}^\top y + b_{r,j} \to -\infty$ and $c_{r,j}(y) \to 0$ pointwise everywhere. Setting $(w_j^*, b_j^*) = (0, 0)$ for diverging $j$ gives $c_r(y) \to \mathrm{ReLU}(W^* y + b^*)$ pointwise; Fatou's lemma on the nonnegative integrand yields $G_\lambda(\Psi^*, W^*, b^*) \le \liminf G_\lambda(\Psi_r, W_r, b_r) = \inf G_\lambda$.

(3) When $\operatorname{supp}(y) = \{y_1, \dots, y_K\}$ with $p_k = \mathbb{P}(y = y_k) > 0$, the code entries satisfy $0 \le c_{r,j}(y_k) \le K_0 / (\lambda p_k)$, so along a subsequence $c_{r,j}(y_k) \to c_j^*(y_k) \ge 0$ for all $j, k$. For fixed $j$, partition $[K] = I_+ \sqcup I_0$ where $I_+ = \{k : c_j^*(y_k) > 0\}$. For all large $r$, $w_{r,j}^\top y_k + b_{r,j} = c_{r,j}(y_k)$ for $k \in I_+$ and $w_{r,j}^\top y_k + b_{r,j} + s_{r,k} = c_{r,j}(y_k)$ with $s_{r,k} = \max(0, -(w_{r,j}^\top y_k + b_{r,j})) \ge 0$ for $k \in I_0$. Thus $(c_{r,j}(y_k))_{k=1}^K$ lies in the linear image of the polyhedral cone $\mathbb{R}^n \times \mathbb{R} \times \mathbb{R}_{\ge 0}^{|I_0|}$, which is closed by Minkowski–Weyl. Hence $(c_j^*(y_k))_{k=1}^K$ is realized by some finite $(w_j^*, b_j^*)$, giving $G_\lambda(\Psi^*, W^*, b^*) = \inf G_\lambda$. $\square$

### Theorem 2 (Explicit non-attainment for compactly supported $\nu = \mathrm{Unif}[1, 2]$)
Consider the superposition model $\mathcal{S} = (\Phi, \pi, \nu, 0)$ with $n = 3$, $m = 4$, $M = 2$, $\lambda = \frac{1}{2}$, $\nu = \mathrm{Unif}[1, 2]$, $\sigma = 0$, columns
$$v_1 = (1, 0, 0)^\top, \qquad v_2 = \left(\frac{4}{5}, \frac{3}{5}, 0\right)^\top, \qquad v_3 = (0, 0, 1)^\top, \qquad v_4 = \left(0, -\frac{\sqrt{3}}{2}, -\frac{1}{2}\right)^\top,$$
and support distribution $\pi(\{1\}) = \pi(\{2\}) = \frac{1-\eta}{2}$, $\pi(\{3, 4\}) = \eta = 10^{-4}$. Let $\Psi^* = [v_1, v_2] \in U_{3, 2}$. Then:
1. $\mathcal{M}_F = \{\Psi^*\}$ uniquely up to column permutation, with $F_{1/2}(\Psi^*) = \frac{75007}{120000}$.
2. $\inf G_{1/2} = F_{1/2}(\Psi^*)$ and $\mathcal{A}_G = \mathcal{M}_F = \{\Psi^*\}$, witnessed by
   $$W_r = \begin{pmatrix} 1 & -4/3 & -r \\ 0 & 5/3 & 0 \end{pmatrix}, \qquad b_r = \begin{pmatrix} -1/2 \\ -1/2 \end{pmatrix},$$
   whose exact excess for every $r \ge 4$ is
   $$G_{1/2}(\Psi^*, W_r, b_r) - F_{1/2}(\Psi^*) \;=\; \frac{\eta\left(\frac{2917}{3456} + \frac{\sqrt{3}}{18}\right)}{r\left(\frac{r}{2} + \frac{2\sqrt{3}}{3}\right)} \;=\; \Theta(r^{-2}) \xrightarrow{\;r \to \infty\;} 0^+.$$
3. **No** finite $(\Psi, W, b) \in U_{3, 2} \times \mathbb{R}^{2 \times 3} \times \mathbb{R}^2$ attains $G_{1/2}(\Psi, W, b) = \inf G_{1/2}$.

*Proof.*
All four columns are unit vectors (`naV_norm`).

*(1) Uniqueness of $\Psi^*$.* On $S = \{1\}$ and $S = \{2\}$, $x \in [1, 2]$ satisfies $x > \frac{1}{2}$ everywhere, so $\Psi^*$ achieves the radial bound $\psi_{1/2}(x) = \frac{1}{2}x - \frac{1}{8}$ with expectation $\int_1^2 (\frac{x}{2} - \frac{1}{8})\,dx = \frac{5}{8}$. On $S = \{3, 4\}$, $y = (0, -\frac{\sqrt{3}}{2}x_4, x_3 - \frac{1}{2}x_4)$ satisfies $\langle y, v_1 \rangle = 0$ and $\langle y, v_2 \rangle = -\frac{3\sqrt{3}}{10}x_4 < 0$, so $z^*(y, \Psi^*) = (0, 0)$ identically and $\mathbb{E}[\frac{1}{2}\|y\|^2 \mid S = \{3, 4\}] = \frac{1}{2}\iint_{[1,2]^2}(x_3^2 - x_3 x_4 + x_4^2)\,dx_3\,dx_4 = \frac{29}{24}$. Thus $F_{1/2}(\Psi^*) = (1 - \eta)\frac{5}{8} + \eta\frac{29}{24} = \frac{75007}{120000}$.

Set $\delta = \frac{3}{20}$. Since $\|v_1 - v_2\| = \frac{\sqrt{10}}{5} > 0.63 > 2\delta$, no single unit vector lies within $\delta$ of both $v_1$ and $v_2$.
- *Inside the $\delta$-ball:* If (up to swap) $\|u_1 - v_1\| \le \delta$ and $\|u_2 - v_2\| \le \delta$, then on $S = \{3, 4\}$ every $y$ satisfies $\|y\|^2 = x_3^2 - x_3 x_4 + x_4^2 \le 4$, so $\|y\| \le 2$. Hence $\langle y, u_1 \rangle \le 2\delta = 0.30 < \frac{1}{2}$ and $\langle y, u_2 \rangle \le -\frac{3\sqrt{3}}{10} + 0.30 < -0.219 < \frac{1}{2}$ (`nonatt_inside_ball_inactive`). Thus $z^*(y, \Psi) = (0, 0)$ identically on $S = \{3, 4\}$, matching $\Psi^*$'s contribution $\frac{29}{24}\eta$. On $S = \{1\}$ and $S = \{2\}$, the radial bound is strict unless $\{u_1, u_2\} = \{v_1, v_2\}$.
- *Outside the $\delta$-ball:* At least one $i \in \{1, 2\}$ satisfies $\rho_i := \max_j \langle v_i, u_j \rangle < 1 - \frac{\delta^2}{2}$. Applying Lemma 2.1(2) on all of $[1, 2]$ gives
  $$F_{1/2}(\Psi) - F_{1/2}(\Psi^*) \;\ge\; \frac{1-\eta}{2}\cdot\frac{\delta^2}{16} - \frac{29}{24}\eta \;=\; \frac{223573}{384000000} \;>\; 0$$
  (`nonatt_outside_ball_margin`). Thus $\mathcal{M}_F = \{\Psi^*\}$.

*(2) Asymptotic attainment.* Direct evaluation of $c_r(y) = \mathrm{ReLU}(W_r y + b_r)$ gives exact codes on $S = \{1\}$ and $S = \{2\}$, and $c_{r,2}(y) = 0$ on $S = \{3, 4\}$. On $S = \{3, 4\}$, writing $t = x_3 - 1 \in [0, 1]$ and $s = 2 - x_4 \in [0, 1]$, we have $x_3 - \frac{1}{2}x_4 = t + \frac{s}{2} \ge 0$ and
$$w_{r,1}^\top y + b_{r,1} = A_0 - r t - \left(\frac{r}{2} + \frac{2\sqrt{3}}{3}\right)s, \qquad A_0 := \frac{4\sqrt{3}}{3} - \frac{1}{2} \approx 1.8094.$$
For $r \ge 4 > 2 A_0$, the positive set is the right triangle $\{t, s \ge 0 : r t + (\frac{r}{2} + \frac{2\sqrt{3}}{3})s \le A_0\} \subset [0, 1]^2$. Substituting $u = rt$, $v = (\frac{r}{2} + \frac{2\sqrt{3}}{3})s$ yields exact excess
$$\frac{\eta}{r\left(\frac{r}{2} + \frac{2\sqrt{3}}{3}\right)}\iint_{u,v\ge 0,\,u+v\le A_0}\left[\frac{1}{2}(A_0 - u - v)^2 + \frac{1}{2}(A_0 - u - v)\right]du\,dv = \frac{\eta\left(\frac{2917}{3456} + \frac{\sqrt{3}}{18}\right)}{r\left(\frac{r}{2} + \frac{2\sqrt{3}}{3}\right)} \to 0^+.$$
Thus $\inf G_{1/2} = \min F_{1/2}$, and continuity of $F_{1/2}$ forces $\mathcal{A}_G \subseteq \mathcal{M}_F = \{\Psi^*\}$, so $\mathcal{A}_G = \{\Psi^*\}$.

*(3) Non-attainment.* Any attaining finite $(\Psi, W, b)$ must satisfy $\Psi = [v_1, v_2]$ (up to swap) and $c_1(y) = \mathrm{ReLU}(w_1^\top y + b_1) = z_1^*(y, \Psi^*)$ a.e., hence everywhere on $\operatorname{supp}(y)$ by continuity. On $S = \{1\}$, $c_1(x_1 v_1) = x_1 - \frac{1}{2}$ for all $x_1 \in [1, 2]$ forces $w_{1,1} = 1$ and $b_1 = -\frac{1}{2}$. On $S = \{2\}$ at $x_2 = 2$, $w_1^\top(2 v_2) + b_1 \le 0$ gives $w_{1,2} \le -\frac{11}{12}$. On $S = \{3, 4\}$ at the corner $(x_3, x_4) = (1, 2)$, $y_* = v_3 + 2 v_4 = (0, -\sqrt{3}, 0)^\top$ gives $-\sqrt{3}\,w_{1,2} - \frac{1}{2} \le 0$, i.e., $w_{1,2} \ge -\frac{1}{2\sqrt{3}} \approx -0.2887$, contradicting $w_{1,2} \le -\frac{11}{12} \approx -0.9167$ (`nonatt_finite_encoder_impossible`). $\square$

---

## 3. Pillar 2: Negative Resolution of Part (1) with $\Omega(\sqrt{n})$ Blowup

### Lemma 3.1 (Sharpened amortized $\ell^1$ lower bound on the regular $d$-simplex)
Let $d \ge 3$ and let $\Phi_0 = [v_1, \dots, v_{d+1}] \in U_{d, d+1}$ be a regular $d$-simplex in $\mathbb{R}^d$ ($\|v_i\| = 1$, $\langle v_i, v_j \rangle = -\frac{1}{d}$ for $i \neq j$, $\sum_{i=1}^{d+1} v_i = 0$). Let $y^{(0)} = \sum_{i \in S_0} x_i v_i$ with $S_0 \sim \mathrm{Bernoulli}(p)^{\otimes (d+1)}$ ($p \in (0, 1)$) and independent $x_i \sim \mathrm{Unif}[1, 2]$. If $W \in \mathbb{R}^{(d+1)\times d}$ and $b \in \mathbb{R}^{d+1}$ satisfy $\Phi_0\,\mathrm{ReLU}(Wy^{(0)} + b) = y^{(0)}$ on $\operatorname{supp}(y^{(0)})$, then $c(y^{(0)}) = \mathrm{ReLU}(Wy^{(0)} + b)$ obeys
$$\mathbb{E}\big[\|c(y^{(0)})\|_1\big] \;\ge\; \min\!\left(d, \; \left(\frac{3}{4}d^2 + d\right)(d+1)\,p(1-p)^d\right).$$

*Proof.*
Because $\Phi_0\Phi_0^\top = \frac{d+1}{d}I_d$ and $\ker(\Phi_0) = \operatorname{span}(\mathbf{1}_{d+1})$, exact reconstruction implies for every $y \in \operatorname{supp}(y^{(0)})$ and every $k \in [d+1]$ (`simplex_kernel_decomp`):
$$c_k(y) = \frac{d}{d+1} v_k^\top y + \alpha(y), \qquad \alpha(y) := \frac{1}{d+1}\|c(y)\|_1 \ge \max_{1 \le j \le d+1}\left(-\frac{d}{d+1} v_j^\top y\right) \ge 0.$$
For each $k \in [d+1]$, writing $a_k := w_k - \frac{d}{d+1}v_k$ and $\beta_k := b_k$, the relation $c_k(y) = \max(0, w_k^\top y + b_k)$ yields
$$\alpha(y) = \max\!\left(-\frac{d}{d+1} v_k^\top y, \; a_k^\top y + \beta_k\right).$$
For every $j \neq k$, the point $y^{(j)} := \sum_{i \neq j} 2 v_i = -2 v_j$ belongs to $\operatorname{supp}(y^{(0)})$. At $y^{(j)}$, $c_j(y^{(j)}) \ge 0$ forces $\alpha(y^{(j)}) \ge \frac{2d}{d+1} > 0$, whereas the first branch is $-\frac{d}{d+1}v_k^\top(-2v_j) = -\frac{2}{d+1} < 0$. Hence $-2 a_k^\top v_j + \beta_k \ge \frac{2d}{d+1}$ for all $j \neq k$. Summing over $j \neq k$ using $\sum_{j \neq k}(-v_j) = v_k$ gives (`simplex_relu_antipodal_sum`):
$$2 a_k^\top v_k + d\beta_k \;\ge\; \frac{2d^2}{d+1} \qquad \text{for every } k \in [d+1].$$
Now split into two exhaustive cases:
- *Case 1 ($\exists\, k \in [d+1]$ with $\beta_k \ge \frac{d}{d+1}$).* Since $\alpha(y) \ge a_k^\top y + \beta_k$ everywhere and $\mathbb{E}[y^{(0)}] = \frac{3}{2}p\sum_i v_i = 0$, we obtain $\mathbb{E}[\|c(y^{(0)})\|_1] = (d+1)\mathbb{E}[\alpha(y^{(0)})] \ge (d+1)\beta_k \ge d$.
- *Case 2 ($\beta_k < \frac{d}{d+1}$ for every $k \in [d+1]$).* For every $k \in [d+1]$ and every $x \in [1, 2]$ on the solo ray $S_0 = \{k\}$ ($y^{(0)} = x v_k$), since $d \ge 3$ implies $1 - \frac{dx}{2} \le -\frac{1}{2} < 0$,
  $$(d+1)\alpha(x v_k) \;\ge\; (d+1)\left[\frac{x}{2}(2 a_k^\top v_k + d\beta_k) + \left(1 - \frac{dx}{2}\right)\beta_k\right] \;>\; \frac{d^2}{2}x + d$$
  (`simplex_relu_solo_lower_bound`). Since $\alpha \ge 0$ everywhere and the $d+1$ solo events $\{S_0 = \{k\}\}_{k=1}^{d+1}$ are pairwise disjoint, each of probability $p(1-p)^d$ with $\mathbb{E}[x] = \frac{3}{2}$, summing over all $k = 1, \dots, d+1$ gives
  $$\mathbb{E}\big[\|c(y^{(0)})\|_1\big] \;\ge\; (d+1)\,p(1-p)^d \left(\frac{3}{4}d^2 + d\right). \qquad \square$$

### Theorem 3 (Negative resolution of Part 1 of MAIS-O39)
For every constant $c > 0$, there exists an explicit integer $d_0(c) \ge 4$ (`part1_conj44_admissible`) such that for every $d \ge d_0(c)$, the superposition model $\mathcal{S}_d = (\Phi, \pi, \nu, 0)$ with:
- $n = d^2$, $m = M = d^2 + d > n$, decomposed orthogonally as $\mathbb{R}^n = \mathbb{R}^d_0 \oplus \mathbb{R}^d_1 \oplus \dots \oplus \mathbb{R}^d_{d-1}$;
- $\Phi \in U_{n,m}$ block-diagonal, placing a regular $d$-simplex $\Phi_0 = [v_1, \dots, v_{d+1}]$ in Block $0$ and placing $\{e_{\ell,1}, \dots, e_{\ell,d}, d^{-1/2}\sum_{i=1}^d e_{\ell,i}\}$ in each Block $\ell \in \{1, \dots, d-1\}$;
- $\pi = \mathrm{Bernoulli}(p)^{\otimes m}$ with $p = d^{-2}$, $\nu = \mathrm{Unif}[1, 2]$, $\sigma = 0$;

satisfies all hypotheses of Conjecture 4.4 (`MAIS-O36`) with constant $c$, and yet there exist $\varepsilon_*(d) > 0$ and $\lambda_0(d) \in (0, c)$ such that for every $\lambda \in (0, \lambda_0(d))$, **no** $\Psi \in \mathcal{A}_{G_\lambda}$ $\varepsilon_*(d)$-recovers $\Phi$. Moreover, the first-order amortized $\ell^1$ cost of any recovering sequence blows up by a factor of $\Omega(\sqrt{n})$ relative to $\inf G_\lambda / \lambda$.

*Proof.*
*(Step 1: Conjecture 4.4 admissibility.)* We have $\mu(\Phi) = d^{-1/2}$, $pm = 1 + d^{-1}$, $\mu(pm + \log m) = d^{-1/2}(1 + d^{-1} + \log(d^2 + d)) \to 0$, and $(pm + \log m)/\sqrt{n / \log m} \to 0$; Lean verifies explicit $d_0(c) = \lceil \max(20/c, 4) \rceil^4$ (`part1_conj44_admissible`).

*(Step 2: Non-recovering upper bound.)* Place the $2d$ signed coordinate vectors $\{\pm e_{0,i}\}_{i=1}^d$ in Block $0$ and $\{e_{\ell,i}\}_{i=1}^d$ in each Block $\ell \in \{1, \dots, d-1\}$ to form $\Psi^* \in U_{n,m}$ (total $2d + d(d-1) = d^2 + d = m$ atoms), with ReLU encoder $c_{0,i,\pm}^*(y) = \mathrm{ReLU}(\pm e_{0,i}^\top y)$ and $c_{\ell,i}^*(y) = \mathrm{ReLU}(e_{\ell,i}^\top y) = y_{\ell,i}$. Then $\Psi^* c^*(y) = y$ a.s. with $\|c^*(y)\|_1 = \|y\|_1$, so for all $\lambda > 0$:
$$\inf G_\lambda \;\le\; G_\lambda(\Psi^*, W^*, 0) = \lambda\,\mathbb{E}[\|y\|_1] \;\le\; \lambda\left(\frac{3}{2} + \frac{3}{\sqrt{d}} - \frac{3}{2d}\right).$$

*(Step 3: Contradiction for recovering dictionaries and high-density extension.)*
Suppose for contradiction that for some $d \ge d_0(c)$, no $(\varepsilon_*(d), \lambda_0(d))$ exists; then there is a sequence $\lambda_k \to 0^+$ and $\Psi_k \in \mathcal{A}_{G_{\lambda_k}}$ that $(1/k)$-recovers $\Phi$. After permuting columns, $\Psi_k \to \Phi$, and by definition of $\mathcal{A}_{G_{\lambda_k}}$ we pick $(\tilde\Psi_k, W_k, b_k)$ with $\|\tilde\Psi_k - \Psi_k\|_F \le \lambda_k$ and $G_{\lambda_k}(\tilde\Psi_k, W_k, b_k) \le \lambda_k\mathbb{E}[\|y\|_1] + \lambda_k^2$. Writing $c_k(y) = \mathrm{ReLU}(W_k y + b_k)$, we have $\mathbb{E}[\|c_k(y)\|_1] \le \mathbb{E}[\|y\|_1] + \lambda_k$ and $\mathbb{E}[\|y - \tilde\Psi_k c_k(y)\|^2] \to 0$. Conditioning on each of the finitely many rest supports $S_{\mathrm{rest}} \subseteq [m] \setminus [d+1]$ (projected onto $V(S_{\mathrm{rest}}) = \mathbb{R}^d_0 + \operatorname{span}\{\Phi_u : u \in S_{\mathrm{rest}}\}$), any diverging unit $(w_{k,j}, b_{k,j})/s_{k,j} \to (\hat{w}_j, \hat{b}_j)$ satisfies $\hat{w}_j^\top y + \hat{b}_j \le 0$ on $\operatorname{supp}(y \mid S_{\mathrm{rest}})$. The zero set of a nonzero affine function on $[1,2]^{|S_0|+|S_{\mathrm{rest}}|}$ has measure $0$, and $\hat{b}_j = 0$ with $\hat{w}_j^\top \Phi_u = 0$ ($\forall u \in S_{\mathrm{rest}}$) contradicts either $\|\hat{w}_j\|^2 + \hat{b}_j^2 = 1$ (if $\hat{w}_j^{(0)} = 0$) or $\hat{w}_j^\top v_{i_+} > 0$ (if $\hat{w}_j^{(0)} \neq 0$, testing $y' = v_{i_+} + \sum_{u \in S_{\mathrm{rest}}} \Phi_u$). Thus every diverging unit converges to $0$ a.e., so $c_k^{(0)}(y) \to c^{*,(0)}(y)$ a.e. where $y^{(0)} \mapsto c^{*,(0)}(y^{(0)}, y^{\mathrm{rest}})$ is a ReLU map satisfying $\Phi_0 c^{*,(0)}(y^{(0)}, y^{\mathrm{rest}}) = y^{(0)}$ on $\operatorname{supp}(y^{(0)})$ for a.e. $y^{\mathrm{rest}}$. Applying Lemma 3.1 conditioned on $y^{\mathrm{rest}}$ and Fatou's lemma yields
$$\liminf_{k \to \infty} \mathbb{E}[\|c_k(y)\|_1] \;\ge\; \liminf_{k \to \infty} \mathbb{E}[\|c_k^{(0)}(y)\|_1] \;\ge\; \min\!\left(d, \; \left(\frac{3}{4}d^2 + d\right)(d+1)p(1-p)^d\right).$$
By `part1_strict_gap_all_d_ge_4`, this Block-0 lower bound strictly exceeds $\frac{3}{2} + \frac{3}{\sqrt{d}} - \frac{3}{2d}$ for **every $d \ge 4$** (e.g., $3.8624 > 2.6250$ at $d = 4$, and $\ge \frac{3}{4}d - \frac{3}{4}$ vs $< 2.1$ for $d \ge 25$, an $\Omega(\sqrt{n})$ multiplicative blowup), contradicting $\liminf \le \limsup$.

*(Density scale outside the joint hypotheses.)* At $p=c_1/(d\sqrt{\log d})$ for fixed $c_1>0$, $dp\to0$, so $(1-p)^d\to1$. The second entry of the minimum grows as $\tfrac34 c_1 d^2/\sqrt{\log d}$ and hence the minimum equals $d$ eventually, whereas the signed-coordinate upper bound $\tfrac32 p(d^2+2d^{3/2}-d)$ is $o(d)$. This proves the same strict gap for large $d$. Although $pm\asymp c_1\sqrt{n/\log m}$, the other quantity $\mu(\Phi)(pm+\log m)\sim c_1\sqrt{d/\log d}$ diverges. The counterexample satisfying **both** conditions uses $p=d^{-2}$. $\square$

---

## 4. Pillar 3: Positive Resolution of Part (2) at Explicit Finite $\lambda$

### Theorem 4 (Amortization creates a live non-degenerate bisector merge for all $\lambda \in (0, 10^{-8}]$)
Let $n = 5$, $m = M = 6$, $\nu = \delta_1$, $\sigma = 0$, and let $\Phi = [v_1, \dots, v_6] \in U_{5, 6}$ have columns
$$v_1 = e_1, \quad v_2 = e_2, \quad v_3 = e_3, \quad v_4 = \frac{e_1 + e_2 + e_3}{\sqrt{3}}, \quad v_5 = e_4, \quad v_6 = e_5.$$
Set $\tau = 10^{-6}$, $a = \frac{1-\tau}{5}$, $p_4 = q = \frac{9}{20}\tau$, $p_0 = \frac{17}{200}\tau$, $\eta = \frac{1}{200}\tau$, and let $\pi$ place mass $p_0$ on $\emptyset$, $a$ on each of $\{1\}, \{2\}, \{3\}, \{5\}, \{6\}$, $p_4$ on $\{4\}$, $q$ on $\{5, 6\}$, and $\eta$ on each of $\{1, 2\}, \{2, 3\}, \{1, 3\}$ (11 data points, probabilities summing to $1$). Let $w_{56} = \frac{e_4 + e_5}{\sqrt{2}}$. Then for **every** $\lambda \in (0, 10^{-8}]$:
1. $G_\lambda$ attains its global minimum on $U_{5, 6} \times \mathbb{R}^{6 \times 5} \times \mathbb{R}^6$.
2. **No** $\Psi \in \mathcal{M}_{F_\lambda}$ contains a $(0.10, 0.20)$-merge of any pair of features.
3. **Every** $\Psi \in \mathcal{A}_{G_\lambda}$ contains a **live** (under exact coding $F_\lambda$) $(0.02, 0.20)$-merge — in particular, a $(0.10, 0.20)$-merge — of features $(v_5, v_6)$, pinned within Euclidean distance $0.014$ of the exact pair bisector $w_{56}$.

*Proof.*
Part (1) follows immediately from Theorem 1(3) since $|\operatorname{supp}(y)| = 11$.

*(Upper bounds.)* For $\Phi$, single-atom soft-thresholding on $e_1, \dots, e_5, v_4$ and two-atom codes on the pairs give (`fiveD_phi_ub`):
$$F_\lambda(\Phi) \;\le\; 5a\left(\lambda - \frac{1}{2}\lambda^2\right) + \lambda(p_4 + 2q + 6\eta).$$
For $\Psi_{\mathrm{merge}} = [e_1, e_2, e_3, e_4, e_5, w_{56}]$, the explicit ReLU encoder
$$c_i(y) = \mathrm{ReLU}(y_i - \lambda)\;(i \le 3), \quad c_4(y) = (1-\lambda)\mathrm{ReLU}(y_4 - y_5), \quad c_5(y) = (1-\lambda)\mathrm{ReLU}(y_5 - y_4), \quad c_6(y) = (\sqrt{2}-\lambda)\mathrm{ReLU}(y_4 + y_5 - 1)$$
realizes the exact $\ell_\lambda$-optimal code at all 11 points and yields (`fiveD_merge_ub`):
$$G_\lambda(\Psi_{\mathrm{merge}}, W^*(\lambda), b^*(\lambda)) \;\le\; 5a\left(\lambda - \frac{1}{2}\lambda^2\right) + \lambda(\sqrt{3}p_4 + \sqrt{2}q + 6\eta).$$
Write $\Delta_\Phi = (\sqrt{3} - 1)p_4 \approx 0.32942\,\tau$ and $\Delta_{\mathrm{merge}} = (2 - \sqrt{2})q \approx 0.26360\,\tau$ for the first-order savings below the 5-axis baseline $5a(\lambda - \frac{1}{2}\lambda^2) + \lambda(\sqrt{3}p_4 + 2q + 6\eta)$.

*(Step A: Positive-$\lambda$ axis pinning for all $\Psi$ beating $\Psi_{\mathrm{merge}}$.)* Let $\Psi \in U_{5, 6}$ and any nonnegative code table $z$ satisfy $\mathrm{obj}_\lambda(\Psi, z) \le 5a(\lambda - \frac{1}{2}\lambda^2) + \lambda(\sqrt{3}p_4 + \sqrt{2}q + 6\eta)$ (which holds for every $\Psi \in \mathcal{M}_{F_\lambda}$ and every $\Psi \in \mathcal{A}_{G_\lambda}$). Subtracting the radial lower bounds $\lambda\|y\| - \frac{1}{2}\lambda^2$ on all nonzero points cancels $5a(\lambda - \frac{1}{2}\lambda^2)$ identically and bounds every solo axis $e_i$ ($i \in [5]$) by (`fiveD_axis_excess_bound`):
$$\mathrm{codeCost}_\lambda(e_i, \Psi, z(e_i)) \;\le\; \left(\lambda - \frac{1}{2}\lambda^2\right) + \lambda\varepsilon_{\mathrm{axis}}, \qquad \varepsilon_{\mathrm{axis}} := 1.7\tau.$$
Using the exact identity
$$\mathrm{codeCost}_\lambda(e_i, \Psi, z) - \left(\lambda - \frac{1}{2}\lambda^2\right) = \frac{1}{2}(1 - s - \lambda)^2 + \frac{1}{2}\|P_{e_i^\perp}(\Psi z)\|^2 + \lambda(\|z\|_1 - s), \qquad s = \langle \Psi z, e_i \rangle,$$
two elementary lemmas give:
- *Coarse proximity (`pos_lambda_axis_coarse`, `fiveD_coarse_perm`):* After permuting columns, five distinct atoms $u_1, \dots, u_5$ satisfy $\|u_i - e_i\| \le 2\sqrt{\varepsilon_{\mathrm{axis}}} < 0.003$.
- *Linear-order rigidity (`pos_lambda_axis_rigid`):* Whenever $\max_{j \neq i} \langle u_j, e_i \rangle \le 0.9$, the same identity with $\lambda \le 10^{-8} < \varepsilon_{\mathrm{axis}}$ yields $\sum_{j \neq i} z_j \le 10\varepsilon_{\mathrm{axis}}$, $z_i \ge \frac{3}{4}$, $\|P_{e_i^\perp} u_i\| \le 16\varepsilon_{\mathrm{axis}}$, and $\|u_i - e_i\| \le 17\varepsilon_{\mathrm{axis}} < 30\tau =: \kappa$.

Set $\theta_\kappa = (1 + 7 \cdot 10^{-5})^{-1} < (1 + \sqrt{5}\,\kappa)^{-1}$ and $s_k = \operatorname{sgn}(u_{6,k}) \in \{\pm 1\}$. If $\langle u_6, e_{i_0} \rangle > 0.9$ for some $i_0 \in [5]$, then every remaining axis $k \neq i_0$ satisfies $\|u_k - e_k\| \le \kappa$ while $\sum_{k \neq i_0} u_{6,k}^2 < 0.19$ (so any two coordinates $a, b \neq i_0$ obey $|u_{6,a}| + |u_{6,b}| \le 0.62$, and every single coordinate $k \neq i_0$ obeys $|u_{6,k}| \le 0.44$).
- If $i_0 \in \{1, 2, 3\}$, apply Lemma 2.1(1) to $e_4 + e_5$ with $h_1 = \theta_\kappa(-e_{i_0} - \sum_{k \in \{1,2,3\}\setminus\{i_0\}} s_k e_k + e_4 + e_5)$ and to $v_4$ with $h_2 = \theta_\kappa(0.35 e_{i_0} + \sum_{k \in \{1,2,3\}\setminus\{i_0\}} e_k - s_4 e_4 - s_5 e_5)$. Both satisfy $\|h_1\|^2, \|h_2\|^2 \le 5$ and $\langle h_r, u_j \rangle \le 1$ for all $j \in [6]$, giving $\ell_\lambda(e_4 + e_5)/\lambda \ge 2\theta_\kappa - \frac{5}{2}\lambda$ and $\ell_\lambda(v_4)/\lambda \ge \frac{2.35}{\sqrt{3}}\theta_\kappa - \frac{5}{2}\lambda > 1.35\theta_\kappa - \frac{5}{2}\lambda$.
- If $i_0 \in \{4, 5\}$, apply Lemma 2.1(1) to $v_4$ with $h_3 = \theta_\kappa(e_1 + e_2 + e_3 - e_{i_0} - s_{9-i_0} e_{9-i_0})$ and to $e_4 + e_5$ with $h_4 = \theta_\kappa(-\sum_{k=1}^3 s_k e_k + 0.55 e_{i_0} + e_{9-i_0})$. Both satisfy $\|h_3\|^2, \|h_4\|^2 \le 5$ and $\langle h_r, u_j \rangle \le 1$ for all $j \in [6]$, giving $\ell_\lambda(v_4)/\lambda \ge \sqrt{3}\theta_\kappa - \frac{5}{2}\lambda$ and $\ell_\lambda(e_4 + e_5)/\lambda \ge 1.55\theta_\kappa - \frac{5}{2}\lambda$.

In both cases the total savings below baseline is at most $0.212\tau + \frac{5}{2}\lambda\tau < \Delta_{\mathrm{merge}}$, a contradiction. Thus $\max_{i \le 5} \langle u_6, e_i \rangle \le 0.9$, and **all five** axis atoms satisfy $\|u_i - e_i\| \le \kappa = 30\tau$ (`fiveD_stepA_axis_pin`).

*(Step B: Exact-coding merge exclusion.)* Let $r_0 = \sqrt{u_{6,1}^2 + u_{6,2}^2 + u_{6,3}^2}$ and $r_1 = \sqrt{u_{6,4}^2 + u_{6,5}^2}$ ($r_0^2 + r_1^2 = 1$). Lemma 2.1(1) gives universal dual bounds on $v_4$ and $e_4 + e_5$:
$$\frac{\ell_\lambda(v_4, \Psi)}{\lambda} \ge \theta_\kappa\min\!\left(\sqrt{3}, \frac{1 + r_1}{r_0}\right) - \frac{5}{2}\lambda, \qquad \frac{\ell_\lambda(e_4 + e_5, \Psi)}{\lambda} \ge \theta_\kappa\min\!\left(2, \frac{\sqrt{2}(1 + r_0)}{r_1}\right) - \frac{5}{2}\lambda.$$
If $\Psi \in \mathcal{M}_{F_\lambda}$ (savings $\ge \Delta_\Phi$), then $r_0 \le 0.87$ yields savings $< 0.280\tau < \Delta_\Phi$, impossible. Hence $r_0 > 0.87$, forcing $\ell_\lambda(e_4 + e_5, \Psi)/\lambda \ge 2\theta_\kappa - \frac{5}{2}\lambda$ and therefore $\ell_\lambda(v_4, \Psi)/\lambda \le 1.020$. By Lemma 2.1(2), $\langle u_6, v_4 \rangle \ge (1.020 + 2\lambda)^{-1} > 0.980$, so $\|u_6 - v_4\| < 0.20 < 0.22$. Relabel the columns of $\Psi$ as $(\tilde{u}_1, \tilde{u}_2, \tilde{u}_3, \tilde{u}_4, \tilde{u}_5, \tilde{u}_6) := (u_1, u_2, u_3, u_6, u_4, u_5)$ so that $\tilde{u}_k$ matches $v_k$ for every $k \in [6]$: then $\|\tilde{u}_k - v_k\| \le \kappa < 0.22$ for $k \neq 4$ and $\|\tilde{u}_4 - v_4\| = \|u_6 - v_4\| < 0.20 < 0.22$. Every $v_k$ lies at distance $\ge 1/\sqrt{3} > 0.577$ from $\operatorname{span}(v_i, v_{i'})$ whenever $k \notin \{i, i'\}$; hence for any pair $i \neq i'$, if $k \in \{i, i'\}$ then $\langle \tilde{u}_k, v_k \rangle \ge 1 - \frac{0.22^2}{2} = 0.9758 > 0.80 = 1 - \delta$, while if $k \notin \{i, i'\}$ then $\operatorname{dist}(\tilde{u}_k, \operatorname{span}(v_i, v_{i'})) \ge \frac{1}{\sqrt{3}} - 0.22 > 0.35 > 0.10 = \varepsilon$. Thus **no** $\Psi \in \mathcal{M}_{F_\lambda}$ contains a $(0.10, 0.20)$-merge.

*(Step C: Amortized live-merge forcing via ReLU convexity.)* Let $\Psi \in \mathcal{A}_{G_\lambda}$ with attaining encoder $(W, b)$ and $c(y) = \mathrm{ReLU}(Wy + b)$ achieving $G_\lambda(\Psi, W, b) \le G_\lambda(\Psi_{\mathrm{merge}}, W^*, b^*)$. Suppose for contradiction that $r_0 \ge 0.34$. Then $\sqrt{2}(1 + r_0)/r_1 > 2$, so $\ell_\lambda(e_4 + e_5, \Psi)/\lambda \ge 2\theta_\kappa - \frac{5}{2}\lambda$.
- *Case A ($\min(u_{6,1}, u_{6,2}, u_{6,3}) > 0.05$).* From the radial excess bound on $y \in \{e_1 + e_2, e_2 + e_3, e_1 + e_3\}$ (mass $\eta$) and $y = 0$ (mass $p_0$), we get $\|y - \Psi c(y)\| \le 12\sqrt{\lambda}$ and $\|c(y)\|_1 \le 72$ on the three pairs, and $\|\Psi c(0)\| \le 3\sqrt{\lambda}$, $\|c(0)\|_1 \le 4.12$ at $0$. Projecting onto the missing coordinate of each pair gives $c_6(y) \le 1440\kappa + 240\sqrt{\lambda}$ on the three pairs, and summing the first three coordinates at $0$ gives $c_6(0) \le 48\kappa + 34\sqrt{\lambda}$. Applying convexity of $c_6(y) = \mathrm{ReLU}(w_6^\top y + b_6)$ to the exact convex combination
  $$v_4 = \frac{\sqrt{3}}{6}(e_1 + e_2) + \frac{\sqrt{3}}{6}(e_2 + e_3) + \frac{\sqrt{3}}{6}(e_1 + e_3) + \left(1 - \frac{\sqrt{3}}{2}\right)0$$
  yields $c_6(v_4) \le 1255\kappa + 213\sqrt{\lambda} < 0.059$ for all $\lambda \le 10^{-8}$. Pairing $v_4 - \Psi c(v_4)$ with $h = (1, 1, 1, 0, 0)$ bounds $\mathrm{codeCost}_\lambda(v_4, \Psi, c(v_4))/\lambda \ge (1 + \sqrt{3}\kappa)^{-1}(\sqrt{3} - (\sqrt{3}-1)c_6(v_4)) - \frac{3}{2}\lambda$, keeping total savings $\le 0.029\tau < \Delta_{\mathrm{merge}}$, contradiction.
- *Case B ($\min(u_{6,1}, u_{6,2}, u_{6,3}) \le 0.05$, say $u_{6,3} \le 0.05$).* Applying Lemma 2.1(1) with $h_B = \theta_\kappa(\alpha, \alpha, 1, -s_4, -s_5)$, $\alpha = 0.95/\sqrt{2}$ gives $\ell_\lambda(v_4, \Psi)/\lambda \ge \theta_\kappa\frac{2\alpha + 1}{\sqrt{3}} - \frac{5}{2}\lambda > 1.351$, keeping total savings $< 0.180\tau < \Delta_{\mathrm{merge}}$, contradiction.

Hence $r_0 < 0.34$ and $r_1 > 0.9404$, which forces $\ell_\lambda(v_4, \Psi)/\lambda \ge \sqrt{3}\theta_\kappa - \frac{5}{2}\lambda$ and $\ell_\lambda(e_i + e_j, \Psi)/\lambda \ge 2\theta_\kappa - \frac{5}{2}\lambda$. Matching $\Delta_{\mathrm{merge}}$ therefore forces $\ell_\lambda(e_4 + e_5, \Psi)/\lambda \le 1.41434$, whence Lemma 2.1(2) yields $\langle u_6, w_{56} \rangle > 0.99991$ and $\|u_6 - w_{56}\| < 0.014 < 0.02$.

- *Merge geometry:* With $\alpha = \beta = \frac{1}{\sqrt{2}} > 0.20 = \delta$, we have $\|u_6 - \alpha v_5 - \beta v_6\| = \|u_6 - w_{56}\| < 0.02$ while $\langle u_6, v_5 \rangle, \langle u_6, v_6 \rangle \le \frac{1}{\sqrt{2}} + 0.02 < 0.728 < 0.80 = 1 - \delta$.
- *Strict liveness under exact coding $F_\lambda$:* Any exact code putting zero mass on $u_6$ pays at least $F_\lambda([u_1, \dots, u_5]) \ge 5a(\lambda - \frac{1}{2}\lambda^2) + \lambda\theta_\kappa(\sqrt{3}p_4 + 2q + 6\eta) - \frac{5}{2}\tau\lambda^2 > G_\lambda(\Psi_{\mathrm{merge}}, W^*, b^*) + 0.25\lambda\tau$, strictly above $F_\lambda(\Psi) \le G_\lambda(\Psi, W, b) \le G_\lambda(\Psi_{\mathrm{merge}}, W^*, b^*)$. Hence $u_6$ is strictly live under $F_\lambda$. $\square$

### Corollary 4.1 (Stability to positive Gaussian noise $\sigma > 0$)
Fix any $\lambda \in (0, 10^{-8}]$ in the model of Theorem 4 and add independent noise $\xi \sim \mathcal{N}(0, \sigma^2 I_5)$. There exists $\sigma_0(\lambda) > 0$ such that for every $\sigma \in (0, \sigma_0(\lambda))$, $G_\lambda^{(\sigma)}$ attains its global minimum (by Theorem 1(2)), no $\Psi \in \mathcal{M}_{F_\lambda}^{(\sigma)}$ contains a $(0.10, 0.20)$-merge, and every $\Psi \in \mathcal{A}_{G_\lambda}^{(\sigma)}$ contains a live (under $F_\lambda^{(\sigma)}$) $(0.10, 0.20)$-merge of $(v_5, v_6)$.

*Proof.*
Let $y_\sigma = y_0 + \xi$. For any $\Psi \in U_{5, 6}$ and $y \in \mathbb{R}^5$, testing $z = 0$ gives $\ell_\lambda(y, \Psi) \le \frac{1}{2}\|y\|^2$, so every optimal code $z^*(y, \Psi)$ has residual $\|y - \Psi z^*(y, \Psi)\| \le \|y\|$. Testing $z^*(y_0, \Psi)$ at $y_0 + \xi$ yields $\ell_\lambda(y_0 + \xi, \Psi) \le \ell_\lambda(y_0, \Psi) + \|y_0\|\|\xi\| + \frac{1}{2}\|\xi\|^2$, and testing $z^*(y_0 + \xi, \Psi)$ at $y_0$ yields $\ell_\lambda(y_0, \Psi) \le \ell_\lambda(y_0 + \xi, \Psi) + (\|y_0\| + \|\xi\|)\|\xi\| + \frac{1}{2}\|\xi\|^2$. Hence
$$|\ell_\lambda(y_0 + \xi, \Psi) - \ell_\lambda(y_0, \Psi)| \;\le\; \|y_0\|\|\xi\| + \frac{3}{2}\|\xi\|^2 \qquad \forall\,\Psi \in U_{5,6},$$
so taking expectations gives $\sup_{\Psi \in U_{5,6}} |F_\lambda^{(\sigma)}(\Psi) - F_\lambda^{(0)}(\Psi)| \le \mathbb{E}[\|y_0\|]\sqrt{5}\,\sigma + \frac{15}{2}\sigma^2 \to 0$ as $\sigma \to 0^+$. Because every $\Psi \in \mathcal{M}_{F_\lambda}^{(0)}$, after relabeling $(\tilde{u}_1, \dots, \tilde{u}_6) = (u_1, u_2, u_3, u_6, u_4, u_5)$, has $\|\tilde{u}_k - v_k\| < 0.22$ for all $k \in [6]$ (hence $\langle \tilde{u}_k, v_k \rangle > 0.97 > 0.80$ and distance $> 0.35 > 0.10$ from every two-feature plane not containing $v_k$), compactness of $U_{5,6}$ and uniform convergence of $F_\lambda^{(\sigma)} \to F_\lambda^{(0)}$ imply that no $\Psi \in \mathcal{M}_{F_\lambda}^{(\sigma)}$ contains a $(0.10, 0.20)$-merge for all sufficiently small $\sigma > 0$.

For the amortized objective, the explicit encoder $(W^*(\lambda), b^*(\lambda))$ of $\Psi_{\mathrm{merge}}$ is Lipschitz on $\mathbb{R}^5$, so $G_\lambda^{(\sigma)}(\Psi_{\mathrm{merge}}, W^*(\lambda), b^*(\lambda)) \to G_\lambda^{(0)}(\Psi_{\mathrm{merge}}, W^*(\lambda), b^*(\lambda))$ as $\sigma \to 0^+$. Conversely, for any sequence $\sigma_k \to 0^+$ and $(\Psi_k, W_k, b_k)$ attaining $\inf G_\lambda^{(\sigma_k)}$ (which exists by Theorem 1(2)) with $\Psi_k \to \Psi^*$, define the conditional mean code on the 11 noiseless points by
$$\bar{c}_k(y_0) \;:=\; \mathbb{E}_{\xi \sim \mathcal{N}(0, \sigma_k^2 I_5)}\big[\mathrm{ReLU}(W_k(y_0 + \xi) + b_k)\big] \in \mathbb{R}_{\ge 0}^6.$$
Each component $y \mapsto \bar{c}_{k,j}(y)$ is nonnegative and convex on $\mathbb{R}^5$ (as a Gaussian average of convex ReLU functions), so $\bar{c}_{k,6}$ satisfies the exact 4-point convexity inequality at $v_4$ for every $k$. Moreover, since $u \mapsto \frac{1}{2}\|u\|^2$ is convex and $\mathbb{E}[\xi] = 0$, Jensen's inequality gives
$$\frac{1}{2}\|y_0 - \Psi_k\bar{c}_k(y_0)\|^2 + \lambda\|\bar{c}_k(y_0)\|_1 \;\le\; \mathbb{E}_\xi\left[\frac{1}{2}\|y_0 + \xi - \Psi_k c_k(y_0 + \xi)\|^2 + \lambda\|c_k(y_0 + \xi)\|_1\right]$$
for every $y_0 \in \operatorname{supp}(y_0)$. Summing with weights $\pi(y_0)$ yields $\mathrm{obj}_\lambda^{(0)}(\Psi_k, \bar{c}_k) \le G_\lambda^{(\sigma_k)}(\Psi_k, W_k, b_k) \le G_\lambda^{(\sigma_k)}(\Psi_{\mathrm{merge}}, W^*, b^*)$. Since $\bar{c}_k(y_0)$ is uniformly bounded on the 11 points, passing to a convergent subsequence $\bar{c}_k(y_0) \to \bar{c}^*(y_0)$ gives a nonnegative code table satisfying the 4-point convexity inequality at $v_4$ with $\mathrm{obj}_\lambda^{(0)}(\Psi^*, \bar{c}^*) \le G_\lambda^{(0)}(\Psi_{\mathrm{merge}}, W^*, b^*)$. Because Steps A and C of Theorem 4 use only nonnegativity, the objective bound, and the 4-point convexity inequality on $c_6$, $\Psi^*$ has five atoms within $30\tau$ of $e_1, \dots, e_5$, its sixth atom within $0.014$ of $w_{56}$, and exact-coding liveness gap $> 0.25\lambda\tau$ under $F_\lambda^{(0)}$. By uniform convergence $F_\lambda^{(\sigma)} \to F_\lambda^{(0)}$, for all sufficiently small $\sigma > 0$, every $\Psi \in \mathcal{A}_{G_\lambda}^{(\sigma)}$ retains a live (under $F_\lambda^{(\sigma)}$) $(0.10, 0.20)$-merge of $(v_5, v_6)$. $\square$

---

## 5. Open Extensions

The problem as posed in MAIS-O39 (Problem 4.9 of MAIS-A3) is completely resolved above. Two natural follow-up questions remain open beyond the stated problem:
1. **Moderate-$\lambda$ recovery in Part (1):** Theorem 3 refutes Part (1) because Conjecture 4.4 requires $(C'\lambda)$-recovery for *every* $\lambda \in (0, c)$. Whether amortized $(C'\lambda)$-recovery holds when $\lambda$ is bounded below at the crosstalk scale $\lambda \asymp \mu\sqrt{pm}$ (or for uniformly random incoherent dictionaries $\Phi \in U_{n,m}$) remains open.
2. **Independent-support merge creation in Part (2):** Theorem 4 uses correlated supports on 11 points (with $M = m = 6$). Determining whether an *independent*-support model $\pi = \mathrm{Bernoulli}(p)^{\otimes m}$ can also force a live $(\varepsilon, \delta)$-merge in $\mathcal{A}_G$ while $\mathcal{M}_F$ has none remains open.

---

## 6. Verification Map

- **Lean 4.33.0 (`MAIS_O39.lean`):** Machine-checked under `lake env lean --trust=0` with zero proof holes, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only. Covers:
  - Pillar 1: `softThreshold_isMin`, `softThreshold_value`, `pos_lambda_dual_bound`, `radial_rho_lower_bound`, `radial_gap_half`, `naV_norm`, `nonatt_outside_ball_margin`, `nonatt_inside_ball_inactive`, `nonatt_finite_encoder_impossible`.
  - Pillar 2: `simplex_kernel_decomp`, `simplex_relu_antipodal_sum`, `simplex_relu_solo_lower_bound`, `part1_strict_gap_all_d_ge_4`, `part1_conj44_admissible`.
  - Pillar 3: `pos_lambda_axis_coarse`, `pos_lambda_axis_rigid`, `fiveD_phi_ub`, `fiveD_merge_ub`, `fiveD_stepA_axis_pin`, `fiveD_stepB_exact_no_merge`, `fiveD_stepC_amortized_live_merge`.
- **Symbolic & numerical (`verify.py`):** Independently verifies exact SymPy integrals, 2D quadrature of the $O(r^{-2})$ non-attainment excess, Part 1 bounds across $d \in [4, 10000]$ and high-density $p = c_1 / (d\sqrt{\log d})$, and every Step A–C constant and two-feature plane distance for Part 2.
