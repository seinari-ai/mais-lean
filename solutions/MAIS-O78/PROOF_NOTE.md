# MAIS-O78: Complete Unconditional Resolution of the Time–Sample Correspondence for the Deep Linear Network (Parts (a) and (b))

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

*Target:* [MAIS-O78](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O78.md) ([MAIS-A7, Problem 3.11](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A7/MAIS-A7.tex#L403)), Parts (a) and (b).

## Executive Summary and Scope

We resolve **MAIS-O78** completely and unconditionally across both parts:

- **Part (a) — Unconditional Refutation of the Literal Statement under Both Geometric Conventions (Theorems 1, 2A, 2B):**
  1. **True Critical Sets $C_k^{\mathrm{crit}}(q)$ (`MAIS-A7`, §2.2, Theorem 2A):** The actual critical sets of $L(A,B) = \tfrac12\|BA-\Phi(q)\|_F^2$ include the stationarity conditions $A v_\alpha = 0$, $B^\top u_\alpha = 0$ for every discarded mode $\alpha > k$. Their ambient codimensions $c_k = 2H^2 - \dim C_k^{\mathrm{crit}}(q)$ are **strictly decreasing** in $k$ ($c_0 > c_1 > \dots > c_r = 2\lambda_r^{\mathrm{AW}}$, `MAISO78.critDim_step_strict_mono`), reversing the Aoyagi–Watanabe ladder. Consequently, Part (a) fails **unconditionally even outside any exclusion zone**: at $n(q) = \lfloor n_1(q)^{1/4}\rfloor \ll n_1(q)$ (where $k^*(q,n) = 0$ and $|n(q)-n_1(q)| \ge \tfrac12 n_1(q)$), $\mathbb{P}(Z(U_r^{\mathrm{crit}}) > Z(U_0^{\mathrm{crit}})) \to 1$ for every $H > r \ge 1$ and every schedule $\delta_{q,n} \le n^{-1/2}$; and at $H = 2, r = 1$, $\mathbb{P}(Z(U_1^{\mathrm{crit}}) > Z(U_0^{\mathrm{crit}})) \to 1$ across **every** radius schedule $\delta_{q,n} \to 0$ without restriction.
  2. **Macroscopic Separation of Rank-$k$ Fibers $F_k(q) = \{BA = \Phi_k(q)\}$ (Theorem 1):** Even if one relaxes $C_k^{\mathrm{crit}}(q)$ to the rank-$k$ fiber $F_k(q)$ (whose codimension equals $2\lambda_k^{\mathrm{AW}}$), for every $H > r \ge 1$ and $0 \le k < k' \le r$ there is a smooth open subset $\Omega_k(q) \subset F_k^{\mathrm{top}}(q) \cap \operatorname{int}(W)$ of uniform $\mathcal{H}^{\dim F_k}$-measure at distance $\ge c_0 > 0$ (independent of $q$) from $F_{k'}(q)$.
  3. **Unconditional Refutation of the Printed $c\sqrt{n\log n}$ Strip even for $F_k(q)$ (Theorem 2B):** Even on the relaxed fibers $F_k(q)$ with $(0,0) \in \operatorname{int}(W)$, at the admissible sample size $n_+(q) = \lceil n_r(q) + 2c\sqrt{n_r(q)\log n_r(q)}\rceil$ (where $k^*(q,n_+) = r$), the deterministic ladder gap vanishes while the $O_p(\sqrt{\log n_r})$ empirical score fluctuation flips the winner with positive limiting probability. On the bounded open event $E_1 := \{\sqrt{n}\|\hat\Sigma - I_H\|_{\mathrm{op}} < M_H,\ -2 < \hat G_{rr} < -1,\ |\hat G_{ij}| < 2\ ((i,j)\ne(r,r))\}$ (so $\|\hat G\|_F < 2H$ deterministically), the joint CLT for $(\hat G, \sqrt{n}(\hat\Sigma - I_H))$ gives: at $H = 2, r = 1$, across **every** radius schedule $\delta_{q,n} \to 0$,
     $$\liminf_{q\to\infty} \mathbb{P}\bigl(Z(U_0^{q,n_+}) > Z(U_1^{q,n_+})\bigr) \ge \frac{47}{50}(\Phi(2)-\Phi(1))(2\Phi(2)-1)^3 > 0.111;$$
     and for **every** $H > r \ge 1$ and every schedule with $\delta_{q,n_+} \le s_r(q)\exp\bigl(\tfrac{1}{4\lambda_r^{\mathrm{AW}}}\sqrt{\log n_r(q)}\bigr)$,
     $$\liminf_{q\to\infty}\mathbb{P}(Z(U_{r-1}^{q,n_+}) > Z(U_r^{q,n_+})) \ge \frac{1}{2}(\Phi(2)-\Phi(1))(2\Phi(2)-1)^{H^2-1} > 0.$$
- **Part (a) — Unconditional Proof of the Doubly-Repaired Positive Theorem (Theorem 3):** Once **both** obstructions are repaired — centering windows on the rank-$k$ fibers $F_k(q) = \{BA = \Phi_k(q)\}$ (with $(0,0) \in \operatorname{int}(W)$) and widening the exclusion zone to $\min_{1 \le k \le r} |\log(n(q)/n_k(q))| \ge \eta_n$ with $\eta_n \sqrt{\log n} \to \infty$ — the explicit sub-thermal schedule $\delta_{q,n} := (\sqrt{n}\,\log(n+2))^{-1}$ unconditionally realizes $k^*(q,n)$ with probability tending to $1$ for **every** $H > r \ge 1$ (without external saddle free-energy assumptions).
- **Part (b) — Complete Resolution of the Uniform Time–Sample Reparametrization Trichotomy (Theorem 4):** Fix $1 \le r < H$, $\tau > 0$, and $u_0(q) \to 0$ with $\log(1/s_r(q)) = o(\log(1/u_0(q)))$. Using $\Delta\lambda_k = \frac{1}{2}\lfloor(H - k + 1)/2\rfloor$, the answer depends on whether the convergence onset $q_0$ may depend on the family $(\mathcal{F}, u_0)$:
  - *Common-map, per-family-onset reading* (one admissible map $\phi$ and distortion constants depending only on $(H, r, \tau)$, holding eventually along every admissible $(\mathcal{F}, u_0)$):
    - **Alternative (i) holds** iff $r = 1$ or ($r = 2$ and $H$ is odd), witnessed by the common admissible function $\phi(x) = \frac{16\Delta\lambda_1}{\tau^2}\, x^2 \log(x + e)$.
    - **Alternative (ii) holds** in all remaining cases ($r = 2$ with $H$ even, or $r \ge 3$), with **exact optimal distortion floor** $C := \sqrt{\Delta\lambda_1 / \Delta\lambda_r} > 1$ — enforced both by a two-family construction (ruling out every function $\phi\colon(0,\infty)\to(0,\infty)$) and by a single fixed well-separated spectral family (ruling out every increasing $\phi$) — attained asymptotically by the common admissible map $\phi^*(x) = \frac{16\sqrt{\Delta\lambda_1\Delta\lambda_r}}{\tau^2}\, x^2 \log(x + e)$, which satisfies $(1-\varepsilon)/C \le \phi^*(x_k(q))/n_k(q) \le (1+\varepsilon)C$ eventually for every $0 < \varepsilon < 1$ and $1 \le k \le r$.
    - **Alternative (iii) does not hold** under this reading for any $(H, r, \tau)$ with $1 \le r < H$.
  - *Single-cutoff (uniform-onset in $q$) reading* (requiring a single cutoff $q_0$ valid simultaneously across all admissible $(\mathcal{F}, u_0)$): **Alternative (iii) holds** for every $(H, r, \tau)$ with $1 \le r < H$ (including $r = 1$ and $(r = 2, H\text{ odd})$), since at any proposed $q_* \ge q_0$ choosing $s_r(q_*) = s$ arbitrarily small with $\log(1/u_0(q_*)) = \log(1/s)/(1 - 2s/\tau)$, geometric spacing $s_j(q_*) = (H+1)^{r-j} s$, and an admissible tail yields $x_r(q_*) = 1$ while $n_r(q_*)$ is arbitrarily large.

Machine-checked Lean 4.33.0 proofs of all 27 algebraic, rank-theoretic, critical-dimension, covariance-Chebyshev, and Part (b) trichotomy theorems are provided in `MAIS_O78.lean` (`--trust=0`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only); see §6 for the exact verification boundary.

---

## 1. Setup and Exact Finite-Sample Likelihood Decomposition

Fix $M = N = H > r \ge 1$. For each $q$, let $\Phi(q) = \sum_{j=1}^r s_j(q)\, u_j v_j^\top$ with $s_1(q) > \dots > s_r(q) > 0$, orthonormal $\{u_j\}$ and $\{v_j\}$, and $\Phi_k(q) = \sum_{j=1}^k s_j(q)\,u_j v_j^\top$ for $0 \le k \le r$. By rotational invariance of the Gaussian data $x_i \sim \mathcal{N}(0,I_H)$, $\xi_i \sim \mathcal{N}(0,I_H)$, we work in the SVD basis at each $q$ so that $u_j = v_j = e_j$, noting that all constants below depend only on $H, r, W, \pi$ (fixing $0 < r_0 \le R$ with $B_{r_0}(0) \subset W \subset B_R(0)$, which exist since $(0,0)\in\operatorname{int}(W)$ and $W$ is compact).

For $0 \le k \le r$, recall the two relevant geometric sets in the SVD basis ($u_j = v_j = e_j$):
- The **true critical set** of $L(A,B) = \tfrac12\|BA-\Phi(q)\|_F^2$ (`MAIS-A7`, §2.2; Baldi–Hornik / Zhou–Liang):
  $$C_k^{\mathrm{crit}}(q) = \bigl\{(A,B) \in \mathbb{R}^{H\times H}\times \mathbb{R}^{H\times H} : BA = \Phi_k(q),\ A e_\alpha = 0,\ B^\top e_\alpha = 0 \text{ for } k < \alpha \le r\bigr\},$$
  with $\delta$-window $U_k^{\mathrm{crit}}(q,\delta) = \{w \in W : \operatorname{dist}(w, C_k^{\mathrm{crit}}(q)) < \delta\}$.
- The **relaxed rank-$k$ fiber** (omitting the stationarity orthogonality conditions for $k < r$; agreeing with $C_r^{\mathrm{crit}}(q)$ at $k = r$):
  $$F_k(q) = \{(A,B) \in \mathbb{R}^{H\times H}\times \mathbb{R}^{H\times H} : BA = \Phi_k(q)\}, \qquad U_k^{q,n} = \{w \in W : \operatorname{dist}(w, F_k(q)) < \delta_{q,n}\}.$$
By Aoyagi–Watanabe (2005),
$$\lambda_k^{\mathrm{AW}} = \frac{(H+k)(3H-k) + p_k}{8}, \qquad p_k = [3H+k \text{ odd}], \qquad \Delta\lambda_k = \lambda_k^{\mathrm{AW}} - \lambda_{k-1}^{\mathrm{AW}} \in \left[\tfrac12, \tfrac{H}{4}\right].$$
On the top smooth stratum $F_k^{\mathrm{top}}(q) = \{(A,B) \in F_k(q) : \operatorname{rank} A = a_k,\ \operatorname{rank} B = b_k\}$ with $a_k = \lceil (H+k)/2 \rceil$, $b_k = \lfloor (H+k)/2 \rfloor$ ($a_k + b_k = H + k$),
$$\dim F_k(q) = H^2 + (b_k - k)(H - b_k) = H^2 + \left\lfloor \frac{(H-k)^2}{4}\right\rfloor, \qquad \operatorname{codim}_{\mathbb{R}^{2H^2}}(F_k(q)) = H^2 - \left\lfloor \frac{(H-k)^2}{4}\right\rfloor = 2\lambda_k^{\mathrm{AW}}.$$
(Verified in `MAISO78.aw_codim_identity` and `MAISO78.aw_increment_bounds`.) In contrast, §3.1 proves that $\operatorname{codim}(C_k^{\mathrm{crit}}(q))$ is strictly *decreasing* in $k$.

For i.i.d. data $(x_i, y_i)$ with $y_i = \Phi(q)x_i + \xi_i$, set $\hat\Sigma = \frac{1}{n}\sum_{i=1}^n x_i x_i^\top$, $\hat G = \frac{1}{\sqrt{n}}\sum_{i=1}^n \xi_i x_i^\top$, and $D(w) = BA - \Phi(q)$. Removing the $w$-independent term $\frac{1}{2}\sum_{i=1}^n \|\xi_i\|_2^2$ leaves all posterior mass ratios unchanged, giving
$$\widetilde Z_k := \int_{U_k^{q,n}} e^{\mathcal{E}(w)}\,\pi(w)\,dw, \qquad \mathcal{E}(w) := -\frac{n}{2}\operatorname{tr}\bigl(D(w)\hat\Sigma D(w)^\top\bigr) + \sqrt{n}\operatorname{tr}\bigl(D(w)\hat G^\top\bigr).$$
Completing the square yields the exact universal upper bound
$$\mathcal{E}(w) = -\frac{n}{2}\left\|D(w)\hat\Sigma^{1/2} - \frac{1}{\sqrt{n}}\hat G\hat\Sigma^{-1/2}\right\|_F^2 + \frac{1}{2}\operatorname{tr}\bigl(\hat G\hat\Sigma^{-1}\hat G^\top\bigr) \le \frac{1}{2}\operatorname{tr}\bigl(\hat G\hat\Sigma^{-1}\hat G^\top\bigr). \tag{1}$$
Moreover, by $\|X-Y\|_F^2 \ge \frac12\|X\|_F^2 - \|Y\|_F^2$, whenever $\hat\Sigma \succeq \frac12 I_H$,
$$\mathcal{E}(w) \le -\frac{n}{8}\|D(w)\|_F^2 + 2\|\hat G\|_F^2. \tag{2}$$

---

## 2. Geometric Foundations: Macroscopic Separation, Uniform Tube Volumes, and SVD Lower Bound

### Theorem 1 (Macroscopic Separation of $F_k(q)$ from $F_{k'}(q)$)

*For every $H > r \ge 1$, every $0 \le k < k' \le r$, and every $q$ with $s_1(q) \le r_0^2 / (16 H)$, there exists a smooth open subset $\Omega_k(q) \subset F_k^{\mathrm{top}}(q) \cap B_{r_0/2}(0)$ of uniform $\mathcal{H}^{\dim F_k}$-measure $\ge c_W > 0$ (independent of $q$) such that for every $w \in \Omega_k(q)$ and every $w' \in F_{k'}(q)$,*
$$\|w - w'\|_F \ge c_0 := \frac{r_0}{16\sqrt{H}} > 0.$$

**Proof.** Set $b_k = \lfloor (H+k)/2 \rfloor$, $a_k = \lceil (H+k)/2 \rceil$, so $a_k + b_k = H + k$. Since $0 \le k < k' \le r < H$, we have $H - k \ge 2$ and $H - k' \ge 1$, so $b_k - k = \lfloor(H-k)/2\rfloor \le H - k - 1$ and $a_k - k = \lceil(H-k)/2\rceil \le H - k - 1$ (including $H - k = 2$, where both equal $1$). Let $W_1 = \operatorname{span}(e_1,\dots,e_{k'})$ ($\dim W_1 = k'$) and $W_2 = W_1^\perp = \operatorname{span}(e_{k'+1},\dots,e_H)$ ($\dim W_2 = H - k' \ge 1$). Set
$$b_k' := \min(b_k - k,\ H - k'), \qquad a_k' := \min(a_k - k,\ H - k').$$
Observe that $b_k' + a_k' \ge H - k' + 1$: if neither minimum is clipped by $H - k'$, the sum is $(b_k - k) + (a_k - k) = H - k \ge H - k' + 1$; if at least one is clipped, the other is at least $1$, so the sum is at least $(H - k') + 1$.

Set $c_1 := \frac{r_0}{4\sqrt{H}}$ and construct $(A^*, B^*) \in F_k^{\mathrm{top}}(q) \cap B_{2r_0/5}(0)$ as follows:
- On hidden indices $\{1,\dots,k\}$: $B^*$ maps $e_j \mapsto c_1 e_j$ and $A^*$ maps $e_j \mapsto (s_j(q)/c_1) e_j$, reproducing $\Phi_k(q) = \sum_{j=1}^k s_j(q) e_j e_j^\top$.
- On hidden indices $\{k+1,\dots,b_k\}$ (count $b_k - k$): the first $b_k'$ columns of $B^*$ form $c_1$ times an orthonormal set in $W_2$, any remaining $(b_k - k) - b_k'$ columns form $c_1$ times an orthonormal set in $\operatorname{span}(e_{k+1},\dots,e_{k'})$, and the corresponding rows of $A^*$ are $0$.
- On hidden indices $\{b_k+1,\dots,H\}$ (count $H - b_k = a_k - k$): the corresponding columns of $B^*$ are $0$, the first $a_k'$ rows of $A^*$ form $c_1$ times an orthonormal set in $W_2$, and any remaining $(a_k - k) - a_k'$ rows form $c_1$ times an orthonormal set in $\operatorname{span}(e_{k+1},\dots,e_{k'})$.

Then $B^* A^* = \Phi_k(q)$, $\|B^*\|_F \le r_0/4$ and $\|A^*\|_F \le r_0/4$ (since $s_1(q)/c_1 \le c_1$), so $\|(A^*, B^*)\|_F \le \frac{\sqrt{2}}{4} r_0 < \frac{2}{5} r_0$; moreover $P_{W_2} B^*$ has $b_k'$ singular values equal to $c_1$, and $A^* P_{W_2}$ has $a_k'$ singular values equal to $c_1$. Splitting hidden indices into $\{1,\dots,b_k\}$ and $\{b_k+1,\dots,H\}$ writes $B = (B_1\ B_2)$ and $A = \binom{A_1}{A_2}$ with $B_1^* \in \mathbb{R}^{H \times b_k}$ and $A_2^* \in \mathbb{R}^{(H-b_k) \times H}$ having all singular values equal to $c_1$. In a $q$-independent neighborhood of $(B_1^*, A_2^*)$, every pair $(A, B) \in F_k^{\mathrm{top}}(q)$ is parametrized smoothly and bijectively by $(B_1, X, A_2)$ where $B_1 \in \mathbb{R}^{H \times b_k}$ satisfies $\operatorname{span}(e_1,\dots,e_k) \subseteq \operatorname{im}(B_1)$ (a smooth manifold of dimension $H b_k - k(H - b_k)$, independent of $q$), $X \in \mathbb{R}^{b_k \times (H-b_k)}$, and $A_2 \in \mathbb{R}^{(H-b_k) \times H}$, via
$$B_2 = B_1 X, \qquad A_1 = (B_1^\top B_1)^{-1} B_1^\top \Phi_k(q) - X A_2.$$
The total parameter dimension is $H^2 + (b_k - k)(H - b_k) = \dim F_k(q)$, and the chart depends on $q$ solely through the linear term $(B_1^\top B_1)^{-1} B_1^\top \Phi_k(q) \to 0$ in $C^\infty$. Restricting $(B_1, X, A_2)$ to a fixed small $q$-independent neighborhood of $(B_1^*, 0, A_2^*)$ inside $B_{r_0/2}(0)$ yields a smooth chart $\Omega_k(q) \subset F_k^{\mathrm{top}}(q) \cap B_{r_0/2}(0)$ with uniform $\mathcal{H}^{\dim F_k}$-measure $\ge c_W > 0$, uniformly bounded second fundamental form, and $\sigma_{b_k'}(P_{W_2} B) > c_1/2$, $\sigma_{a_k'}(A P_{W_2}) > c_1/2$.

Now let $(A, B) \in \Omega_k(q)$ and suppose $(A', B') \in F_{k'}(q)$ satisfies $\|A' - A\|_F < c_1/4$ and $\|B' - B\|_F < c_1/4$.
1. By Weyl's singular-value perturbation inequality, $\sigma_{b_k'}(P_{W_2} B') > c_1/4 > 0$ and $\sigma_{a_k'}(A' P_{W_2}) > c_1/4 > 0$, so $\operatorname{rank}(P_{W_2} B') \ge b_k'$ and $\operatorname{rank}(A' P_{W_2}) \ge a_k'$.
2. Because $B' A' = \Phi_{k'}(q)$ has image and row space equal to $W_1$, we have $W_1 \subseteq \operatorname{im}(B') \cap \ker P_{W_2}$ and $W_1 \subseteq \operatorname{im}((A')^\top) \cap \ker P_{W_2}$. Applying rank-nullity (`MAISO78.subspace_rank_nullity_lower`) to $P_{W_2}$ restricted to $\operatorname{im}(B')$ and $\operatorname{im}((A')^\top)$ gives
   $$\operatorname{rank}(B') \ge b_k' + k', \qquad \operatorname{rank}(A') \ge a_k' + k'.$$
3. Summing yields $\operatorname{rank}(B') + \operatorname{rank}(A') \ge b_k' + a_k' + 2k' \ge (H - k' + 1) + 2k' = H + k' + 1$, contradicting Sylvester's rank inequality $\operatorname{rank}(B') + \operatorname{rank}(A') \le H + \operatorname{rank}(B' A') = H + k'$ (`MAISO78.macroscopic_separation_sylvester`). $\square$

### Lemma 1 (Uniform Tube Volume Bounds for $F_k(q)$)

*For every $0 \le k \le r < H$, every $\Phi_k(q)$ with $s_1(q)$ sufficiently small, and every $\delta \in (0, \delta_0(W)]$,*
$$c_W\,\delta^{2\lambda_k^{\mathrm{AW}}} \le \int_{U_k(q,\delta)} \pi(w)\,dw \le C_W\,\delta^{2\lambda_k^{\mathrm{AW}}}, \tag{3}$$
*where $U_k(q,\delta) = \{w \in W : \operatorname{dist}(w, F_k(q)) < \delta\}$, with constants $0 < c_W \le C_W < \infty$ independent of $q$ and $\delta$.*

**Proof.**
- *Upper bound:* $F_k(q) = \{(A,B) \in \mathbb{R}^{2H^2} : BA - \Phi_k(q) = 0\}$ is a real algebraic set defined by $H^2$ quadratic polynomials with dimension $p_k = 2H^2 - 2\lambda_k^{\mathrm{AW}}$. By Wongkew's tubular-neighborhood bound (Wongkew 1993, *Pacific J. Math.* 159(1), Theorem 1), for every $R > 0$ and $\delta \in (0, R]$,
  $$\operatorname{Vol}_{2H^2}\bigl(\{w \in B_R(0) : \operatorname{dist}(w, F_k(q)) < \delta\}\bigr) \le C(H, R)\,\delta^{2H^2 - p_k} = C(H, R)\,\delta^{2\lambda_k^{\mathrm{AW}}},$$
  with $C(H, R)$ depending only on $H$ and $R$ (independent of $\Phi_k(q)$). Multiplying by $\sup_W \pi$ gives the upper bound.
- *Lower bound:* The explicit $C^\infty$-uniform chart $\Omega_k(q) \subset F_k^{\mathrm{top}}(q) \cap B_{r_0/2}(0)$ of Theorem 1 has uniform $\mathcal{H}^{p_k}$-measure $\ge c_W' > 0$ and uniformly bounded second fundamental form (independent of $q$ as $s_1(q) \to 0$). Its normal $\delta$-tube inside $W$ has volume $\ge c_W''\,\delta^{2\lambda_k^{\mathrm{AW}}}$; multiplying by $\inf_W \pi > 0$ gives the lower bound. $\square$

### Lemma 2 (SVD Zero-Fiber Lower Bound)

*For every $(A, B) \in \mathbb{R}^{H\times H} \times \mathbb{R}^{H\times H}$,*
$$\operatorname{dist}\bigl((A, B), F_0\bigr)^2 \le \sqrt{H}\,\|BA\|_F. \tag{4}$$

**Proof.** Let $B = \sum_{j=1}^H \sigma_j p_j q_j^\top$ be an SVD of $B$ ($\sigma_j \ge 0$), and write $A = \sum_{j=1}^H q_j r_j^\top$. Set $B' = \sum_{\sigma_j > \|r_j\|} \sigma_j p_j q_j^\top$ and $A' = \sum_{\sigma_j \le \|r_j\|} q_j r_j^\top$. Then $B' A' = 0$, so $(A', B') \in F_0$, $\|BA\|_F^2 = \sum_{j=1}^H \sigma_j^2 \|r_j\|^2$, and
$$\operatorname{dist}((A, B), F_0)^2 \le \|A - A'\|_F^2 + \|B - B'\|_F^2 = \sum_{j=1}^H \min(\sigma_j^2, \|r_j\|^2) \le \sum_{j=1}^H \sigma_j \|r_j\| \le \sqrt{H}\,\|BA\|_F,$$
by `MAISO78.svd_zero_fiber_lower_bound`. $\square$

---

## 3. Unconditional Refutation of Literal Part (a) (Theorems 2A and 2B)

### 3.1 Theorem 2A (Unconditional Refutation for the True Critical Sets $C_k^{\mathrm{crit}}(q)$)

*Let $C_k^{\mathrm{crit}}(q) = \{(A,B) : BA = \Phi_k(q),\ A v_\alpha = 0,\ B^\top u_\alpha = 0\ (k < \alpha \le r)\}$ be the exact stationarity critical sets of `MAIS-A7`, §2.2, and put $U_k^{\mathrm{crit}}(q,\delta) = \{w \in W : \operatorname{dist}(w, C_k^{\mathrm{crit}}(q)) < \delta\}$ on any compact $W \subset \mathbb{R}^{2H^2}$ with $(0,0) \in \operatorname{int}(W)$ and smooth positive prior $\pi$. Fix any well-separated spectral family and set $n(q) := \lfloor n_1(q)^{1/4}\rfloor$ (which satisfies $n(q) \to \infty$, $n(q) = o(n_1(q)) = O(n_r(q))$, $k^*(q,n(q)) = 0$, and $\min_k |n(q) - n_k(q)| \ge \tfrac12 n_1(q) \gg c\sqrt{n\log n}$ for every $c > 0$).*
1. *(Reversed codimension staircase, all $H > r \ge 1$)* Writing $d_k = H - r + k$, $\dim C_k^{\mathrm{crit}}(q) = \max_{k \le b \le d_k}[d_k H + (b-k)(d_k-b) + b(r-k)]$ satisfies $\dim C_{k+1}^{\mathrm{crit}}(q) - \dim C_k^{\mathrm{crit}}(q) \ge 2(r-k) - 1 \ge 1$ for every $0 \le k < r$ (`MAISO78.critDim_step_strict_mono`), while $\dim C_r^{\mathrm{crit}}(q) = H^2 + \lfloor (H-r)^2/4\rfloor$ (`MAISO78.critDim_optimal`). Hence the ambient codimensions $c_k = 2H^2 - \dim C_k^{\mathrm{crit}}(q)$ satisfy $c_0 > c_1 > \dots > c_r = 2\lambda_r^{\mathrm{AW}}$. Consequently, for **every** $H > r \ge 1$ and every schedule with $\delta_{q,n(q)} \le n(q)^{-1/2}$,
   $$\mathbb{P}\Bigl(Z\bigl(U_r^{\mathrm{crit}}(q,\delta_{q,n})\bigr) > Z\bigl(U_0^{\mathrm{crit}}(q,\delta_{q,n})\bigr)\Bigr) \longrightarrow 1.$$
2. *(All radius schedules at $H = 2, r = 1$)* At $H = 2, r = 1$ ($c_0 = 5 > 4 = c_1$, `MAISO78.critDim_H2_r1`), for **every** radius schedule $\delta_{q,n} \to 0$ without restriction,
   $$\mathbb{P}\Bigl(Z\bigl(U_1^{\mathrm{crit}}(q,\delta_{q,n})\bigr) > Z\bigl(U_0^{\mathrm{crit}}(q,\delta_{q,n})\bigr)\Bigr) \longrightarrow 1.$$

**Proof.** Put $n = n(q) = \lfloor n_1(q)^{1/4}\rfloor$. Since $s_1(q)^2 = 2\Delta\lambda_1 \frac{\log n_1(q)}{n_1(q)}$ and $n_1(q) \ge n^4$, we have $s_1(q) = O(\sqrt{\log n_1}/n^2)$, $\sqrt{s_1(q)} = o(n^{-1/2})$, and $n\|\Phi(q)\|_F^2 \le r n s_1(q)^2 \to 0$. For any $M \ge 1$, set $E_M := \{\|\hat\Sigma - I_H\|_{\mathrm{op}} \le \tfrac12,\ \|\hat G\|_F \le M\}$; then $\liminf_{q\to\infty}\mathbb{P}(E_M) \ge \mathbb{P}(\|G\|_F < M) \to 1$ as $M \to \infty$. On $E_M$, $\frac12 I_H \preceq \hat\Sigma \preceq \frac32 I_H$ and (2) gives $\mathcal{E}(w) \le -\frac{n}{8}\|BA-\Phi\|_F^2 + 2M^2 \le -\frac{n}{16}\|BA\|_F^2 + 2M^2 + 1$ for large $q$, whereas $\|BA-\Phi\|_F \le L n^{-1/2}$ implies $\mathcal{E}(w) \ge -\frac34 L^2 - L M$.

*Proof of (1):* For $\delta \le n^{-1/2}$, every $w \in U_r^{\mathrm{crit}}(q,\delta) = U_r(q,\delta)$ has $\|BA-\Phi\|_F \le L_W \delta \le L_W n^{-1/2}$, so Lemma 1 gives $\widetilde Z(U_r^{\mathrm{crit}}) \ge c_1 e^{-C_1(M)} \delta^{c_r}$. Meanwhile $C_0^{\mathrm{crit}}(q)$ is an algebraic set of codimension $c_0 > c_r$ defined by $H^2$ quadratic and $2rH$ linear equations, so Wongkew's bound gives $\widetilde Z(U_0^{\mathrm{crit}}) \le C_0 e^{2M^2+1} \delta^{c_0}$. Thus $\widetilde Z(U_0^{\mathrm{crit}})/\widetilde Z(U_r^{\mathrm{crit}}) \le C_2(M) \delta^{c_0 - c_r} \to 0$ on $E_M$; letting $M \to \infty$ proves (1).

*Proof of (2):* At $H = 2, r = 1$, (1) settles $\delta \le n^{-1/2}$, so assume $n^{-1/2} < \delta = \delta_{q,n} \to 0$ and write $s = s_1(q)$.
- *Lower bound on $\widetilde Z(U_1^{\mathrm{crit}} \setminus U_0^{\mathrm{crit}})$:* Parametrize $\mathcal{B}_1 \subset B_{r_0}(0)$ by
  $$B = \begin{pmatrix} \sigma_1\cos\theta & 0 \\ \sigma_1\sin\theta & \sigma_2 \end{pmatrix} R(\phi)^\top, \qquad A = R(\phi)\begin{pmatrix} a_{11} & a_{12} \\ r_{21} & r_{22} \end{pmatrix},$$
  with $\sigma_1, r_{21}, r_{22} \in [r_0/4, r_0/2]$, $\phi \in [0, \pi/2]$, $\theta \in [0, \min(\delta/(4r_0), \pi/4)]$, and $|a_{11}|, |a_{12}|, |\sigma_2| \le (10\sqrt{n})^{-1}$. Setting $\theta \mapsto 0$, $\sigma_2 \mapsto 0$, $a_{11} \mapsto s/\sigma_1$, $a_{12} \mapsto 0$ lands in $C_1^{\mathrm{crit}}(q)$ at squared Frobenius distance $\le (\frac{\delta}{8})^2 + (\frac{\delta}{10})^2 + (\frac{\delta}{5})^2 + (\frac{\delta}{10})^2 < \delta^2$, so $\mathcal{B}_1 \subset U_1^{\mathrm{crit}}$. Every $(A_0,B_0) \in C_0^{\mathrm{crit}}(q)$ has row $1$ of $B_0$ zero, whereas $\|e_1^\top B\|_2 = \sigma_1\cos\theta \ge r_0/(4\sqrt{2}) > \delta$ on $\mathcal{B}_1$, so $\mathcal{B}_1 \subset U_1^{\mathrm{crit}} \setminus U_0^{\mathrm{crit}}$. On $\mathcal{B}_1$, $\|BA - \Phi\|_F = O(n^{-1/2})$, so $\mathcal{E}(w) \ge -C_3(M)$ on $E_M$. The map $(\sigma_1,\sigma_2,\theta,\phi) \mapsto B$ is injective on $\sigma_1 > 0, \theta \in [0,\pi/4], \phi \in [0,\pi/2]$ (row $1$ of $B$ is $\sigma_1\cos\theta(\cos\phi, \sin\phi)$, recovering $\phi$ then $B R(\phi)$ uniquely) with exact Jacobian $|\det| = \sigma_1^2 \cos\theta \ge r_0^2/(16\sqrt{2})$, giving $\widetilde Z(U_1^{\mathrm{crit}} \setminus U_0^{\mathrm{crit}}) \ge c_3 e^{-C_3(M)}\,\delta\, n^{-3/2}$.
- *Upper bound on $\widetilde Z(U_0^{\mathrm{crit}} \setminus U_1^{\mathrm{crit}})$:* Since $(\sqrt{s}\,e_1 e_1^\top, \sqrt{s}\,e_1 e_1^\top) \in C_1^{\mathrm{crit}}(q)$ has norm $\sqrt{2s} = o(n^{-1/2}) < \delta/2$, every $(A,B) \in U_0^{\mathrm{crit}} \setminus U_1^{\mathrm{crit}}$ satisfies $\|(A,B)\|_F \ge \delta/2$ (so $\sigma_1(B) \ge \delta/4$ or $\sigma_1(A) \ge \delta/4$) together with $\|e_1^\top B\|_2 < \delta$ and $\|A e_1\|_2 < \delta$. On the half $\sigma_1(B) \ge \delta/4$, write the SVD $B = U\operatorname{diag}(\sigma_1,\sigma_2)V^\top$ ($\sigma_1 \ge \sigma_2 \ge 0$) and $A = VR$ (rows $r_1^\top, r_2^\top$). Then $\|e_1^\top B\|_2 < \delta \implies |u_{11}| < \delta/\sigma_1$ (angular measure $\le 4\pi \delta/\sigma_1$ on $O(2)$), and $\|A e_1\|_2 < \delta \implies |r_{11}| < \delta$, $|r_{21}| < \delta$. Integrating $r_1 \in \mathbb{R}^2$ against $e^{-\frac{n}{16}\sigma_1^2\|r_1\|^2}$ gives $\frac{16\pi}{n\sigma_1^2}$, cancelling $|\sigma_1^2-\sigma_2^2| \le \sigma_1^2$. Integrating $r_2 \in (-\delta,\delta)\times(-R,R)$ gives $\le \min(2\delta, \frac{4\sqrt{\pi}}{\sqrt{n}\sigma_2})\min(2R, \frac{4\sqrt{\pi}}{\sqrt{n}\sigma_2})$, whose $\sigma_2$-integral over $[0,R]$ (split at $n^{-1/2}$ and $\min(R, (\sqrt{n}\delta)^{-1})$) is $\le C_4 \frac{\delta\log(2/\delta)}{\sqrt{n}}$. Finally $\int_{\delta/4}^R \frac{4\pi\delta}{\sigma_1}\,d\sigma_1 = 4\pi\delta\log(4R/\delta)$. By $(A,B) \mapsto (B^\top, A^\top)$, the $\sigma_1(A) \ge \delta/4$ half obeys the identical bound, yielding $\widetilde Z(U_0^{\mathrm{crit}} \setminus U_1^{\mathrm{crit}}) \le C_5 e^{2M^2+1}\,\delta^2(\log(4R/\delta))^2 n^{-3/2}$.

Comparing the two bounds on $E_M$, $\widetilde Z(U_0^{\mathrm{crit}} \setminus U_1^{\mathrm{crit}}) / \widetilde Z(U_1^{\mathrm{crit}} \setminus U_0^{\mathrm{crit}}) \le C_6(M)\,\delta(\log(4R/\delta))^2 \to 0$. Letting $M \to \infty$ proves (2). $\square$

### 3.2 Theorem 2B (Unconditional Refutation of the Printed $c\sqrt{n\log n}$ Strip even for Relaxed Fibers $F_k(q)$)

*(i) Fix $H = 2, r = 1$, any well-separated spectral family $s_1(q) \to 0$, any compact $W \subset \mathbb{R}^8$ with $(0,0) \in \operatorname{int}(W)$, and any smooth positive prior $\pi$ on $W$. For **every** constant $c > 0$ and **every** radius schedule $\delta_{q,n} \to 0$, set $n_+(q) = \lceil n_1(q) + 2c\sqrt{n_1(q)\log n_1(q)}\rceil$. Then $k^*(q, n_+(q)) = 1$ for all sufficiently large $q$ and $n_+(q)$ satisfies the printed exclusion condition $\min_k |n_+(q) - n_k(q)| \ge c\sqrt{n_+(q)\log n_+(q)}$, yet on the relaxed fiber windows $U_k^{q,n} = \{w \in W : \operatorname{dist}(w, F_k(q)) < \delta_{q,n}\}$,*
$$\liminf_{q\to\infty} \mathbb{P}\bigl(Z(U_0^{q,n_+}) > Z(U_1^{q,n_+})\bigr) \ge \frac{47}{50}(\Phi(2)-\Phi(1))(2\Phi(2)-1)^3 > 0.111.$$

*(ii) For **every** $H > r \ge 1$, every well-separated spectral family, every compact $W$ with $(0,0) \in \operatorname{int}(W)$, every smooth positive prior $\pi$, every $c > 0$, and every schedule satisfying $\delta_{q,n_+} \le s_r(q)\exp\bigl(\tfrac{1}{4\lambda_r^{\mathrm{AW}}}\sqrt{\log n_r(q)}\bigr)$ at $n_+(q) = \lceil n_r(q) + 2c\sqrt{n_r(q)\log n_r(q)}\rceil$,*
$$\liminf_{q\to\infty} \mathbb{P}\bigl(Z(U_{r-1}^{q,n_+}) > Z(U_r^{q,n_+})\bigr) \ge \frac{1}{2}(\Phi(2)-\Phi(1))(2\Phi(2)-1)^{H^2-1} > 0.$$

**Proof.** Write $n = n_+(q)$, $s = s_r(q)$, and $\delta = \delta_{q,n}$. Since $n_r(q)/\log n_r(q) = 2\Delta\lambda_r / s^2$, `MAISO78.exclusion_strip_gap_bound` yields
$$0 \le \frac{n}{2} s^2 - \Delta\lambda_r \log n \le \Delta\lambda_r \frac{n - n_r(q)}{n_r(q)} \log n_r(q) = O\left(\frac{(\log n_r)^{3/2}}{\sqrt{n_r}}\right) \to 0, \tag{5}$$
and $\sqrt{n}\,s = \sqrt{2\Delta\lambda_r \log n_r}(1+o(1))$. Because $n > n_r(q) > \dots > n_1(q)$ for large $q$, we have $k^*(q,n) = r$ and $\min_{1\le k \le r}|n - n_k(q)| = n - n_r(q) \ge c\sqrt{n\log n}$ for all large $q$.

Set $M_H := \max\bigl(10,\ \sqrt{2 H(H+1)}\bigr)$ (so $M_2 = 10$) and define the bounded open fixed-probability event
$$E_1 := \left\{\sqrt{n}\|\hat\Sigma - I_H\|_{\mathrm{op}} < M_H,\quad -2 < \hat G_{rr} < -1,\quad |\hat G_{ij}| < 2 \text{ for all } (i,j) \ne (r,r)\right\}.$$
Let us compute $\liminf_{n\to\infty}\mathbb{P}(E_1)$ via the joint central limit theorem for $(\hat G, \sqrt{n}(\hat\Sigma - I_H))$. Since $(x_i, \xi_i)$ are i.i.d. standard Gaussian with $\xi_i \perp x_i$ and $\mathbb{E}[\xi_i] = 0$, the cross-covariances vanish identically:
$$\mathrm{Cov}\bigl(\xi_{i,a} x_{i,b},\ x_{i,c} x_{i,d} - \delta_{cd}\bigr) = \mathbb{E}[\xi_{i,a}]\,\mathbb{E}\bigl[x_{i,b}(x_{i,c} x_{i,d} - \delta_{cd})\bigr] = 0.$$
Hence $(\hat G, \sqrt{n}(\hat\Sigma - I_H)) \xrightarrow{d} (G, Z)$ jointly, where $G \in \mathbb{R}^{H\times H}$ has i.i.d. $\mathcal{N}(0, 1)$ entries and $Z \in \mathbb{R}^{H\times H}$ is an **independent** self-adjoint Gaussian matrix with independent upper-triangular entries $Z_{ii} \sim \mathcal{N}(0, 2)$ and $Z_{ij} = Z_{ji} \sim \mathcal{N}(0, 1)$ ($1 \le i < j \le H$). Because the defining region of $E_1$ is open in $\mathbb{R}^{H^2} \times \mathbb{R}^{H(H+1)/2}$, Portmanteau's theorem gives
$$\liminf_{n\to\infty}\mathbb{P}(E_1) \ge \mathbb{P}\bigl(\|Z\|_{\mathrm{op}} < M_H\bigr)\cdot (\Phi(2)-\Phi(1))(2\Phi(2)-1)^{H^2-1}.$$
Now $\mathbb{E}[\|Z\|_F^2] = \sum_{i=1}^H \mathbb{E}[Z_{ii}^2] + 2\sum_{1\le i < j \le H} \mathbb{E}[Z_{ij}^2] = 2H + H(H-1) = H(H+1)$, and $\|Z\|_{\mathrm{op}} \le \|Z\|_F$. By Markov's inequality (`MAISO78.cov_chebyshev_bounds`),
$$\mathbb{P}(\|Z\|_{\mathrm{op}} < M_H) \ge \mathbb{P}(\|Z\|_F^2 < M_H^2) \ge 1 - \frac{H(H+1)}{M_H^2} \ge \frac{1}{2}$$
for every $H \ge 2$, and at $H = 2$ with $M_2 = 10$ this gives $\mathbb{P}(\|Z\|_{\mathrm{op}} < 10) \ge 1 - \frac{6}{100} = \frac{47}{50} = 0.94$, yielding
$$\liminf_{n\to\infty}\mathbb{P}(E_1) \ge \frac{47}{50}(\Phi(2)-\Phi(1))(2\Phi(2)-1)^3 > 0.111 \quad (H = 2).$$
*(Remark: even at the literal threshold $10$ for arbitrary fixed $H \ge 2$, the nondegenerate centered Gaussian law of $Z$ puts strictly positive mass on $\{\|Z\|_{\mathrm{op}} < 10\} \supset \{|Z_{ii}| < 10/H,\ |Z_{ij}| < 10/H\}$, giving $\mathbb{P}(\|Z\|_{\mathrm{op}} < 10) \ge (2\Phi(10/(\sqrt{2}H)) - 1)^H (2\Phi(10/H) - 1)^{H(H-1)/2} > 0$.)* On $E_1$, $\|\hat\Sigma - I_H\|_{\mathrm{op}} < M_H n^{-1/2} \to 0$ (so $\hat\Sigma \succeq \frac{1}{2} I_H$ for all large $q$) and every entry satisfies $|\hat G_{ij}| < 2$, hence $\|\hat G\|_F^2 < 4 H^2$ deterministically (`MAISO78.event_E1_frobenius_bound`).

#### Case 1 (All $H > r \ge 1$): $0 < \delta \le s \exp\bigl(\tfrac{1}{4\lambda_r^{\mathrm{AW}}}\sqrt{\log n_r}\bigr)$ (proving (ii) and Case 1 of (i)).

On $E_1$, (1) and $\|\hat G\|_F^2 < 4 H^2$ give $\mathcal{E}(w) \le \frac12\operatorname{tr}(\hat G \hat\Sigma^{-1} \hat G^\top) \le 4 H^2$ everywhere on $W$, so Lemma 1 yields $\widetilde Z_r \le e^{4 H^2} C_W\,\delta^{2\lambda_r^{\mathrm{AW}}}$. For $\widetilde Z_{r-1}$, let $\rho := \min(\delta, n^{-1/2})$ and take the normal $\rho$-tube $T_\rho$ around $\Omega_{r-1}(q) \subset F_{r-1}^{\mathrm{top}}(q) \cap \operatorname{int}(W)$. Writing each $w \in T_\rho$ as $w = w_0 + v$ with $w_0 = (A_0, B_0) \in \Omega_{r-1}(q)$ and $v = (\delta A, \delta B) \in N_{w_0} F_{r-1}^{\mathrm{top}}(q)$ ($\|v\|_F < \rho$), we have $D(w) = -s e_r e_r^\top + \Delta(w)$ where $\Delta(w) = L_{w_0}(v) + \delta B\,\delta A$, $L_{w_0}(v) := B_0 \delta A + \delta B A_0$, and $\|\Delta(w)\|_F \le L_W \rho \le L_W n^{-1/2}$. Reflecting $v \mapsto -v$ negates the linear functional $v \mapsto \operatorname{tr}(e_r e_r^\top \hat\Sigma L_{w_0}(v)^\top)$ while preserving normal-tube volume up to $1 + O(\rho)$, so the half-tube $T_\rho^+ := \{w_0 + v \in T_\rho : \operatorname{tr}(e_r e_r^\top \hat\Sigma L_{w_0}(v)^\top) \ge 0\}$ satisfies $\int_{T_\rho^+} \pi(w)\,dw \ge c_1 \rho^{2\lambda_{r-1}^{\mathrm{AW}}}$. Since the quadratic remainder obeys $n s |\operatorname{tr}(e_r e_r^\top \hat\Sigma (\delta B\,\delta A)^\top)| \le n s \|\hat\Sigma\|_{\mathrm{op}} \rho^2 \le 2 s = o(1)$, on $T_\rho^+$ we have
$$\mathcal{E}(w) \ge -\frac{n}{2} s^2 \hat\Sigma_{rr} + \sqrt{n}\,s\,(-\hat G_{rr}) - 2s - \frac{n}{2}\|\Delta\|_F^2 \|\hat\Sigma\|_{\mathrm{op}} - \sqrt{n}\|\Delta\|_F \|\hat G\|_F.$$
On $E_1$, $\frac{n}{2} s^2 \hat\Sigma_{rr} = \Delta\lambda_r \log n + o(1)$ by (5), $-\hat G_{rr} \ge 1$ gives $\sqrt{n}\,s\,(-\hat G_{rr}) \ge \sqrt{2\Delta\lambda_r \log n_r}(1-o(1)) \ge \sqrt{\log n_r}(1-o(1))$ (since $\Delta\lambda_r \ge 1/2$), and the $\Delta$-terms are $O(1)$. Hence on $E_1$,
$$\widetilde Z_{r-1} \ge c_2\,\rho^{2\lambda_{r-1}^{\mathrm{AW}}}\,n^{-\Delta\lambda_r}\,e^{\frac{3}{4}\sqrt{\log n_r}}.$$
Taking the ratio on $E_1$:
- If $\delta \le n^{-1/2}$ ($\rho = \delta$):
  $$\frac{\widetilde Z_r}{\widetilde Z_{r-1}} \le C_1\,\delta^{2\Delta\lambda_r}\,n^{\Delta\lambda_r}\,e^{-\frac{3}{4}\sqrt{\log n_r}} \le C_1\,e^{-\frac{3}{4}\sqrt{\log n_r}} \to 0.$$
- If $n^{-1/2} < \delta \le s \exp\bigl(\tfrac{1}{4\lambda_r^{\mathrm{AW}}}\sqrt{\log n_r}\bigr)$ ($\rho = n^{-1/2}$): since $s^2 = O(\frac{\log n_r}{n})$, $\delta^{2\lambda_r^{\mathrm{AW}}} \le C_2 n^{-\lambda_r^{\mathrm{AW}}}(\log n_r)^{\lambda_r^{\mathrm{AW}}} e^{\frac12\sqrt{\log n_r}}$, so
  $$\frac{\widetilde Z_r}{\widetilde Z_{r-1}} \le C_3\,(\log n_r)^{\lambda_r^{\mathrm{AW}}}\,e^{-\frac{1}{4}\sqrt{\log n_r}} \to 0.$$
Thus $\widetilde Z_{r-1} > \widetilde Z_r$ on $E_1$ for all sufficiently large $q$.

#### Case 2 ($H = 2, r = 1$): $s(\log\log n_1)^2 < \delta \le 4\sqrt{s}$.

Here $\lambda_0^{\mathrm{AW}} = 3/2$, $\lambda_1^{\mathrm{AW}} = 2$, $n s^2 = \log n_1 + o(1)$, and $s = \sqrt{\frac{\log n_1}{n}}(1+o(1))$. Work on $E_0 := \{\|\hat\Sigma - I_2\|_{\mathrm{op}} \le 10 n^{-1/2},\ \|\hat G\|_F \le 10\}$, which contains $E_1$ literally since $\|\hat G\|_F < 4 < 10$ on $E_1$ (`MAISO78.event_E1_frobenius_bound`).

*Lower bound on $\widetilde Z(U_0 \setminus U_1)$:* Consider the 8-dimensional box $\mathcal{B} \subset B_{r_0}(0) \subset W$ parametrized by
$$B = \begin{pmatrix} \sigma_1\cos\theta & 0 \\ \sigma_1\sin\theta & \sigma_2 \end{pmatrix} R(\phi)^\top, \qquad A = R(\phi) \begin{pmatrix} s/\sigma_1 + a_1 & a_2 \\ r_{21} & r_{22} \end{pmatrix},$$
with $\sigma_1, r_{21}, r_{22} \in [r_0/4, r_0/2]$, $\phi \in [0, \pi/2]$, $|a_1|, |a_2|, |\sigma_2| \le (10\sqrt{n})^{-1}$, and $\theta \in [8\delta/r_0,\ (10\sqrt{\log n_1})^{-1}]$ (nonempty of width $\ge (20\sqrt{\log n_1})^{-1}$ for large $q$ since $\delta \le 4\sqrt{s} = o((\log n_1)^{-1/2})$).
1. *$\mathcal{B} \subset U_0$:* Setting $a_1 \mapsto -s/\sigma_1, a_2 \mapsto 0, \sigma_2 \mapsto 0$ lands in $F_0$ at Frobenius distance $\le \frac{4s}{r_0} + \frac{1}{\sqrt{n}} < \delta$ (as $\delta > s(\log\log n_1)^2$).
2. *$\mathcal{B} \cap U_1 = \emptyset$:* Any $(A', B') \in F_1(q)$ satisfies $\operatorname{rank} B' = 1$ or $\operatorname{rank} A' = 1$ by Sylvester's inequality. If $\operatorname{rank} B' = 1$, then $\operatorname{im}(B') = \operatorname{span}(e_1)$ so row $2$ of $B'$ vanishes, giving $\|B - B'\|_F \ge \sigma_1 \sin\theta \ge \frac{r_0}{4} \cdot \frac{1}{2}(8\delta/r_0) = \delta$. If $\operatorname{rank} A' = 1$, then $\operatorname{im}((A')^\top) = \operatorname{span}(e_1)$ so column $2$ of $A'$ vanishes, giving $\|A - A'\|_F \ge \|A e_2\|_2 \ge r_{22} \ge r_0/4 > \delta$. Thus $\mathcal{B} \subset U_0 \setminus U_1$.
3. *Mass of $\mathcal{B}$:* On $\mathcal{B}$, every entry of $BA - s e_1 e_1^\top$ is $O(s\theta^2 + s\theta + n^{-1/2}) = O(n^{-1/2})$, so $\mathcal{E}(w) \ge -C_3$ on $E_0$. As in Theorem 2A, the parametrization is injective on $\phi \in [0,\pi/2]$ with exact Jacobian $|\det| = \sigma_1^2 \cos\theta \asymp r_0^2 \asymp 1$, giving
   $$\widetilde Z(U_0 \setminus U_1) \ge \widetilde Z(\mathcal{B}) \ge c_3\,\frac{n^{-3/2}}{\sqrt{\log n_1}}. \tag{6}$$

*Upper bound on $\widetilde Z(U_1 \setminus U_0)$:* On $E_0$, (2) gives $\mathcal{E}(w) \le -\frac{n}{8}\|BA - \Phi\|_F^2 + 200$. Write $B = U\operatorname{diag}(\sigma_1, \sigma_2)V^\top$ ($\sigma_1 \ge \sigma_2 \ge 0$, $u_{11} = \cos\theta, u_{12} = \sin\theta$) and $A = V R$ (rows $r_1^\top, r_2^\top$), so $\|BA-\Phi\|_F^2 = \|\sigma_1 r_1 - p_1\|^2 + \|\sigma_2 r_2 - p_2\|^2$ with $\|p_1\| = s|\cos\theta|$, $\|p_2\| = s|\sin\theta|$, and $dA\,dB = c|\sigma_1^2-\sigma_2^2|\,d\sigma_1\,d\sigma_2\,d\theta\,d\phi\,dr_1\,dr_2$. On $U_1 \setminus U_0$, $\operatorname{dist}((A,B), F_0) \ge \delta$, so $\max\bigl(\min(\sigma_1, \|r_1\|),\ \min(\sigma_2, \|r_2\|)\bigr) \ge \delta/\sqrt{2}$ by the proof of Lemma 2:
- *Region 2a ($\min(\sigma_2, \|r_2\|) \ge \delta/\sqrt{2}$):* Integrating $r_1, r_2 \in \mathbb{R}^2$ gives $\frac{8\pi}{n\sigma_1^2} \cdot \frac{8\pi}{n\sigma_2^2}$; $|\sigma_1^2 - \sigma_2^2| \le \sigma_1^2$ cancels $\sigma_1^{-2}$, leaving
  $$C \int_0^R \frac{d\sigma_1}{n} \int_{\delta/\sqrt{2}}^R \frac{d\sigma_2}{n\sigma_2^2} \le \frac{C'}{n^2 \delta} \le \frac{C'}{n^2 s (\log\log n_1)^2} = o\left(\frac{n^{-3/2}}{\sqrt{\log n_1}}\right).$$
- *Region 2b(i) ($\min(\sigma_1, \|r_1\|) \ge \delta/\sqrt{2}$ and $\sigma_1 > 4s/\delta$):* Here $\sigma_1\|r_1\| > 2\sqrt{2}\,s$, so $\|\sigma_1 r_1 - p_1\| \ge (2\sqrt{2}-1)s > 1.8 s$, giving $e^{-\frac{n}{16}\|\sigma_1 r_1 - p_1\|^2} \le n^{-0.2}$. For the remaining integral, integrating $r_1$ against $e^{-\frac{n}{16}\|\sigma_1 r_1 - p_1\|^2}$ cancels $|\sigma_1^2-\sigma_2^2| \le \sigma_1^2$ to yield $O(n^{-1})$, and integrating $r_2$ then $\sigma_2 \in [0,R]$ gives $\int_0^R \min(\pi R^2, \frac{8\pi}{n\sigma_2^2})\,d\sigma_2 = O(n^{-1/2})$ (splitting at $n^{-1/2}$), contributing $O(n^{-1.7}) = o\bigl(n^{-3/2}/\sqrt{\log n_1}\bigr)$.
- *Region 2b(ii) ($\delta/\sqrt{2} \le \sigma_1 \le 4s/\delta$):* Integrating $r_1$ cancels $\sigma_1^2$ to give $\frac{C}{n}$, and integrating $\sigma_1 \in [\delta/\sqrt{2}, 4s/\delta]$ gives $\frac{4Cs}{n\delta}$. Using half the $r_2$-exponent for the $r_2$-integral ($\le \min(\pi R^2, \frac{16\pi}{n\sigma_2^2})$) and half for the pointwise bound $\|\sigma_2 r_2 - p_2\| \ge \max(0, s|\sin\theta| - R\sigma_2)$, split $\sigma_2$ at $\frac{s\sin\theta}{2R}$ and $\theta$ at $\theta_0 = \arcsin(\min(1, \frac{2R}{\sqrt{n}s})) \asymp (\log n_1)^{-1/2}$:
  - for $\sigma_2 \le \frac{s\sin\theta}{2R}$, the $\sigma_2$-integral is $O(n^{-1/2})$ and $\int_0^{\pi/2} e^{-\frac{n}{64} s^2 \sin^2\theta}\,d\theta = O((\log n_1)^{-1/2})$;
  - for $\sigma_2 > \frac{s\sin\theta}{2R}$, $\theta \le \theta_0$ gives $O(n^{-1/2}\theta_0) = O((n\log n_1)^{-1/2})$, while $\theta \in [\theta_0, \pi/2]$ gives $\int_{\theta_0}^{\pi/2} \frac{32\pi R}{n s \sin\theta}\,d\theta = O\bigl(\frac{\log\log n_1}{ns}\bigr) = O\bigl(\frac{\log\log n_1}{\sqrt{n\log n_1}}\bigr)$.
  Multiplying by $\frac{4Cs}{n\delta}$ gives $O\left(\frac{s\log\log n_1}{\delta}\cdot \frac{n^{-3/2}}{\sqrt{\log n_1}}\right) = o\left(\frac{n^{-3/2}}{\sqrt{\log n_1}}\right)$ since $\delta > s(\log\log n_1)^2$.

Comparing with (6), $\widetilde Z(U_0 \setminus U_1) > \widetilde Z(U_1 \setminus U_0)$ on $E_0$ for all large $q$.

#### Case 3 ($H = 2, r = 1$): $4\sqrt{s} < \delta \to 0$.

For all large $q$, $\delta < c_0 / 2$ (where $c_0$ is from Theorem 1). On $U_1 \setminus U_0$, Lemma 2 gives $\|BA\|_F \ge \delta^2/\sqrt{2} \ge 8\sqrt{2}\,s$, hence $\|BA - \Phi\|_F \ge \delta^2/2$. On $E_0$, (2) gives $\mathcal{E}(w) \le -\frac{n}{32}\delta^4 + 200 \le -8 n s^2 + 200$, so $\widetilde Z(U_1 \setminus U_0) \le C\,n^{-8}$. Meanwhile, by Theorem 1, the $n^{-1/2}$-tube around $\Omega_0 \subset F_0 \cap \operatorname{int}(W)$ lies strictly inside $U_0 \setminus U_1$, giving $\widetilde Z(U_0 \setminus U_1) \ge c\,n^{-2} e^{-C'\sqrt{\log n_1}} \gg C n^{-8}$. Hence $\widetilde Z_0 > \widetilde Z_1$ on $E_0$ for all large $q$.

Combining Cases 1–3 along any subsequence of $q \to \infty$ proves Theorem 2B(i). $\square$

---

## 4. Unconditional Proof of Doubly-Repaired Part (a) (Theorem 3)

### Theorem 3 (Unconditional Proof on Rank-$k$ Fibers under Sharp Exclusion)

*Fix $H > r \ge 1$, any well-separated spectral family $s_1(q) > \dots > s_r(q) > 0$ with $A_k(q) = 2\Delta\lambda_k/s_k(q)^2 \to \infty$, any compact $W \subset \mathbb{R}^{2H^2}$ with $(0,0) \in \operatorname{int}(W)$, and any smooth positive prior $\pi$ on $W$. Center the windows on the rank-$k$ fibers $F_k(q) = \{BA = \Phi_k(q)\}$, i.e., $U_k^{q,n} := \{w \in W : \operatorname{dist}(w, F_k(q)) < \delta_{q,n}\}$, and set*
$$\delta_{q,n} := \frac{1}{\sqrt{n}\,\log(n+2)}.$$
*Let $\eta_n > 0$ be any sequence with $\eta_n \sqrt{\log n} \to \infty$. Then along every sequence $q \to \infty$ and $n = n(q) \to \infty$ with $n(q) = O(n_r(q))$ and $\min_{1\le k \le r} |\log(n(q)/n_k(q))| \ge \eta_n$,*
$$\mathbb{P}\Bigl(Z\bigl(U_{k^*(q,n)}^{q,n}\bigr) > \max_{k \ne k^*(q,n)} Z\bigl(U_k^{q,n}\bigr)\Bigr) \longrightarrow 1.$$

**Proof.** Put $k^* = k^*(q,n)$. Since $\psi_{q,n}(j) - \psi_{q,n}(j-1) = \frac{1}{2} s_j(q)^2 \log n \bigl(A_j(q) - n/\log n\bigr)$ and $x \mapsto x/\log x$ is strictly increasing on $[e, \infty)$ (`MAISO78.crossover_root_strict_mono`), well-separation $n_1(q) < \dots < n_r(q)$ implies $k \mapsto \psi_{q,n}(k)$ is strictly decreasing for $n_j(q) < n$ and strictly increasing for $n_j(q) > n$. Thus $k^*$ is unique, with $n \ge e^{\eta_n} n_j(q)$ for all $1 \le j \le k^*$ and $n \le e^{-\eta_n} n_j(q)$ for all $k^* < j \le r$. By Lemma 1, for every $0 \le k \le r$,
$$-\log \int_{U_k^{q,n}} \pi(w)\,dw = \lambda_k^{\mathrm{AW}}(\log n + 2\log\log(n+2)) + O(1), \tag{7}$$
uniformly in $q$ and $n$. On $U_k^{q,n}$, write $BA - \Phi(q) = R_k + \Delta_k(w)$ where $R_k = -\sum_{j=k+1}^r s_j(q) e_j e_j^\top$ and $\|\Delta_k(w)\|_F \le L_W \delta_{q,n} = \frac{L_W}{\sqrt{n}\log(n+2)}$. Note that $n\|\Delta_k\|_F^2 = O((\log n)^{-2}) = o(1)$ and $\sqrt{n}\|\Delta_k\|_F \|\hat G\|_F = O_P((\log n)^{-1}) = o_P(1)$.

**Step 1: Upper rungs $k \ge k^*$ (including $k = k^*$).** For every $j > k^*$, $n \le n_j(q)$, so monotonicity of $x \mapsto (\log x)/x$ on $[e,\infty)$ gives $n s_j(q)^2 = 2\Delta\lambda_j \frac{n \log n_j(q)}{n_j(q)} \le 2\Delta\lambda_j \log n$. Hence $\sqrt{n}\|R_k\|_F \le C\sqrt{\log n}$, so
$$n\bigl|\operatorname{tr}(R_k \hat\Sigma \Delta_k^\top)\bigr| \le C \frac{\sqrt{n}\|R_k\|_F}{\log(n+2)} = O_P\left(\frac{1}{\sqrt{\log n}}\right) = o_P(1).$$
Since $\{e_j\}$ are orthonormal, $\operatorname{tr}(R_k \hat\Sigma R_k^\top) = \sum_{j=k+1}^r s_j^2 \hat\Sigma_{jj}$, so uniformly on $U_k^{q,n}$ ($k \ge k^*$),
$$\mathcal{E}(w) = -\frac{n}{2}\sum_{j=k+1}^r s_j^2 \hat\Sigma_{jj} - \sqrt{n}\sum_{j=k+1}^r s_j \hat G_{jj} + o_P(1). \tag{8}$$
Combining (7) and (8), for every $k > k^*$:
$$\log \frac{\widetilde Z_k}{\widetilde Z_{k^*}} = \sum_{j=k^*+1}^k \left(\frac{n}{2} s_j^2 \hat\Sigma_{jj} - \Delta\lambda_j \log n + \sqrt{n}\,s_j \hat G_{jj} - 2\Delta\lambda_j \log\log(n+2)\right) + O_P(1).$$
For each $j \in \{k^*+1,\dots,k\}$, put $\alpha_j = \log(n_j(q)/n) \ge \eta_n$ and $L = \log n$. Using $\frac{n}{2} s_j^2 = \Delta\lambda_j e^{-\alpha_j}(L + \alpha_j)$, `MAISO78.upper_rung_monotonicity` gives $e^{-\alpha_j}(L + \alpha_j) \le e^{-\eta_n}(L + \eta_n)$ (for $L \ge 2$), and `MAISO78.upper_rung_gap_lower` gives $1 - e^{-\eta_n}(1 + \eta_n/L) \ge \frac{1}{4}\min(\eta_n, 1)$ for $L \ge 4$. Since $\hat\Sigma_{jj} = 1 + O_P(n^{-1/2})$ and $\sqrt{n}\,s_j |\hat G_{jj}| = O_P(\sqrt{\log n}) = o_P(\min(\eta_n, 1)\log n)$, every summand is $\le -\frac{1}{8}\Delta\lambda_j \min(\eta_n, 1)\log n + O_P(\sqrt{\log n}) \to -\infty$. Hence $\widetilde Z_k / \widetilde Z_{k^*} \xrightarrow{P} 0$ for all $k > k^*$.

**Step 2: Lower rungs $k < k^*$.** Write $R_k = R_{k^*} + D_{k,k^*}$ with $D_{k,k^*} = -\sum_{j=k+1}^{k^*} s_j e_j e_j^\top \perp R_{k^*}$. By Cauchy–Schwarz and AM–GM, on $U_k^{q,n}$,
$$n\bigl|\operatorname{tr}(R_k \hat\Sigma \Delta_k^\top)\bigr| \le \frac{C_1}{\log n}\sqrt{n}\bigl(\|D_{k,k^*}\|_F + \|R_{k^*}\|_F\bigr) \le \frac{1}{\sqrt{\log n}}\cdot \frac{n}{2}\|D_{k,k^*}\|_F^2 + O_P\left(\frac{1}{\sqrt{\log n}}\right).$$
Therefore, combining (7) and (8) (at $k^*$),
$$\log\frac{\widetilde Z_k}{\widetilde Z_{k^*}} \le \sum_{j=k+1}^{k^*} \left(-\frac{n}{2}\bigl(\hat\Sigma_{jj} - \tfrac{1}{\sqrt{\log n}}\bigr) s_j^2 + \Delta\lambda_j \log n - \sqrt{n}\,s_j \hat G_{jj} + 2\Delta\lambda_j \log\log(n+2)\right) + O_P(1).$$
For each $j \in \{k+1,\dots,k^*\}$, set $x_j = \log(n / n_j(q)) \ge \eta_n > 0$ and $L_j = \log n_j(q) \to \infty$ (so $L_j \ge 4$ for large $q$ and $\log n = L_j + x_j$). Then $\frac{n}{2} s_j^2 = \Delta\lambda_j e^{x_j} L_j$. By `MAISO78.exp_margin_small_x` and `MAISO78.exp_margin_large_x`:
- If $x_j \le 1$: $e^{x_j} L_j - (L_j + x_j) \ge \frac{1}{4} x_j \log n \ge \frac{1}{4}\min(\eta_n, 1)\log n$, while $\sqrt{n}\,s_j = O(\sqrt{\log n}) = o(\min(\eta_n, 1)\log n)$ and $\frac{n s_j^2}{\sqrt{\log n}} = O(\sqrt{\log n}) = o(\min(\eta_n, 1)\log n)$.
- If $x_j \ge 1$: $e^{x_j} L_j - (L_j + x_j) \ge \frac{1}{4} e^{x_j} L_j + \frac{1}{4}\log n$, which strictly dominates $\frac{e^{x_j} L_j}{\sqrt{\log n}} + O_P(\sqrt{e^{x_j} L_j}) + 2\log\log n$.

Hence every summand tends to $-\infty$ in probability, so $\widetilde Z_k / \widetilde Z_{k^*} \xrightarrow{P} 0$ for every $k < k^*$ as well. Taking a union bound over the finitely many $k \ne k^*$ completes the proof. $\square$

---

## 5. Complete Resolution of Part (b): Uniform Time–Sample Reparametrization (Theorem 4)

Recall that a reparametrization $n(t) = \phi\bigl(t / \log(1/u_0)\bigr)$ is **admissible** if $\phi\colon (0,\infty) \to (0,\infty)$ is a single continuous increasing function depending only on $H, r, \tau$, independent of $q$, the spectral family $\mathcal{F} = (s_1(q) > \dots > s_r(q) > 0)$, and the initialization scale $u_0(q) \to 0$. Write
$$x_k(q) := \frac{t_k(q, u_0(q))}{\log(1/u_0(q))} = \frac{\tau}{2 s_k(q)}\left(1 - \frac{\log(1/s_k(q))}{\log(1/u_0(q))}\right), \qquad y_k(q) := \frac{2\Delta\lambda_k}{s_k(q)^2},$$
so $n_k(q)$ is the large root of $n_k / \log n_k = y_k(q) \to \infty$ (hence $s_k(q) \to 0$ for all $1 \le k \le r$), under the assumption $\log(1/s_r(q)) = o(\log(1/u_0(q)))$.

### Theorem 4 (Exact Part (b) Trichotomy and Quantitative Obstruction)

*Fix $1 \le r < H$ and $\tau > 0$.*
1. *(Closed-form increments and equality criterion, `MAISO78.deltaLambda_closed_form`, `MAISO78.all_deltaLambda_equal_iff`)* For every $1 \le k < H$,
   $$\Delta\lambda_k = \frac{1}{2}\left\lfloor \frac{H - k + 1}{2} \right\rfloor,$$
   which is antitone in $k$ (`MAISO78.deltaLambda_antitone`), with maximum $\Delta\lambda_1 = \frac{1}{2}\lfloor H/2\rfloor$ and minimum $\Delta\lambda_r = \frac{1}{2}\lfloor(H - r + 1)/2\rfloor$. All increments $\Delta\lambda_1, \dots, \Delta\lambda_r$ coincide if and only if
   $$r = 1 \qquad \text{or} \qquad \bigl(r = 2 \text{ and } H \text{ is odd}\bigr).$$
2. *(Exact asymptotic elimination)* For every well-separated spectral family $\mathcal{F}$ and every $u_0(q) \to 0$ with $\log(1/s_r(q)) = o(\log(1/u_0(q)))$, uniformly over $1 \le k \le r$,
   $$x_k(q) = \frac{\tau}{2 s_k(q)}\bigl(1 + o(1)\bigr) \to \infty, \qquad n_k(q) = \frac{16\,\Delta\lambda_k}{\tau^2}\, x_k(q)^2 \log x_k(q)\,\bigl(1 + o(1)\bigr). \tag{9}$$
3. *(Alternative **(i)** holds under per-family onset iff $r = 1$ or $(r = 2, H\text{ odd})$)* In these cases $\Delta\lambda_k \equiv \Delta\lambda_1$ for all $1 \le k \le r$, and the single common continuous strictly increasing admissible function
   $$\phi(x) := \frac{16\,\Delta\lambda_1}{\tau^2}\, x^2 \log(x + e)$$
   satisfies $\phi(x_k(q)) = n_k(q)\,(1 + o(1))$ as $q \to \infty$, uniformly over $1 \le k \le r$, along every well-separated spectral family $\mathcal{F}$ and admissible $u_0(q)$ (with the convergence onset in $q$ depending on $(\mathcal{F}, u_0)$).
4. *(Alternative **(ii)** holds under per-family onset iff $(r = 2, H\text{ even})$ or $r \ge 3$, with sharp distortion floor $C := \sqrt{\Delta\lambda_1/\Delta\lambda_r}$)* Whenever $\neg(r = 1 \lor (r = 2 \land H\text{ odd}))$, we have $\Delta\lambda_r < \Delta\lambda_1$ (`MAISO78.deltaLambda_strict_gap`):
   - *(Lower obstruction to **(i)**)* For **every** function $\phi\colon (0,\infty) \to (0,\infty)$, there exist two well-separated spectral families $\mathcal{F}^{(A)}, \mathcal{F}^{(B)}$ sharing a common $u_0(q)$ such that
     $$\liminf_{q\to\infty}\; \max\left(\frac{\phi(x_1^{(A)}(q))}{n_1^{(A)}(q)},\; \frac{n_1^{(A)}(q)}{\phi(x_1^{(A)}(q))},\; \frac{\phi(x_r^{(B)}(q))}{n_r^{(B)}(q)},\; \frac{n_r^{(B)}(q)}{\phi(x_r^{(B)}(q))}\right) \ge \sqrt{\frac{\Delta\lambda_1}{\Delta\lambda_r}} > 1.$$
     Moreover, there exists a **single** fixed well-separated spectral family $\mathcal{F}$ and initialization $u_0(q)$ on which **every** increasing $\phi\colon (0,\infty)\to(0,\infty)$ obeys
     $$\liminf_{q\to\infty}\; \max\left(\frac{\phi(x_r(q))}{n_r(q)},\; \frac{n_1(q + r - 1)}{\phi(x_1(q + r - 1))}\right) \ge \sqrt{\frac{\Delta\lambda_1}{\Delta\lambda_r}} > 1.$$
     In particular, no admissible $\phi$ achieves relative error $o(1)$ along all well-separated spectral families (nor even along one fixed family).
   - *(Optimal admissible upper construction)* The single common continuous strictly increasing admissible function (`MAISO78.partB_phiStar_admissible`)
     $$\phi^*(x) := \frac{16\sqrt{\Delta\lambda_1\,\Delta\lambda_r}}{\tau^2}\, x^2 \log(x + e)$$
     satisfies, along every well-separated spectral family $\mathcal{F}$ and admissible $u_0(q)$, uniformly over $1 \le k \le r$,
     $$\frac{\phi^*(x_k(q))}{n_k(q)} \;\longrightarrow\; \frac{\sqrt{\Delta\lambda_1\,\Delta\lambda_r}}{\Delta\lambda_k} \;\in\; \left[\frac{1}{C},\; C\right], \qquad C := \sqrt{\frac{\Delta\lambda_1}{\Delta\lambda_r}}.$$
     Thus for every $0 < \varepsilon < 1$, every well-separated spectral family $\mathcal{F}$, and every admissible $u_0(q)$, there exists $q_0 = q_0(\mathcal{F}, u_0, \varepsilon)$ such that for all $q \ge q_0$ and all $1 \le k \le r$,
     $$\frac{1 - \varepsilon}{C} \;\le\; \frac{\phi^*(x_k(q))}{n_k(q)} \;\le\; (1 + \varepsilon) C.$$
     Here the map $\phi^*$ and the two-sided distortion constants $(1-\varepsilon)/C$ and $(1+\varepsilon)C$ are common to all $(\mathcal{F}, u_0)$ (with the constants depending solely on $(H, r, \varepsilon)$, independent of $\tau$, the spectrum, and $u_0$), while the onset $q_0$ may depend on $(\mathcal{F}, u_0, \varepsilon)$.
5. *(Quantifier on the onset in $q$; resolution of both readings)*
   - *(Common-map, per-family-onset reading)* Under the reading where $\phi$ and the distortion constants are common across all admissible $(\mathcal{F}, u_0)$ while the convergence onset $q_0$ may depend on $(\mathcal{F}, u_0)$, items 3–4 exhaust all $(H, r, \tau)$ with $1 \le r < H$, and alternative **(iii)** does not hold.
   - *(Single-cutoff, uniform-onset reading)* If "uniformly over all well-separated spectral families" is read to require a **single** cutoff $q_0$ independent of $(\mathcal{F}, u_0)$ such that $c_- \le \phi(x_k(q))/n_k(q) \le c_+$ holds simultaneously for all $q \ge q_0$, all $1 \le k \le r$, and every admissible $(\mathcal{F}, u_0)$, then **alternative (iii) holds for every $(H, r, \tau)$ with $1 \le r < H$** (including $r = 1$ and $(r = 2, H\text{ odd})$): for every function $\phi\colon (0,\infty) \to (0,\infty)$, every proposed cutoff $q_0$, and every $c_- > 0$, there exists an admissible well-separated pair $(\mathcal{F}, u_0)$ and $q_* \ge q_0$ with $x_r(q_*) = 1$ and $\phi(x_r(q_*))/n_r(q_*) = \phi(1)/n_r(q_*) < c_-$.

**Proof.**
- *Step 1 (Increments):* By `MAISO78.aw_codim_identity`, $2\lambda_k^{\mathrm{AW}} = H^2 - \lfloor (H - k)^2/4\rfloor$, so $2\Delta\lambda_k = \lfloor (d+1)^2/4\rfloor - \lfloor d^2/4\rfloor = \lfloor (d+1)/2\rfloor$ for $d = H - k \ge 1$ (`MAISO78.deltaLambda_closed_form`). Antitonicity and the exact equality condition `r = 1 ∨ (r = 2 ∧ Odd H)` follow directly (`MAISO78.all_deltaLambda_equal_iff`, `MAISO78.deltaLambda_strict_gap`).
- *Step 2 (Asymptotic inversion):* Since $y_k(q) = 2\Delta\lambda_k / s_k(q)^2 \to \infty$ and $\Delta\lambda_k \in [\tfrac12, \tfrac{H}{4}]$, we have $s_1(q) \to 0$, so $0 < \log(1/s_k(q)) \le \log(1/s_r(q)) = o(\log(1/u_0(q)))$ for all large $q$ and all $1 \le k \le r$. Hence
  $$x_k(q) = \frac{\tau}{2 s_k(q)}\bigl(1 - o(1)\bigr) \to \infty, \qquad \frac{1}{s_k(q)} = \frac{2}{\tau}\,x_k(q)\bigl(1 + o(1)\bigr),$$
  uniformly in $1 \le k \le r$. By `MAISO78.partB_lambert_sandwich`, for all large $q$ (once $y_k(q) \ge e^2$ and $n_k(q) \ge e$),
  $$y_k(q)\log y_k(q) < n_k(q) \le y_k(q)\bigl(\log y_k(q) + 2\log\log y_k(q)\bigr),$$
  so $n_k(q) = y_k(q)\log y_k(q)\,(1 + o(1))$. Expanding $\log y_k(q) = \log(2\Delta\lambda_k) + 2\log(1/s_k(q)) = 2\log x_k(q)\,(1 + o(1))$ and $y_k(q) = \frac{8\Delta\lambda_k}{\tau^2} x_k(q)^2 (1 + o(1))$ yields (9) uniformly in $1 \le k \le r$.
- *Step 3 (Admissible upper bounds for **(i)** and **(ii)**):* By `MAISO78.partB_phiStar_admissible`, $\phi^*(x) = \frac{16\sqrt{\Delta\lambda_1\Delta\lambda_r}}{\tau^2} x^2 \log(x + e)$ is strictly positive, continuous, and strictly increasing on $(0, \infty)$, depending only on $(H, r, \tau)$, with $\log(x + e) = \log x\,(1 + o(1))$ as $x \to \infty$. Equation (9) gives
  $$\frac{\phi^*(x_k(q))}{n_k(q)} = \frac{\sqrt{\Delta\lambda_1\,\Delta\lambda_r}}{\Delta\lambda_k}\,\bigl(1 + o(1)\bigr)$$
  uniformly in $1 \le k \le r$. By `MAISO78.partB_optimal_distortion_bounds`, the limiting factor lies in $\bigl[\sqrt{\Delta\lambda_r/\Delta\lambda_1},\ \sqrt{\Delta\lambda_1/\Delta\lambda_r}\bigr]$, which collapses to $\{1\}$ iff $\Delta\lambda_1 = \Delta\lambda_r$ (proving **(i)** when $r = 1$ or $(r = 2, H\text{ odd})$ and the upper half of **(ii)** in all other cases).
- *Step 4 (Sharp obstructions to **(i)** when $\Delta\lambda_r < \Delta\lambda_1$):* Put $K := H + 1$.
  1. *Two-family obstruction (unrestricted $\phi$):* Fix $s(q) := e^{-q} \to 0$ and $u_0(q) := e^{-q^2}$, and define
     $$s_j^{(A)}(q) := K^{-(j-1)} s(q), \qquad s_j^{(B)}(q) := K^{r - j} s(q) \qquad (1 \le j \le r).$$
     Since $\Delta\lambda_j / \Delta\lambda_{j-1} \ge \frac{1/2}{H/4} = \frac{2}{H}$, both families satisfy $y_j / y_{j-1} = K^2 \Delta\lambda_j / \Delta\lambda_{j-1} \ge 2(H+1)^2/H > 4 > 1$, so $n_1(q) < \dots < n_r(q)$ for all large $q$ (`MAISO78.crossover_root_strict_mono`). Moreover $s_1^{(A)}(q) = s(q) = s_r^{(B)}(q)$ and $\log(1/s_r(q)) = q + O(1) = o(q^2)$, so $x_1^{(A)}(q) = x_r^{(B)}(q) =: x(q) \to \infty$ identically. Setting $\alpha(q) := \phi(x(q)) / (\frac{16}{\tau^2} x(q)^2 \log x(q)) > 0$, equation (9) and `MAISO78.partB_distortion_lower_bound` give
     $$\max\left(\frac{\phi(x_r^{(B)}(q))}{n_r^{(B)}(q)},\ \frac{n_1^{(A)}(q)}{\phi(x_1^{(A)}(q))}\right) = \max\left(\frac{\alpha(q)}{\Delta\lambda_r},\ \frac{\Delta\lambda_1}{\alpha(q)}\right)(1+o(1)) \ge \sqrt{\frac{\Delta\lambda_1}{\Delta\lambda_r}}(1+o(1)).$$
  2. *Single-family obstruction (increasing $\phi$):* Fix the single family $s_j(q) := K^{-(q + j - 1)}(1 - j/q)$ ($1 \le j \le r$, $q > r$) with $u_0(q) := K^{-q^3}$. Then $s_j/s_{j-1} < K^{-1}$ and $y_j/y_{j-1} \ge K^2 \cdot \frac{2}{H} > 4 > 1$, so $\mathcal{F}$ is well separated and $\log(1/s_r(q)) = O(q) = o(q^3)$. Setting $q' := q + r - 1$, we have $\varepsilon_k(q) = O(q^{-2})$, $x_r(q) = \frac{\tau}{2} K^{q+r-1}(1 + \frac{r}{q} + O(q^{-2}))$, and $x_1(q') = \frac{\tau}{2} K^{q+r-1}(1 + \frac{1}{q} + O(q^{-2}))$. Since $r \ge 2$, $x_1(q') < x_r(q)$ for all large $q$ while $x_r(q)/x_1(q') \to 1$. Hence (9) yields $n_1(q')/n_r(q) \to \Delta\lambda_1 / \Delta\lambda_r$, and `MAISO78.partB_single_family_monotone_floor` gives for every increasing $\phi\colon(0,\infty)\to(0,\infty)$:
     $$\max\left(\frac{\phi(x_r(q))}{n_r(q)},\ \frac{n_1(q')}{\phi(x_1(q'))}\right) \ge \sqrt{\frac{n_1(q')}{n_r(q)}} \longrightarrow \sqrt{\frac{\Delta\lambda_1}{\Delta\lambda_r}} > 1.$$
  Taking $\liminf_{q\to\infty}$ establishes the sharp distortion floor and rules out **(i)**.
- *Step 5 (Single-cutoff obstruction — alternative **(iii)** under uniform onset in $q$):* Fix any function $\phi\colon(0,\infty)\to(0,\infty)$, any proposed uniform cutoff $q_0$, and any $c_- > 0$. Choose an index $q_* \ge \max(q_0, 1)$, keep $K := H + 1$ as in Step 4, and choose $s > 0$ small enough that
  $$s < \frac{\tau}{2}, \qquad K^{r-1} s\, e^{q_*} < \min\left(1,\; \sqrt{\frac{2\Delta\lambda_1}{e}}\right), \qquad \frac{2\Delta\lambda_r}{s^2} > \max\left(e^2,\; \frac{\phi(1)}{c_-}\right).$$
  Define $u_* \in (0, s)$ by $\log(1/u_*) := \frac{\log(1/s)}{1 - 2s/\tau}$ (which strictly exceeds $\log(1/s) > 0$ since $0 < s < \min(1, \tau/2)$). Set, for all $q \ge 0$,
  $$s_j(q) := K^{r-j} s\, e^{-(q - q_*)} \quad (1 \le j \le r), \qquad u_0(q) := \begin{cases} u_*\, e^{-(q - q_*)} & (q \le q_*), \\ u_*\, e^{-(q - q_*) - (q - q_*)^2} & (q \ge q_*). \end{cases}$$
  Then $s_1(q) > \dots > s_r(q) > 0$ with $y_1(q) = 2\Delta\lambda_1 / s_1(q)^2 > e$ and $y_j(q)/y_{j-1}(q) = K^2 \Delta\lambda_j / \Delta\lambda_{j-1} \ge 2(H+1)^2/H > 4 > 1$ for every $q \ge 0$, so `MAISO78.crossover_root_strict_mono` gives $e < n_1(q) < \dots < n_r(q)$ everywhere and $y_k(q) \to \infty$ as $q \to \infty$. Moreover, $0 < u_0(q) < s_r(q) < 1$ everywhere, $u_0(q) \to 0$, and $\log(1/s_r(q)) / \log(1/u_0(q)) = (\log(1/s) + q - q_*)/(\log(1/u_*) + (q - q_*) + (q - q_*)^2) \to 0$ as $q \to \infty$. (Equivalently, modifying any given admissible family at the single index $q_*$ to $(s_j(q_*), u_*)$ preserves every asymptotic hypothesis.) At $q = q_* \ge q_0$,
  $$x_r(q_*) = \frac{\tau}{2s}\left(1 - \frac{\log(1/s)}{\log(1/u_*)}\right) = \frac{\tau}{2s}\cdot \frac{2s}{\tau} = 1,$$
  while $y_r(q_*) = 2\Delta\lambda_r/s^2 > e^2$ (hence $\log y_r(q_*) > 2 > 1$) and `MAISO78.partB_lambert_sandwich` yield
  $$n_r(q_*) > y_r(q_*)\log y_r(q_*) > y_r(q_*) = \frac{2\Delta\lambda_r}{s^2} > \frac{\phi(1)}{c_-}.$$
  Hence $\phi(x_r(q_*))/n_r(q_*) = \phi(1)/n_r(q_*) < c_-$, so no fixed $\phi$ can satisfy a uniform positive lower ratio from a single cutoff $q_0$. $\square$

---

## 6. Lean 4.33.0 Verification Summary and Verification Boundary

`MAIS_O78.lean` compiles cleanly under Lean 4.33.0 + Mathlib (`lake env lean --trust=0 MAIS_O78.lean`) with zero errors, zero warnings, zero proof holes, and depends exclusively on standard axioms `[propext, Classical.choice, Quot.sound]`.

**Machine-checked in `MAIS_O78.lean` (27 theorems):**
- *Aoyagi–Watanabe ladder & fiber codimension:* `aw_codim_identity`, `two_mul_lambdaAW_eq_codim`, `aw_increment_bounds`.
- *True critical-set reversed staircase (Theorem 2A):* `critDim_step_strict_mono`, `critDim_optimal`, `critDim_H2_r1`.
- *Macroscopic separation & zero-fiber geometry (Theorem 1, Lemma 2):* `macroscopic_separation_sylvester`, `subspace_rank_nullity_lower`, `svd_zero_fiber_lower_bound`.
- *Ladder-gap & exclusion-strip inequalities (Theorems 2B, 3):* `exp_margin_small_x`, `exp_margin_large_x`, `upper_rung_monotonicity`, `upper_rung_gap_lower`, `hyperbola_dist_bounds`, `exclusion_strip_gap_bound`.
- *Covariance Chebyshev & bounded score event $E_1$ (Theorem 2B):* `cov_chebyshev_bounds`, `event_E1_frobenius_bound`.
- *Part (b) trichotomy, admissibility, and sharp distortion floor (Theorem 4):* `deltaLambda_closed_form`, `deltaLambda_antitone`, `all_deltaLambda_equal_iff`, `deltaLambda_strict_gap`, `partB_optimal_distortion_bounds`, `partB_distortion_lower_bound`, `partB_single_family_monotone_floor`, `partB_lambert_sandwich`, `crossover_root_strict_mono`, `partB_phiStar_admissible`.

**Proved analytically in this note:**
- The explicit $C^\infty$-uniform local chart for $F_k^{\mathrm{top}}(q)$ and Weyl singular-value perturbation (Theorem 1), and Wongkew's tubular-neighborhood volume bound (Lemma 1).
- The joint CLT and Portmanteau lower bound for $(\hat G, \sqrt{n}(\hat\Sigma - I_H))$ (Theorems 2A and 2B), and the 8-dimensional SVD / Gaussian integral estimates for Cases 2–3 (Theorems 2A and 2B).
- The high-probability convergence of the empirical likelihood ratios in Theorem 3, and the $q \to \infty$ asymptotic combination of `partB_lambert_sandwich` with the dynamical time formula (and single-cutoff construction) in Theorem 4.
