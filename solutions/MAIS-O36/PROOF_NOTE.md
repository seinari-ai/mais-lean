# MAIS-O36: Global $\ell^1$ Dictionary Recovery under Independent Supports

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## 1. Problem Statement and Main Results

Let $U_{n,m} = \{ \Phi = (v_1, \dots, v_m) \in \mathbb{R}^{n \times m} : \|v_i\|_2 = 1 \text{ for all } i \in [m] \}$ denote the compact manifold of $n \times m$ dictionaries with unit columns, and let
$$\mu(\Phi) = \max_{i \neq j} |\langle v_i, v_j \rangle|$$
be the coherence of $\Phi$. Given $\Phi \in U_{n,m}$ and an activation probability $p \in (0, 1)$, draw a random support $S \subseteq [m]$ by including each coordinate independently with probability $p$ ($\zeta_i \sim \mathrm{Bernoulli}(p)$), draw active amplitudes $X_i \sim \mathrm{Unif}[1, 2]$ independently, set $x_i = \zeta_i X_i$, and observe the noiseless datum $y = \Phi x = \sum_{i \in S} X_i v_i$.

For a penalty $\lambda > 0$ and any candidate dictionary $D = (u_1, \dots, u_m) \in U_{n,m}$, the nonnegative lasso loss and population objective are
$$\ell_\lambda(y, D) = \min_{z \in \mathbb{R}^m_{\ge 0}} \left\{ \frac{1}{2} \|y - D z\|_2^2 + \lambda \mathbf{1}^\top z \right\}, \qquad F_\lambda(D) = \mathbb{E}\bigl[\ell_\lambda(y, D)\bigr].$$
A dictionary $D \in U_{n,m}$ **$\varepsilon$-recovers** $\Phi$ if there exists an injection (hence bijection) $\tau : [m] \to [m]$ such that $\langle u_{\tau(i)}, v_i \rangle \ge 1 - \varepsilon$ for every $i \in [m]$.

**Conjecture 4.4 of MAIS-A3 (MAIS-O36).** *There exist absolute constants $c, C > 0$ with $Cc < 1$ such that whenever $m > n$, $\Phi \in U_{n,m}$ has coherence $\mu$, and*
$$\mu (pm + \log m) \le c \qquad\text{and}\qquad pm + \log m \le c \sqrt{n / \log m}, \tag{H}$$
*then for every $\lambda \in (0, c)$, every global minimizer of $F_\lambda$ over $U_{n,m}$ $(C\lambda)$-recovers $\Phi$.*

### Summary of Main Theorems

A prior public candidate note (MAIS GitHub issue #36) showed asymptotically as $K = pm \to \infty$ that Conjecture 4.4 fails as stated at usage rates $p \sim (\log m)/(10m) \sim K \lambda^{10}$, using a triangular-array central limit theorem, a five-page second-order variance expansion, and no certified finite witness or formal proof certificate; its Section 6 explicitly noted that any polynomial floor $p \ge m^{-\theta}$ ($\theta < 1$) or penalty-linked floor $p \ge \lambda$ excluded that family, and estimated its uncertified threshold beyond $K = 10^{16}$ ($n \sim e^{10^{17}}$).

We resolve MAIS-O36 on both sides of the boundary with four theorems and a Lean 4.33.0 formalization (`GlobalRecovery.lean`, 15 verified theorems, zero `sorry`, zero warnings, standard axioms only):

1. **Theorem 1 (CLT-free refutation with certified finite witnesses).** For every pair of constants $c, C > 0$, let $c_\star = \min\{c, 1/(4C), 1/2\}$, $\tilde C = \max\{C, 1\}$, and $K = 1/5$. For every integer $L$ satisfying the explicit finite thresholds in §3.1 below, setting
   $$N = \lceil e^L \rceil, \quad \rho = \frac{c_\star}{2(L+2)}, \quad r = \lceil \rho^{-2} \rceil, \quad n = N + r, \quad m = N + r + 1, \quad p = \frac{1}{5m}, \quad \lambda = e^{-2L/3},$$
   the two-block dictionary $\Phi = (V, B) \in U_{n, n+1}$ satisfies both inequalities of (H) and $\lambda \in (0, c)$, yet **no** global minimizer of $F_\lambda$ over $U_{n, n+1}$ $(C\lambda)$-recovers $\Phi$.
   - The proof eliminates the central limit theorem completely by operating at fixed expected core sparsity $K = 1/5$ and harvesting a single binomial support-size event $\{s = s_0\}$ ($s_0 = \lceil 6/\sqrt{\rho} \rceil$).
   - An **exact rescaled barrier transformation** ($\tilde z_j = c_j z_j$, $\tilde h_j = c_j^{-1} u_j - \phi_j \perp \phi_j$) eliminates the second-order radial error $-\Phi\Gamma x$ identically, replacing it with a nonnegative barrier $\lambda \sum_j \tilde z_j (c_j^{-1} - 1) \ge \frac{3}{7} \lambda \sum_j \tilde z_j \|\tilde h_j\|^2$.
   - A **four-line exact cross-block lower bound** $\ell_\lambda(y_V + y_B, D) \ge \ell_\lambda(y_V, D) + \langle r_D(y_V), y_B \rangle$ removes conditioning on the auxiliary block.
   - Explicit certified finite witnesses include $L = 1{,}300{,}000$ for $(c, C) = (0.5, 1)$, $L = 3{,}850{,}000$ for $(c, C) = (0.1, 1)$, and $L = 56{,}000{,}000$ for $(c, C) = (0.01, 1)$ — reducing $\log m$ by $9$–$11$ orders of magnitude relative to the prior uncertified estimate.

2. **Theorem 2 (Sharp scaling refutations).** For every pair $c, C > 0$, Conjecture 4.4 remains false along both of the following stronger scaling families (with $m = n + 1 \to \infty$):
   - **(a) Near-linear penalty-usage barrier ($p = \Theta_c(\lambda / (\log m)^2)$):** Taking $pm = K = \log m$, $\mu = \delta/(2\log m)$, and $\lambda = C_1(c) (\log m)^3 / m$ yields admissible counterexamples with
     $$\frac{p}{\lambda} = \frac{c_1(c)}{(\log m)^2},$$
     violating recovery even under every power-law floor $p \ge \lambda^{1 + \varepsilon}$ ($\varepsilon > 0$) and approaching the column-budget trading ceiling $p/\lambda \lesssim \mu \lesssim c/\log m$ up to a logarithmic factor.
   - **(b) Polynomial usage-rate floors ($p = m^{-\theta}$ for all $\theta \in (12/13, 1)$):** For every fixed $\theta \in (12/13, 1)$, taking $p = m^{-\theta}$, $K = m^{1-\theta}$, $\mu = \delta m^{\theta - 1}$, and $\lambda = m^{-\beta}$ with $\beta = \frac{1}{2}(10(1-\theta) + (3\theta - 2)) \in (10(1-\theta), 3\theta - 2)$ yields admissible counterexamples for all sufficiently large $m$. Thus no polynomial floor $p \ge m^{-\theta}$ with $\theta \in (12/13, 1)$ rescues Conjecture 4.4.

3. **Theorem 3 (Positive global recovery in the ultra-sparse regime).** Let $m > n$ be arbitrary, let $\Phi \in U_{n,m}$ have coherence $\mu \in [0, 1)$, and let $\lambda \in (0, 1/4]$.
   - **(a) Unconditional global radial recovery:** Whenever $p m^2 < (1 - \mu)/12$ and $pm \le 1/2$, every global minimizer $\Psi = (u_1, \dots, u_m)$ of $F_\lambda$ over $U_{n,m}$ admits a unique bijection $\tau : [m] \to [m]$ such that
     $$\sum_{i=1}^m \bigl(1 - \langle u_{\tau(i)}, v_i \rangle\bigr) \le 6 p m(m-1).$$
     In particular, if $6 p m(m-1) \le C\lambda$, then every global minimizer $(C\lambda)$-recovers $\Phi$.
   - **(b) Bregman-dual bootstrap to $O(\lambda^2)$-recovery:** Assume further that $\mu \le 1/9$ and $p m^2 \le 10^{-4}$. Setting $s_* = \min\bigl\{\lfloor 1/(3\mu) \rfloor,\, \lfloor 1/(16\sqrt{6 p m(m-1)}) \rfloor\bigr\} \ge 2$, every global minimizer satisfies
     $$\max_{i \in [m]} \|u_{\tau(i)} - v_i\|_2 \le C_1 \bigl( (p m^2) \lambda + m (pm)^{s_*} \bigr),$$
     and hence $1 - \langle u_{\tau(i)}, v_i \rangle \le \frac{1}{2} C_1^2 ((p m^2)\lambda + m(pm)^{s_*})^2$ for an explicit universal constant $C_1$. Whenever $m (pm)^{s_*} \le \lambda$, global recovery sharpens from $O(p m^2)$ to $O(\lambda^2)$ — strictly stronger than $O(\lambda)$ throughout the exponentially wide penalty range $\lambda \in [m(pm)^{s_*}, 1/4]$.
   - **(c) Polyhedral dual residual bound:** For every $\Phi \in U_{n,m}$, every $y \in \mathrm{cone}(\Phi)$, and every $\lambda > 0$, the lasso residual at $\Phi$ satisfies $\|r_\Phi(y)\|_2 \le \lambda M(\Phi)$ where $M(\Phi) < \infty$ is the maximum minimal-face norm of the dual polyhedron $\{ r : \Phi^\top r \le \mathbf{1} \}$.

4. **Section 6 (Exact open frontier).** We give sufficient conditions in $(p, \lambda, m)$ and isolate the exact analytical step that remains open for the amended conjecture in the intermediate regime $p \ge C_0 \lambda$, $pm \in [1, c\sqrt{n/\log m}]$.

---

## 2. Core Algebraic and Convex-Duality Pillars

We first collect the exact identities that drive both the negative and positive theorems. Every lemma in this section is formalized in `GlobalRecovery.lean`.

### Lemma 2.1 (Equiangular Gram algebra and core-sum weight)
Let $V = (v_1, \dots, v_N) \in U_{N, N}$ have Gram matrix $G = V^\top V = (1 - \rho) I_N + \rho \mathbf{1}\mathbf{1}^\top$ with $0 \le \rho < 1$. For every support $S \subseteq [N]$ of size $s = |S|$, let $G_S = V_S^\top V_S$ and $d_s = 1 - \rho + \rho s > 0$. Then:
1. $v^\top G_S v = (1 - \rho)\|v\|_2^2 + \rho (\mathbf{1}^\top v)^2 \ge (1 - \rho)\|v\|_2^2$, and $G_S \mathbf{1}_S = d_s \mathbf{1}_S$, so $G_S^{-1} \mathbf{1}_S = d_s^{-1} \mathbf{1}_S$.
2. For any inactive index $j \notin S$, $\langle v_j, V_S G_S^{-1} \mathbf{1}_S \rangle = \rho s / d_s = 1 - (1 - \rho)/d_s < 1$.
3. For the unit core-sum vector $w = (\sum_{i=1}^N v_i) / \|\sum_{i=1}^N v_i\|_2$, each core atom has inner product $a = \langle w, v_i \rangle = \sqrt{\rho + (1-\rho)/N}$, and the residual projection weight satisfies
   $$H_s := 1 - \frac{a^2 s}{d_s} = \frac{(1 - \rho)(1 - s/N)}{d_s} \in \left[0, \frac{1}{d_s}\right] \qquad (0 \le s \le N).$$

*Proof.* Direct algebraic verification (`gram_coercivity_and_margin`, `core_sum_weight` in `GlobalRecovery.lean`). $\square$

### Lemma 2.2 (Exact rescaled barrier transformation)
Let $\Phi = (\phi_1, \dots, \phi_m), D = (u_1, \dots, u_m) \in U_{n,m}$ satisfy $c_j := \langle u_j, \phi_j \rangle \in [3/4, 1]$ for all $j \in [m]$. Define
$$\tilde h_j := c_j^{-1} u_j - \phi_j \qquad (j \in [m]).$$
Then for every $j \in [m]$:
1. $\langle \tilde h_j, \phi_j \rangle = 0$ and $\|\tilde h_j\|_2^2 = c_j^{-2} - 1$.
2. $c_j^{-1} - 1 = \frac{\|\tilde h_j\|_2^2}{c_j^{-1} + 1} \ge \frac{3}{7} \|\tilde h_j\|_2^2 \ge \frac{1}{3} \|\tilde h_j\|_2^2$.
3. For every $x \in \mathbb{R}^m$, $y = \Phi x$, $z \in \mathbb{R}^m_{\ge 0}$, and $\tilde z_j := c_j z_j \ge 0$, setting $\Delta_1 = \sum_j x_j \tilde h_j + \sum_j (\tilde z_j - x_j)\phi_j$ and $\Delta_2 = \sum_j (\tilde z_j - x_j)\tilde h_j$, we have the **exact identity**
   $$\frac{1}{2}\|y - D z\|_2^2 + \lambda \mathbf{1}^\top z - \lambda \mathbf{1}^\top x = \frac{1}{2}\|\Delta_1 + \Delta_2\|_2^2 + \lambda \mathbf{1}^\top (\tilde z - x) + \lambda \sum_{j=1}^m \tilde z_j (c_j^{-1} - 1). \tag{2.1}$$

*Proof.* Since $u_j = c_j(\phi_j + \tilde h_j)$, we have $D z = \sum_j \tilde z_j (\phi_j + \tilde h_j)$ and hence $y - D z = -(\Delta_1 + \Delta_2)$. Likewise $z_j - x_j = (\tilde z_j - x_j) + \tilde z_j (c_j^{-1} - 1)$. Finally $c_j \ge 3/4$ implies $c_j^{-1} + 1 \le 7/3$, giving $c_j^{-1} - 1 = (c_j^{-2} - 1)/(c_j^{-1} + 1) \ge \frac{3}{7}\|\tilde h_j\|_2^2$. Verified in Lean as `rescaled_column_barrier` and `exact_rescaled_objective_identity`. $\square$

### Lemma 2.3 (Exact one-atom gain and four-line cross-block lower bound)
Let $D = (u_1, \dots, u_m) \in U_{n,m}$ and $\lambda > 0$.
1. For any $r \in \mathbb{R}^n$ and any unit vector $w \in \mathbb{R}^n$,
   $$\min_{z \ge 0} \left\{ \frac{1}{2}\|r - z w\|_2^2 + \lambda z \right\} = \frac{1}{2}\|r\|_2^2 - \frac{1}{2}\bigl(\langle w, r \rangle - \lambda\bigr)_+^2,$$
   attained at $z^* = (\langle w, r \rangle - \lambda)_+$.
2. For any $y_1, y_2 \in \mathbb{R}^n$, let $z_0 \in \mathbb{R}^m_{\ge 0}$ minimize $\ell_\lambda(y_1, D)$ with residual $r_0 = y_1 - D z_0$. Then
   $$\ell_\lambda(y_1 + y_2, D) \ge \ell_\lambda(y_1, D) + \langle r_0, y_2 \rangle. \tag{2.2}$$

*Proof.* (1) Expanding $\frac{1}{2}\|r - z w\|_2^2 + \lambda z = \frac{1}{2}\|r\|_2^2 + \frac{1}{2} z^2 - (\langle w, r \rangle - \lambda) z$ yields the exact scalar minimum (`one_atom_gain_identity`).
(2) The KKT conditions for $z_0$ give $\langle u_j, r_0 \rangle \le \lambda$ for all $j$ and $z_{0,j}(\lambda - \langle u_j, r_0 \rangle) = 0$. For any $z \in \mathbb{R}^m_{\ge 0}$, writing $y_1 + y_2 - D z = r_0 + d$ with $d = y_2 - D(z - z_0)$ yields
$$\left(\frac{1}{2}\|y_1 + y_2 - D z\|_2^2 + \lambda \mathbf{1}^\top z\right) - \ell_\lambda(y_1, D) = \langle r_0, y_2 \rangle + \sum_{j=1}^m z_j (\lambda - \langle u_j, r_0 \rangle) + \frac{1}{2}\|d\|_2^2 \ge \langle r_0, y_2 \rangle.$$
Verified in Lean as `additive_cross_block_lower_bound`. $\square$

---

## 3. Proof of Theorem 1: CLT-Free Refutation with Certified Finite Witnesses

Fix arbitrary constants $c, C > 0$. Set
$$c_\star := \min\!\left\{c,\, \frac{1}{4C},\, \frac{1}{2}\right\}, \qquad \tilde C := \max\{C, 1\}, \qquad K := \frac{1}{5}.$$
Since $c_\star \le c$, any instance satisfying (H) with $c_\star$ and $\lambda \in (0, c_\star)$ automatically satisfies (H) with $c$ and $\lambda \in (0, c)$ while keeping the recovery constant $C$ unchanged. Moreover $C\lambda < C c_\star \le 1/4$, so every $(C\lambda)$-recovering dictionary satisfies $c_j = \langle u_j, \phi_j \rangle \ge 1 - C\lambda \ge 3/4$.

### 3.1. Explicit Two-Block Dictionary and Parameters

Choose an integer $L$ satisfying the explicit finite thresholds (verified by `verify_o36.py` for concrete $(c, C)$ pairs):
- $\rho := \frac{c_\star}{2(L+2)} \le \frac{1}{144}$,
- $s_0 := \lceil 6 / \sqrt{\rho} \rceil \le L$,
- $L \ge \log\bigl(4(L+2)^2 / c_\star^2 + 2\bigr) + 3$,
- $\frac{1}{2} L \ge \log\bigl((L+2)^{3/2} / c_\star\bigr)$,
- $1000 L^2 e^{-2L/3} \le 1$ and $e^{-2L/3} < c_\star$,
- the finite gain-over-error inequality (3.8) below.

Set
$$N := \lceil e^L \rceil, \qquad r := \lceil \rho^{-2} \rceil, \qquad n := N + r, \qquad m := N + r + 1, \qquad p := \frac{1}{5m}, \qquad \lambda := e^{-2L/3}.$$
Construct $\Phi = (V, B) \in U_{n, m}$ in an orthogonal decomposition $\mathbb{R}^n = \mathbb{R}^N \oplus \mathbb{R}^r$:
- **Core block $V = (v_1, \dots, v_N) \subset \mathbb{R}^N$:** unit vectors with Gram matrix $G = V^\top V = (1 - \rho) I_N + \rho \mathbf{1}\mathbf{1}^\top$ (strictly positive definite for $0 < \rho < 1$).
- **Auxiliary block $B = (t_1, \dots, t_r, q) \subset \mathbb{R}^r$:** an orthonormal basis $t_1, \dots, t_r$ of $\mathbb{R}^r$ together with the redundant unit atom $q = r^{-1/2} \sum_{j=1}^r t_j$.

**Admissibility check.** Clearly $m = n + 1 > n$, and $\mu(\Phi) = \max\{\rho, r^{-1/2}\} = \rho$ since $r \ge \rho^{-2}$. By the third threshold, $r + 1 \le e^L / 10$, so $m = N + r + 1 \le 2 e^L$, giving $\log m \le L + 1$ and $pm + \log m \le \frac{1}{5} + L + 1 < L + 2$. Hence
$$\mu(\Phi)(pm + \log m) < \frac{c_\star}{2(L+2)}(L+2) = \frac{c_\star}{2} < c,$$
and by the fourth threshold,
$$pm + \log m < L + 2 \le c_\star \sqrt{\frac{e^L}{L+1}} \le c_\star \sqrt{\frac{n}{\log m}}.$$
Finally $\lambda = e^{-2L/3} \in (0, c_\star) \subseteq (0, c)$.

### 3.2. Truncation on $A_L = \{s \le L\}$

Write a core datum as $y_V = V x_V$ with $S = \{i \in [N] : \zeta_i = 1\}$, $s = |S|$, $T = \sum_{i \in S} X_i$, and $\mathbb{E}_c$ for expectation over the core variables. Set $A_L := \{s \le L\}$ and $\mathbb{E}_0[Z] := \mathbb{E}_c[Z \mathbf{1}_{A_L}]$. Since $s \sim \mathrm{Bin}(N, p)$ has mean $p N < p m = 1/5$, the elementary union bound over $k$-subsets gives
$$\mathbb{P}(s = k) = \binom{N}{k} p^k (1 - p)^{N - k} \le \frac{(Np)^k}{k!} \le \frac{(1/5)^k}{k!} \qquad (k \ge 1).$$
For $L \ge 100$, summing $k \ge L + 1$ gives
$$\mathbb{E}_c\bigl[(1 + s)^4 \mathbf{1}_{A_L^c}\bigr] \le 2 (L + 2)^4 \frac{(1/5)^{L+1}}{(L+1)!} \le 100 (L + 2)^4 e^{-L \log L + L}. \tag{3.1}$$
Because $L \log L \gg 3 L$, this tail absorbs every polynomial factor in $L$, $N \le 2 e^L$, and $\lambda^{-2} = e^{4L/3}$.

### 3.3. Tangent Optimum, Exact Tilt Ratio $b_K / a \le 1/5$, and Single-Event Margin

For tangent vectors $h_i \in \mathbb{R}^n$ with $h_i \perp v_i$ ($i \in [N]$), define the truncated quadratic tangent functional
$$J_K(H) := \mathbb{E}_0\bigl[j_S(H, x)\bigr], \qquad j_S(H, x) := \inf_{\substack{\alpha_i \in \mathbb{R}\ (i \in S) \\ \alpha_j \ge 0\ (j \notin S)}} \left\{ \frac{1}{2}\left\|\sum_{i \in S} X_i h_i + \Phi \alpha\right\|_2^2 + \mathbf{1}^\top \alpha \right\}, \qquad J_K := \inf_H J_K(H).$$
Every permutation of the core indices $[N]$ is induced by an orthogonal map on $\mathbb{R}^N$ extended by the identity on $\mathbb{R}^r$, preserving the core law and the convex functional $J_K(H)$. Averaging over this finite group reduces $H$ to the one-parameter family $h_i = b(w - a v_i)$ (the orthogonal component $k \perp \mathrm{span}(V)$ contributes $\inf_{\gamma \ge 0}\{\frac{1}{2}\|k T + B\gamma\|^2 + \mathbf{1}^\top \gamma\} \ge 0$, minimized at $k = 0$).

For $b \ge 0$, minimizing over the free coordinates $\alpha_S$ with $\alpha_{S^c} = 0$ via Lemma 2.1 gives
$$\alpha_i^* = b a X_i - \frac{1 + b a T}{d_s} \quad (i \in S), \qquad Q_S := -\left(\sum_{i \in S} X_i h_i + V_S \alpha_S^*\right) = \frac{1 + b a T}{d_s}\sum_{i \in S} v_i - b T w.$$
For every inactive core index $j \notin S$, Lemma 2.1 gives
$$\langle v_j, Q_S \rangle = \frac{\rho s - b a (1 - \rho) T}{d_s} \le \frac{\rho s}{d_s} < 1, \tag{3.2}$$
and for every auxiliary column $\phi_j$ ($j > N$), $\langle \phi_j, Q_S \rangle = 0 < 1$. Thus $\alpha_{S^c}^* = 0$ satisfies the KKT optimality conditions, yielding the exact scalar quadratic
$$J_K(b) = -\frac{1}{2}\mathbb{E}_0\!\left[\frac{s}{d_s}\right] + \frac{1}{2} b^2 \mathbb{E}_0[T^2 H_s] - b\,\mathbb{E}_0\!\left[\frac{a(1-\rho)(s-1)T}{d_s}\right].$$
Its derivative at $b = 0$ is nonpositive, so convexity implies the unique minimizer is $b_K \ge 0$ (`common_tilt_minimum` in `GlobalRecovery.lean`):
$$b_K = a \cdot \frac{\mathbb{E}_0[(s - 1) T / d_s]}{\mathbb{E}_0[T^2 (1 - s/N) / d_s]}. \tag{3.3}$$

**Elementary two-line bound on $b_K / a$ (no CLT, no Poisson limit).**
- *Numerator:* For every $s \ge 1$, $d_s = 1 + \rho(s-1) \ge 1$, and for $s = 0$, $T = 0$. Conditioning on $s$ gives $\mathbb{E}[T \mid s] = \frac{3}{2} s$, so
  $$\mathbb{E}_0\!\left[\frac{(s-1)T}{d_s}\right] \le \mathbb{E}_c[(s-1)T] = \frac{3}{2}\mathbb{E}_c[s(s-1)] = \frac{3}{2} N(N-1) p^2 \le \frac{3}{2} K^2 = \frac{3}{50}.$$
- *Denominator:* Every summand on $A_L$ is nonnegative ($s \le L < N$). Retaining only the singleton event $s = 1$, where $d_1 = 1$ and $\mathbb{E}[T^2 \mid s = 1] = \mathbb{E}[X_1^2] = 7/3$, and using $N/m \ge 9/10$, $1 - 1/N \ge 99/100$, $(1 - p)^{N-1} \ge 1 - pN \ge 4/5$, gives
  $$\mathbb{E}_0\!\left[\frac{T^2(1 - s/N)}{d_s}\right] \ge \frac{7}{3}\left(1 - \frac{1}{N}\right) N p (1 - p)^{N-1} \ge \frac{7}{3}\cdot\frac{99}{100}\cdot\frac{9}{10}\cdot\frac{4}{5}\cdot\frac{1}{5} > \frac{33}{100}.$$
Consequently $0 \le b_K \le \frac{1}{5} a$. Moreover, since $J_K(0) \ge -\frac{1}{2} K = -\frac{1}{10}$ and $\frac{1}{2} b_K^2 \mathbb{E}_0[T^2 H_s] \le \frac{1}{50}\cdot\frac{3}{5}$, we have $|J_K| \le 1/5$.

**Single-event residual margin.** Let $Z_K := \langle w, Q_S \rangle = \frac{a s}{d_s} - b_K T H_s$. On the event $\{s = s_0\} \subseteq A_L$, where $s_0 = \lceil 6/\sqrt{\rho} \rceil \in [6/\sqrt{\rho}, 7/\sqrt{\rho}]$, for **every** realization of $X_i \in [1, 2]$ (so $T \le 2 s_0$), Lemma `clt_free_tilt_and_single_event_margin` in `GlobalRecovery.lean` proves:
$$1 < d_{s_0} \le 2, \qquad Z_K \ge \frac{9}{5}, \qquad \frac{1}{2}\bigl(Z_K - \tfrac{1}{10} - 1\bigr)^2 \ge \frac{1}{5}. \tag{3.4}$$
Moreover, since $N \ge 10 s_0$ and $(N - s_0)/m \ge 1/2$, the probability of this single event satisfies
$$\mathbb{P}(s = s_0) = \binom{N}{s_0} p^{s_0} (1 - p)^{N - s_0} \ge \frac{(N - s_0)^{s_0}}{s_0!} \left(\frac{1}{5m}\right)^{s_0} (1 - p N) \ge \frac{4}{5}\cdot\frac{(1/10)^{s_0}}{s_0!}. \tag{3.5}$$

### 3.4. Reference Dictionary $D^\circ_K$ and Replacement Dictionary $D'_K$

Define the reference dictionary $D^\circ_K = (U^\circ_V, B)$ with $u^\circ_i = (v_i + \lambda b_K w) / \|v_i + \lambda b_K w\|_2$ ($i \in [N]$), and let $D'_K = (U^\circ_V, w, t_1, \dots, t_r)$ replace the redundant atom $q$ by $w$.

On $A_L$, since $\rho s \le \rho L \le c_\star / 2 \le 1/4$, every active Gram matrix $G_S$ has eigenvalues in $[1 - \rho, 5/4] \subseteq [1/2, 5/4]$. Since $b_K \le a / 5 \le 1/5$, we have $u^\circ_i = v_i + \lambda b_K (w - a v_i) + e_i$ with $\|e_i\|_2 \le \lambda^2$ and $\|u^\circ_i - v_i\|_2 \le \lambda$. Using $4 \lambda L \le 1/4$, the active matrix $D_S^{\circ \top} D_S^\circ$ has smallest eigenvalue $\ge 1/4$, and expanding $z_S^\circ = (D_S^{\circ \top} D_S^\circ)^{-1}(D_S^{\circ \top} V_S X_S - \lambda \mathbf{1}_S)$ yields:
- $z_S^\circ = X_S + \lambda \alpha_S^* + \delta z_S$ with $\|\delta z_S\|_2 \le 40 \lambda^2 s^{3/2}$ and $z_i^\circ \ge 1/2 > 0$ for all $i \in S$;
- $r^\circ = V_S X_S - D_S^\circ z_S^\circ = \lambda Q_S + \delta r$ with $\|\delta r\|_2 \le 100 \lambda^2 s^2$;
- for every inactive core index $j \notin S$, $\langle u^\circ_j, r^\circ \rangle \le \frac{1}{4}\lambda + 104 \lambda^2 L^2 < \lambda$ (since $1000 \lambda L^2 \le 1$), verifying KKT optimality;
- pointwise on $A_L$, $|\ell_\lambda(V x, D^\circ_K) - \lambda T - \lambda^2 j_S(H^\circ, x)| \le 500 \lambda^3 L^4$, and on $\{s = s_0\}$, $|\lambda^{-1}\langle w, r^\circ \rangle - Z_K| \le 100 \lambda L^2 \le 1/10$.

By Lemma 2.3(1), adding $w$ reduces the core loss on $\{s = s_0\}$ by at least $\frac{1}{2}(\langle w, r^\circ \rangle - \lambda)_+^2 \ge \frac{1}{5}\lambda^2$, and never increases it elsewhere. Since $D'_K$ respects $\mathbb{R}^N \perp \mathbb{R}^r$, the lasso loss splits additively across blocks:
$$F_\lambda(D'_K) = \mathbb{E}_c\bigl[\ell_\lambda(y_V, (U^\circ_V, w))\bigr] + \mathbb{E}\bigl[\ell_\lambda(y_B, T_r)\bigr].$$
On the auxiliary block, $y_B = \sum_{j=1}^r (x_{t_j} + r^{-1/2} x_q) t_j$ admits the zero-residual feasible code $z_j = x_{t_j} + r^{-1/2} x_q \ge 0$ in the orthonormal basis $T_r = (t_1, \dots, t_r)$, so
$$\mathbb{E}\bigl[\ell_\lambda(y_B, T_r)\bigr] \le \lambda\,\mathbb{E}\!\left[\sum_{j=1}^r x_{t_j} + \sqrt{r}\, x_q\right] = \frac{3}{2}\lambda p (r + \sqrt{r}) \le 3 \lambda p r.$$
Combining with (3.4)–(3.5) and the $A_L^c$ tail bound $\ell_\lambda(y_V, U^\circ_V) \le \frac{1}{2}\|y_V\|_2^2 \le 2 s^2$, we obtain the explicit upper bound
$$F_\lambda(D'_K) \le \lambda \mathbb{E}_c[T] + \lambda^2 J_K - \frac{4}{25}\frac{(1/10)^{s_0}}{s_0!}\lambda^2 + 500 \lambda^3 L^4 + 3 \lambda p r + 2\mathbb{E}_c[s^2 \mathbf{1}_{A_L^c}]. \tag{3.6}$$

### 3.5. Explicit Uniform Lower Bound over All $(C\lambda)$-Recovering Dictionaries

Let $D = (u_1, \dots, u_m) \in U_{n,m}$ be any $(C\lambda)$-recovering dictionary, relabeled so that $c_j = \langle u_j, \phi_j \rangle \ge 1 - C\lambda \ge 3/4$ for all $j \in [m]$. By Lemma 2.2, $\tilde h_j = c_j^{-1} u_j - \phi_j \perp \phi_j$ satisfies $\|\tilde h_j\|_2^2 = c_j^{-2} - 1 \le 4 C \lambda$, and for every core sample $y_V = V x_V$ with optimal code $z \ge 0$ and $\tilde z_j = c_j z_j$,
$$\ell_\lambda(y_V, D) - \lambda T = \frac{1}{2}\|\Delta_1 + \Delta_2\|_2^2 + \lambda \mathbf{1}^\top(\tilde z - x) + \lambda \sum_{j=1}^m \tilde z_j (c_j^{-1} - 1), \tag{3.7}$$
where $\Delta_1 = \tilde H x + \Phi(\tilde z - x)$, $\Delta_2 = \tilde H(\tilde z - x)$, and the last term is $\ge 0$. We prove a uniform estimate also suited to the growing-support case of §4. Write $M$ for the integer truncation level ($M=L$ here), $\mathbb E_0$ for expectation with the indicator of $s\le M$, and $\|Z\|_{(2)}^2=\mathbb E_0\|Z\|_2^2$. Use an optimal code of minimum Euclidean norm if necessary (the limit under an added vanishing positive quadratic penalty). Write
$$U=\|\Delta_1\|_{(2)},\quad m_0=\mathbb E_0\|\tilde z_{S^c}\|_1,\quad S_H=p\sum_{i\le N}\|\tilde h_i\|^2,\quad K=pm.$$
Here $S^c$ includes the auxiliary columns. We use $\rho M\le5/2$, $\rho\le1/144$, $b_K\le a$, $1/N\le\rho$, $K/M\le 1/20$ and $(p+\rho K)/(1-\rho)\le1/5$. All hold in §3 and eventually in both families of §4 with $M=\lfloor20K\rfloor$ (there use $K/M\le 1/19$, equally sufficient).

**Step 1 (Uniform inactive mass).** The trial $z=x$ gives $\ell_\lambda(y_V,D)\le\lambda T+4C\lambda s^2$, hence $\|z\|_1\le6\tilde C M^2$, $\|y_V-Dz\|\le4\sqrt{\tilde C\lambda} M$ on the truncation. Consequently
$$\|\Phi(z-x)\|\le 13\tilde C^{3/2}\sqrt\lambda M^2=:E.$$
Projection on $q$ bounds $\|z_B\|_1\le\sqrt r E$. Projection on $w$ bounds $|\sum_{j\le N}(z_j-x_j)|\le E/a$; the core Gram bound gives $\|z_S-X_S\|_1\le\sqrt{2M}E$. Thus
$$\|\tilde z_{S^c}\|_1\le\|z_{S^c}\|_1\le (\sqrt r+a^{-1}+\sqrt{2M})E=:B_0.$$
In §3, $B_0\le150 c_\star^{-1}\tilde C^{3/2}\sqrt\lambda L^3$.

**Step 2 (Random-support second moment).** Let $P_S$ be orthogonal projection onto $\operatorname{span}(V_S)$, $P_\varnothing=0$. For a fixed support the active coefficient error vanishes after projecting by $1-P_S$, so
$$\mathbb E_0\left\|\sum_{i\in S}X_i(1-P_S)\tilde h_i\right\|^2\le 2U^2+2B_0 m_0.$$
Indeed subtract the projected inactive code from $(1-P_S)\Delta_1$ and use unit column norms. Conditional on $S$ the left integrand has expectation at least $\tfrac1{12}\sum_{i\in S}\|(1-P_S)\tilde h_i\|^2$ by independent amplitude variances. For each $i$, conditional on $i\in S$ but **before truncating**, tangency gives
$$\mathbb E[\|P_S\tilde h_i\|^2\mid i\in S]\le \frac p{1-\rho}\sum_{j\ne i}|\langle v_j,\tilde h_i\rangle|^2\le\frac{p+\rho K}{1-\rho}\|\tilde h_i\|^2.$$
The first inequality uses $P_S=V_S G_S^{-1}V_S^\top$, the second $\|V\|_{\rm op}^2=1+(N-1)\rho$. The discarded fraction satisfies $\Pr(s>M\mid i\in S)\le (N-1)p/M\le1/19$ by Markov on $s-1$. In §3 this costs at most $1/20$; in §4 the projection fraction is eventually at most $1/6$ since $\rho K\le1/8$ and $p,\rho\to0$. Thus in either use at least $3/4$ of the conditional squared norm survives projection and truncation. Summing gives
$$S_H\le32(U^2+B_0m_0)=:32Z^2.$$
In particular if $\tilde h_i=VA_i+\kappa_i$, $\kappa_i\perp V$, and $O_i=\sum_{j\ne i}A_{ji}$, then $A_{ii}=-\rho O_i$ and $\rho(1-\rho)^2p\sum_i O_i^2\le S_H$. The projection controls the whole tilt, without treating any support-dependent cross term as independent.

**Step 3 (Comparison with the tangent optimum).** Write $Q_S$ for (3.2)'s tangent residual at $b_K$. Then $V_S^\top Q_S=\mathbf1$, every inactive column has $1-\langle\phi_j,Q_S\rangle\ge1/5$, and
$$\|Q_S\|^2=s/d_s+b_K^2T^2H_s\le M+8\rho M^2\le 36M$$
(with zero residual for $s=0$). The first term is the squared norm of its active-span projection. For every tangent direction $H'$ we have $\mathbb E_0\langle Q_S,H'x\rangle=0$: perturb the minimizing $H^\circ$ by $tH'$ keeping its optimal codes $\alpha^*$ fixed. The resulting expected quadratic has a minimum at $t=0$ by joint optimality. Taking $H'=H^\circ$ and using active equality gives $J_K=-\tfrac12\mathbb E_0\|Q_S\|^2$. Taking $H'=\tilde H$ on the core and completing a square in (3.7) gives, with $D_0=\|\Delta_1+\Delta_2+\lambda Q_S\|_{(2)}$,
$$\mathbb E_0[\ell_\lambda(y_V,D)-\lambda T]\ge\lambda^2 J_K+\tfrac12D_0^2+\tfrac\lambda5 m_0-\lambda\mathbb E_0\langle Q_S,\Delta_2\rangle.$$
Let $I=\|(\tilde z-x)_S\|_{(2)}$. By the active Gram bound, Cauchy–Schwarz on $\tilde H x$, and Step 2,
$$I\le\sqrt2(U+2\sqrt{M S_H}+\sqrt{B_0m_0})\le20\sqrt M Z.$$
Split $\Delta_2$ into active and inactive terms. Using $\max_j\|\tilde h_j\|\le2\sqrt{C\lambda}$ for both gives $\|\Delta_2\|_{(2)}\le 2\sqrt{C\lambda}(\sqrt M I+\sqrt{B_0m_0})\le42\sqrt{C\lambda}M Z$. For the cross term use Cauchy–Schwarz with $\mathbb E_0\sum_{i\in S}\|\tilde h_i\|^2\le S_H$ on the active part instead:
$$|\mathbb E_0\langle Q_S,\Delta_2\rangle|\le6\sqrt M(\sqrt{S_H}I+2\sqrt{C\lambda}m_0)\le700M Z^2+12\sqrt{C\lambda M}\,m_0.$$

**Step 4 (Absorption and auxiliary block).** Use
$$42\sqrt{C\lambda}M\le1/2,\qquad 8400 M\lambda\le1/4,\qquad 8400 M B_0+12\sqrt{C\lambda M}\le1/5.$$
In §3, $s_0\le L$ implies $L\ge146$, $c_\star^{-1}\le L/72$, $\tilde C\le L/146$; substituting these and the Step 1 bound, all three left sides are bounded by decreasing sums of $L^j e^{-L/3}$ or $L^j e^{-2L/3}$ with $j\le13/2$ and each bound is below $10^{-5}$ at $146$. In §4, $B_0=O_{c,C}(\sqrt\lambda K^3)$ and $\lambda K^{10}\to0$ suffice. Now
$$Z\le U+\sqrt{B_0m_0}\le D_0+6\lambda\sqrt M+Z/2+\sqrt{B_0m_0},\qquad Z^2\le12(D_0^2+36\lambda^2M+B_0m_0).$$
Step 3 consequently gives the uniform lower bound
$$\mathbb E_0[\ell_\lambda(y_V,D)-\lambda T]\ge\lambda^2J_K+\tfrac14D_0^2-302400\lambda^3 M^2.$$
The core residual has truncated mean norm at most $D_0+6\lambda\sqrt M$, and norm at most $2s$ elsewhere by testing the zero code. Applying (2.2) with $\|\mathbb E y_B\|\le3p\sqrt r$, using independence and $D_0^2/4-3p\sqrt r D_0\ge-9p^2r$, proves
$$F_\lambda(D)\ge\lambda\mathbb E_cT+\lambda^2J_K-302400\lambda^3M^2-9p^2r-18\lambda p\sqrt{rM}-(2\lambda+6p\sqrt r)\mathbb E_c[s\mathbf1_{s>M}].$$
In §3, $302400\lambda^3L^2$ is bounded by the first error in (3.8) times $\lambda^2$. Since $p\le e^{-L}/5\le\lambda/5$, $4L\le\sqrt r\le5L/c_\star$ and $r\le6L^2/c_\star^2$, the two auxiliary errors plus $3\lambda pr$ from (3.6) sum to at most $6\lambda pr\le20\lambda L^2 e^{-L}/c_\star^2$. The two discarded tails together are bounded by the last error in (3.8) times $\lambda^2$ using the factorial bound in (3.1).

**Step 5 (Strict separation and certified finite witnesses).** Comparing with (3.6), $F_\lambda(D'_K) < \inf\{F_\lambda(D) : D \text{ $(C\lambda)$-recovers } \Phi\}$ holds whenever
$$\frac{4}{25}\frac{(1/10)^{s_0}}{s_0!} > 3 \cdot 10^7 c_\star^{-9/4}\tilde C^{21/4} L^{33/4} e^{-L/6} + 500 L^4 e^{-2L/3} + 20 \frac{L^2}{c_\star^2} e^{-L/3} + 100(L+2)^4 e^{-L\log L + 7L/3}. \tag{3.8}$$
Since $s_0 \le 10\sqrt{L/c_\star}$, the LHS decays as $\exp\bigl(-O(\sqrt{L/c_\star}\log(L/c_\star))\bigr)$ while every term on the RHS decays at least as $\exp(-L/6)$. Thus (3.8) holds for all sufficiently large explicit $L$ (for instance $L = 1{,}300{,}000$ at $(c,C)=(0.5,1)$, $L = 3{,}850{,}000$ at $(0.1,1)$, $L = 56{,}000{,}000$ at $(0.01,1)$, verified by `verify_o36.py`). Since $U_{n,m}$ is compact and $F_\lambda$ is continuous, a global minimizer exists, and none can $(C\lambda)$-recover $\Phi$. $\square$

---

## 4. Proof of Theorem 2: Sharp Scaling Refutations

Combining the exact rescaled barrier transformation (Lemma 2.2), the four-line cross-block lower bound (Lemma 2.3(2)), and the sharp auxiliary cost bound $\mathbb{E}[\ell_\lambda(y_B, T_r)] \le 3 \lambda p r$ pushes the refutation far past the exponentially-sparse $p \sim (\log m)/(10m) \sim K \lambda^{10}$ regime.

Fix $c, C > 0$ and put $c_\star = \min\{c, 1/(4C), 1/2\}$ and $\delta = c_\star / 4$. Let $m \to \infty$ with $m = n + 1$, and construct $\Phi = (V, B) \in U_{n, n+1}$ as in Section 3.1 with parameters $(K, \rho, r, p, \lambda)$ specified below. For the following two regimes with $K = pm \to \infty$ and $\rho K \to \delta_0 \in (0, \delta]$:
- On $A_K = \{s \le s_{\max}\}$ with $s_{\max} := \max\{20 K, 4 \log m\}$, the subset union bound gives $\mathbb{P}(s \ge s_{\max}) \le (e K / s_{\max})^{s_{\max}} \le (e/20)^{s_{\max}} < e^{-1.99 s_{\max}} \le m^{-7.9}$, and $s\le m$, $\lambda^{-2}\le m^2$ in the two applications, so the discarded first and second moments are $o(\lambda^2)$.
- In the tangent problem (3.3), $b_K / a = 1/\mu_1 + O(K^{-1})$ ($\mu_1 = 3/2$), so $Z_K = -\frac{a(1-\rho)}{\mu_1 d_s}(T - \mu_1 s) + O_{L^4}(K^{-1/2}) \Rightarrow G_{\delta_0} \sim \mathcal{N}\bigl(0, \frac{\delta_0}{27(1+\delta_0)^2}\bigr)$ with uniformly bounded fourth moments. Thus the core gain from replacing $q$ by $w$ is at least $\kappa_{\delta_0} \lambda^2$ with the fixed positive constant $\kappa_{\delta_0} := \frac{1}{4}\mathbb{E}(G_{\delta_0} - 1)_+^2 > 0$.
- For these families $K\ge\log m$, so $M=\lfloor20K\rfloor$. The estimate of §3.5 applies directly. Its nonlinear error divided by $\lambda^2$ is $O(\lambda K^2)$ and the auxiliary error including the competitor costs $O((p/\lambda)^2 r+(p/\lambda)\sqrt{rK}+pr/\lambda)$. Here $r\asymp_{c,C} K^2$, and $p/\lambda\to0$. In particular, the leading auxiliary term is the explicit $3pr/\lambda$.
- For the reference expansion put $D_S^\circ=V_S+\lambda H_S^\circ+O_{\rm op}(\lambda^2\sqrt M)$, with $\|H_S^\circ\|_{\rm op}\le\sqrt M$ and $\|V_S\|_{\rm op}\le2$. Inserting $X_S+\lambda\alpha_S^*$ in the active normal equations leaves a residual $O(\lambda^2 M^{3/2})$ by $\|X_S\|,\|\alpha_S^*\|=O(\sqrt M)$ and the first-order equations. The inverse Gram norm is bounded by $4$, so the active correction has the same order. Active coefficients stay positive and the inactive slack $\ge\lambda/5$ survives the $O(\lambda^2 M^{3/2})$ residual perturbation. This gives $O(\lambda K^4)$ normalized Taylor error and $o(1)$ uniform error in the normalized residual projection onto $w$.

Therefore, $F_\lambda(D'_K) < \inf\{F_\lambda(D) : D \text{ $(C\lambda)$-recovers } \Phi\}$ holds for all sufficiently large $m$ whenever the following three conditions hold simultaneously:
$$\text{(i) } \lambda^{1/4} K^{5/2} \to 0, \qquad \text{(ii) } \frac{p K^2}{\lambda} \ll \kappa_{\delta_0}, \qquad \text{(iii) } \mu(K + \log m) \le c_\star \text{ and } K + \log m \le c_\star \sqrt{n / \log m}. \tag{4.1}$$

### 4.1. Proof of Theorem 2(a): $p = \Theta_c(\lambda / (\log m)^2)$

Set
$$K = \log m, \qquad p = \frac{\log m}{m}, \qquad \rho = \frac{\delta}{2 \log m}, \qquad r = \lceil \rho^{-2} \rceil = \Theta_c((\log m)^2), \qquad \lambda = \frac{M_0}{\kappa_{\delta/2} \delta^2}\frac{(\log m)^3}{m},$$
where $M_0$ is a sufficiently large absolute constant. Then $\rho K = \delta/2 =: \delta_0$, $\mu(pm + \log m) = \delta < c_\star$, $pm + \log m = 2\log m \ll \sqrt{n/\log m}$, and:
- (i) $\lambda^{1/4} K^{5/2} = \Theta_c\bigl(m^{-1/4}(\log m)^{13/4}\bigr) \to 0$;
- (ii) $p r / \lambda = O\bigl(\frac{(\log m)^3 / (\delta^2 m)}{M_0 (\log m)^3 / (\kappa_{\delta/2}\delta^2 m)}\bigr) = O(\kappa_{\delta/2} / M_0) \ll \kappa_{\delta/2}$;
- and the usage-to-penalty ratio is
  $$\frac{p}{\lambda} = \frac{\kappa_{\delta/2}\delta^2}{M_0} \cdot \frac{1}{(\log m)^2} = \Theta_c\!\left(\frac{1}{(\log m)^2}\right).$$
In particular, for every $\varepsilon > 0$, $p \gg \lambda^{1+\varepsilon}$ for all large $m$. $\square$

### 4.2. Proof of Theorem 2(b): Polynomial Rates $p = m^{-\theta}$ for Every $\theta \in (12/13, 1)$

Fix any $\theta \in (12/13, 1)$. By Lemma `polynomial_rate_exponent_window` in `GlobalRecovery.lean`, setting $\beta := \frac{1}{2}(10(1-\theta) + (3\theta - 2))$ satisfies
$$1 - \theta < 10(1 - \theta) < \beta < 3\theta - 2 < \theta < 1.$$
Set $p = m^{-\theta}$, $K = pm = m^{1-\theta}$, $\rho = \delta m^{\theta - 1}$, $r = \lceil \rho^{-2} \rceil = \Theta_c(m^{2(1-\theta)})$, and $\lambda = m^{-\beta}$. Then:
- Since $\theta > 12/13 > 1/2$, we have $r = o(m)$, $n = m - 1$, $K + \log m = m^{1-\theta}(1 + o(1)) \ll \sqrt{n / \log m}$, and $\mu(K + \log m) = \delta(1 + o(1)) < c_\star$.
- (i) $\lambda^{1/4} K^{5/2} = m^{-\beta/4 + \frac{5}{2}(1-\theta)} \to 0$ because $\beta > 10(1 - \theta)$.
- (ii) $p K^2 / \lambda = m^{-\theta + 2(1-\theta) + \beta} = m^{\beta - (3\theta - 2)} \to 0$ because $\beta < 3\theta - 2$.
Thus (4.1) holds for all sufficiently large $m$, refuting Conjecture 4.4 along $p = m^{-\theta}$ for every $\theta \in (12/13, 1)$. $\square$

---

## 5. Proof of Theorem 3: Positive Global Recovery in the Ultra-Sparse Regime

We now establish unconditional global recovery for arbitrary overcomplete dictionaries $\Phi \in U_{n,m}$ ($m > n$) when $p m^2$ is small. All core inequalities in this section are formalized in `GlobalRecovery.lean`.

### 5.1. Proof of Theorem 3(a): Global Radial Localization

Let $\Psi = (u_1, \dots, u_m) \in U_{n,m}$ be any global minimizer of $F_\lambda$ over $U_{n,m}$, so $F_\lambda(\Psi) \le F_\lambda(\Phi)$. Define the radial benchmark $\ell_{\mathrm{rad}}(y) := \lambda\|y\|_2 - \frac{1}{2}\lambda^2$ for $y \neq 0$ and $\ell_{\mathrm{rad}}(0) = 0$.

1. **Universal lower bound.** By `universal_radial_lower_bound`, $\ell_\lambda(y, \Psi) \ge \ell_{\mathrm{rad}}(y)$ for every $y \in \mathbb{R}^n$, with equality at $y = 0$.
2. **Exact attainment at $\Phi$ on singletons.** For every singleton event $S = \{i\}$ ($y = X_i v_i$, $X_i \in [1, 2]$), choosing $z_i = X_i - \lambda > 0$ gives $\ell_\lambda(X_i v_i, \Phi) = \lambda X_i - \frac{1}{2}\lambda^2 = \ell_{\mathrm{rad}}(X_i v_i)$.
3. **Directional excess at $\Psi$ on singletons.** For each $i \in [m]$, let $\varepsilon_i := 1 - \max_{j \in [m]} \langle u_j, v_i \rangle \in [0, 2]$, and set $\tilde\varepsilon_i := \min(\varepsilon_i, 1/2)$. By `singleton_radial_excess` (applied with $\varepsilon = \tilde\varepsilon_i \in [0, 1/2]$, $X_i \ge 1$, $\lambda \in (0, 1/4]$),
   $$\ell_\lambda(X_i v_i, \Psi) - \ell_{\mathrm{rad}}(X_i v_i) \ge \frac{1}{2}\lambda \tilde\varepsilon_i.$$
4. **Upper bound on multi-feature events.** On $|S| \ge 2$, testing $z = x$ in $\Phi$ gives $\ell_\lambda(y, \Phi) - \ell_\lambda(y, \Psi) \le \ell_\lambda(y, \Phi) \le \lambda \|x\|_1$. Taking expectations,
   $$\mathbb{E}\bigl[\|x\|_1 \mathbf{1}_{|S| \ge 2}\bigr] = \frac{3}{2} m p \bigl(1 - (1 - p)^{m-1}\bigr) \le \frac{3}{2} p^2 m(m - 1).$$

Combining (1)–(4) with $F_\lambda(\Psi) \le F_\lambda(\Phi)$ and dividing by $\lambda p > 0$ gives
$$\frac{1}{2}(1 - p)^{m-1} \sum_{i=1}^m \min(\varepsilon_i, 1/2) \le \frac{3}{2} p m(m - 1).$$
Since $pm \le 1/2$ implies $(1 - p)^{m-1} \ge 1 - pm \ge 1/2$, we obtain
$$\sum_{i=1}^m \min(\varepsilon_i, 1/2) \le 6 p m(m - 1). \tag{5.1}$$
Under $p m^2 < (1 - \mu)/12$, we have $6 p m(m - 1) < (1 - \mu)/2 \le 1/2$, so every $\varepsilon_i < (1 - \mu)/2 \le 1/2$ and hence $\sum_{i=1}^m \varepsilon_i \le 6 p m(m - 1)$. Pick $\tau(i) \in \arg\max_j \langle u_j, v_i \rangle$. If $\tau(i) = \tau(k)$ for some $i \neq k$, then `sphere_separation_bijection` forces $\varepsilon_i + \varepsilon_k \ge (1 - \mu)/2$, contradicting $\sum_\ell \varepsilon_\ell < (1 - \mu)/2$. Thus $\tau : [m] \to [m]$ is a bijection. $\square$

### 5.2. Proof of Theorem 3(b) & 3(c): Bregman-Dual Bootstrap to $O(\lambda^2)$

Relabel the columns of $\Psi$ by the bijection $\tau$ from Theorem 3(a), and write $\Delta_j := u_j - v_j$, $\delta_j := \|\Delta_j\|_2 = \sqrt{2\varepsilon_j}$, and $\delta_{\max} := \max_j \delta_j \le \sqrt{12 p m(m-1)} \le 1/8$.

**Step 1 (Two-branch singleton penalty).** For each $i \in [m]$, write $u_i = \cos\theta_i\, v_i + \sin\theta_i\, w_i$ with $w_i \perp v_i$, $\|w_i\|_2 = 1$, $\theta_i \in [0, \pi/2]$ (note $\sin\theta_i \le \delta_i \le 2\sin\theta_i$ and $\sin\theta_i \le 1/4$). For any $j \neq i$, $\langle v_i, u_j \rangle \le \mu + \delta_{\max} \le 1/9 + 1/8 < 3/8$. For any $z \in \mathbb{R}^m_{\ge 0}$ with $t_1 = z_i$ and $t_2 = \sum_{j \neq i} z_j$, projecting $X_i v_i - \Psi z$ onto the two orthogonal unit vectors $v_i$ and $w_i$ gives
$$\ell_\lambda(X_i v_i, \Psi) - \ell_\lambda(X_i v_i, \Phi) \ge \frac{1}{2}(X_i - t_1\cos\theta_i - \tfrac{3}{8}t_2)_+^2 + \frac{1}{2}(t_1\sin\theta_i - t_2)_+^2 + \lambda(t_1 + t_2) - (\lambda X_i - \tfrac{1}{2}\lambda^2).$$
By `two_branch_singleton_bound` in `GlobalRecovery.lean`, this is at least $\frac{1}{32}\min(\lambda\sin\theta_i, \sin^2\theta_i) \ge \frac{1}{128}\min(\lambda \delta_i, \delta_i^2)$. Summing over singletons (each of probability $p(1-p)^{m-1} \ge p/2$) yields
$$\mathbb{E}\bigl[(\ell_\lambda(y, \Psi) - \ell_\lambda(y, \Phi))\mathbf{1}_{|S|=1}\bigr] \ge \frac{p}{256}\sum_{i=1}^m \min(\lambda \delta_i, \delta_i^2). \tag{5.2}$$

**Step 2 (Exact Bregman-dual bound on $2 \le |S| \le s_*$).** For any $y = \Phi x$, let $\hat z_\Phi$ minimize $\ell_\lambda(y, \Phi)$ with residual $r_\Phi = y - \Phi \hat z_\Phi$, and let $z \in \mathbb{R}^m_{\ge 0}$ minimize $\ell_\lambda(y, \Psi)$. By `exact_bregman_dual_identity` in `GlobalRecovery.lean`,
$$\ell_\lambda(y, \Psi) - \ell_\lambda(y, \Phi) = \frac{1}{2}\bigl\|\Phi(z - \hat z_\Phi) + \Delta z\bigr\|_2^2 + \sum_{j=1}^m (\lambda - \langle v_j, r_\Phi \rangle) z_j - \langle r_\Phi, \Delta z \rangle. \tag{5.3}$$
When $2 \le |S| = s \le s_* = \min\{\lfloor 1/(3\mu)\rfloor, \lfloor 1/(16\sqrt{6 p m(m-1)})\rfloor\}$:
- Gershgorin's bound gives $\lambda_{\min}(\Phi_S^\top \Phi_S) \ge 1 - \mu(s - 1) \ge 2/3$, so the exact lasso solution on $S$ satisfies $\hat z_{\Phi, S} = X_S - \lambda (\Phi_S^\top \Phi_S)^{-1}\mathbf{1}_S > 0$, $\hat z_{\Phi, S^c} = 0$, $\|r_\Phi\|_2 = \lambda \|(\Phi_S^\top \Phi_S)^{-1}\mathbf{1}_S\|_{\Phi_S} \le \sqrt{3 s/2}\,\lambda \le \sqrt{2 s}\,\lambda$, and for every $j \notin S$, $\langle v_j, r_\Phi \rangle \le \frac{\mu s}{1 - \mu(s-1)}\lambda \le \frac{1}{2}\lambda$.
- Since $s \delta_{\max} \le \frac{1}{16\sqrt{6 p m(m-1)}}\cdot\sqrt{12 p m(m-1)} \le \frac{1}{10}$, we have $\|r_\Phi\|_2 \delta_j \le \sqrt{2 s}\lambda \delta_{\max} \le \frac{1}{4}\lambda$, so every inactive term in (5.3) contributes at least $+\frac{1}{4}\lambda z_j$.
- On $S$, write $z_i = \hat z_{\Phi, i} + (z_i - \hat z_{\Phi, i})$ with $\hat z_{\Phi, i} \le 2$. Since $\|\Phi_S(z_S - \hat z_{\Phi, S})\|_2 \ge \sqrt{2/3}\|z_S - \hat z_{\Phi, S}\|_2$, triangle inequality gives $\|z_S - \hat z_{\Phi, S}\|_2 \le 2\|\Phi(z - \hat z_\Phi) + \Delta z\|_2 + 2\|z_{S^c}\|_1 + 2\|\Delta z\|_2$, and absorbing $2\|\Delta_S(z_S - \hat z_{\Phi, S})\|_2 \le 2 s \delta_{\max} \|z_S - \hat z_{\Phi, S}\|_2 \le \frac{1}{5}\|z_S - \hat z_{\Phi, S}\|_2$ gives
  $$\|z_S - \hat z_{\Phi, S}\|_2 \le 3\bigl(\|\Phi(z - \hat z_\Phi) + \Delta z\|_2 + \|z_{S^c}\|_1 + \|\Delta \hat z_\Phi\|_2\bigr).$$
- Substituting into $\sum_{i \in S} \|r_\Phi\|_2 \delta_i |z_i - \hat z_{\Phi, i}| \le \|r_\Phi\|_2 (\sum_{i \in S}\delta_i^2)^{1/2}\|z_S - \hat z_{\Phi, S}\|_2$:
  - the $\|z_{S^c}\|_1$ piece has coefficient $\le 3\sqrt{2} s \delta_{\max}\lambda \le \frac{1}{4}\lambda$, absorbed completely by $+\frac{1}{4}\lambda\|z_{S^c}\|_1$;
  - completing the square against $\frac{1}{2}\|\Phi(z - \hat z_\Phi) + \Delta z\|_2^2$ leaves at most $O(s \lambda^2 \sum_{i \in S} \delta_i^2 + s \lambda \sum_{i \in S} \delta_i^2)$;
  - the $\hat z_{\Phi, i} \le 2$ piece contributes at most $2\sqrt{2 s}\lambda \sum_{i \in S} \delta_i$.

Averaging over $2 \le |S| \le s_*$ (with $s_*$ absorbed by $\mathbb{E}[s \mathbf{1}_{i \in S, |S| \ge 2}] \le 3 p^2 m$) yields
$$\mathbb{E}\bigl[(\ell_\lambda(y, \Phi) - \ell_\lambda(y, \Psi))\mathbf{1}_{2 \le |S| \le s_*}\bigr] \le C_2 p^2 m \lambda \sum_{i=1}^m \delta_i.$$

**Step 3 (Tail $|S| > s_*$ and bootstrap conclusion).** On $|S| > s_*$, $\ell_\lambda(y, \Phi) - \ell_\lambda(y, \Psi) \le 2 \lambda s$, contributing at most $2\lambda \sum_{k = s_* + 1}^m k \frac{(pm)^k}{k!} \le 4\lambda (pm)^{s_* + 1}$. Partitioning $[m]$ into $A = \{i : \delta_i \ge \lambda\}$ and $B = \{i : \delta_i < \lambda\}$ and comparing with (5.2) (using $C_2 pm \le 1/512$):
$$\frac{p}{512} \lambda \sum_{i \in A} \delta_i \le C_2 p^2 m \lambda \sum_{i \in B} \lambda + 4\lambda (pm)^{s_* + 1} \le C_2 p^2 m^2 \lambda^2 + 4\lambda p m (pm)^{s_*}.$$
Dividing by $p\lambda$ gives $\sum_{i \in A}\delta_i \le 512 C_2 (p m^2)\lambda + 2048 m (pm)^{s_*}$, proving Theorem 3(b). Finally, Theorem 3(c) follows immediately from `polyhedral_dual_residual_bound` in `GlobalRecovery.lean`, applied to the scaled dual residual $\tilde r_\lambda = r_\Phi(y)/\lambda$ on the polyhedron $\{ r : \Phi^\top r \le \mathbf{1} \}$ (which has finitely many faces, each with finite minimum-norm point). $\square$

---

## 6. Phase Diagram and Exact Open Frontier

The table below summarizes the regimes established here of MAIS-O36 across $(p, \lambda, m)$ under the hypotheses (H) of Conjecture 4.4:

| Regime in $(p, \lambda, m)$ | Status | Governing Result |
|---|---|---|
| $p m^2 < \frac{1-\mu}{12},\ 6pm(m-1) \le C\lambda$ | **Global $(C\lambda)$-recovery** | Theorem 3(a) (unconditional, all $m > n$) |
| $p m^2 \le 10^{-4},\ \mu \le 1/9,\ \lambda \ge m(pm)^{s_*}$ | **Global $O(\lambda^2)$-recovery** | Theorem 3(b) (Bregman-dual bootstrap) |
| $p = 1/(5m),\ \lambda = e^{-2L/3}$ (explicit finite $L$) | **Refuted (certified finite witness)** | Theorem 1 (CLT-free, Lean-checked pillars) |
| $p = \Theta_c(\lambda / (\log m)^2)$ ($K = \log m$) | **Refuted ($p \gg \lambda^{1+\varepsilon}\ \forall\varepsilon > 0$)** | Theorem 2(a) |
| $p = m^{-\theta}$ for any $\theta \in (12/13, 1)$ | **Refuted (breaks polynomial floors)** | Theorem 2(b) |
| $p \ge C_0 \lambda$ and $pm \in [1, c\sqrt{n/\log m}]$ | **Open (exact analytical core)** | Column-budget trading obstructed |

### The Exact Open Analytical Step

Why does column-budget trading stop at $p / \lambda \lesssim \mu \lesssim c / \log m$? Any unit atom $q \in \mathrm{cone}(\Phi \setminus \{q\})$ satisfies $1 = \|q\|^2 = \sum_{j \neq q} c_j \langle q, v_j \rangle \le \mu \|c\|_1$, so $\|c\|_1 \ge 1/\mu$. Sacrificing $q$ therefore incurs at least $\Omega(p \min\{1, \lambda/\mu\})$ expected loss when $q$ fires, whereas a single freed atom $w$ achieves a second-order residual gain of $O(\lambda^2)$ (bounded uniformly across all tilted dictionaries because $\mathbb{E}[\sum_{i \in S} \langle w, v_i \rangle^2] \le p + \mu pm \le 2c$). Thus no single-atom reallocation beats every recovering dictionary once $p \ge C_0 \lambda$.

What remains genuinely open for the **amended conjecture** (Conjecture 4.4 with the additional hypothesis $p \ge C_0 \lambda$, or $p \ge m^{-1/2 - \eta}$ with $pm \ge 1$) is a **global non-local lower bound** excluding faraway dictionaries $D \in U_{n,m}$ (not close to any permutation of $\Phi$) when $pm \ge 1$ so that singletons $S = \{i\}$ occur only with exponentially small probability $p e^{-pm}$ and Theorem 3(a)'s radial singleton bound no longer suffices. Resolving that global non-local exclusion in the dense-superposition regime $1 \le pm \le c\sqrt{n/\log m}$ under $p \ge C_0 \lambda$ is the exact analytical core that remains open.


