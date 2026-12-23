# The Geometry and Identifiability of Superposition (MAIS-O3)

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## Results

Problem 4.3 of MAIS-A3 has two obstructions in its stated generality.

1. **The summaries do not determine either region.** Theorem 5.3 gives equal-summary populations with opposite answers for recovery and for the existence of a merge. This holds even with a common signed Gram matrix. Proposition 6.3 gives a necessary and sufficient criterion using the full law, including boundary ties. It applies in arbitrary dimension and at any specified tolerance, for example $\varepsilon=\min(1/2,\lambda+\sigma)$ in normalized units. The countable criterion uses population integrals; with finite algebraic data and zero noise it becomes a finite real-algebraic test.
2. **Exact population recovery at a prescribed tolerance need not give a finite sample guarantee at that tolerance.** Proposition 7.3 gives a population right on the boundary for which the probability of sample failure stays bounded away from zero at every sample size. With a positive gap, in particular at any larger tolerance, Theorem 7.1 gives a finite bound. Even with exact population identification and inverse-linear marginals, the necessary sample size can grow exponentially (Theorem 7.2).

For quantitative sufficient conditions, Theorem 4.1 gives an explicit recovery tolerance and risk gap for incoherent, possibly overcomplete dictionaries with correlated supports satisfying (4.1). In that region the tolerance tends to zero as $\lambda\to0$ and $\sigma^2/\lambda\to0$ with the model fixed. Theorem 5.1 shows why some control of noise relative to the penalty is essential. Theorems 5.2 and 6.2 give pair-specific tests for non-recovery and live merging. Theorem 6.1 shows how the coefficient law can switch a nested pair from merging to recovery. The activity and full-law approaches and rare-ray lower bound build on [MAIS issue 70](https://github.com/Math-for-AI-Safety/MAIS/issues/70). Section 8 lists the Lean results; the probability arguments and general optimizer criteria are proved here.

---

## 1. Model, Estimator, and Scope

We follow MAIS-A3 Definitions 2.1–2.2, Section 2.4, and Definitions 4.1–4.2 verbatim.

- **Dictionary & coherence:** $\Phi = [v_1, \dots, v_m] \in U_{n,m} \subset \mathbb{R}^{n \times m}$ has unit columns $\|v_i\| = 1$ ($i \in [m]$) and coherence $\mu(\Phi) = \max_{1 \le i < j \le m} |\langle v_i, v_j \rangle|$.
- **Superposition model $\mathcal{S} = (\Phi, \pi, \nu, \sigma)$:** Draw $S \sim \pi$ on $\{S \subseteq [m] : |S| \le k\}$ ($k$-sparse). Conditional on $S$, draw $X_i \sim \nu$ independently for $i \in S$ (where $\nu$ is a probability distribution on $(0, \infty)$ with finite moments $M_1 = \mathbb{E}_\nu[X]$, $M_2 = \mathbb{E}_\nu[X^2] < \infty$) and set $X_i = 0$ for $i \notin S$. Draw $\xi \sim \mathcal{N}(0, \sigma^2 I_n)$ independently ($\sigma \ge 0$), and output $Y = Y_0 + \xi$ where $Y_0 = \Phi X = \sum_{i \in S} X_i v_i$.
- **Scalar support statistics:**
  - marginal rates $p_i = \Pr(i \in S)$, with $p_{\max} = \max_{i \in [m]} p_i$,
  - conditional solo-firing rates $\mathrm{solo}_i = \Pr(S = \{i\} \mid i \in S)$ (for $p_i > 0$),
  - unconditional solo probabilities $s_i = \pi(\{i\}) = p_i\,\mathrm{solo}_i$, with $s_{\min} = \min_{i \in [m]} s_i$,
  - co-occurrence ratio $r(\pi) = \max_{i \ne j,\, p_i > 0} \Pr(j \in S \mid i \in S)$.
- **Estimator ($M = m$, $\lambda > 0$):** For $\Psi = [u_1, \dots, u_m] \in U_{n,m}$ and $y \in \mathbb{R}^n$,
  $$\ell_\lambda(y, \Psi) = \min_{z \in \mathbb{R}^m_{\ge 0}} \left(\frac{1}{2}\|y - \Psi z\|^2 + \lambda \|z\|_1\right), \qquad \ell_0(y, \Psi) = \inf\bigl\{\|z\|_1 : z \in \mathbb{R}^m_{\ge 0},\, \Psi z = y\bigr\}.$$
  The population objectives are $F_\lambda^\sigma(\Psi) = \mathbb{E}[\ell_\lambda(Y, \Psi)]$, $F_\lambda^0(\Psi) = \mathbb{E}[\ell_\lambda(Y_0, \Psi)]$, $F_0(\Psi) = \mathbb{E}[\ell_0(Y_0, \Psi)]$, and the empirical objective is $\widehat{F}_\lambda^N(\Psi) = \frac{1}{N}\sum_{t=1}^N \ell_\lambda(Y^{(t)}, \Psi)$ for i.i.d. draws $Y^{(1)}, \dots, Y^{(N)}$.
- **Recovery and merging predicates (MAIS-A3 Definitions 4.1–4.2):**
  - $\Psi$ **$\varepsilon$-recovers** $\Phi$ ($\varepsilon \in [0, 1)$) if there exists a bijection (injection $[m]\to[m]$) $\tau : [m] \to [m]$ with $\langle u_{\tau(i)}, v_i \rangle \ge 1 - \varepsilon$ for all $i \in [m]$.
  - An atom $u_j$ is **live** if $\Pr(\exists \text{ minimizer } z \text{ of } \ell_\lambda(Y, \Psi) \text{ with } z_j > 0) > 0$.
  - A live atom $u_j$ is an **$(\varepsilon, \delta)$-merge** of $i \ne i'$ if there exist $\alpha, \beta \ge \delta$ with $\|u_j - \alpha v_i - \beta v_{i'}\| \le \varepsilon$ while $\langle u_j, v_i \rangle \le 1 - \delta$ and $\langle u_j, v_{i'} \rangle \le 1 - \delta$.

---

## 2. Weak Duality, Radial Cost, Noise Sandwich, and Activity Dichotomy

All lower bounds in this paper flow from a single two-line weak-duality inequality (verified in Lean as `dual_lower_bound`).

### Lemma 2.1 (Weak Duality, Radial Floor, and Directional Forcing)
Fix $\lambda > 0$, $\Psi = [u_1, \dots, u_m] \in U_{n,m}$, and $y \in \mathbb{R}^n$.
1. *(Weak duality.)* For every $r \in \mathbb{R}^n$ with $\langle u_j, r \rangle \le \lambda$ for all $j \in [m]$,
   $$\ell_\lambda(y, \Psi) \ge \langle y, r \rangle - \frac{1}{2}\|r\|^2.$$
   Moreover, equality holds at the unique optimal residual $r_\Psi(y) = y - \Psi \hat{z}$.
2. *(Radial floor.)* Define $g_\lambda(r) := \frac{1}{2}r^2 - \frac{1}{2}(r - \lambda)_+^2 = \begin{cases}r^2/2&r\le\lambda,\\ \lambda r-\lambda^2/2&r>\lambda.\end{cases}$ for $r \ge 0$. Then $\ell_\lambda(y, \Psi) \ge g_\lambda(\|y\|)$, with equality when $\|y\| > \lambda$ if and only if $y/\|y\| \in \{u_1, \dots, u_m\}$ (and all positive mass of every optimal code lies on atoms equal to $y/\|y\|$).
3. *(Directional forcing.)* If $d \in (0, 1)$ and every atom satisfies $\langle u_j, y/\|y\| \rangle \le d$, then $\ell_\lambda(y, \Psi) \ge g_{\lambda/d}(\|y\|)$. For all $r \ge 0$:
   $$g_{\lambda/d}(r) - g_\lambda(r) \ge \lambda \frac{1 - d}{d}\left(r - \frac{\lambda}{d}\right)_+,$$
   with exact equality $g_{\lambda/d}(r) - g_\lambda(r) = \lambda(d^{-1}-1)\bigl(r - \frac{\lambda}{2}(1 + d^{-1})\bigr)$ whenever $r \ge \lambda/d$.

*Proof.*
(1) For any $z \in \mathbb{R}^m_{\ge 0}$, $\lambda \sum_j z_j \ge \sum_j z_j \langle u_j, r \rangle = \langle \Psi z, r \rangle$, so
$$\frac{1}{2}\|y - \Psi z\|^2 + \lambda \|z\|_1 \ge \frac{1}{2}\|y - \Psi z\|^2 + \langle \Psi z, r \rangle = \langle y, r \rangle - \frac{1}{2}\|r\|^2 + \frac{1}{2}\|y - \Psi z - r\|^2 \ge \langle y, r \rangle - \frac{1}{2}\|r\|^2.$$
KKT optimality for the convex program gives $\Psi^\top r_\Psi(y) \le \lambda \mathbf{1}$ and $\langle \Psi \hat{z}, r_\Psi(y) \rangle = \lambda \|\hat{z}\|_1$, attaining equality.
(2) Take $r = \min(\|y\|, \lambda)\, y/\|y\|$ in (1) (if $y = 0$, $g_\lambda(0) = 0 \le \ell_\lambda(0, \Psi)$). Equality at $\|y\| > \lambda$ forces $\|y - \Psi\hat{z} - \lambda y/\|y\|\| = 0$ and $\langle u_j, y/\|y\| \rangle = 1$ for every $j$ with $\hat{z}_j > 0$.
(3) Take $r = \min(\|y\|, \lambda/d)\, y/\|y\|$ in (1); the algebraic identity and lower bound follow directly from expanding $g_{\lambda/d}(r) - g_\lambda(r)$ (verified in Lean as `directional_forcing_excess` and `directional_forcing_lower_bound`). $\square$

### Lemma 2.2 (Gaussian Noise Sandwich and Attainment)
For every $\Psi \in U_{n,m}$ and $\sigma \ge 0$,
$$F_\lambda^0(\Psi) \le F_\lambda^\sigma(\Psi) \le F_\lambda^0(\Psi) + \frac{n\sigma^2}{2}.$$
Moreover, $F_\lambda^\sigma$ is continuous on the compact manifold $U_{n,m}$ and attains its global minimum.

*Proof.* The map $(y, z) \mapsto \frac{1}{2}\|y - \Psi z\|^2 + \lambda\|z\|_1$ is jointly convex on $\mathbb{R}^n \times \mathbb{R}^m_{\ge 0}$, so $y \mapsto \ell_\lambda(y, \Psi)$ is convex. Conditional Jensen's inequality with $\mathbb{E}[\xi \mid Y_0] = 0$ yields $\mathbb{E}[\ell_\lambda(Y_0 + \xi, \Psi) \mid Y_0] \ge \ell_\lambda(Y_0, \Psi)$. Conversely, for any measurable optimal code $\hat{z}(Y_0)$ of $\ell_\lambda(Y_0, \Psi)$ (e.g. the unique minimum-Euclidean-norm minimizer), testing $\hat{z}(Y_0)$ at $Y_0 + \xi$ gives
$$\mathbb{E}[\ell_\lambda(Y_0 + \xi, \Psi) \mid Y_0] \le \frac{1}{2}\mathbb{E}[\|Y_0 - \Psi\hat{z}(Y_0) + \xi\|^2 \mid Y_0] + \lambda\|\hat{z}(Y_0)\|_1 = \ell_\lambda(Y_0, \Psi) + \frac{n\sigma^2}{2}.$$
Compactness of $U_{n,m}$, the bound $\|\hat{z}\|_1 \le \|y\|^2/(2\lambda)$ (testing $z=0$), and dominated convergence using $\ell_\lambda(y, \Psi) \le \|y\|^2/2$ and $\mathbb{E}\|Y\|^2 < \infty$ yield continuity and attainment. $\square$

### Proposition 2.3 (Activity Dichotomy — Unified from Issue #70)
Let $B = \mathbb{E}[g_\lambda(\|Y\|)]$, and let $A \subset \mathbb{S}^{n-1}$ be the essential support of $Y/\|Y\|$ on the event $\{\|Y\| > \lambda\}$ (finite iff this subprobability measure is supported on finitely many atoms, in which case $A$ is the set of its positive-mass directions).
1. *(Radial regime.)* $\min_{U_{n,m}} F_\lambda^\sigma = B$ if and only if $|A| \le m$. Every global minimizer then contains all rays of $A$ with arbitrary remaining columns, and its live atoms are precisely the columns belonging to $A$.
2. *(Nonradial regime.)* If $\min_{U_{n,m}} F_\lambda^\sigma > B$ (in particular whenever $\sigma > 0$ and $n \ge 2$, or whenever $\sigma = 0$ and $|A| > m$), then every global minimizer has $m$ pairwise distinct, non-removable, **live** atoms.

*Proof.* Part (1) follows directly from Lemma 2.1(2). For (2), if $\Psi^*$ is optimal and column $j$ can be deleted without changing $F_\lambda^\sigma$, then $\ell_\lambda(Y, \Psi^*_{-j}) = \ell_\lambda(Y, \Psi^*)$ almost surely, so their unique optimal residuals coincide almost surely. Since $F_\lambda^\sigma(\Psi^*) > B$, the event $\{\|r_{\Psi^*}(Y)\| > \lambda\}$ has positive probability; covering it by the countable open sets $\{\langle w, r_{\Psi^*}(Y) \rangle > \lambda\}$ for a countable dense set of $w \in \mathbb{S}^{n-1}$ yields a fixed $w$ with $\Pr(\langle w, r_{\Psi^*}(Y) \rangle > \lambda) > 0$. Replacing column $j$ by $w$ never increases $\ell_\lambda$ and strictly lowers it on that event via $t(\lambda - \langle w, r_{\Psi^*}(Y)\rangle) + t^2/2 < 0$ for small $t > 0$, contradicting optimality. Duplicate columns are removable, so all $m$ columns are distinct and live. $\square$

---

## 3. Core Analytical Engines for Overcomplete Superposition ($m > n$)

For $m>n$, the positive cone of a competing dictionary may cover all of $\mathbb R^n$. Dropping a feature can cost $O(\lambda)$ rather than $O(1)$ on its solo event, freeing an atom to lower the cost of a joint event.

To defeat this mechanism globally at arbitrary $m \gg n$, we prove two dimension-free engines:
1. **The Dual Solo-Tilt Lower Bound (Theorem 3.1):** Even when $v \in \mathrm{cone}(\Psi)$ with $m \gg n$ atoms, if $u_{j_0}$ is the unique atom in the $\frac{1}{5}$-cap around $v$, tilting $u_{j_0}$ by angle $\theta$ away from $v$ incurs an unavoidable solo excess that is **quadratic** ($\Omega(x^2 \sin^2\theta)$) for tiny tilts $\sin\theta \lesssim \lambda/x$ and **linear** ($\Omega(\lambda x \sin\theta)$) for moderate tilts $\lambda/x \lesssim \sin\theta < 3/5$.
2. **Coherence-Controlled Bessel–Schur Multi-Feature Bounds (Lemmas 3.3–3.4):** Any single unit vector (whether a free atom or the orthogonal tilt direction $e_{\ell,\perp}$ of a matched atom) can have inner product exceeding $1$ with the true dual certificates $w_S = \Phi_S(\Phi_S^\top\Phi_S)^{-1}\mathbf{1}_S$ on only a tightly controlled fraction of supports $S$, **completely independent of $m$ and $n$**.

### Theorem 3.1 (Dual Solo-Tilt Lower Bound — Lean: `dual_solo_tilt_lower_bound`, `solo_missed_lower_bound`)
Let $E$ be any real inner product space, $v \in E$ with $\|v\| = 1$, $u_1, \dots, u_m \in E$ with $\|u_j\| = 1$, $\lambda > 0$, and $x \ge 0$.
1. *(Missed feature.)* If $\langle u_j, v \rangle \le 4/5$ for all $j \in [m]$, then
   $$\ell_\lambda(x v, \Psi) - g_\lambda(x) \ge \frac{\lambda}{4}\left(x - \frac{5}{4}\lambda\right)_+.$$
2. *(Unique cap atom.)* If there is a unique index $j_0 \in [m]$ with $c := \langle u_{j_0}, v \rangle > 4/5$, and $\langle u_j, v \rangle \le 4/5$ for all $j \ne j_0$, then writing $s := \sqrt{1 - c^2} \in [0, 3/5)$,
   $$\ell_\lambda(x v, \Psi) - g_\lambda(x) \ge \min\!\left(\frac{1}{2}\left(x - \frac{5}{4}\lambda\right)_+^2 s^2,\ \frac{\lambda}{30}\left(x - \frac{5}{4}\lambda\right)_+ s\right).$$

*Proof.*
Part (1) follows from Lemma 2.1(3) with $d = 4/5$.
For Part (2), if $x \le \frac{5}{4}\lambda$ or $s = 0$, the right-hand side is $0$ while the left-hand side is $\ge 0$ by Lemma 2.1(2). Assume $x > \frac{5}{4}\lambda$ and $s > 0$.
- *Case 2a ($4/5 < c < 9/10$):* Since $\langle u_j, v \rangle \le c$ for all $j$, Lemma 2.1(3) with $d = c$ gives
  $$\ell_\lambda(x v, \Psi) - g_\lambda(x) \ge \lambda \frac{1 - c}{c}\left(x - \frac{\lambda}{c}\right) \ge \frac{\lambda}{9}\left(x - \frac{5}{4}\lambda\right) \ge \frac{\lambda}{30}\left(x - \frac{5}{4}\lambda\right)s.$$
- *Case 2b ($c \ge 9/10$):* Define the unit vector $e_\perp := -\frac{u_{j_0} - c v}{s}$. Then $\langle v, e_\perp \rangle = 0$, $\|e_\perp\| = 1$, and $\langle u_{j_0}, e_\perp \rangle = -s$. For any $\beta > 0$, set $\alpha(\beta) := \frac{\lambda + \beta s}{c}$ and test the dual vector
  $$r(\beta) := \alpha(\beta) v + \beta e_\perp$$
  in Lemma 2.1(1). Check dual feasibility:
  - For $j = j_0$: $\langle u_{j_0}, r(\beta) \rangle = \alpha(\beta) c - \beta s = \lambda$.
  - For $j \ne j_0$: since $\langle u_j, v \rangle \le 4/5$ and $\langle u_j, e_\perp \rangle \le 1$,
    $$\langle u_j, r(\beta) \rangle \le \frac{4}{5}\alpha(\beta) + \beta = \frac{\frac{4}{5}\lambda + \beta(c + \frac{4}{5}s)}{c} \le \lambda \iff \beta \le \beta_{\max} := \lambda \frac{c - 4/5}{c + \frac{4}{5}s}.$$
  Since $c \ge 9/10$ and $s < 3/5$, $c + \frac{4}{5}s < \frac{3}{2}$ and $c - \frac{4}{5} \ge \frac{1}{10}$, so $\beta_{\max} \ge \frac{\lambda}{15}$.
  Set $\beta^* := (x c - \lambda)s > 0$ and choose $\beta := \min(\beta^*, \beta_{\max})$. Since $\langle x v, r(\beta) \rangle = \alpha(\beta) x$ and $\|r(\beta)\|^2 = \alpha(\beta)^2 + \beta^2$, a direct algebraic identity (using $c^2 + s^2 = 1$) gives
  $$\Bigl(\alpha(\beta)x - \frac{\alpha(\beta)^2 + \beta^2}{2}\Bigr) - g_{\lambda/c}(x) = \frac{\beta(2\beta^* - \beta)}{2 c^2}.$$
  Since $g_{\lambda/c}(x) \ge g_\lambda(x)$:
  - If $\beta^* \le \beta_{\max}$, then $\beta = \beta^*$ and $\frac{(\beta^*)^2}{2c^2} = \frac{1}{2}(x - \lambda/c)^2 s^2 \ge \frac{1}{2}(x - \frac{5}{4}\lambda)^2 s^2$.
  - If $\beta^* > \beta_{\max}$, then $\beta = \beta_{\max}$, $2\beta^* - \beta_{\max} > \beta^*$, and
    $$\frac{\beta_{\max}(2\beta^* - \beta_{\max})}{2c^2} \ge \frac{\beta_{\max}}{2c}\left(x - \frac{\lambda}{c}\right)s \ge \frac{\lambda}{30}\left(x - \frac{5}{4}\lambda\right)s.$$
  Taking the minimum of the two branches completes the proof. $\square$

### Lemma 3.2 (Cap Disjointness and Atom Counting — Lean: `cap_disjointness`, `atom_counting_identity`)
Let $\Phi = [v_1, \dots, v_m] \in U_{n,m}$ have coherence $\mu(\Phi) < 1/5$, and let $\Psi = [u_1, \dots, u_m] \in U_{n,m}$ be arbitrary. For each $i \in [m]$, define the cap-membership set $C_i := \{j \in [m] : \langle u_j, v_i \rangle > 4/5\}$.
1. The sets $C_1, \dots, C_m$ are pairwise disjoint.
2. Partition $[m]$ into $R_1 = \{i : |C_i| = 1\}$, $R_{\ge 2} = \{i : |C_i| \ge 2\}$, and $B = \{i : C_i = \emptyset\}$ with $b := |B|$, and put $U_{\mathrm{free}} := [m] \setminus \bigcup_{i=1}^m C_i$. Then
   $$|U_{\mathrm{free}}| + \sum_{i \in R_{\ge 2}} (|C_i| - 1) = b, \qquad |U_{\mathrm{free}}| \le b, \qquad \sum_{i \in R_{\ge 2}} |C_i| \le 2b.$$

*Proof.*
(1) If $j \in C_i \cap C_{i'}$ with $i \ne i'$, then $\|v_i - u_j\|^2 < 2/5$ and $\|u_j - v_{i'}\|^2 < 2/5$, so $\|v_i - v_{i'}\|^2 \le 2(\|v_i - u_j\|^2 + \|u_j - v_{i'}\|^2) < 8/5$, giving $\langle v_i, v_{i'} \rangle > 1/5 > \mu$, contradiction.
(2) Disjointness gives $|U_{\mathrm{free}}| + \sum_{i=1}^m |C_i| = m = |B| + |R_1| + |R_{\ge 2}|$. Writing $\sum_{i \in R_1} |C_i| = |R_1|$ and $\sum_{i \in R_{\ge 2}} |C_i| = |R_{\ge 2}| + \sum_{i \in R_{\ge 2}}(|C_i|-1)$ cancels $|R_1| + |R_{\ge 2}|$, yielding the identity; since $|C_i| \le 2(|C_i|-1)$ for $|C_i| \ge 2$, the two inequalities follow. $\square$

### Lemma 3.3 (Coherence-Controlled Bessel Frame Bounds — Lean: `bessel_cardinality_bound`, `bessel_l2_bound`)
Let $v_1, \dots, v_m \in E$ be unit vectors with $\langle v_i, v_j \rangle \le \mu$ for $i \ne j$ ($\mu \ge 0$), and let $u \in E$ be any unit vector.
1. For any $\tau > 0$ with $\mu \le \tau^2/2$, the high-correlation set $H_\tau(u) := \{i \in [m] : \langle u, v_i \rangle \ge \tau\}$ satisfies
   $$|H_\tau(u)| \le \frac{2}{\tau^2}.$$
2. For any subset $H \subseteq [m]$ with $(|H| - 1)\mu \le 1$ and $\langle u, v_i \rangle \ge 0$ for all $i \in H$ (in particular $H = H_\tau(u)$ whenever $\mu \le \tau^2/2$),
   $$\sum_{i \in H} \langle u, v_i \rangle^2 \le 2.$$

*Proof.*
(1) Put $z = \sum_{i \in H} v_i$. Then $|H|\tau \le \langle u, z \rangle \le \|z\|$, and $\|z\|^2 = |H| + \sum_{i \ne j \in H} \langle v_i, v_j \rangle \le |H| + |H|(|H|-1)\mu \le |H| + \frac{1}{2}|H|^2\tau^2$. Hence $\frac{1}{2}|H|^2\tau^2 \le |H|$, giving $|H| \le 2/\tau^2$.
(2) Put $a_i = \langle u, v_i \rangle \ge 0$ and $w = \sum_{i \in H} a_i v_i$. Then $\sum_{i \in H} a_i^2 = \langle u, w \rangle \le \|w\|$, while AM–GM ($a_i a_j \le (a_i^2 + a_j^2)/2$) gives
$$\|w\|^2 = \sum_{i \in H} a_i^2 + \sum_{i \ne j \in H} a_i a_j \langle v_i, v_j \rangle \le \bigl(1 + (|H|-1)\mu\bigr)\sum_{i \in H} a_i^2 \le 2\sum_{i \in H} a_i^2.$$
Thus $(\sum_{i \in H} a_i^2)^2 \le 2 \sum_{i \in H} a_i^2$, so $\sum_{i \in H} a_i^2 \le 2$. $\square$

### Lemma 3.4 (True Dual Certificates $w_S$ and Schur Co-occurrence Inequality — Lean: `pairwise_product_lower_bound`, `schur_cooccurrence_bound`)
Suppose $k \ge 2$ and $\mu \le \frac{1}{800 k^2}$. For every support $S \subseteq [m]$ with $2 \le |S| \le k$:
1. The Gram matrix $G_S = \Phi_S^\top \Phi_S = I + E_S$ is invertible with $\|E_S\|_{\infty\to\infty} \le (k-1)\mu \le \frac{1}{800}$. Setting $\alpha^{(S)} := G_S^{-1}\mathbf{1}_S$ and $w_S := \Phi_S \alpha^{(S)}$, every entry satisfies
   $$0 < \frac{1 - 2(k-1)\mu}{1 - (k-1)\mu} \le \alpha_i^{(S)} \le \frac{1}{1 - (k-1)\mu} \le \frac{800}{799},$$
   with $\langle v_i, w_S \rangle = 1$ for $i \in S$, $|\langle v_\ell, w_S \rangle| \le \frac{k\mu}{1-(k-1)\mu}$ for $\ell \notin S$, and $\|w_S\|^2 \le \frac{k}{1-(k-1)\mu}$.
2. Define the co-occurrence quantity
   $$Q := \min\!\left((k-1)\max_{i \in [m]} p_i(1 - \mathrm{solo}_i),\ 800 k^2 p_{\max} r(\pi)\right).$$
   - *(Free-atom bound.)* For any unit vector $u$ with $\max_{i \in [m]} \langle u, v_i \rangle \le 4/5$,
     $$\sum_{S:\, |S|\ge 2,\, \langle u, w_S \rangle > 1} |S|\,\pi(S) \le 23 k\, Q.$$
   - *(Off-support tilt bound.)* For any unit vector $e_\perp$,
     $$\sum_{S:\, |S|\ge 2,\, \langle e_\perp, w_S \rangle > 3/2} |S|\,\pi(S) \le 4 k\, Q.$$
   - *(On-support tilt bound.)* For any $\ell \in [m]$ and any unit vector $e_\perp \perp v_\ell$,
     $$\sum_{S \ni \ell,\, |S| \ge 2} |S|\,\pi(S)\,\langle e_\perp, w_S \rangle_+ \le T_{\mathrm{in}}(\ell) := \frac{k\, p_\ell}{1-(k-1)\mu}\min\!\left(\sqrt{k}(1-\mathrm{solo}_\ell),\ 2\sqrt{2kr(\pi)(1-\mathrm{solo}_\ell)} + \sqrt{2\mu}\,k(1-\mathrm{solo}_\ell)\right).$$

*Proof.*
(1) Neumann series $G_S^{-1} = \sum_{t=0}^\infty (-E_S)^t$ gives $\|G_S^{-1}\|_{\infty\to\infty} \le (1-(k-1)\mu)^{-1}$ and $\|G_S^{-1} - I\|_{\infty\to\infty} \le (k-1)\mu/(1-(k-1)\mu)$, whence all claims on $\alpha^{(S)}$ and $w_S$.
(2) Put $\tau_0 = \frac{1}{20k}$ (so $\mu \le \tau_0^2/2$) and $H = H_{\tau_0}(u)$. By Lemma 3.3, $|H| \le 2/\tau_0^2 = 800 k^2$ and $\|a_H\|_2^2 = \sum_{i \in H} a_i^2 \le 2$, where $a_i = \langle u, v_i \rangle_+$.
- If $\langle u, w_S \rangle > 1$, then $\sum_{i \in S} a_i > 1 - (k-1)\mu$, so $\sum_{i \in S \cap H} a_i > 1 - (k-1)\mu - k\tau_0 \ge 1 - \frac{1}{800} - \frac{1}{20} > \frac{9}{10}$. Since $a_i \le 4/5$, the pairwise identity gives
  $$\sum_{i \ne j \in S \cap H} a_i a_j = \Bigl(\sum_{i \in S \cap H} a_i\Bigr)^2 - \sum_{i \in S \cap H} a_i^2 \ge \frac{9}{10}\Bigl(\frac{9}{10} - \frac{4}{5}\Bigr) = \frac{9}{100}.$$
  Taking expectation over $S \sim \pi$ and applying the Schur inequality (`schur_cooccurrence_bound`, using $2 a_i a_j \le a_i^2 + a_j^2$ and $q_{ij} = \Pr(i \in S, j \in S) = q_{ji}$):
  $$\Pr(\langle u, w_S \rangle > 1) \le \frac{100}{9}\sum_{i \ne j \in H} q_{ij} a_i a_j \le \frac{100}{9}\|a_H\|_2^2 \max_{i \in H}\sum_{j \in H \setminus \{i\}} q_{ij} \le \frac{200}{9} Q.$$
  Multiplying by $|S| \le k$ and noting $200/9 < 23$ yields the free-atom bound.
- For $\langle e_\perp, w_S \rangle > 3/2$ with $H = H_{\tau_0}(e_\perp)$, $\sum_{i \in S \cap H} a_i > \frac{3}{2}(1-(k-1)\mu) - \frac{1}{20} > \frac{7}{5}$ and $a_i \le 1$, so $\sum_{i \ne j \in S \cap H} a_i a_j \ge \frac{7}{5}(\frac{7}{5} - 1) = \frac{14}{25} > \frac{1}{2}$. Thus $\Pr(\langle e_\perp, w_S \rangle > 3/2) \le 2 \|a_H\|_2^2 Q \le 4 Q$, giving $\le 4 k Q$ after multiplying by $|S| \le k$.
- For $S \ni \ell$ and $e_\perp \perp v_\ell$, the $i = \ell$ term in $\langle e_\perp, w_S \rangle = \sum_{i \in S} \alpha_i^{(S)}\langle e_\perp, v_i \rangle$ vanishes. The first branch of the minimum uses $\langle e_\perp, w_S \rangle \le \|w_S\| \le \sqrt{k/(1-(k-1)\mu)}$ and $\sum_{S \ni \ell, |S|\ge 2} \pi(S) = p_\ell(1-\mathrm{solo}_\ell)$. For the second branch, summing over $S \ni \ell$ gives
  $$\sum_{S \ni \ell, |S|\ge 2} |S|\,\pi(S)\langle e_\perp, w_S \rangle_+ \le \frac{k}{1-(k-1)\mu}\sum_{j \ne \ell} \Pr(\ell \in S, j \in S)\,a_j.$$
  If $r(\pi) = 0$ or $\mathrm{solo}_\ell = 1$, the sum is $0$. Otherwise choose $\tau_1 := \max\!\bigl(\sqrt{2\mu},\, \sqrt{\frac{2r(\pi)}{k(1-\mathrm{solo}_\ell)}}\bigr)$ and split at $H_{\tau_1}(e_\perp)$:
  - For $j \in H_{\tau_1} \setminus \{\ell\}$: Cauchy–Schwarz and Lemma 3.3 give $\sum_{j \in H_{\tau_1}\setminus\{\ell\}} q_{\ell j} a_j \le p_\ell r(\pi) \sqrt{|H_{\tau_1}|}\|a_{H_{\tau_1}}\|_2 \le \frac{2}{\tau_1} p_\ell r(\pi)$.
  - For $j \notin H_{\tau_1}$: $a_j < \tau_1$, so $\sum_{j \notin H_{\tau_1}, j\ne\ell} q_{\ell j} a_j \le \tau_1 (k-1) p_\ell (1-\mathrm{solo}_\ell)$.
  Evaluating $\frac{2r(\pi)}{\tau_1} + \tau_1 k(1-\mathrm{solo}_\ell)$ on both branches of the maximum gives $\le 2\sqrt{2kr(\pi)(1-\mathrm{solo}_\ell)} + \sqrt{2\mu}\,k(1-\mathrm{solo}_\ell)$. $\square$

---

## 4. Part 1 (Sufficient): Overcomplete Global Correlated Recovery

We now combine Theorems 3.1–3.4 into an explicit global recovery theorem valid for **arbitrary** $n, m, k \ge 2$ (including exponentially overcomplete $m \gg n$), arbitrary correlated $k$-sparse supports $\pi$, arbitrary finite-second-moment coefficient laws $\nu$ on $(0, \infty)$, and Gaussian noise $\sigma \ge 0$. For $k=1$ with distinct true rays and positive solos, use disjoint caps of radius smaller than half the minimal ray separation. A missed cap costs at least a fixed multiple of $\lambda$ for small $\lambda$ by Lemma 2.1(3), whereas noise changes risk by at most $n\sigma^2/2$. Shrinking those fixed caps gives consistency when $\sigma^2/\lambda\to0$.

### Theorem 4.1 (Overcomplete Global Correlated Recovery and Explicit Risk Gap)
Fix $n \ge 1$, $m \ge 2$, $k \ge 2$, and a $k$-sparse superposition model $\mathcal{S} = (\Phi, \pi, \nu, \sigma)$ with $s_{\min} = \min_{i \in [m]} \pi(\{i\}) > 0$. Choose any amplitude quantile $a > 0$ with $q_a := \Pr_\nu(X \ge a) > 0$, let $\lambda \in (0, \frac{2}{5}a]$, and put
$$m_a := \mathbb{E}_\nu\Bigl[\Bigl(X - \frac{5}{4}\lambda\Bigr)\mathbf{1}_{X \ge a}\Bigr] \ge \frac{a}{2}q_a > 0, \qquad M_1 := \mathbb{E}_\nu[X].$$
Assume $\mu(\Phi) \le \frac{1}{800 k^2}$, and let $Q$ and $T_{\mathrm{in}}(\ell)$ be defined as in Lemma 3.4. Put
$$\gamma_\ell := T_{\mathrm{in}}(\ell) + 4\sqrt{\frac{k}{1-(k-1)\mu}}\,k Q, \qquad \Gamma_{\mathrm{mac}} := 2\max_{\ell \in [m]} T_{\mathrm{in}}(\ell) + 31 k Q.$$
Suppose the model lies in the recovery region defined by the two scalar inequalities
$$M_1\,\Gamma_{\mathrm{mac}} \le \frac{1}{8} s_{\min} m_a \qquad \text{and} \qquad M_1\,\gamma_\ell \le \frac{1}{60}\pi(\{\ell\}) m_a \quad (\forall \ell \in [m]). \tag{4.1}$$
In particular, (4.1) holds under either of the two purely scalar-parameter regimes:
- **Regime I (arbitrary positive solo rates $\mathrm{solo}_i > 0$, small co-occurrence and coherence):**
  $$\mu(\Phi) \le \frac{1}{800 k^2}, \qquad k\bigl(2\sqrt{2kr(\pi)} + k\sqrt{2\mu(\Phi)}\bigr) + 4000 k^{7/2} r(\pi) \le \frac{m_a}{120 M_1}\cdot\frac{s_{\min}}{p_{\max}}.$$
- **Regime II (high solo rates, arbitrary multi-feature correlation structure):**
  $$\mu(\Phi) \le \frac{1}{800 k^2}, \qquad k^{5/2}\max_{i \in [m]} p_i(1 - \mathrm{solo}_i) \le \frac{m_a}{360 M_1}\, s_{\min}.$$

Define the total quadratic/tail/noise slack
$$E_{\mathrm{tot}}(\lambda, \sigma) := \frac{n\sigma^2}{2} + \frac{\lambda^2 m_a^2}{1800 a^2 q_a} + \frac{\lambda^2 k^2}{2(1-(k-1)\mu)}\Pr(|S| \ge 2)\,\nu\!\left(\Bigl(0, \frac{\lambda}{1-(k-1)\mu}\Bigr)\right),$$
and set
$$\bar{s}(\lambda, \sigma) := \max\!\left(\frac{4\lambda m_a}{15 a^2 q_a},\ \frac{60 E_{\mathrm{tot}}(\lambda, \sigma)}{\lambda m_a s_{\min}}\right).$$
Then whenever $E_{\mathrm{tot}}(\lambda, \sigma) < \frac{1}{8} s_{\min} \lambda m_a$ (which holds for all sufficiently small $\lambda$ and $\sigma^2/\lambda$):
1. *(Global recovery with explicit vanishing error.)* Every global minimizer $\Psi^*$ of $F_\lambda^\sigma$ over $U_{n,m}$ $\varepsilon$-recovers $\Phi$ with
   $$\varepsilon_* := \min\{1/5,\bar{s}(\lambda, \sigma)^2\} \longrightarrow 0 \qquad \text{as } \lambda \to 0,\ \frac{\sigma^2}{\lambda} \to 0.$$
   When $\sigma = 0$ and $\operatorname{ess\,inf}\nu \ge a > 0$, $E_{\mathrm{tot}}(\lambda, 0) = \frac{\lambda^2 m_a^2}{1800 a^2 q_a}$ for all $\lambda \le \frac{2}{5}a$, yielding the sharp quadratic rate $\varepsilon = O(\lambda^2 / s_{\min}^2)$.
2. *(Global population risk gap.)* For every target tolerance $\varepsilon \in \bigl(4\bar{s}(\lambda,\sigma)^2,\, 1/5\bigr)$, every dictionary $\Psi \in U_{n,m}$ failing $\varepsilon$-recovery satisfies
   $$F_\lambda^\sigma(\Psi) - F_\lambda^\sigma(\Phi) \ge g(\varepsilon) := \frac{1}{120} s_{\min} \lambda m_a \sqrt{\varepsilon} > 0.$$

*Proof.*
Fix any $\Psi = [u_1, \dots, u_m] \in U_{n,m}$, and form the cap partition $C_i$, $R_1$, $R_{\ge 2}$, $B$ ($b = |B|$), and $U_{\mathrm{free}}$ of Lemma 3.2. By Lemma 2.2, $F_\lambda^\sigma(\Psi) - F_\lambda^\sigma(\Phi) \ge F_\lambda^0(\Psi) - F_\lambda^0(\Phi) - \frac{n\sigma^2}{2}$. We decompose $F_\lambda^0(\Psi) - F_\lambda^0(\Phi)$ by support size $|S|$:

*Step 1 (Solo events $|S| = 1$).*
- For each $i \in B$, Theorem 3.1(1) gives $\mathbb{E}_\nu[\ell_\lambda(X_i v_i, \Psi) - g_\lambda(X_i)] \ge \frac{\lambda}{4}\mathbb{E}_\nu[(X - \frac{5}{4}\lambda)_+] \ge \frac{\lambda}{4} m_a$. Summing over $i \in B$ yields at least $\frac{1}{4} b\, s_{\min} \lambda m_a$.
- For each $\ell \in R_1$, let $u_{\tau(\ell)}$ be the unique atom in $C_\ell$, with $c_\ell = \langle u_{\tau(\ell)}, v_\ell \rangle > 4/5$ and $s_\ell = \sqrt{1 - c_\ell^2} < 3/5$. On $\{X_\ell \ge a\}$, since $\lambda \le \frac{2}{5}a$ implies $X_\ell - \frac{5}{4}\lambda \ge \frac{a}{2}$, write $D=X_\ell-5\lambda/4$. The pointwise minimum in Theorem 3.1(2) is at least $D\min(a s_\ell^2/4,\lambda s_\ell/30)$ on this event. Integrate the common factor first and use $m_a\ge a q_a/2$; this gives
  $$\mathbb{E}_\nu[\ell_\lambda(X_\ell v_\ell, \Psi) - g_\lambda(X_\ell)] \ge \min\!\left(\frac{1}{8} a^2 q_a s_\ell^2,\ \frac{\lambda}{30} m_a s_\ell\right).$$
- For each $\ell \in R_{\ge 2}$, Lemma 2.1(2) gives $\ell_\lambda(X_\ell v_\ell, \Psi) - g_\lambda(X_\ell) \ge 0$.

*Step 2 (Multi-feature events $|S| \ge 2$).*
Fix $S$ with $2 \le |S| \le k$ and $y = \sum_{i \in S} x_i v_i$. With $w_S$ from Lemma 3.4(1), set $M_S := \max\bigl(1, \max_{j \in [m]} \langle u_j, w_S \rangle\bigr) \ge 1$ and test $r = (\lambda/M_S)w_S$ in Lemma 2.1(1):
$$\ell_\lambda(y, \Psi) \ge \frac{\lambda}{M_S}\|x_S\|_1 - \frac{\lambda^2}{2 M_S^2}\|w_S\|^2.$$
To upper-bound $\ell_\lambda(y, \Phi)$:
- On the good event $\mathcal{G}_S = \{\forall i \in S,\, x_i \ge \lambda/(1-(k-1)\mu)\}$, the vector $z_S = x_S - \lambda \alpha^{(S)} \ge 0$ is feasible for $\Phi$ with residual $\lambda w_S$, yielding $\ell_\lambda(y, \Phi) \le \lambda\|x_S\|_1 - \frac{\lambda^2}{2}\|w_S\|^2$. Hence
  $$\ell_\lambda(y, \Phi) - \ell_\lambda(y, \Psi) \le \lambda\|x_S\|_1\Bigl(1 - \frac{1}{M_S}\Bigr) - \frac{\lambda^2}{2}\|w_S\|^2\Bigl(1 - \frac{1}{M_S^2}\Bigr) \le \lambda\|x_S\|_1\Bigl(1 - \frac{1}{M_S}\Bigr).$$
- On $\mathcal{G}_S^c$ (which has conditional probability at most $|S|\,\nu((0, \lambda/(1-(k-1)\mu)))$), testing $z = x_S$ gives $\ell_\lambda(y, \Phi) - \ell_\lambda(y, \Psi) \le \lambda\|x_S\|_1(1 - 1/M_S) + \frac{\lambda^2 k}{2(1-(k-1)\mu)}$.

Now bound $1 - \frac{1}{M_S} \le \sum_{j=1}^m \min\bigl(1,\, (\langle u_j, w_S \rangle - 1)_+\bigr)$ and take expectation over $(S, X)$, splitting the sum over $j$ into four disjoint parts:
1. *$j = \tau(\ell)$ for $\ell \in R_1 \cap S$:* Write $u_{\tau(\ell)} = c_\ell v_\ell + s_\ell e_{\ell,\perp}$ ($e_{\ell,\perp} \perp v_\ell$, $\|e_{\ell,\perp}\| = 1$). Since $c_\ell \le 1$, $(\langle u_{\tau(\ell)}, w_S \rangle - 1)_+ \le s_\ell \langle e_{\ell,\perp}, w_S \rangle_+$. By Lemma 3.4(2), summing over $S \ni \ell$ contributes at most $\lambda M_1 T_{\mathrm{in}}(\ell) s_\ell$.
2. *$j = \tau(\ell)$ for $\ell \in R_1 \setminus S$:* We have $\langle u_{\tau(\ell)}, w_S \rangle \le \frac{k\mu}{1-(k-1)\mu} + s_\ell \langle e_{\ell,\perp}, w_S \rangle$. Since $k\mu/(1-(k-1)\mu) < 1/10$ and $s_\ell < 3/5$, $\langle u_{\tau(\ell)}, w_S \rangle > 1$ forces $\langle e_{\ell,\perp}, w_S \rangle > 3/2$ and $(\langle u_{\tau(\ell)}, w_S \rangle - 1)_+ \le s_\ell \|w_S\| \le s_\ell \sqrt{k/(1-(k-1)\mu)}$. By Lemma 3.4(2), summing over $S \not\ni \ell$ contributes at most $\lambda M_1 \cdot 4\sqrt{k/(1-(k-1)\mu)}\,k Q\, s_\ell$.
3. *$j \in C_\ell$ for $\ell \in R_{\ge 2}$:* Each such atom satisfies $s_j < 3/5 < 1$, so summing over $S \ni \ell$ gives at most $\lambda M_1 T_{\mathrm{in}}(\ell)$ and over $S \not\ni \ell$ gives at most $\lambda M_1 \cdot 4 k Q$. By Lemma 3.2(2), $\sum_{\ell \in R_{\ge 2}} |C_\ell| \le 2b$, so this part totals at most $b\,\lambda M_1\bigl(2\max_\ell T_{\mathrm{in}}(\ell) + 8 k Q\bigr)$.
4. *$j \in U_{\mathrm{free}}$:* Since $\max_i \langle u_j, v_i \rangle \le 4/5$ and $|U_{\mathrm{free}}| \le b$, Lemma 3.4(2) bounds this part by $b\,\lambda M_1 \cdot 23 k Q$.

*Step 3 (Assembly and quadratic slack).*
Combining Steps 1–2 and writing $E_{\mathrm{low}}(\lambda) := \frac{\lambda^2 k^2}{2(1-(k-1)\mu)}\Pr(|S|\ge 2)\nu((0,\lambda/(1-(k-1)\mu)))$:
$$F_\lambda^0(\Psi) - F_\lambda^0(\Phi) \ge b\,\lambda\Bigl(\frac{1}{4}s_{\min} m_a - M_1 \Gamma_{\mathrm{mac}}\Bigr) + \sum_{\ell \in R_1} f_\ell(s_\ell) - E_{\mathrm{low}}(\lambda),$$
where $f_\ell(s) := \pi(\{\ell\})\min\bigl(\frac{1}{8}a^2 q_a s^2,\, \frac{\lambda}{30} m_a s\bigr) - \lambda M_1 \gamma_\ell s$.
By (4.1), $\frac{1}{4}s_{\min}m_a - M_1\Gamma_{\mathrm{mac}} \ge \frac{1}{8}s_{\min}m_a$. Put $s_{\mathrm{cross}} := \frac{4\lambda m_a}{15 a^2 q_a}$. For every $\ell \in R_1$:
- If $s_\ell \ge s_{\mathrm{cross}}$, then $f_\ell(s_\ell) = \lambda\bigl(\frac{1}{30}\pi(\{\ell\})m_a - M_1\gamma_\ell\bigr)s_\ell \ge \frac{\lambda}{60}\pi(\{\ell\})m_a s_\ell > 0$.
- If $0 \le s_\ell < s_{\mathrm{cross}}$, completing the square (`quadratic_slack_and_angle`) and using (4.1) gives
  $$f_\ell(s_\ell) = \frac{1}{8}a^2 q_a \pi(\{\ell\})s_\ell^2 - \lambda M_1\gamma_\ell s_\ell \ge -\frac{2\lambda^2 M_1^2 \gamma_\ell^2}{a^2 q_a \pi(\{\ell\})} \ge -\frac{\lambda^2 m_a^2}{1800 a^2 q_a}\pi(\{\ell\}).$$
Summing the negative slack over all $\ell \in R_1$ and using $\sum_{\ell=1}^m \pi(\{\ell\}) = \Pr(|S| = 1) \le 1$ yields a dimension-free, $m$-independent bound:
$$\sum_{\ell \in R_1} (-f_\ell(s_\ell))_+ \le \frac{\lambda^2 m_a^2}{1800 a^2 q_a}.$$
Hence for every $\Psi \in U_{n,m}$:
$$F_\lambda^\sigma(\Psi) - F_\lambda^\sigma(\Phi) \ge \frac{1}{8} b\,s_{\min}\lambda m_a + \sum_{\ell \in R_1:\, s_\ell \ge s_{\mathrm{cross}}} \frac{\lambda}{60}\pi(\{\ell\}) m_a s_\ell - E_{\mathrm{tot}}(\lambda, \sigma). \tag{4.2}$$

*Step 4 (Conclusions (1) and (2)).*
If $\Psi^*$ is a global minimizer, the left side of (4.2) is $\le 0$. Since $E_{\mathrm{tot}}(\lambda, \sigma) < \frac{1}{8}s_{\min}\lambda m_a$, we must have $b = 0$, so $R_1 = [m]$ and $\tau : [m] \to [m]$ is a bijection. Every $\ell \in [m]$ with $s_\ell \ge s_{\mathrm{cross}}$ satisfies $\frac{\lambda}{60}\pi(\{\ell\})m_a s_\ell \le E_{\mathrm{tot}}(\lambda,\sigma)$, hence $s_\ell \le \bar{s}(\lambda,\sigma)$ for all $\ell \in [m]$. By $1 - c_\ell \le 1 - c_\ell^2 = s_\ell^2 \le \bar{s}(\lambda,\sigma)^2$, $\Psi^*$ recovers $\Phi$ at tolerance $\varepsilon_*$, using also $c_\ell>4/5$.

For (2), suppose $\Psi$ fails $\varepsilon$-recovery for $\varepsilon \in (4\bar{s}(\lambda,\sigma)^2, 1/5)$. Note $E_{\mathrm{tot}}(\lambda,\sigma) \le \frac{1}{60}s_{\min}\lambda m_a \bar{s}(\lambda,\sigma) \le \frac{1}{120}s_{\min}\lambda m_a \sqrt{\varepsilon}$.
- If $b \ge 1$, then (4.2) gives $F_\lambda^\sigma(\Psi) - F_\lambda^\sigma(\Phi) \ge \frac{1}{8}s_{\min}\lambda m_a - \frac{1}{120}s_{\min}\lambda m_a \sqrt{\varepsilon} \ge \frac{1}{120}s_{\min}\lambda m_a \sqrt{\varepsilon}$.
- If $b = 0$, some $\ell \in [m]$ satisfies $1 - c_\ell > \varepsilon$, so $s_\ell = \sqrt{1 - c_\ell^2} > \sqrt{\varepsilon} \ge 2\bar{s}(\lambda,\sigma) \ge s_{\mathrm{cross}}$ (`quadratic_slack_and_angle`), and (4.2) gives
  $$F_\lambda^\sigma(\Psi) - F_\lambda^\sigma(\Phi) \ge \frac{1}{60}s_{\min}\lambda m_a \sqrt{\varepsilon} - \frac{1}{120}s_{\min}\lambda m_a \sqrt{\varepsilon} = \frac{1}{120}s_{\min}\lambda m_a \sqrt{\varepsilon}. \quad \square$$

### Remark 4.2 (Size of the sufficient region)
For independent Bernoulli supports conditioned on $|S|\le k$, $p=O(1/m)$, $k=O(\log m)$ and $\mu=o(1/\log^4 m)$, we have $s_{\min}/p_{\max}\ge(1-p)^{m-1}$ and $r(\pi)\le p$ (conditioning on an upper count decreases the success probability). With fixed $a,q_a,\nu$ and the stated penalty bound, Regime I holds for large $m$. The slack condition must also be enforced as $m$ varies.

---

## 5. Part 1: Noise, a replacement barrier and summary obstructions

### Theorem 5.1 (Noise–Penalty Lower Bound — Lean: `noise_halfspace_containment`, `widened_comparator_exact_l1`)
Consider the minimal orthogonal solo model $n = m = 2$, $k = 1$, $\Phi = (e_1, e_2)$ ($\mu = 0$, $r(\pi) = 0$, $\mathrm{solo}_1 = \mathrm{solo}_2 = 1$), $\pi(\{1\}) = \pi(\{2\}) = 1/2$, $\nu = \delta_1$, and Gaussian noise $\xi \sim \mathcal{N}(0, \sigma^2 I_2)$. There exist explicit absolute constants $c_0, c_1 > 0$ (e.g., $c_0 = e^{-40}$, $c_1 = 1/64$) such that for every $\sigma \in (0, 1/20]$ and every $\lambda \in (0, c_0 \sigma]$, every global minimizer $\Psi^*$ of $F_\lambda^\sigma$ over $U_{2,2}$ fails $\varepsilon$-recovery for every
$$\varepsilon < \min\!\left(\frac{1}{200},\ c_1 \sigma^2 \log\!\left(\frac{\sigma}{\lambda}\right)\right).$$
In particular:
1. No joint limit $(\lambda, \sigma) \to (0, 0)$ can achieve vanishing recovery error $\varepsilon(\lambda, \sigma) \to 0$ unless $\sigma^2 \log(\sigma/\lambda) \to 0$ (equivalently $\lambda \gg \exp(-c/\sigma^2)$ for every $c > 0$).
2. Along every polynomial path $\lambda = \sigma^p$ ($p > 1$), for sufficiently small $\sigma$, every global minimizer suffers recovery error $\varepsilon \ge c_1(p - 1)\sigma^2 \log(1/\sigma)$.

*Proof.*
Let $\Psi = (u_1, u_2) \in U_{2,2}$ be any dictionary that $\varepsilon$-recovers $\Phi$ with $\varepsilon \in [0, 1/200]$, ordered so $\langle u_1, e_1 \rangle \ge 1 - \varepsilon$ and $\langle u_2, e_2 \rangle \ge 1 - \varepsilon$. Put $t := \frac{10}{9}\sqrt{2\varepsilon} \in [0, 1/9]$. By `noise_halfspace_containment`, both $u_1$ and $u_2$ lie in the closed half-space $H_1 = \{y \in \mathbb{R}^2 : y_2 + t y_1 \ge 0\}$, hence $\mathrm{cone}(\Psi) \subseteq H_1$.

*Lower bound on $F_\lambda^\sigma(\Psi)$:* For any $y \notin H_1$, decompose $y = y_\parallel + y_\perp$ where $y_\parallel = P_{H_1}(y) \in \partial H_1$ and $y_\perp = y - y_\parallel$ points outward from $H_1$. Because $\Psi z \in H_1$ implies $\langle y_\perp, -\Psi z \rangle \ge 0$, every $z \in \mathbb{R}^2_{\ge 0}$ satisfies $\|y - \Psi z\|^2 \ge \|y_\perp\|^2 + \|y_\parallel - \Psi z\|^2$, hence
$$\ell_\lambda(y, \Psi) \ge \frac{1}{2}\|y_\perp\|^2 + g_\lambda(\|y_\parallel\|).$$
Since $g_\lambda$ is $\lambda$-Lipschitz and $\|y\| - \|y_\parallel\| = \|y_\perp\|^2/(\|y\| + \|y_\parallel\|) \le \|y_\perp\|^2/(2\|y_\parallel\|)$, whenever $\|y_\parallel\| \ge 2\lambda$ we have
$$\ell_\lambda(y, \Psi) - g_\lambda(\|y\|) \ge \frac{1}{2}\|y_\perp\|^2\Bigl(1 - \frac{\lambda}{\|y_\parallel\|}\Bigr) \ge \frac{1}{4}\mathrm{dist}(y, H_1)^2.$$
On the event $E_1 := \{S = \{1\},\, |\xi_1| \le 1/4,\, \xi_2 \in [-2t - 2\sigma,\, -2t - \sigma]\}$: we have $\|y_\parallel\| \ge \frac{3}{4} - \frac{1}{4} \ge \frac{1}{2} \ge 2\lambda$ and $\mathrm{dist}(y, H_1) = \frac{-\xi_2 - t(1+\xi_1)}{\sqrt{1+t^2}} \ge \frac{9}{10}(\sigma + \frac{3}{4}t) \ge \frac{9}{10}\sigma$. Using $\Pr(|\xi_1| \le 1/4) \ge 1/2$ (since $\sigma \le 1/10$) and the Gaussian density on $[-2t-2\sigma, -2t-\sigma]$:
$$\Pr(E_1) \ge \frac{1}{2} \cdot \frac{1}{2} \cdot \frac{\sigma}{\sqrt{2\pi}\sigma}\exp\!\left(-\frac{(2t + 2\sigma)^2}{2\sigma^2}\right) \ge \frac{1}{12}\exp\!\left(-\frac{4 t^2}{\sigma^2} - 4\right).$$
Combined with $\ell_\lambda(y, \Psi) \ge g_\lambda(\|y\|)$ everywhere, this gives
$$F_\lambda^\sigma(\Psi) - \mathbb{E}[g_\lambda(\|Y\|)] \ge \frac{1}{4}\cdot\frac{81}{100}\sigma^2 \cdot \frac{e^{-4}}{12}\exp\!\left(-\frac{4 t^2}{\sigma^2}\right) \ge 3\cdot 10^{-4}\,\sigma^2 \exp\!\left(-\frac{4 t^2}{\sigma^2}\right). \tag{5.1}$$

*Widened comparator.* Write $L=\log(\sigma/\lambda)\ge40$ and $\beta=\min(1/2,4\sigma\sqrt L)$, and take columns $(\cos\beta,-\sin\beta)$ and $(-\sin\beta,\cos\beta)$ in a matrix $W$. Compute the signed code $z=W^{-1}Y$ and use $z_+$ as the feasible code. Conditional on either singleton, the two entries have standard deviation $\sigma/\cos(2\beta)$ and means $\cos\beta/\cos(2\beta)$ and $\sin\beta/\cos(2\beta)$ in some order. Their means sum to $1/(\cos\beta-\sin\beta)\le 1+4\beta$: the reciprocal is convex on $[0,1/2]$ and its right endpoint is less than $3$ by $\cos(1/2)\ge7/8$, $\sin(1/2)\le1/2$. Thus $\mathbb E\|z_+\|_1\le 1+4\beta+4\sigma$, since $\cos(2\beta)\ge1/2$.

For standard normal $Z$ and $b\ge0$, $\mathbb E[(Z-b)_+^2]\le e^{-b^2/2}/2$ by translating the density on the positive half-line. Consequently $\mathbb E\|Y-Wz_+\|^2/2\le \mathbb E\|z_-\|^2\le4\sigma^2 e^{-\sin^2\beta/(2\sigma^2)}$, using $\|W\|_{\rm op}^2\le2$. Also $\mathbb E g_\lambda(\|Y\|)\ge\lambda-\lambda^2/2$ by conditional Jensen and $g_\lambda(r)\ge\lambda r-\lambda^2/2$. Since $\sin\beta\ge0.9\beta$, the comparator's excess over the radial value, divided by $\sigma^2$, is at most
$$ (16\sqrt L+5)e^{-L}+4\exp[-\min(0.1/\sigma^2,6L)]. \tag{5.2}$$
If $\varepsilon<\min(1/200,\sigma^2 L/64)$ then $D=4t^2/\sigma^2\le\min(0.05/\sigma^2,L/6)$. Multiplying (5.2) by $e^D$ gives at most $(16\sqrt L+5)e^{-5L/6}+4e^{-20}<3\cdot10^{-4}$, since $L\ge40$ and $1/\sigma^2\ge400$. This contradicts optimality by (5.1). $\square$

### Theorem 5.2 (Replacing a feature by a pair direction)

For a pair $i,j$ let $c=\cos(\theta_{ij}/2)>0$, $w=(v_i+v_j)/(2c)$, and $D$ be $\Phi$ with $v_j$ replaced by $w$. Suppose $d=\max(c,\mu/c)+\sqrt{2\varepsilon}<1$. On $S=\{i,j\}$ put $R=\|Y_0\|$, $d_Y=\min(1,d+\|Y_0/R-w\|)$. Let $P$ denote this support's probability. Use the following sufficient test:
$$P\,\mathbb E\big[g_{\lambda/d_Y}(R)-\ell_\lambda(Y_0,D)\mid S=\{i,j\}\big] >
\mathbb E\big[(\ell_\lambda(Y_0,D)-g_\lambda(\|Y_0\|))\mathbf1_{S\ne\{i,j\}}\big]+n\sigma^2/2. \tag{5.3}$$
Then every optimum fails $\varepsilon$-recovery. Indeed, every recovering column has inner product at most $d$ with $w$, by the triangle inequality and the true Gram entries. Thus the pair contribution is bounded below by the first radial cost in (5.3) by Lemma 2.1, and every other contribution by its radial cost. Lemma 2.2 proves the strict comparison to $D$. This charges the full off-pair cost, including misalignment effects. For unit coefficients and supports restricted to singletons other than $j$ and the pair, the right hand side vanishes at zero noise and the test holds for $P>0$ and $0<\lambda<2cd$.

### Theorem 5.3 (Equal summaries with different recovery and merge decisions)

Here are three constructions. In all of them $\nu=\delta_1$, $\sigma=0$, $k=2$, $0<\lambda\le1/2$.

**Both decisions, fixed signed Gram.** In two orthogonal planes choose unit pairs $(v_1,v_2)$ and $(v_3,v_4)$ with inner products $9/10$ within each pair. Put mass $1/4$ on each of $\{1\},\{3\}$ and on each of two pairs: either $\{1,2\},\{3,4\}$ (law A), or $\{1,4\},\{3,2\}$ (law B). All listed scalar summaries agree: the two anchors have marginals $1/2$ and conditional solo probabilities $1/2$, the other two have marginals $1/4$ and solo probabilities zero, and $r=1$. Each law has exactly four high-amplitude rays, so Proposition 2.3 forces precisely the two anchors and the two unit bisectors, all live.

At $\varepsilon=1/20$, $\delta=1/10$, A recovers because $\sqrt{19/20}>19/20$. A has no merge: within either plane each available atom there has inner product greater than $9/10$ with at least one of that pair, and the other plane is at distance at least one. A putative cross-plane merge has an orthogonal component of norm at least $\delta>\varepsilon$. In B the two bisectors are exact merges, with coefficients and own-feature inner products $1/\sqrt2$. Neither can match a true direction, since all their inner products are at most $1/\sqrt2$. This proves the summary obstruction for both questions. One can take $\varepsilon=\lambda$ for any sufficiently small $\lambda$ by replacing $9/10$ with $1-\lambda$ in both planes; the same proof works for $0<\lambda<1/10$.

**Recovery, fixed absolute Gram and full support law.** Take $v_1=(3/5,4/5),v_2=(3/5,-4/5),v_3=(1,0)$, singleton masses $a=10^{-3}$ each, and mass $1-3a$ on $\{1,2\}$. These three true rays give exact recovery. Flip the sign of $v_2$. The pair now gives $(0,8/5)$. Every optimum has an atom of dot product $>199/200$ with $(0,1)$: otherwise Lemma 2.1(3) gives pair excess over the radial value, divided by $\lambda$, at least $(1/d-1)(8/5-(1+1/d)/4)$ for $d=199/200$. The comparator $(e_2,e_1,-e_1)$ pays the radial pair cost and has total singleton excess divided by $\lambda$ at most $2(7/5)+1-3(3/4)<17/5$, by exact coding and $g_\lambda(1)/\lambda\ge3/4$. The strict weighted difference is at least $1667013/792020000$ (`same_summary_separation_margins`). The forced atom lies within $1/10$ of $e_2$ and has inner product $<9/10$ with every true feature. Thus $0.1$-recovery fails; this atom is live by Proposition 2.3 and is a $(0.1,0.1)$-merge.

**Recovery, positive singleton masses and fixed signed Gram.** In two orthogonal planes take copies of the unflipped triple, numbered $(1,2,5)$ and $(3,4,6)$. Assign mass $a=10^{-4}$ per singleton and $b=(1-6a)/2$ to each of two pairs. The pairs $\{1,2\},\{3,4\}$ give exact recovery. Change to $\{1,3\},\{2,4\}$, preserving the scalar summaries. A comparator has, for each cross pair $(i,j)$, the three columns $(v_i+v_j)/\sqrt2,\ \pm(v_i-v_j)/\sqrt2$. Each joint datum attains its radial cost. The first four singletons have exact codes of mass $\sqrt2$ each, and $v_5,v_6$ of mass at most $5\sqrt2/3$ each by addition. Their total excess divided by $\lambda$ is at most $(4+10/3)\sqrt2-6(3/4)<22/3$. If a joint ray has all dot products $\le99/100$, use Lemma 2.1(3) with $\sqrt2\ge7/5$. The weighted difference divided by $\lambda$ is at least $7442189/1960200000>0$ (`same_summary_separation_margins`). So there is an atom within $\sqrt{0.02}$ of that ray, with dot products $\le1/\sqrt2+\sqrt{0.02}<0.9$ against the true features. This precludes $0.1$-recovery. $\square$

---

## 6. Part 2: General Coefficient-Law Merging Boundary, Overcomplete Pair-Specific Merging, and Full-Law Criteria

### Theorem 6.1 (Coefficient-Law Aspect-Ratio Dichotomy for Nested Pairs — Lean: `extreme_ray_merge_properties`)
Let $n \ge 2$, $m = 2$, $\Phi = (v_1, v_2)$ with $\langle v_1, v_2 \rangle = \cos\theta$, $\theta \in (0, \pi)$, nested support law $\pi(\{1\}) = 1 - \rho$, $\pi(\{1, 2\}) = \rho$ ($\rho \in (0, 1)$), $\sigma \ge 0$, and coefficient law $\nu$ on $(0, \infty)$ with finite second moment. Let $a := \operatorname{ess\,inf}(\nu) \in [0, \infty)$, $b := \operatorname{ess\,sup}(\nu) \in (0, \infty]$, and define the **support aspect ratio** $\kappa(\nu) := a/b \in [0, 1]$ (with $\kappa(\nu) = 0$ if $a = 0$ or $b = \infty$).

1. *(Compactly supported away from zero: $\kappa(\nu) > 0$ forces an extreme-ray merge.)*
   Define the unit extreme ray
   $$w_{a,b} := \frac{a v_1 + b v_2}{\|a v_1 + b v_2\|}.$$
   - The **unique** global minimizer of $F_0$ over $U_{n,2}$ (up to permutation) is $\{v_1, w_{a,b}\}$. Note $w_{a,b}$ coincides with the bisector $(v_1+v_2)/\|v_1+v_2\|$ if and only if $\kappa(\nu) = 1$ ($\nu = \delta_a$).
   - $w_{a,b}$ is a $(0, \delta)$-merge of $(v_1, v_2)$ with explicit merge margin
     $$\delta(\kappa, \theta) := \frac{\kappa^2 \sin^2\theta}{2(1 + \kappa)^2} > 0.$$
   - Along every sequence $(\lambda_t, \sigma_t) \to (0, 0)$ with $\sigma_t^2/\lambda_t \to 0$, every global minimizer of $F_{\lambda_t}^{\sigma_t}$ over $U_{n,2}$ converges (up to permutation) to $\{v_1, w_{a,b}\}$, and therefore contains a live $(\varepsilon_t, \delta(\kappa,\theta)/2)$-merge of $(v_1, v_2)$ with $\varepsilon_t \to 0$.

2. *(Unbounded support ratio: $\kappa(\nu) = 0$ restores global recovery despite 100% nesting.)*
   If $a = 0$ or $b = \infty$ (e.g., $\nu = \mathrm{Unif}(0, 1]$ or $\nu = \mathrm{Exp}(1)$), then:
   - The **unique** global minimizer of $F_0$ over $U_{n,2}$ (up to permutation) is the **true dictionary $\Phi = \{v_1, v_2\}$**.
   - Along every sequence $(\lambda_t, \sigma_t) \to (0, 0)$ with $\sigma_t^2/\lambda_t \to 0$, every global minimizer of $F_{\lambda_t}^{\sigma_t}$ over $U_{n,2}$ $\varepsilon_t$-recovers $\Phi$ with $\varepsilon_t \to 0$.

*Proof.*
Work in the plane $V = \mathrm{span}(v_1, v_2)$ with angular coordinate $\varphi \in [0, \theta]$ ($v_1$ at $0$, $v_2$ at $\theta$).
(1) When $0 < a \le b < \infty$, the essential angular support is contained in $\{0\} \cup [\varphi_{b,a}, \varphi_{a,b}]$ and contains all three endpoints, where $\varphi_{a,b} = \angle(v_1, a v_1 + b v_2) \in (0, \theta)$ because $X_2/X_1 \in [a/b, b/a]$ almost surely and takes values arbitrarily close to $b/a$. Hence any $\Psi = (u_1, u_2)$ with $F_0(\Psi) < \infty$ must contain $0$ and $\varphi_{a,b}$ in $\mathrm{cone}(u_1, u_2)$, placing its atoms at angles $-s \le 0$ and $\varphi_{a,b} + t$ ($t \ge 0$, $s + \varphi_{a,b} + t < \pi$). By the exact derivative computation of MAIS-A3 Proposition 3.2,
$$\frac{\partial K(\varphi; s, t)}{\partial s} = \frac{\sin(\varphi_{a,b} + t - \varphi)(1 - \cos(s + \varphi_{a,b} + t))}{\sin^2(s + \varphi_{a,b} + t)} \ge 0,$$
strictly positive for $\varphi < \varphi_{a,b} + t$ (which includes $\varphi = 0$ of mass $1-\rho > 0$), and similarly $\partial K/\partial t > 0$ for $\varphi > -s$ (which includes all $\varphi \in [\varphi_{b,a}, \varphi_{a,b}]$ of mass $\rho > 0$). Thus the unique global minimizer of $F_0$ is $s = t = 0$, i.e., $\{v_1, w_{a,b}\}$. By `extreme_ray_merge_properties`, $w_{a,b}$ has coefficients $\ge \delta(\kappa, \theta)$ on $v_1, v_2$ and inner products $\le 1 - \delta(\kappa, \theta)$ with both, while every $x_1 v_1 + x_2 v_2$ ($x_1, x_2 \in [a, b]$) lies in $\mathrm{cone}(v_1, w_{a,b})$ with strictly smaller $\ell^1$ mass than $x_1 + x_2$.

For convergence of $F_{\lambda_t}^{\sigma_t}$-minimizers $\Psi_t$ as $\lambda_t \to 0$ and $\sigma_t^2/\lambda_t \to 0$: pass to any convergent subsequence $\Psi_t \to \Psi^* \in U_{n,2}$. By Lemma 2.2,
$$\frac{1}{\lambda_t}F_{\lambda_t}^0(\Psi_t) \le \frac{1}{\lambda_t}F_{\lambda_t}^{\sigma_t}(\Psi_t) \le \frac{1}{\lambda_t}F_{\lambda_t}^{\sigma_t}(v_1, w_{a,b}) \le F_0(v_1, w_{a,b}) + \frac{n\sigma_t^2}{2\lambda_t} \longrightarrow F_0(v_1, w_{a,b}).$$
For every fixed $y \in \mathbb{R}^n$, $\liminf_{t \to \infty} \frac{1}{\lambda_t}\ell_{\lambda_t}(y, \Psi_t) \ge \ell_0(y, \Psi^*)$ (if a sequence of codes $z_t \ge 0$ had bounded $\frac{1}{\lambda_t}\ell_{\lambda_t}(y, \Psi_t) \le C$, then $\|z_t\|_1 \le C$ and $\|y - \Psi_t z_t\| \le \sqrt{2 C \lambda_t} \to 0$, so any cluster point $z^*$ satisfies $\Psi^* z^* = y$ and $\|z^*\|_1 \le C$). By Fatou's lemma, $F_0(\Psi^*) \le \liminf_{t\to\infty}\frac{1}{\lambda_t}F_{\lambda_t}^0(\Psi_t) \le F_0(v_1, w_{a,b})$. Uniqueness of $\{v_1, w_{a,b}\}$ forces $\Psi^* = \{v_1, w_{a,b}\}$. By Proposition 2.3, liveness of the merged atom holds for all small $\lambda_t$ (both for $\sigma_t > 0$ and for $\sigma_t = 0$ since $a v_1 + b v_2$ lies strictly outside $\mathbb{R}_{\ge 0} v_1$).

(2) When $\kappa(\nu) = 0$, the ratio $X_1 / X_2$ takes arbitrarily small positive values with positive probability (since $X_1, X_2$ are i.i.d. draws from $\nu$: if $a = 0$, fix $c > 0$ with $\nu([c,\infty)) > 0$, then $\Pr(X_1 \le tc, X_2 \ge c) > 0$; if $b = \infty$, fix $c > 0$ with $\nu((0, c]) > 0$, then $\Pr(X_1 \le c, X_2 \ge c/t) > 0$). Thus the closure of the essential ray support of $Y_0$ contains both $v_1$ and $v_2$, so any finite-$F_0$ cone must satisfy $s \ge 0$ and $t \ge 0$ around $[0, \theta]$. The exact same derivative $\partial F_0/\partial s > 0$, $\partial F_0/\partial t > 0$ proves $\Phi = \{v_1, v_2\}$ is the unique global minimizer of $F_0$, and the identical Fatou compactness argument proves every global minimizer of $F_{\lambda_t}^{\sigma_t}$ converges to $\Phi$ as $\lambda_t \to 0$, $\sigma_t^2/\lambda_t \to 0$. $\square$

### Theorem 6.2 (Overcomplete Multi-Feature Pair-Specific Live Merging)
Fix $n \ge 2$, $m \ge 3$, $k \ge 2$, and $\Phi \in U_{n,m}$ with coherence $\mu(\Phi) \le \frac{1}{800 k^2}$. Fix a designated pair $(i_0, j_0)$ with angle $\theta_0 = \arccos(\langle v_{i_0}, v_{j_0} \rangle)$ ($c_0 = \cos(\theta_0/2)$) and bisector $w_0 = \frac{v_{i_0} + v_{j_0}}{2 c_0}$. Let $I' = [m] \setminus \{j_0\}$ be the remaining $m - 1$ anchor features, and let $s'_{\min} := \min_{\ell \in I'} \pi(\{\ell\}) > 0$, $p'_{\max} := \max_{\ell \in I'} \Pr(\ell \in S,\, j_0 \notin S)$, $r'(\pi) := \max_{a \ne b \in I'} \Pr(b \in S \mid a \in S,\, j_0 \notin S)$, and
$$Q' := \min\!\left((k-1)\max_{\ell \in I'} \Pr(\ell \in S,\, |S|\ge 2,\, j_0 \notin S),\ 800 k^2 p'_{\max} r'(\pi)\right).$$
Choose $a, a_0 > 0$ with $q_a>0$, $h > 0$, and $\varepsilon \in (0, 1/20]$ with $h \le \frac{c_0 \varepsilon}{4}$, $r_0 = 2 a_0 c_0$, $\lambda \le \min(\frac{2}{5}a, \frac{r_0}{4})$, and $p_{E_0} := \pi(\{i_0, j_0\})\nu([a_0, a_0(1+h)])^2 > 0$. Assume:
1. *(Anchor localization on $I'$.)* Write $\Gamma'_{\mathrm{mac}}$ for the quantity in Theorem 4.1 on the anchor sublaw (unconditional weights and conditional ratios within that sublaw). The sub-model restricted to supports $S \subseteq I'$ satisfies (4.1) with $s'_{\min}$ and $Q'$ in place of $s_{\min}$ and $Q$.
2. *(Pair dominance over one free atom, leakage, and noise.)* Let $\delta_{\mathrm{leak}} := \Pr(j_0 \in S,\, S \ne \{i_0, j_0\})$ and $\Delta_{\mathrm{conc}} := \mathbb{E}[\ell_\lambda(Y_0, \{v_{i_0}, w_0\}) - g_\lambda(\|Y_0\|) \mid S = \{i_0, j_0\}]$. Suppose
   $$p_{E_0}\frac{\lambda r_0 \varepsilon^2}{16} > \pi(\{i_0, j_0\})\Delta_{\mathrm{conc}} + \lambda M_1 \Gamma'_{\mathrm{mac}} + \frac{1}{2}k^2 M_2 \delta_{\mathrm{leak}} + E_{\mathrm{tot}}(\lambda, \sigma). \tag{6.1}$$

Then **every global minimizer $\Psi^*$ of $F_\lambda^\sigma$ over $U_{n,m}$ contains a live $(\varepsilon, \delta)$-merge of the specific pair $(i_0, j_0)$** with $\delta = \frac{1 - c_0}{2} > 0$.

The test includes the cost of allocating one additional atom to the anchor sublaw, even if it duplicates an anchor cap. It is nonvacuous: for unit coefficients, positive mass on the designated pair, and otherwise positive anchor solos, $\Delta_{\mathrm{conc}}=\Gamma'_{\mathrm{mac}}=\delta_{\mathrm{leak}}=0$ and the right side of (6.1) is $O(\lambda^2+n\sigma^2)$. This allows $\varepsilon\downarrow0$ when $\lambda+n\sigma^2/\lambda\to0$, for example $\varepsilon=(\lambda+n\sigma^2/\lambda)^{1/4}$ with sufficiently small parameters. Strict inequalities persist under sufficiently small perturbations of the support weights at fixed parameters.

*Proof.*
Let $\Phi^{\mathrm{merge}}$ be obtained from $\Phi$ by replacing $v_{j_0}$ with $w_0$. Let $\Psi \in U_{n,m}$ be any dictionary with $F_\lambda^\sigma(\Psi) \le F_\lambda^\sigma(\Phi^{\mathrm{merge}})$. Form the pairwise disjoint $1/5$-cap sets $C_\ell$ ($\ell \in I'$) around the $m - 1$ anchor features, with $R'_1$, $R'_{\ge 2}$, $B'$ ($b' = |B'|$), and $U'_{\mathrm{free}} = [m] \setminus \bigcup_{\ell \in I'} C_\ell$. Counting the $m$ atoms of $\Psi$ gives
$$|U'_{\mathrm{free}}| + \sum_{\ell \in R'_{\ge 2}}(|C_\ell| - 1) = b' + 1.$$
Suppose for contradiction that **no** atom of $\Psi$ lies within Euclidean distance $\varepsilon$ of $w_0$.
- On $E_0$: $\|Y_0/\|Y_0\| - w_0\| \le 2h/c_0 \le \varepsilon/2$, so every atom of $\Psi$ has distance $\ge \varepsilon/2$ from $Y_0/\|Y_0\|$, hence inner product $\le d := 1 - \varepsilon^2/8$. By Lemma 2.1(3) (with $d \ge 1/2$ and $\lambda \le r_0/4$), $\ell_\lambda(Y_0, \Psi) - g_\lambda(\|Y_0\|) \ge \frac{\lambda r_0 \varepsilon^2}{16}$, whereas $\Phi^{\mathrm{merge}}$ pays $g_\lambda(\|Y_0\|) + \Delta_{\mathrm{conc}}$ on $S = \{i_0, j_0\}$ in expectation.
- On all supports $S \subseteq I'$: $\Phi^{\mathrm{merge}}$ contains every $v_\ell$ ($\ell \in I'$), so the exact calculation of Theorem 4.1 applies to $I'$ with one extra free atom ($b' + 1$ instead of $b'$): indeed at most $b'+1$ atoms are outside all anchor caps and at most $2(b'+1)$ are in multiply occupied caps. Step 2 of Theorem 4.1 thus charges $(b'+1)\lambda M_1\Gamma'_{\mathrm{mac}}$ for these atoms. The missed-anchor charge absorbs the $b'$ part by (4.1); the unique-cap and small-coefficient errors are bounded by the corresponding terms of $E_{\mathrm{tot}}$ calculated using the full support law.
- On $\{j_0 \in S,\, S \ne \{i_0, j_0\}\}$: $\ell_\lambda(Y_0, \Phi^{\mathrm{merge}}) \le \frac{1}{2}\|Y_0\|^2$, contributing at most $\frac{1}{2}k^2 M_2 \delta_{\mathrm{leak}}$.

Summing over all events and applying Lemma 2.2 yields
$$F_\lambda^\sigma(\Psi) - F_\lambda^\sigma(\Phi^{\mathrm{merge}}) \ge p_{E_0}\frac{\lambda r_0 \varepsilon^2}{16} - \pi(\{i_0, j_0\})\Delta_{\mathrm{conc}} - \lambda M_1 \Gamma'_{\mathrm{mac}} - \frac{1}{2}k^2 M_2 \delta_{\mathrm{leak}} - E_{\mathrm{tot}}(\lambda, \sigma) > 0,$$
contradicting $F_\lambda^\sigma(\Psi) \le F_\lambda^\sigma(\Phi^{\mathrm{merge}})$. Thus every global minimizer $\Psi^*$ has an atom $u_*$ with $\|u_* - w_0\| < \varepsilon$. Since $w_0 = \frac{1}{2c_0}(v_{i_0} + v_{j_0})$ has both coefficients $\frac{1}{2c_0} \ge \frac{1}{2} \ge \delta = \frac{1-c_0}{2}$ and $\langle u_*, v_{i_0} \rangle, \langle u_*, v_{j_0} \rangle \le c_0 + \varepsilon \le 1 - \delta$ (for $\varepsilon \le \frac{1-c_0}{2}$, automatic since $c_0 \le \sqrt{(1+1/800)/2} < 0.71$ and $\varepsilon \le 1/20$), $u_*$ satisfies the geometric $(\varepsilon, \delta)$-merge predicate. Finally, liveness of $u_*$ follows immediately: in the nonradial regime every atom of $\Psi^*$ is live by Proposition 2.3(2); in the radial regime, choose the close atom directly from $A$: $E_0$ has positive mass at norm $>\lambda$ and within $\varepsilon/2$ of the bisector in direction. Every optimum contains such a live ray by Proposition 2.3(1). $\square$

### Proposition 6.3 (Full-law criteria, including equality)

Use the maximum column distance on $U_{n,m}$. Define
$$e(\Psi)=\min_{\tau\in\mathfrak S_m}\max_i(1-\langle v_i,u_{\tau(i)}\rangle),\qquad s_{\rm rec}=e-\varepsilon.$$
For each pair put $C_{ii'}=\delta(v_i+v_{i'})+\operatorname{cone}(v_i,v_{i'})$ (a closed polyhedron) and
$$q_{ii'}(u)=\max\{\operatorname{dist}(u,C_{ii'})-\varepsilon,\langle u,v_i\rangle-1+\delta,\langle u,v_{i'}\rangle-1+\delta\}.$$
Set $s_{\rm merge}=\min_{j,i<i'}q_{ii'}(u_j)$, restricting the minimum to the specified pair when desired. Pair-dependent margins can be inserted directly. These scores are 1-Lipschitz since distance and unit linear forms are, and finite minima and maxima preserve that bound. Use the recovery score for all dictionaries. Use the merge score as written on nonradial optima, whose atoms are all live by Proposition 2.3. For the radial case substitute $\min_{u\in A,i<i'}q_{ii'}(u)$ (empty minimum $+\infty$), because exactly the rays in $A$ are live. In that case recovery also has a direct test: for each feature subset $I$, let $C_I$ be the union of its closed matching caps and $a_I=|A\cap C_I|$. Require
$$ a_I+(m-|A|)\mathbf1_{C_I=\mathbb S^{n-1}}\ge |I|.$$
Indeed the left side is the smallest possible number of columns in $C_I$ across completions: put every free column outside the union when possible. Hall's theorem proves both directions.

For either continuous score $s$, write $F=F_\lambda^\sigma$. For each $l\ge1$ choose a finite $1/l$-net $D_l$ of the dictionary space, and compute
$$m_l=\min_{D_l}F,\qquad b_{j,l}=\max\{s(V): V\in D_l,\ F(V)\le m_l+1/j\}.$$
Then
$$\max_{\operatorname{argmin}F}s=\lim_{j\to\infty}\limsup_{l\to\infty}b_{j,l}.$$
For fixed $j$, approximate a score-maximizing optimum by net points; continuity makes them eligible eventually. Conversely for increasing $j$ choose $l_j\ge j$ approximating the inner limsup to $1/j$ and take a convergent subsequence of maximizing net points. Since $m_l\to\min F$ the limit is optimal, proving the reverse bound. The test is that the displayed limit be **nonpositive**. This is a countable criterion, without a finite stopping rule for arbitrary laws. It uses the signed Gram matrix, which determines the features up to orthogonal coordinates, and the full support and coefficient laws. With finite algebraic data and zero noise, express each sample cost by existence of a nonnegative code and comparison with every nonnegative code (attainment by coercivity). Comparing weighted sums across all dictionaries and quantifying the cap or merge conditions then gives a finite real-closed-field decision by quantifier elimination. In this finite case liveness is an existential test over positive-weight samples and minimizing codes.

---

## 7. Part 3: Sample bounds and their scope

### Theorem 7.1 (Positive-gap sample bound)

For any of the populations in Section 1, fix $\eta\in(0,1)$ and target $0\le\varepsilon<1$. Assume a number $g>0$ such that
$$ F(\Psi)\ge\min F+g\quad\text{whenever }e(\Psi)>\varepsilon. $$
This covers every population recovering at some $\varepsilon_0<\varepsilon$: take the minimum of $F-\min F$ over the compact set $\{e\ge\varepsilon\}$, disjoint from the minimizing set, or any $g>0$ for an empty set. At exact equality the gap must be checked, as Proposition 7.3 illustrates. In the quantitative region of Theorem 4.1 with $4\bar s^2<\varepsilon<1/5$, one may take $g=s_{\min}\lambda m_a\sqrt{\varepsilon}/120$ by comparison to $\Phi$.

Choose a truncation radius $B_0 \ge 1$ such that
$$\mathbb{E}\Bigl[\frac{\|Y\|^2}{2}\mathbf{1}_{\|Y\| > B_0}\Bigr] \le \frac{\eta g}{64}$$
which exists by the finite second moment. **Bounded signal and Gaussian noise.** If $\nu$ is bounded above by $M_\nu$, put $A=k M_\nu$. At $\sigma=0$ take $B_0=\max(1,A)$. Otherwise take
$$C=2^{n/2}(A^2+2n\sigma^2),\qquad u=4\log\!\left(1+\frac{64 C}{\eta g}\right),\qquad B_0=\max(1,A+\sigma\sqrt u).$$
In fact let $T=\|G\|^2$ for a standard $n$-dimensional normal. The tail event implies $T>u$, and $\|Y\|^2/2\le A^2+\sigma^2T$. The Gaussian integral gives $\mathbb E e^{tT}=(1-2t)^{-n/2}$ for $t<1/2$; its derivative at $1/4$ gives $\mathbb E T e^{T/4}=2n\,2^{n/2}$. Thus the omitted second moment divided by two is at most
$$e^{-u/4}\mathbb E[(A^2+\sigma^2 T)e^{T/4}]=C/(1+64C/(\eta g))\le\eta g/64.$$
This includes the signal contribution and has a nonnegative radicand even for arbitrarily small positive noise.

Set $\rho=\min(1,2\lambda/B_0,g\lambda/(12B_0^3))$. For every
$$N\ge \frac{8B_0^4}{g^2}\left[nm\log(1+2/\rho)+\log(8/\eta)\right], \tag{7.1}$$
with probability at least $1-\eta$ every minimizer of $\widehat F_\lambda^N$ recovers at the target tolerance. The prefactor in Theorem 4.1's quantitative regime becomes $115200B_0^4/(s_{\min}^2\lambda^2 m_a^2\varepsilon)$. Thus (7.1) is polynomial in $m$ when $n,B_0,1/g,1/\lambda,\log(1/\eta)$ are polynomially bounded. For a bounded signal the displayed cutoff adds at most polynomial dependence on $\log(1/\eta)$; for a general $(2+\delta)$-moment, $B_0=\max\{1,(32\mathbb E\|Y\|^{2+\delta}/(\eta g))^{1/\delta}\}$ works and has power dependence on $1/\eta$.

*Proof.*
For any $\Psi, \Psi' \in U_{n,m}$ with $\max_j \|u_j - u'_j\| \le \rho$ and any $y$ with $\|y\| \le B_0$, an optimal code $\hat{z}$ for $(y, \Psi)$ satisfies $\|\hat{z}\|_1 \le B_0^2/(2\lambda)$ and $\|y - \Psi\hat{z}\| \le B_0$. Evaluating $\hat{z}$ at $\Psi'$ gives
$$\ell_\lambda(y, \Psi') - \ell_\lambda(y, \Psi) \le B_0 \cdot \rho\|\hat{z}\|_1 + \frac{1}{2}(\rho\|\hat{z}\|_1)^2 \le \frac{B_0^3 \rho}{2\lambda} + \frac{B_0^4 \rho^2}{8\lambda^2} \le \frac{3 B_0^3 \rho}{4\lambda} \le \frac{g}{16},$$
and identically with $\Psi, \Psi'$ swapped. Let $\mathcal{N}_\rho \subset U_{n,m}$ be a product $\rho$-net of $(\mathbb{S}^{n-1})^m$; standard volume packing gives $|\mathcal{N}_\rho| \le (1 + 2/\rho)^{nm}$. On the truncated variable $L_\Psi(Y) := \ell_\lambda(Y, \Psi)\mathbf{1}_{\|Y\| \le B_0} \in [0, B_0^2/2]$, Hoeffding's inequality and a union bound over $\mathcal{N}_\rho$ yield
$$\Pr\!\left(\max_{V \in \mathcal{N}_\rho} \Bigl|\frac{1}{N}\sum_{t=1}^N L_V(Y^{(t)}) - \mathbb{E}[L_V(Y)]\Bigr| > \frac{g}{8}\right) \le 2|\mathcal{N}_\rho|\exp\!\left(-\frac{N g^2}{8 B_0^4}\right) \le \frac{\eta}{4}$$
under (7.1). Net interpolation adds at most $2 \cdot \frac{g}{16} = \frac{g}{8}$ uniformly over $U_{n,m}$. For the omitted tail, since $0 \le \ell_\lambda(Y, \Psi) \le \|Y\|^2/2$ uniformly in $\Psi$, Markov's inequality bounds the empirical tail $\frac{1}{N}\sum_{t=1}^N \frac{\|Y^{(t)}\|^2}{2}\mathbf{1}_{\|Y^{(t)}\| > B_0}$ by $\frac{g}{16}$ with probability at least $1 - \frac{\eta}{4}$, while the population tail is $\le \frac{\eta g}{64} \le \frac{g}{64}$. Combining all error terms, with probability at least $1 - \eta/2 > 1 - \eta$:
$$\sup_{\Psi \in U_{n,m}} \bigl|\widehat{F}_\lambda^N(\Psi) - F_\lambda^\sigma(\Psi)\bigr| \le \frac{g}{8} + \frac{g}{8} + \frac{g}{16} + \frac{g}{64} = \frac{21}{64}g < \frac{g}{2}.$$
Hence, for a sample minimizer $\widehat\Psi$ and a population minimizer $\Psi_*$,
$$F(\widehat\Psi)<\widehat F_\lambda^N(\widehat\Psi)+g/2\le\widehat F_\lambda^N(\Psi_*)+g/2<F(\Psi_*)+g,$$
so the positive-gap hypothesis implies $e(\widehat\Psi)\le\varepsilon$. $\square$

### Theorem 7.2 (Exponential Lower Bound Under Marginal-Only Bounds — Lean: `exp_sample_lower_bound`)
The answer to the literal marginal-only polynomiality question in MAIS-O3(3) is **negative**, even inside the exact population recovery region with arbitrarily small coherence and vanishing co-occurrence ratio:
For any integers $t, k \ge 2$, set $n = 1 + t(k-1)$, $m = 1 + tk$, and let $\Phi$ consist of an orthonormal basis $\{e_0\} \cup \{e_{g,j} : 1 \le g \le t, 1 \le j \le k-1\}$ together with $w_g = (e_0 + \sum_{j=1}^{k-1} e_{g,j})/\sqrt{k}$ ($1 \le g \le t$). Then $\mu(\Phi) = 1/\sqrt{k}$. With $\nu = \delta_1$, $\sigma = 0$, $\lambda = 1/2$, and support probabilities $a = 2^{-m-3}$ on $\{e_0\}$, $b = [4 t^2(k-1)]^{-1}$ on each joint support $\{e_0, e_{g,1}, \dots, e_{g,k-1}\}$, $s = (t-1)b$ on each $\{e_{g,j}\}$, and $c = (1 - a - tb - t(k-1)s)/t > 0$ on each $\{w_g\}$:
1. Every marginal rate satisfies $\Pr(i \in S) \ge \frac{1}{4m}$ (inverse linear in $m$), the co-occurrence ratio is $r(\pi) = 1/t$, and every solo probability is strictly positive.
2. Every population datum has norm $> \lambda$ and lies on one of the $m$ true rays (since each joint support evaluates to $\sqrt{k}\,w_g$), so every population global minimizer **exactly recovers** $\Phi$ by Proposition 2.3(1).
3. If no solo $\{e_0\}$ sample occurs among $N$ draws (probability $(1 - a)^N$), padding the observed rays with $w_1$ yields an empirical global minimizer whose best alignment with $e_0$ is $1/\sqrt{k}$. Hence requiring every empirical global minimizer to $\varepsilon$-recover $\Phi$ ($\varepsilon < 1 - 1/\sqrt{k}$) with probability $\ge 1 - \eta$ forces $(1 - a)^N \le \eta$, and by `exp_sample_lower_bound`:
   $$N \ge \frac{1 - a}{a}\log\!\left(\frac{1}{\eta}\right) = (2^{m+3} - 1)\log\!\left(\frac{1}{\eta}\right).$$

### Proposition 7.3 (A population exactly on the boundary)

An exact-tolerance guarantee in clause (3) need not exist even for two orthogonal features, bounded amplitudes and positive solo probabilities. Take $\Phi=(e_1,e_2)$ in the plane, $k=2$, $\sigma=0$, $\nu=\delta_1$, $\lambda=1/2$. Put masses $p,q,t$ on $\{1\},\{2\},\{1,2\}$, with $p=q=(1-t)/2$ and fixed sufficiently small $t>0$. We exhibit a positive tolerance $\varepsilon$ and confidence parameter $\eta$ for which the population satisfies recovery yet no sample size gives the requested guarantee.

At $t=0$ the unique optimal directions up to order are the axes by Proposition 2.3. Parametrize nearby columns by $(\cos a,\sin a)$ and $(\sin b,\cos b)$. For each solo datum the matching code is strictly positive and the other dual constraint is strict at $a=b=0$, so the solo losses locally are
$$ f(a)=\tfrac12-\tfrac12(\cos a-\lambda)^2,\qquad f(b)=\tfrac12-\tfrac12(\cos b-\lambda)^2.$$
For the joint datum both codes are strictly positive at zero. In a fixed neighborhood the matrix $U$ of these two columns is invertible and its minimizing code $(U^\top U)^{-1}(U^\top(1,1)^\top-\lambda\mathbf1)$ stays positive. Its optimized loss $h(a,b)$ is analytic there. Differentiating at zero gives $h_a=h_b=-\lambda(1-\lambda)$, by the residual $\lambda(1,1)$ and both code entries $1-\lambda$.

The loss $p f(a)+q f(b)+t h(a,b)$ has Hessian $(1-\lambda)I/2$ at $a=b=t=0$, $p=q=1/2$. By the implicit function theorem its critical point near zero is unique and analytic in the two independent probabilities. Compactness puts every global minimum in this neighborhood up to ordering for all probabilities close enough to $(1/2,1/2,0)$: otherwise a subsequence would limit to another minimum at $t=0$. On the equal-solo line the solution has $a=b=\theta(t)$ by exchanging coordinates, and implicit differentiation gives $\theta(0)=0$, $\theta'(0)=2\lambda>0$. Choose $t>0$ so small that $0<\theta(t)<\pi/8$ and $\theta'(t)>0$. Take $\varepsilon=1-\cos\theta(t)$; equivalently $\theta(t)$ is the small root of $\tfrac{1-t}{2} f'(\theta)+t h_a(\theta,\theta)=0$. This gives equality in recovery at all population optima. The tolerance can be arbitrarily small, and the risk gap is zero by increasing $a$ slightly.

Write $a(p,q,t)$ for the smooth first angle above. Its differential on the probability simplex is nonzero because of $\theta'(t)>0$. At these strictly positive probabilities the multinomial covariance is positive definite on the sum-zero plane. The sample proportions converge to $(p,q,t)$ and the multinomial central limit theorem and delta method give a centered normal limit of positive variance for $\sqrt N(a(\widehat p,\widehat q,\widehat t)-\theta(t))$, extending the angle arbitrarily outside the neighborhood. Thus with probability tending to $1/2$ the sample lies in this neighborhood and $a>\theta(t)$. Recovery then fails: the first column misses its required cap, and the second is near $e_2$. For each fixed finite $N$, failure also has probability at least $p^N>0$, since a sample entirely of $e_1$ admits a minimizing dictionary $(e_1,e_1)$. The failure probabilities therefore have strictly positive infimum (use $1/4$ for all sufficiently large $N$ and the minimum of finitely many positive values otherwise). Taking $\eta$ below it proves the assertion. $\square$

This distinguishes a closed population criterion from a uniform sample guarantee. With any strict increase of tolerance one can use Theorem 7.1. The failure here is different from the large but finite sample requirement of Theorem 7.2.

---

## 8. Formal Verification Ledger and Open Directions

### Lean 4.33.0 Machine-Checked Pillars (`SuperpositionIdentifiability.lean`)
All 19 listed theorems in `SuperpositionIdentifiability.lean` compile cleanly under Lean 4.33.0 (`lake env lean --trust=0`) with zero proof holes, zero warnings, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

- **Pillar 1 (Duality & Forcing):** `dual_lower_bound`, `radial_cost_lower_bound`, `directional_forcing_excess`, `directional_forcing_lower_bound`.
- **Pillar 2 (Overcomplete Solo-Tilt Engine):** `solo_missed_lower_bound`, `dual_solo_tilt_lower_bound`.
- **Pillar 3 (Overcomplete Localization & Bessel–Schur Bounds):** `cap_disjointness`, `atom_counting_identity`, `bessel_cardinality_bound`, `bessel_l2_bound`, `pairwise_product_lower_bound`, `schur_cooccurrence_bound`, `quadratic_slack_and_angle`.
- **Pillar 4 (Coefficient-Law Extreme-Ray Merge):** `extreme_ray_merge_properties`.
- **Pillar 5 (Noise Lower Bound, Sample Lower Bound, Witnesses):** `noise_halfspace_containment`, `widened_comparator_exact_l1`, `exp_sample_lower_bound`, `same_summary_separation_margins`.
- **Pillar 6 (Truncation):** `gaussian_cutoff` checks the sign of the radicand and the exponential bound after evaluation of the Gaussian moments.

### Numerical & Exact-Rational Verification (`verify_o3.py`)
`verify_o3.py` reports the following checks:

- **Cutoff.** The 135 numerical cases include zero noise and noise as small as $10^{-40}$.
- **Solo tilt.** For each of 360 cases with $n=6, m=15$, the script tests the dual vector from Theorem 3.1 against every atom, including an opposite tilt at $\langle u_j,v\rangle=4/5$. It checks the analytic excess bound against the dual excess and checks that the dual objective is at most the primal objective. Numerical coordinate descent supplies a feasible primal iterate, hence an upper bound on the minimum. The minimum dual excess divided by the bound was $4.1370$ to four decimals.
- **Bessel bounds.** The script computes coherence over all pairs in one seeded frame of 600 unit vectors in $\mathbb R^{400}$. At $\tau=\sqrt{2\mu}+0.01$ it tests Lemma 3.3 on 30 random directions, 30 columns and 30 normalized column sums. Of these 90 queries, 47 had nonempty $H_\tau$; the largest set had size 2 and the largest sum of squared correlations was $1.1376$ to four decimals.
- **Two-atom examples.** Floating-point active-set evaluations on finite angle and coefficient grids give angles $54.4^\circ,58.4^\circ,60.8^\circ$ for the discretization of $\mathrm{Unif}[1,2]$ and $71^\circ,80^\circ,85^\circ$ for that of $\mathrm{Unif}(0,1]$, at $\lambda=0.05,0.01,0.002$, respectively. The noise experiment compares four Monte Carlo grid minima with $\sigma\sqrt{2\log(\sigma/\lambda)}$ at $\sigma=0.05$.
- **Rational arithmetic.** The script checks two witness margins and the normalization, marginals and co-occurrence ratios of nine rare-ray examples.

### Quantitative questions
1. **Optimal coherence exponent in $k$:** Theorem 4.1 gives sufficient conditions for global recovery under (4.1). Whether global overcomplete recovery extends all the way to the compressed-sensing ERC threshold $\mu = \Theta(1/k)$ (and in particular full Conjecture 4.4 / MAIS-O36 at dense sparsity $pm \gg 1$ where solo probability $e^{-pm}$ becomes exponentially small) remains open.
2. **Intermediate noise–penalty gap:** Theorem 4.1 proves vanishing error when $\sigma^2/\lambda \to 0$, while Theorem 5.1 proves non-vanishing error unless $\sigma^2 \log(\sigma/\lambda) \to 0$. Closing the logarithmic-vs-linear gap in the intermediate regime $\exp(-c/\sigma^2) \ll \lambda \ll \sigma^2$ for general $m$-feature models remains open.
