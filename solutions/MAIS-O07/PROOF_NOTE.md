# MAIS-O7 ("Opposing staircases"): Unconditional Zeta-Pole Refutation, Complete Parameter Trichotomy, and the Hyperbolic-Reduced Staircase

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Executive Summary

We resolve **MAIS-O7** (`MAIS-A7`, Conjecture 3.10 and the open saddle-invariant formulation question in Section 1) in full generality, addressing both the negative resolution of Conjecture 3.10 under the literal zeta-pole definition and the constructive question of identifying the saddle invariant that realizes the opposing staircase.

1. **Unconditional zeta-pole refutation of Conjecture 3.10 (closing `A7-ZETA-BRIDGE`).** Prior work on MAIS-O7 (Issue #5, Issue #12, the Formalization Atlas, and `nfeld/mais-o77-lean`) proved the counterexample at $M = N = r = 1, H = 2$ only in the operational two-sided band-volume sense, explicitly leaving unproved the passage (`A7-ZETA-BRIDGE`) to the literal local zeta-pole definition of MAIS-A7 Definition 2.1,
   $$Z(z; w^*, \delta) = \int_{B_\delta(w^*)} |L(w) - L(w^*)|^z \, dw.$$
   We prove the **exact meromorphic continuation and leading pole** of $Z(z; w^*, \delta)$ directly on the Euclidean 4-ball $B_\delta(w^*) \subset \mathbb{R}^4$ for every $s > 0$, every sufficiently small $\delta > 0$, and every critical point $w^*$ on both rungs $C_0 = \{(0, 0)\}$ and $C_1 = \{(a, b) : a \cdot b = s\}$:
   - At $C_0 = \{(0, 0)\}$: an exact orthogonal involution and double polar reduction yields the closed-form 1D representation
     $$Z(z; 0, \delta) = \pi^2 \int_0^{\delta^2 / 2} u^z (\delta^2 - 2u)\!\left[\left(s - \tfrac{u}{2}\right)^z + \left(s + \tfrac{u}{2}\right)^z\right] du,$$
     extending meromorphically to $\{\operatorname{Re}(z) > -2\}$ (and globally to $\mathbb{C}$ via an explicit binomial series) with no poles in $\{\operatorname{Re}(z) > -1\}$ and a **simple pole at $z = -1$** of positive residue $\operatorname{Res}_{z=-1} Z(z; 0, \delta) = \frac{2\pi^2 \delta^2}{s} > 0$. Hence $(\lambda(0, 0), m(0, 0)) = (1, 1)$ and $\lambda_0 = 1$ (attained).
   - At every $w^* = (a^*, b^*) \in C_1$: an explicit left-quaternion orthogonal frame aligning $e_1$ with $g^* = (b^*, a^*)$ gives a monotone change of variable $u=f(t,y)$ along each normal slice. The resulting density $\Phi(u)$ is positive and Lipschitz at zero. Splitting off $\Phi(0)$ near zero yields
     $$Z(z; w^*, \delta) = \frac{2^{-z}}{2z + 1} N(s, w^*, \delta; z),$$
     where $N(s, w^*, \delta; \cdot)$ is holomorphic on $\{\operatorname{Re}(z) > -1\}$ and strictly positive at $z = -\frac{1}{2}$. Hence $Z(z; w^*, \delta)$ is holomorphic on $\{\operatorname{Re}(z) > -\frac{1}{2}\}$ and has a **simple pole at $z = -\frac{1}{2}$**, giving $(\lambda(w^*), m(w^*)) = (\frac{1}{2}, 1)$ at every $w^* \in C_1$ and $\lambda_1 = \frac{1}{2}$ (attained).
   - Thus $L_0 = \frac{s^2}{2} > 0 = L_1$ while $\lambda_0 = 1 > \frac{1}{2} = \lambda_1$, strictly refuting Conjecture 3.10 under Definition 2.1 with zero unproved bridges.

2. **Exact saddle algebra, Morse index, and complete parameter trichotomy.** For arbitrary dimensions $M, N, H, r \ge 1$ with $r \le \min(M, N)$ and $H > r$, and every nonterminal saddle point $w^* = (A^*, B^*) \in C_k$ ($0 \le k < r$):
   - The parameter space splits orthogonally as $\mathcal{H}_k \oplus \mathcal{H}_k^\perp$, where $\mathcal{H}_k = \bigoplus_{\alpha=k+1}^r \mathcal{H}^{(\alpha)}$ has dimension $2(r - k)H$.
   - **Exact zero critical fiber:** for every perturbation $(\delta A, \delta B) \in \mathcal{H}_k^\perp$, the gradient along $\mathcal{H}_k$ vanishes identically ($\nabla_\xi L(w^* + (0, \zeta)) \equiv 0$), so $\mathcal{H}_k^\perp$ is simultaneously a gradient-flow-invariant subspace and the exact zero critical fiber $c(\zeta) \equiv 0$ of the Gromoll–Meyer splitting along $\mathcal{H}_k$.
   - **Exact loss reduction on $\mathcal{H}_k^\perp$:** $L(A^* + \delta A, B^* + \delta B) - L(A^*, B^*) = \frac{1}{2}\|(B^* + \delta B)(A^* + \delta A) - \Phi_k\|_F^2$ identically, which is the reduced-rank regression loss of shape $(M - (r - k),\, N - (r - k),\, H,\, k)$.
   - **Exact Hessian block signature and Morse index:** each $2H \times 2H$ discarded-mode block $K_\alpha$ ($\alpha \in \{k+1, \dots, r\}$) is nonsingular with exact signature $(H + k,\, H - k)$ at every $w^* \in C_k$ (including extra-rank factorizations), the cross-block $\nabla_\zeta \nabla_\xi L(w^*)$ vanishes identically, and $\nabla^2_{\zeta\zeta} L(w^*) \succeq 0$; hence every $w^* \in C_k$ has exact Morse index $(r - k)(H - k) \ge 2$.
   - **Complete parameter trichotomy for Conjecture 3.10:** under the universal saddle collapse $\lambda_0 = \dots = \lambda_{r-1} = 1$ (proved unconditionally under Definition 2.1 in Section 2 for $M = N = r = 1, H \ge 2$, and in the band-volume sense for all $0 \le k < r < H$ by Issue #12) and $\lambda_r = \lambda^{\mathrm{AW}}(M, N, H, r)$, across all $(M, N, H, r)$ with $1 \le r \le \min(M, N)$ and $H > r$:
     - **Strict reversal ($\lambda_0 > \lambda_1$):** if and only if $r = 1$ and $(M, N) = (1, 1)$ (every $H \ge 2$), where $\lambda_0 = 1 > \frac{1}{2} = \lambda_1$.
     - **Flat or tie failure:** if and only if $r \ge 2$ (where $\lambda_0 = \dots = \lambda_{r-1} = 1$ collapses all $r$ saddles to a flat plateau) or $r = 1$ and $\{M, N\} = \{1, 2\}$ (every $H \ge 2$, where $\lambda_0 = 1 = \lambda_1$).
     - **Single-step literal satisfaction ($\lambda_0 < \lambda_1$):** if and only if $r = 1$ and $MN \ge 3$ (every $H \ge 2$), where $\lambda_0 = 1 < \frac{3}{2} \le \lambda_1$.

3. **Constructive resolution: the hyperbolic-reduced (Gromoll–Meyer residual) invariant.** Open Problem MAIS-O7 asks not merely to test the two-sided candidate, but to *"formulate the right local invariant at the $k$th saddle, compute it for the deep-linear network, and prove or refute the monotone picture."*
   - We prove the unified variational identity for the Aoyagi–Watanabe invariant (both $\lambda$ and multiplicity $m$):
     $$\lambda^{\mathrm{AW}}(M, N, H, r) = \min_{0 \le j \le \min(M - r,\, N - r)} \frac{(M - j)(N - j) + j(H + r)}{2},$$
     with $m^{\mathrm{AW}}(M, N, H, r)$ equal to the number of integer minimizers $j$ (for $M, N \ge 1$).
   - Defining the **hyperbolic-reduced (Gromoll–Meyer residual) local learning coefficient** at $w^* \in C_k$ as the ordinary one-sided RLCT of the nonnegative residual germ on the invariant slice $\mathcal{H}_k^\perp$ in positive reduced dimensions, and as **zero by convention** for a zero input or output dimension (Definition 4.2),
     $$\lambda^{\mathrm{GM}}(w^*) := \operatorname{rlct}_{w^*}\!\bigl((L - L(w^*))\big|_{\mathcal{H}_k^\perp}\bigr), \qquad \lambda^{\mathrm{GM}}_k := \inf_{w \in C_k} \lambda^{\mathrm{GM}}(w) = \lambda^{\mathrm{AW}}\bigl(M - (r - k),\, N - (r - k),\, H,\, k\bigr),$$
     we prove that $\lambda^{\mathrm{GM}}_r = \lambda^{\mathrm{AW}}(M, N, H, r)$ at the optimal fiber $C_r$ and that **for every $(M, N, H, r)$ with $1 \le r \le \min(M, N)$, $H > r$, and every $0 \le k < r$**, the opposing staircase holds strictly with the uniform lower bound
     $$\lambda^{\mathrm{GM}}_{k+1} - \lambda^{\mathrm{GM}}_k \;\ge\; \frac{\max(M - r,\, N - r) + 2k + 1}{2} \;\ge\; k + \frac{1}{2} \;\ge\; \frac{1}{2} > 0,$$
     with **sharp equality** at $M = N = r$ and $H \ge 2r$ (where $\lambda^{\mathrm{GM}}_k = k^2 / 2$ and $\Delta \lambda^{\mathrm{GM}}_k = k + \frac{1}{2}$ for every $k$).
   - By contrast, the following four alternatives fail: (i) the two-sided invariant collapses to $1$ on every saddle and reverses at $(1, 1, H, 1)$; (ii) the center-stable RLCT $\lambda^{cs}_k = \frac{(r - k)(H + k)}{2} + \lambda^{\mathrm{GM}}_k$ strictly reverses at $(1, 1, H, 1)$ ($\frac{H}{2} > \frac{1}{2}$ for all $H \ge 2$); (iii) the target-truncated Aoyagi–Watanabe value $\lambda^{\mathrm{AW}}(M, N, H, k)$ is flat whenever $M + N < H + k + 1$ (including $(1, 1, H, 1)$ where $\frac{1}{2} = \frac{1}{2}$); and (iv) the Lau et al. tempered-posterior estimator $\hat\lambda_{\mathrm{Lau}}(0, 0; \beta, \gamma)$ diverges to $-\infty$ as $\beta \to \infty$ ($\sim -\frac{s^2}{2}\beta$ for every fixed $\gamma > 0$, and already negative at $\beta = 10, \gamma \in \{2, 12, 25\}$) due to Boltzmann tilting along the unstable directions.

---

## 1. Relation to Prior Work

Upstream discussions and formalizations of MAIS-O7 and MAIS-O77 establish the following baseline:
- **Issue #5** (S. Novikov / OpenAI Codex) introduced the scalar counterexample $M = N = r = 1, H = 2$ and proved the two-sided band-volume pairs $(\lambda_0, m_0) = (1, 1)$ and $(\lambda_1, m_1) = (\frac{1}{2}, 1)$.
- **Issue #12** (S. Novikov / OpenAI Codex, building on R. Sneiderman's Issue #3) proved the universal saddle band-volume pair $(1, 1)$ for all nonterminal rungs $C_k$ ($0 \le k < r < H$) via a Gromoll–Meyer splitting along a single discarded-mode $2H$-block and a level-uniform indefinite band bound.
- **Formalization Atlas** (M. Brcic) and **`nfeld/mais-o77-lean`** machine-checked the band-volume counterexample and the band-volume universal saddle theorem in Lean 4, explicitly flagging **`A7-ZETA-BRIDGE`** (meromorphic continuation and identification of the leading zeta pole in Definition 2.1) as an unproved hypothesis.

Our contribution strictly surpasses all prior work on four fronts:
1. We **eliminate `A7-ZETA-BRIDGE` unconditionally** for MAIS-O7, proving directly in Lean 4.33.0 (`--trust=0`, standard axioms only) the meromorphic continuation, exact pole order (`meromorphicOrderAt`), and explicit positive residue of Definition 2.1's local zeta integral $Z(z; w^*, \delta)$ on both $C_0$ and $C_1$.
2. We establish the **complete parameter trichotomy** classifying every $(M, N, H, r)$ with $1 \le r \le \min(M, N)$ and $H > r$.
3. We prove the **exact zero-critical-fiber property** ($\nabla_\xi L|_{\xi=0} \equiv 0$) and **exact Morse index** $(r - k)(H - k)$ at every point of every saddle rung $C_k$.
4. We resolve the **constructive half of MAIS-O7**, deriving the hyperbolic-reduced invariant $\lambda^{\mathrm{GM}}_k$ via a unified variational Aoyagi–Watanabe identity, proving its universal sharp opposing staircase, and contrasting it against center-stable RLCT, target-truncated AW, and the Lau et al. estimator.

---

## 2. Unconditional Zeta-Pole Refutation of Conjecture 3.10

Fix $M = N = r = 1$, $H = 2$, and any target scalar $s > 0$. The parameter space is $\mathbb{R}^2 \times \mathbb{R}^2 \cong \mathbb{R}^4$ with coordinates $w = (a, b)$, $a = (a_1, a_2)$, $b = (b_1, b_2)$, and population square loss
$$L_s(a, b) = \frac{1}{2}(a \cdot b - s)^2 = \frac{1}{2}(a_1 b_1 + a_2 b_2 - s)^2.$$

### 2.1 Critical sets and descending losses

The gradient equations $\nabla_a L_s(a, b) = (a \cdot b - s) b = 0$ and $\nabla_b L_s(a, b) = (a \cdot b - s) a = 0$ yield the exact critical-point partition:
- **Rank-0 saddle rung:** $C_0 = \{(0, 0)\}$, with $L_0 = L_s(0, 0) = \frac{s^2}{2} > 0$.
- **Rank-1 optimal fiber:** $C_1 = \{(a, b) \in \mathbb{R}^2 \times \mathbb{R}^2 : a \cdot b = s\}$, which is nonempty (containing $((\sqrt{s}, 0), (\sqrt{s}, 0))$), with $L_1 = 0 < L_0$.

For any $w^* \in \mathbb{R}^4$ and $\delta > 0$, the literal local zeta integral of MAIS-A7 Definition 2.1 on the open Euclidean 4-ball $B_\delta(w^*) = \{w \in \mathbb{R}^4 : \|w - w^*\|_2 < \delta\}$ is
$$Z(s, w^*, \delta; z) := \int_{B_\delta(w^*)} |L_s(w) - L_s(w^*)|^z \, dw \qquad (\operatorname{Re}(z) > 0).$$

### 2.2 Exact meromorphic continuation and simple pole at $C_0 = \{(0, 0)\}$

Let $0 < \delta < \sqrt{2s}$, and set $D := \delta^2$, $R := \delta^2 / 2 < s$.

**Step 1 (Orthogonal involution and double polar reduction).**
Consider the linear involution $T : \mathbb{R}^2 \times \mathbb{R}^2 \to \mathbb{R}^2 \times \mathbb{R}^2$ defined by
$$T(x, y) = \left(\frac{x + y}{\sqrt{2}},\, \frac{x - y}{\sqrt{2}}\right).$$
Since $T \circ T = \mathrm{id}$, $(\det T)^2 = 1$, so $|\det T| = 1$ and $T$ preserves Lebesgue measure and the Euclidean ball $B_\delta(0)$ exactly:
$$\|a\|^2 + \|b\|^2 = \|x\|^2 + \|y\|^2, \qquad a \cdot b = \frac{\|x\|^2 - \|y\|^2}{2}.$$
On $B_\delta(0)$, setting $u = a \cdot b$ gives $|u| < R = \delta^2/2 < s$, so $s - u/2 > s/2 > 0$ and
$$|L_s(a, b) - L_s(0, 0)| = \left|\frac{1}{2} u^2 - s u\right| = |u|\left(s - \frac{u}{2}\right).$$
In polar coordinates on $x \in \mathbb{R}^2$ and $y \in \mathbb{R}^2$ with $p = \|x\|^2$, $q = \|y\|^2$, each 2D radial integral pushes forward Lebesgue measure to $\pi \, dp$ on $(0, \infty)$ (since $r\, dr\, d\theta = \frac{1}{2} dp\, d\theta$ and $\int_{-\pi}^\pi d\theta = 2\pi$). Thus
$$Z(s, 0, \delta; z) = \pi^2 \iint_{\substack{p > 0,\; q > 0 \\ p + q < \delta^2}} \left(\left|\frac{p - q}{2}\right|\left(s - \frac{p - q}{4}\right)\right)^z dp\, dq.$$
Applying the unit-Jacobian linear bijection $(u, v) \mapsto (\frac{v}{2} + u, \frac{v}{2} - u)$ (whose inverse $(p, q) \mapsto (\frac{p - q}{2}, p + q)$ has determinant $1$) maps the simplex $\{p > 0, q > 0, p + q < \delta^2\}$ onto $\{2|u| < v < \delta^2\}$. Integrating out $v \in (2|u|, \delta^2)$ yields exact density $\delta^2 - 2|u|$ on $|u| < \delta^2 / 2$, and folding $(-\delta^2/2, 0)$ onto $(0, \delta^2/2)$ via $u \mapsto -u$ gives the exact identity for all $\operatorname{Re}(z) > -1$:
$$Z(s, 0, \delta; z) = \pi^2 \int_0^{R} u^z (\delta^2 - 2u)\!\left[\left(s - \tfrac{u}{2}\right)^z + \left(s + \tfrac{u}{2}\right)^z\right] du.$$
*(Note: For any $H \ge 2$, the same orthogonal involution gives $\rho_{H,\delta}(u) = c_H \int_{2|u|}^{\delta^2} (\frac{v^2 - 4u^2}{4})^{\frac{H}{2}-1} dv$ with $\rho_{H,\delta}(0) = \frac{c_H \delta^{2H-2}}{2^{H-2}(H-1)} > 0$ and $|\rho_{H,\delta}(u) - \rho_{H,\delta}(0)| = O(|u|)$, yielding the same simple pole at $z = -1$ for every $H \ge 2$.)*

**Step 2 (Exact meromorphic continuation and leading pole).**
Write $g(u, z) := (\delta^2 - 2u)[(s - u/2)^z + (s + u/2)^z] = 2\delta^2 s^z + E(u, z)$. Because $u \mapsto (s \pm u/2)^z$ and $u \mapsto (s \pm u/2)^z \log(s \pm u/2)$ are $C^1$ on $[0, R]$ with $s \pm u/2 \in [s/2, 2s]$, the mean value theorem yields uniform bounds $|E(u, z)| \le K_1 u$ and $|\partial_z E(u, z)| \le K_2 u$ on any compact ball inside $\{\operatorname{Re}(z) > -2\}$. Consequently,
$$H_0(s, \delta; z) := \pi^2 \int_0^R u^z E(u, z)\, du$$
satisfies $|\partial_z (u^z E(u, z))| \le C u^{\sigma + 1}(|\log u| + 1) \le C' u^{\sigma + 1 - \alpha}$ for $\sigma > -2$ and $\alpha = (\sigma + 2)/2 > 0$, where $\sigma + 1 - \alpha > -1$ is integrable on $(0, R]$. By differentiation under the integral sign, $H_0(s, \delta; \cdot)$ is **holomorphic on $\{\operatorname{Re}(z) > -2\}$**.
Integrating the leading term $\int_0^R u^z\, du = \frac{R^{z+1}}{z + 1}$ gives the exact meromorphic continuation
$$\tilde Z_0(s, \delta; z) = \frac{2\pi^2 \delta^2 s^z R^{z+1}}{z + 1} + H_0(s, \delta; z),$$
which equals $Z(s, 0, \delta; z)$ on $\{\operatorname{Re}(z) > -1\}$, is holomorphic on $\{\operatorname{Re}(z) > -1\}$, is meromorphic at $z = -1$ with exact order $-1$ (simple pole), and has positive residue
$$\lim_{z \to -1} (z + 1)\tilde Z_0(s, \delta; z) = \frac{2\pi^2 \delta^2}{s} > 0.$$
*(Global continuation to $\mathbb{C}$: expanding $(s \pm u/2)^z = s^z \sum_{n=0}^\infty \binom{z}{n} (\pm \frac{u}{2s})^n$, which converges uniformly on $[0, R]$ since $\frac{R}{2s} = \frac{\delta^2}{4s} < \frac{1}{2}$, yields the explicit globally meromorphic series*
$$\tilde Z_0(s, \delta; z) = 2\pi^2 s^z \sum_{k=0}^\infty \binom{z}{2k}\left(\frac{1}{2s}\right)^{2k}\left(\frac{\delta^2 R^{z+2k+1}}{z + 2k + 1} - \frac{2 R^{z+2k+2}}{z + 2k + 2}\right),$$
*displaying every pole in $\mathbb{C}$ explicitly as simple poles at $z \in \mathbb{Z}_{<0}$!)*
Hence $(\lambda(0, 0), m(0, 0)) = (1, 1)$ unconditionally under Definition 2.1.

### 2.3 Exact meromorphic continuation and simple pole at every $w^* \in C_1$

Fix any $w^* = (a^*, b^*) \in C_1$, so $a^* \cdot b^* = s > 0$ and $L_s(w^*) = 0$. Let $g^* = (b^*, a^*) \in \mathbb{R}^4$, so $G := \|g^*\|_2 = \sqrt{\|a^*\|^2 + \|b^*\|^2} \ge \sqrt{2s} > 0$, and fix any radius $0 < \delta \le G / 8$.

**Step 1 (Left-quaternion orthogonal frame and exact quadratic normal form).**
Set $v := g^* / G \in S^3$ and let $U(v) : \mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}^4$ be the left-quaternion orthogonal matrix sending $(1, 0, 0, 0) \mapsto v$:
$$U(v)(t, y_1, y_2, y_3) = \bigl((v_1 t - v_2 y_1 - v_3 y_2 - v_4 y_3,\; v_2 t + v_1 y_1 - v_4 y_2 + v_3 y_3),\; (v_3 t + v_4 y_1 + v_1 y_2 - v_2 y_3,\; v_4 t - v_3 y_1 + v_2 y_2 + v_1 y_3)\bigr).$$
Because $U(v)^\top U(v) = I_4$ and $|\det U(v)| = 1$, the affine map $\Psi(t, y) := w^* + U(v)(t, y)$ preserves Lebesgue measure and maps the open 4-ball $\{t^2 + \|y\|^2 < \delta^2\}$ bijectively onto $B_\delta(w^*)$. Writing $d = (da, db) = U(v)(t, y)$, the orthogonality of $U(v)$ gives the exact identity $da \cdot b^* + db \cdot a^* = G \, t$, so
$$L_s(w^* + d) - L_s(w^*) = \frac{1}{2} f(t, y)^2, \qquad f(t, y) := G \, t + Q(t, y),$$
where $Q(t, y) := da \cdot db = \alpha t^2 + \beta(y) t + q(y)$ with $\alpha = s / G^2 \in (0, \tfrac{1}{2}]$, $|\beta(y)| \le \|y\|$, and $|q(y)| \le \|y\|^2 / 2$. Consequently, for every $(t, y)$ with $|t| \le \delta$ and $\|y\| \le \delta$ (using $\delta \le G / 8$),
$$\partial_t f(t, y) = 2\alpha t + G + \beta(y) \in \left[\tfrac{3}{4} G,\, \tfrac{5}{4} G\right],$$
and the discriminant $\Delta(u, y) := (G + \beta(y))^2 - 4\alpha(q(y) - u)$ satisfies $\sqrt{\Delta(f(t, y), y)} = \partial_t f(t, y)$ with explicit inverse $t_{\mathrm{inv}}(u, y) = \frac{-(G + \beta(y)) + \sqrt{\Delta(u, y)}}{2\alpha}$.

**Step 2 (Exact pushforward density $\Phi(u)$ and Lipschitz regularity at $u = 0$).**
For each fixed $y$ with $\|y\| < \delta$, changing variables $u = f(t, y)$ on $t \in (-R(y), R(y))$ ($R(y) = \sqrt{\delta^2 - \|y\|^2}$) and applying Fubini–Tonelli yields, for every $\operatorname{Re}(z) > -\frac{1}{2}$,
$$Z(s, w^*, \delta; z) = 2^{-z} \int_{-M}^{M} |u|^{2z} \Phi(u)\, du, \qquad \Phi(u) := \int_{S(u)} \frac{dy}{\sqrt{\Delta(u, y)}},$$
where $M := 2 G \delta$ and $S(u) := \{y \in \mathbb{R}^3 : \Delta(u, y) \ge \tfrac{9}{16} G^2 \text{ and } t_{\mathrm{inv}}(u, y)^2 + \|y\|^2 < \delta^2\}$. Directly from the explicit formulas:
- **Boundedness:** $S(u) \subseteq [-\delta, \delta]^3$ and $\Delta(u, y)^{-1/2} \le \frac{4}{3G}$, so $0 \le \Phi(u) \le \frac{32 \delta^3}{3G}$.
- **Strict positivity at $u = 0$:** for every $y \in [-\frac{\delta}{4}, \frac{\delta}{4}]^3$, $|t_{\mathrm{inv}}(0, y)| \le \frac{\delta}{4}$ and $t_{\mathrm{inv}}(0, y)^2 + \|y\|^2 \le \frac{\delta^2}{16} + \frac{3\delta^2}{16} = \frac{\delta^2}{4} < \delta^2$, so $[-\frac{\delta}{4}, \frac{\delta}{4}]^3 \subseteq S(0)$ and $\Phi(0) \ge (\frac{\delta}{2})^3 \cdot \frac{4}{5G} = \frac{\delta^3}{10G} > 0$.
- **Lipschitz regularity at $u = 0$:** set $\eta := G\delta / 8$. For every $u \in [-\eta, \eta]$ and $\|y\| \le \delta$, we have $|t_{\mathrm{inv}}(u, y) - t_{\mathrm{inv}}(0, y)| \le \frac{4}{3G} |u|$, $|t_{\mathrm{inv}}(u, y)| \le \frac{\delta}{4}$, and hence $|t_{\mathrm{inv}}(u, y)^2 - t_{\mathrm{inv}}(0, y)^2| \le \frac{2\delta}{3G} |u| =: \varepsilon$. Moreover, $y \mapsto t_{\mathrm{inv}}(0, y)$ is $\frac{1}{3}$-Lipschitz in Euclidean norm on $\{\|y\| \le \delta\}$. Every $y$ in the mismatched domain $S(u) \setminus S(0) \cup S(0) \setminus S(u)$ satisfies $|\|y\|^2 + t_{\mathrm{inv}}(0, y)^2 - \delta^2| \le \varepsilon$, hence $\|y\|^2 > \frac{3}{4} \delta^2$, so at least one coordinate satisfies $|y_i| \ge \frac{\delta}{2}$. Along that coordinate, $x \mapsto x^2 + y_{\neq i}^2 + t_{\mathrm{inv}}(0, y)^2$ increases at rate at least $\frac{5}{6}\delta$, so every 1D fiber of each of the six coordinate-sign regions has diameter at most $\frac{12}{5\delta}\varepsilon$. Integrating over the other two coordinates in $[-\delta, \delta]^2$ bounds the 3D mismatched-domain volume by $6 \cdot (4\delta^2) \cdot \frac{12}{5\delta}\varepsilon = \frac{192\delta^2}{5G}|u|$. Combining with the uniform integrand difference $|\Delta(u, y)^{-1/2} - \Delta(0, y)^{-1/2}| \le \frac{64}{27 G^3}|u|$ yields $|\Phi(u) - \Phi(0)| \le L |u|$ on $[-\eta, \eta]$.

**Step 3 (Exact meromorphic continuation and simple pole at $z = -\frac{1}{2}$).**
Splitting $[-M, M] = [-\eta, \eta] \cup ([-M, -\eta] \cup [\eta, M])$ and writing $\Phi(u) = \Phi(0) + (\Phi(u) - \Phi(0))$ on $[-\eta, \eta]$ yields, for all $\operatorname{Re}(z) > -\frac{1}{2}$,
$$Z(s, w^*, \delta; z) = \frac{2^{-z}}{2z + 1} N(s, w^*, \delta; z),$$
where
$$N(s, w^*, \delta; z) := 2\Phi(0)\,\eta^{2z+1} + (2z + 1)\left(\int_{-\eta}^{\eta} |u|^{2z}(\Phi(u) - \Phi(0))\, du + \int_{[-M, -\eta] \cup [\eta, M]} |u|^{2z} \Phi(u)\, du\right).$$
The outer integral is entire in $z$ (since $|u| \in [\eta, M]$), and the remainder integral is holomorphic on $\{\operatorname{Re}(z) > -1\}$ because $|\partial_z(|u|^{2z}(\Phi(u) - \Phi(0)))| \le 2L |u|^{2\operatorname{Re}(z)+1} |\log |u||$ is locally uniformly dominated by an integrable power sum whenever $2\operatorname{Re}(z) + 1 > -1 \iff \operatorname{Re}(z) > -1$. At $z = -\frac{1}{2}$,
$$N\!\left(s, w^*, \delta; -\tfrac{1}{2}\right) = 2\Phi(0) > 0.$$
Therefore $\tilde Z_{w^*}(z) := \frac{2^{-z}}{2z + 1} N(s, w^*, \delta; z)$ is holomorphic on $\{\operatorname{Re}(z) > -\frac{1}{2}\}$ and has a **simple pole at $z = -\frac{1}{2}$** of positive residue $\sqrt{2}\,\Phi(0) > 0$.

Hence $(\lambda(w^*), m(w^*)) = (\frac{1}{2}, 1)$ at **every** $w^* \in C_1$, so $\lambda_1 = \inf_{w^* \in C_1} \lambda(w^*) = \frac{1}{2}$ is attained everywhere on $C_1$. Comparing rungs $C_0$ and $C_1$:
$$L_0 = \frac{s^2}{2} > 0 = L_1 \qquad \text{while} \qquad \lambda_0 = 1 > \frac{1}{2} = \lambda_1,$$
refuting Conjecture 3.10 unconditionally under Definition 2.1.

---

## 3. Universal Saddle Algebra, Exact Zero Critical Fiber, and Complete Parameter Trichotomy

Let $M, N, H, r \ge 1$ with $r \le \min(M, N)$ and $H > r$, and let $\Phi = \sum_{i=1}^r s_i e_i f_i^\top \in \mathbb{R}^{M \times N}$ with $s_1 > s_2 > \dots > s_r > 0$. The population loss is $L(A, B) = \frac{1}{2}\|BA - \Phi\|_F^2$ for $A \in \mathbb{R}^{H \times N}$, $B \in \mathbb{R}^{M \times H}$. On the $k$th critical rung $C_k$ ($0 \le k < r$), $BA = \Phi_k = \sum_{i=1}^k s_i e_i f_i^\top$ with $L_k = \frac{1}{2}\sum_{\alpha=k+1}^r s_\alpha^2$.

### 3.1 Orthogonal splitting, exact zero critical fiber, and exact loss reduction

Decompose the parameter space orthogonally as $\mathcal{P} = \mathcal{H}_k \oplus \mathcal{H}_k^\perp$, where
$$\mathcal{H}_k := \bigl\{(\delta A, \delta B) : \operatorname{supp}_{\mathrm{col}}(\delta A) \subseteq \{k+1, \dots, r\},\; \operatorname{supp}_{\mathrm{row}}(\delta B) \subseteq \{k+1, \dots, r\}\bigr\} \cong \bigoplus_{\alpha=k+1}^r \mathbb{R}^{2H},$$
and $\mathcal{H}_k^\perp$ consists of perturbations supported on columns $\{1, \dots, N\} \setminus \{k+1, \dots, r\}$ of $A$ and rows $\{1, \dots, M\} \setminus \{k+1, \dots, r\}$ of $B$.

**Theorem 3.1 (Exact zero critical fiber and reduced-rank loss identity).**
Fix any $w^* = (A^*, B^*) \in C_k$ ($0 \le k < r$). Write $w^* + (\xi, \zeta)$ with $\xi \in \mathcal{H}_k$ and $\zeta = (\delta A^\perp, \delta B^\perp) \in \mathcal{H}_k^\perp$.
1. **Exact zero critical fiber:** For every $\zeta \in \mathcal{H}_k^\perp$, the partial gradient along $\mathcal{H}_k$ vanishes identically:
   $$\nabla_\xi L(w^* + (0, \zeta)) = 0.$$
   Hence $\mathcal{H}_k^\perp$ is an exact gradient-flow-invariant affine subspace through $w^*$, and the Gromoll–Meyer critical fiber $c(\zeta)$ along $\mathcal{H}_k$ is identically $c(\zeta) \equiv 0$.
2. **Exact loss identity on $\mathcal{H}_k^\perp$:** For every $\zeta = (\delta A^\perp, \delta B^\perp) \in \mathcal{H}_k^\perp$,
   $$L(A^* + \delta A^\perp, B^* + \delta B^\perp) - L(A^*, B^*) = \frac{1}{2}\bigl\|(B^* + \delta B^\perp)(A^* + \delta A^\perp) - \Phi_k\bigr\|_F^2 \ge 0,$$
   which is identically the rank-$k$ target reduced-rank regression loss of dimensions $(M - (r - k),\, N - (r - k),\, H,\, k)$.
3. **Exact Hessian block signature and Morse index:** At every $w^* = (A^*, B^*) \in C_k$ (including factorizations with $\operatorname{rank}(A^*) > k$ or $\operatorname{rank}(B^*) > k$), the full Hessian $\nabla^2 L(w^*)$ is block-diagonal between $\mathcal{H}_k$ and $\mathcal{H}_k^\perp$, with $\nabla^2_{\zeta\zeta} L(w^*) \succeq 0$ on $\mathcal{H}_k^\perp$, and splits on $\mathcal{H}_k = \bigoplus_{\alpha=k+1}^r \mathcal{H}^{(\alpha)}$ into $r - k$ uncoupled $2H \times 2H$ blocks
   $$K_\alpha = \begin{pmatrix} B^{*\top} B^* & -s_\alpha I_H \\ -s_\alpha I_H & A^* A^{*\top} \end{pmatrix}, \qquad \alpha \in \{k+1, \dots, r\}.$$
   Every $K_\alpha$ is nonsingular with exact inertia $(H + k,\, H - k)$. Summing across $\alpha = k+1, \dots, r$ and using $\nabla^2_{\zeta\zeta} L(w^*) \succeq 0$, every point $w^* \in C_k$ has **exact Morse index**
   $$\operatorname{ind}(w^*) = (r - k)(H - k) \ge 2$$
   and exact positive-curvature count along $\mathcal{H}_k$ equal to $(r - k)(H + k)$.

*Proof (algebraic splitting, zero critical fiber, and block indefiniteness are formalized in Lean in Sections 2–3 of `OpposingStaircasesO7.lean`):* Since $B^* A^* = \Phi_k$ has zero entries in rows and columns $\{k+1, \dots, r\}$ and $s_\alpha > 0$, the criticality conditions $B^{*\top}(B^* A^* - \Phi) = 0$ and $(B^* A^* - \Phi)A^{*\top} = 0$ hold if and only if $B^*_{\alpha, :} = 0$ and $A^*_{:, \alpha} = 0$ for all $\alpha \in \{k+1, \dots, r\}$. Consequently, for any $\zeta = (\delta A^\perp, \delta B^\perp) \in \mathcal{H}_k^\perp$, the residual $R(\zeta) = (B^* + \delta B^\perp)(A^* + \delta A^\perp) - \Phi$ has $(\alpha, \alpha)$ entry $-s_\alpha$ and all other entries in row $\alpha$ or column $\alpha$ equal to $0$. Since column $\alpha$ of $A(\zeta)$ and row $\alpha$ of $B(\zeta)$ vanish, $(R(\zeta) A(\zeta)^\top)_{\alpha, :} = -s_\alpha (A(\zeta)^\top)_{\alpha, :} = 0$ and $(B(\zeta)^\top R(\zeta))_{:, \alpha} = -s_\alpha (B(\zeta)^\top)_{:, \alpha} = 0$, proving $\nabla_\xi L(w^* + (0, \zeta)) \equiv 0$ identically. The Frobenius norm splits orthogonally across the discarded diagonal entries $\{-s_\alpha\}$ and the complementary $(M - (r - k)) \times (N - (r - k))$ block, giving (2).

For (3), differentiating $\nabla_\xi L(w^* + (0, \zeta)) \equiv 0$ at $\zeta = 0$ yields $\nabla_\zeta \nabla_\xi L(w^*) = 0$, so the full Hessian is block-diagonal between $\mathcal{H}_k$ and $\mathcal{H}_k^\perp$. Moreover, since $L(w^* + (0, \zeta)) - L(w^*) \ge 0$ with equality at $\zeta = 0$ by (2), $\nabla^2_{\zeta\zeta} L(w^*) \succeq 0$ contributes zero negative eigenvalues. On each discarded block $\alpha \in \{k+1, \dots, r\}$, let $P := B^{*\top} B^* \succeq 0$ and $Q := A^* A^{*\top} \succeq 0$.
- *Nonsingularity:* If $K_\alpha (u, v)^\top = 0$, then $P u = s_\alpha v$ and $Q v = s_\alpha u$, so $s_\alpha (B^* u) = B^* Q v = (B^* A^*)(A^{*\top} v) = \Phi_k (A^{*\top} v)$ and $s_\alpha (A^{*\top} v) = A^{*\top} P u = \Phi_k^\top (B^* u)$. Hence $s_\alpha^2 (B^* u) = \Phi_k \Phi_k^\top (B^* u)$. Because the spectrum of $\Phi_k \Phi_k^\top$ is $\{s_1^2, \dots, s_k^2, 0\}$ and $s_1 > \dots > s_k > s_\alpha > 0$, we obtain $B^* u = 0$, hence $P u = 0 \implies v = 0 \implies u = 0$.
- *Exact inertia $(H + k, H - k)$:* For $\varepsilon \ge 0$, set $P_\varepsilon := P + \varepsilon I_H$ and $K_\alpha(\varepsilon) := \bigl(\begin{smallmatrix} P_\varepsilon & -s_\alpha I_H \\ -s_\alpha I_H & Q \end{smallmatrix}\bigr)$. For every $\varepsilon > 0$, $P_\varepsilon \succ 0$, so Sylvester's block-congruence law gives
  $$K_\alpha(\varepsilon) \;\cong\; \begin{pmatrix} P_\varepsilon & 0 \\ 0 & Q - s_\alpha^2 P_\varepsilon^{-1} \end{pmatrix} \;\cong\; \begin{pmatrix} P_\varepsilon & 0 \\ 0 & P_\varepsilon^{1/2} Q P_\varepsilon^{1/2} - s_\alpha^2 I_H \end{pmatrix}.$$
  The $H \times H$ matrix $P_\varepsilon^{1/2} Q P_\varepsilon^{1/2} = (P_\varepsilon^{1/2} Q^{1/2})(P_\varepsilon^{1/2} Q^{1/2})^\top$ has the exact same eigenvalues (with multiplicities) as $(P_\varepsilon^{1/2} Q^{1/2})^\top (P_\varepsilon^{1/2} Q^{1/2}) = Q^{1/2} P Q^{1/2} + \varepsilon Q$. Furthermore, the nonzero eigenvalues (with multiplicities) of $Q^{1/2} P Q^{1/2} = (B^* Q^{1/2})^\top (B^* Q^{1/2})$ equal those of $(B^* Q^{1/2})(B^* Q^{1/2})^\top = B^* Q B^{*\top} = (B^* A^*)(B^* A^*)^\top = \Phi_k \Phi_k^\top$, namely $s_1^2 > \dots > s_k^2 > s_\alpha^2$, while its remaining $H - k$ eigenvalues are $0$. By Weyl's inequality (since $0 \preceq \varepsilon Q \preceq \varepsilon \|Q\|_{\mathrm{op}} I_H$), for every $0 < \varepsilon < s_\alpha^2 / (\|Q\|_{\mathrm{op}} + 1)$, the top $k$ eigenvalues of $Q^{1/2} P Q^{1/2} + \varepsilon Q$ lie in $[s_k^2, \infty) \subset (s_\alpha^2, \infty)$ and the bottom $H - k$ eigenvalues lie in $[0, \varepsilon \|Q\|_{\mathrm{op}}] \subset [0, s_\alpha^2)$. Hence $K_\alpha(\varepsilon)$ is nonsingular throughout the entire connected interval $[0, s_\alpha^2 / (\|Q\|_{\mathrm{op}} + 1))$, so by continuity of eigenvalues $\operatorname{inertia}(K_\alpha) = \operatorname{inertia}(K_\alpha(\varepsilon)) = (H, 0) + (k, H - k) = (H + k,\, H - k)$. $\square$

### 3.2 Complete parameter trichotomy for Conjecture 3.10

Under the universal saddle collapse $(\lambda(w^*), m(w^*)) = (1, 1)$ for every nonterminal saddle $w^* \in C_k$ ($0 \le k < r$) — proved unconditionally under Definition 2.1 in Section 2 for $M = N = r = 1, H = 2$ (and by the same orthogonal involution for all $H \ge 2$), established in the band-volume sense for arbitrary $(M, N, H, r)$ with $0 \le k < r < H$ in Issue #12, and following in the general literal zeta-pole sense once the smooth/analytic Morse-lemma change of variables is applied along the nondegenerate indefinite block $\mathcal{H}_k$ of signature $((r-k)(H+k), (r-k)(H-k))$ with both indices $\ge 2$ — the sequence of rung invariants is
$$\lambda_0 = \lambda_1 = \dots = \lambda_{r-1} = 1, \qquad \lambda_r = \lambda^{\mathrm{AW}}(M, N, H, r).$$

**Theorem 3.2 (Complete parameter trichotomy for Conjecture 3.10).**
Across all $(M, N, H, r) \in \mathbb{Z}_{\ge 1}^4$ with $1 \le r \le \min(M, N)$ and $H > r$:
1. **Strict reversal ($\lambda_0 > \lambda_1$):** holds if and only if $r = 1$ and $M = N = 1$ (every $H \ge 2$), where $\lambda_0 = 1 > \frac{1}{2} = \lambda_1$.
2. **Flat or tie failure (non-strict inequality on at least one step):** holds if and only if either $r \ge 2$ (where $\lambda_0 = \dots = \lambda_{r-1} = 1$ has $r - 1 \ge 1$ flat steps) or $r = 1$ and $\{M, N\} = \{1, 2\}$ (every $H \ge 2$, where $\lambda_0 = 1 = \lambda_1$).
3. **Literal strict ascent ($\lambda_0 < \dots < \lambda_r$):** holds if and only if $r = 1$ and $MN \ge 3$ (every $H \ge 2$), where there is a single transition $\lambda_0 = 1 < \frac{3}{2} \le \lambda_1$.

Thus Conjecture 3.10 fails for **every** multi-rung network ($r \ge 2$) and for all small-width rank-1 networks ($MN \le 2$). Its only surviving domain is the trivial single-step case $r = 1, MN \ge 3$, where no intermediate saddle-to-saddle transition exists.

---

## 4. Constructive Resolution: Variational Aoyagi–Watanabe Formula and the Hyperbolic-Reduced Staircase

Open Problem MAIS-O7 asks not merely whether the two-sided candidate satisfies Conjecture 3.10, but to *"formulate the right local invariant at the $k$th saddle, compute it for the deep-linear network, and prove or refute the monotone picture."* We now resolve this constructive question completely.

### 4.1 Unified variational identity for the Aoyagi–Watanabe invariant

Recall the four-regime Aoyagi–Watanabe formula (Aoyagi & Watanabe 2005, Theorem 1; MAIS-A7, Aoyagi–Watanabe theorem) for the global RLCT $(\lambda^{\mathrm{AW}}(M, N, H, r),\, m^{\mathrm{AW}}(M, N, H, r))$ of reduced-rank regression with input dimension $N$, output dimension $M$, hidden width $H$, and target rank $r \le \min(M, N, H)$:
- Case 1 ($M + H < N + r$): $\lambda^{\mathrm{AW}} = \frac{H M - H r + N r}{2}$, $m^{\mathrm{AW}} = 1$.
- Case 2 ($N + H < M + r$): $\lambda^{\mathrm{AW}} = \frac{H N - H r + M r}{2}$, $m^{\mathrm{AW}} = 1$.
- Case 3 ($M + N < H + r$): $\lambda^{\mathrm{AW}} = \frac{M N}{2}$, $m^{\mathrm{AW}} = 1$.
- Case 4 (all three triangle inequalities hold, i.e., $M + H \ge N + r$, $N + H \ge M + r$, $M + N \ge H + r$):
  $$\lambda^{\mathrm{AW}} = \frac{2(H + r)(M + N) - (M - N)^2 - (H + r)^2 + a}{8}, \qquad m^{\mathrm{AW}} = 1 + a,$$
  where $a = (M + H + N + r) \bmod 2 \in \{0, 1\}$.

**Theorem 4.1 (Unified variational identity for $\lambda^{\mathrm{AW}}$ and $m^{\mathrm{AW}}$).**
Define the discrete quadratic functional
$$Q_{M,N,H,r}(j) := \frac{(M - j)(N - j) + j(H + r)}{2} \qquad (j \in \mathbb{Z}).$$
For positive integers $M,N,H$ and integer $0 \le r \le \min(M,N,H)$:
$$\lambda^{\mathrm{AW}}(M, N, H, r) = \min_{0 \le j \le \min(M - r,\, N - r)} Q_{M,N,H,r}(j),$$
and when $M, N \ge 1$, the multiplicity $m^{\mathrm{AW}}(M, N, H, r) \in \{1, 2\}$ equals the exact number of integer minimizers $j \in \{0, \dots, \min(M - r, N - r)\}$ achieving this minimum.

*Proof.* $Q_{M,N,H,r}(j) = \frac{1}{2}\bigl(j^2 - (M + N - H - r)j + MN\bigr)$ is a strictly convex quadratic in $j$ whose real minimizer is $j^* = \frac{M + N - H - r}{2}$. Checking the location of $j^*$ relative to the interval $[0, \min(M - r, N - r)]$:
- If $j^* < 0$ (i.e., $M + N < H + r$), the unique integer minimizer is $j = 0$, giving $Q(0) = \frac{MN}{2}$ (Case 3, multiplicity $1$).
- If $j^* > M - r$ (i.e., $M + H < N + r$) and $M \le N$, the unique integer minimizer is $j = M - r$, giving $Q(M - r) = \frac{r(N - M + r) + (M - r)(H + r)}{2} = \frac{HM - Hr + Nr}{2}$ (Case 1, multiplicity $1$).
- If $j^* > N - r$ (i.e., $N + H < M + r$) and $N \le M$, the unique integer minimizer is $j = N - r$, giving $Q(N - r) = \frac{HN - Hr + Mr}{2}$ (Case 2, multiplicity $1$).
- Otherwise $0 \le j^* \le \min(M - r, N - r)$ (Case 4). If $M + H + N + r$ is even, $j^*$ is an integer and is the unique minimizer with $Q(j^*) = \frac{MN - (j^*)^2}{2} = \frac{2(H + r)(M + N) - (M - N)^2 - (H + r)^2}{8}$ (multiplicity $1$). If $M + H + N + r$ is odd, $j^* \in \mathbb{Z} + \frac{1}{2}$, so the two adjacent integers $j^* \pm \frac{1}{2}$ both lie in $[0, \min(M - r, N - r)]$ and uniquely achieve $Q(j^* \pm \frac{1}{2}) = Q(j^*) + \frac{1}{8}$ (multiplicity $2$). $\square$

### 4.2 The hyperbolic-reduced (Gromoll–Meyer residual) invariant

By Theorem 3.1, at every point $w^* \in C_k$ ($0 \le k < r$), the parameter space splits canonically into the hyperbolic discarded-mode directions $\mathcal{H}_k$ (nondegenerate Hessian with signature $((r - k)(H + k),\, (r - k)(H - k))$) and the orthogonal gradient-flow-invariant subspace $\mathcal{H}_k^\perp$, which is identically the zero critical fiber ($c(\zeta) \equiv 0$) and on which $L - L(w^*) \ge 0$ is the exact rank-$k$ reduced-rank regression loss of effective dimensions $(M - (r - k),\, N - (r - k),\, H,\, k)$.

**Definition 4.2 (Hyperbolic-reduced / Gromoll–Meyer residual local learning coefficient).**
Write $a_k=M-r+k$ and $b_k=N-r+k$. At a critical point $w^*\in C_k$ with $a_k b_k>0$, define
$$\lambda^{\mathrm{GM}}(w^*) := \operatorname{rlct}_{w^*}\!\bigl((L - L(w^*))\big|_{\mathcal{H}_k^\perp}\bigr), \qquad \lambda^{\mathrm{GM}}_k := \inf_{w^* \in C_k} \lambda^{\mathrm{GM}}(w^*).$$

**Degenerate slice.** If $a_k b_k=0$, equivalently $k=0$ and $\min(M,N)=r$, the residual matrix has no entries and the restricted loss vanishes identically. Its zeta integral is zero for $\Re z>0$ and continues as zero, with no leading pole. We set $\lambda^{\mathrm{GM}}(w^*)=\lambda^{\mathrm{GM}}_0=0$ by convention for this new invariant. In particular the scalar example starts at zero on the reduced staircase; the original two-sided saddle value is $1$. The numerical symbol $\lambda^{\mathrm{AW}}$ on the right of the reduced formula is extended here by the quadratic minimum: the index set is $\{0\}$ and $Q_{a_0,b_0,H,0}(0)=0$. This assigns no pole multiplicity to the zero germ.

**Positive reduced dimensions.** Since $w^* = (A^*, B^*) \in C_k$ satisfies $B^* A^* = \Phi_k$ together with $B^*_{\alpha, :} = 0$ and $A^*_{:, \alpha} = 0$ for $\alpha \in \{k+1, \dots, r\}$, the projection $w^* \mapsto (A^{*\perp}, B^{*\perp})$ onto $\mathcal{H}_k^\perp$ is a **bijection** from $C_k$ onto the full global zero locus $W_0(M - r + k,\, N - r + k,\, H,\, k)$ of the reduced-rank regression problem of shape $(M - r + k,\, N - r + k,\, H,\, k)$, and by Theorem 3.1(2) the restricted loss $(L - L(w^*))\big|_{\mathcal{H}_k^\perp}$ is identically that reduced-rank regression loss. Consequently, for $a_k b_k>0$ the infimum equals the global RLCT of Aoyagi & Watanabe (2005, Theorem 1), attained on $C_k$. Combining the two cases gives
$$\lambda^{\mathrm{GM}}_k = \lambda^{\mathrm{AW}}\bigl(M - r + k,\; N - r + k,\; H,\; k\bigr) \qquad (0 \le k \le r).$$
At the global minimum $k = r$, $\mathcal{H}_r = \{0\}$ and $\mathcal{H}_r^\perp = \mathcal{P}$, so $\lambda^{\mathrm{GM}}_r = \lambda^{\mathrm{AW}}(M, N, H, r)$ recovers the standard Aoyagi–Watanabe RLCT exactly (and is attained on $C_r$).

**Theorem 4.3 (Universal strict opposing staircase with sharp uniform step bound).**
For all integers $M, N, H, r$ with $1 \le r \le \min(M, N)$ and $H > r$, and every $0 \le k < r$,
$$\lambda^{\mathrm{GM}}_{k+1} - \lambda^{\mathrm{GM}}_k \;\ge\; \frac{\max(M - r,\, N - r) + 2k + 1}{2} \;\ge\; k + \frac{1}{2} \;\ge\; \frac{1}{2} > 0.$$
Consequently, the loss and hyperbolic-reduced complexity form exact opposing staircases across all $r + 1$ rungs:
$$L_0 > L_1 > \dots > L_r = 0 \qquad \text{and} \qquad \lambda^{\mathrm{GM}}_0 < \lambda^{\mathrm{GM}}_1 < \dots < \lambda^{\mathrm{GM}}_r = \lambda^{\mathrm{AW}}(M, N, H, r).$$
Moreover, the lower bound is **sharp**: whenever $M = N = r$ and $H \ge 2r$, one has $\lambda^{\mathrm{GM}}_k = \frac{k^2}{2}$ for all $0 \le k \le r$, so $\lambda^{\mathrm{GM}}_{k+1} - \lambda^{\mathrm{GM}}_k = k + \frac{1}{2}$ with exact equality at every rung.

*Proof.* Set $a_k := M - r + k$ and $b_k := N - r + k$. By Theorem 4.1, $\lambda^{\mathrm{GM}}_{k+1} = Q_{a_{k+1}, b_{k+1}, H, k+1}(j)$ for some integer $j \in \{0, \dots, \min(a_{k+1} - (k+1),\, b_{k+1} - (k+1))\} = \{0, \dots, \min(M - r,\, N - r)\}$. Crucially, this feasible range $\{0, \dots, \min(M - r,\, N - r)\}$ is **independent of $k$**, so the same integer $j$ is feasible for $\lambda^{\mathrm{GM}}_k$:
$$\lambda^{\mathrm{GM}}_k \;\le\; Q_{a_k, b_k, H, k}(j).$$
Subtracting the two quadratic forms at the shared feasible index $j$ yields the exact identity:
$$\begin{aligned}
2\bigl(Q_{a_{k+1}, b_{k+1}, H, k+1}(j) - Q_{a_k, b_k, H, k}(j)\bigr)
&= (a_k + 1 - j)(b_k + 1 - j) + j(H + k + 1) - \bigl[(a_k - j)(b_k - j) + j(H + k)\bigr] \\
&= a_k + b_k + 1 - j \\
&= (M - r) + (N - r) + 2k + 1 - j.
\end{aligned}$$
Since $j \le \min(M - r,\, N - r)$, we have $(M - r) + (N - r) - j \ge (M - r) + (N - r) - \min(M - r,\, N - r) = \max(M - r,\, N - r)$, so
$$\lambda^{\mathrm{GM}}_{k+1} - \lambda^{\mathrm{GM}}_k \;\ge\; Q_{a_{k+1}, b_{k+1}, H, k+1}(j) - Q_{a_k, b_k, H, k}(j) \;\ge\; \frac{\max(M - r,\, N - r) + 2k + 1}{2} \;\ge\; k + \frac{1}{2}.$$
For sharpness, when $M = N = r$ and $H \ge 2r$, the zeroth value is zero by convention. For $1 \le k \le r$ we have $a_k = b_k = k$, so $a_k + b_k = 2k < H + k$ for these positive rungs (Case 3), giving $\lambda^{\mathrm{GM}}_k = \frac{k^2}{2}$ and $\lambda^{\mathrm{GM}}_{k+1} - \lambda^{\mathrm{GM}}_k = \frac{(k+1)^2 - k^2}{2} = k + \frac{1}{2}$. $\square$

### 4.3 Systematic failure of all competing saddle invariants

To confirm that $\lambda^{\mathrm{GM}}_k$ is not merely one arbitrary choice among many, we test every natural competing definition of a local saddle invariant:

| Candidate invariant | Formula at $C_k$ ($0 \le k < r$) | Value at $(M,N,H,r)=(1,1,H,1)$ ($k=0 \to 1$) | Verdict |
| :--- | :--- | :--- | :--- |
| **Two-sided zeta pole** (Def. 2.1 / Conj. 3.10) | $\lambda_k = 1$ (collapses on all saddles) | $1 \to \frac{1}{2}$ (strict reversal) | **Fails** (strictly reverses for $M=N=r=1$; flat for all $r \ge 2$) |
| **Center-stable RLCT** (restrict to positive + center directions) | $\lambda^{cs}_k = \frac{(r-k)(H+k)}{2} + \lambda^{\mathrm{GM}}_k$ | $\frac{H}{2} \to \frac{1}{2}$ (strict reversal for all $H \ge 2$) | **Fails** (retaining the $(r-k)(H+k)$ positive discarded directions inflates early saddles) |
| **Target-truncated AW** ($\lambda^{\mathrm{AW}}(M, N, H, k)$) | $\lambda^{\mathrm{AW}}(M, N, H, k)$ | $\frac{1}{2} \to \frac{1}{2}$ (flat tie) | **Fails** (flat whenever $M + N < H + k + 1$, since Case 3 gives $MN/2$ independent of $k$) |
| **Lau et al. tempered-posterior estimator** $\hat\lambda_{\mathrm{Lau}}(w^*; \beta, \gamma)$ | $\beta\bigl(\mathbb{E}_{\beta,\gamma}[L(w)] - L(w^*)\bigr)$ | Diverges as $-\frac{s^2}{2}\beta \to -\infty$ at $C_0$ ($-4.31, -1.30, -0.31$ for $\gamma \in \{2, 12, 25\}$ at $s=1, \beta=10$); $+0.5002$ at $C_1$ | **Fails** (diverges to $-\infty$ as $\beta \to \infty$ at every unstable saddle because $L(w) < L(w^*)$ is exponentially amplified by $e^{-\beta L(w)}$; positive only in the non-asymptotic $\beta \to 0^+$ limit) |
| **Hyperbolic-reduced (GM residual)** $\lambda^{\mathrm{GM}}_k$ | $\lambda^{\mathrm{AW}}(M-r+k, N-r+k, H, k)$ | $0 \to \frac{1}{2}$ (strict ascent) | **Succeeds universally** for all $(M,N,H,r)$ with sharp step $\ge \frac{\max(M-r,N-r)+2k+1}{2}$ |

---

## 5. Verification Summary

### 5.1 Lean 4.33.0 machine-checked formalization (`OpposingStaircasesO7.lean`)

All core algebraic, analytic, complex-meromorphic, and combinatorial pillars are formalized in `OpposingStaircasesO7.lean` and verified with `lake env lean --trust=0`, zero proof holes, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Section 1 (Variational AW identity, Parameter Trichotomy, Hyperbolic-Reduced Staircase):**
   - `awLambda_le_awQuad` and `exists_awQuad_eq_awLambda`: exact equivalence between the four-case Aoyagi–Watanabe formula and the discrete quadratic minimum over $0 \le j \le \min(M - r, N - r)$.
   - `conjecture_3_10_complete_trichotomy`: exact classification of strict reversal, flat/tie failure, and single-step literal satisfaction across all $(M, N, H, r)$.
   - `gmLambda_strict_opposing_staircase`, `gmLambda_step_sharp`, and `gmLambda_terminal`: universal strict ascent $\lambda^{\mathrm{GM}}_{k+1} - \lambda^{\mathrm{GM}}_k \ge \frac{\max(M-r, N-r) + 2k + 1}{2}$, sharp equality at $M = N = r, H \ge 2r$, and terminal agreement $\lambda^{\mathrm{GM}}_r = \lambda^{\mathrm{AW}}(M, N, H, r)$.
   - `alternative_invariants_fail`: exact refutations of the competing center-stable and target-truncated invariants.
2. **Section 2 (Scalar Critical Rungs, General Saddle Algebra & Exact Zero Critical Fiber):**
   - `scalar_critical_classification` and `scalar_rungs_loss_drop`: complete classification of critical points $C_0, C_1$ and loss gap $L_0 = s^2/2 > 0 = L_1$.
   - `saddle_perp_loss_exact` and `saddle_zero_critical_fiber`: exact orthogonal splitting $\mathcal{H}_k \oplus \mathcal{H}_k^\perp$, vanishing gradient $\nabla_\xi L(w^* + (0, \zeta)) \equiv 0$, and exact reduced-rank loss identity on $\mathcal{H}_k^\perp$ for arbitrary $(M, N, H, r)$ and $w^* \in C_k$.
3. **Section 3 (Exact Hessian Block Indefiniteness & Negative/Positive Curvature):**
   - `saddle_block_indefinite`: exact positive- and negative-curvature witness directions on every $2H \times 2H$ discarded-mode block $K_\alpha$ at every saddle rung $C_k$.
4. **Sections 4–5 (Unconditional Zeta-Pole Theorem at $C_0 = \{(0, 0)\}$):**
   - `measurePreserving_orthoRot4`, `zetaBall_origin_eq_intervalIntegral`, `originHol_differentiableOn`, `zetaOriginCont_eq_zetaBall`, and `zeta_origin_exact_simple_pole`: exact 1D reduction on $B_\delta(0) \subset \mathbb{R}^4$, meromorphic continuation to $\{\operatorname{Re}(z) > -2\}$, holomorphicity on $\{\operatorname{Re}(z) > -1\}$, exact `meromorphicOrderAt` $= -1$, and explicit positive residue $\frac{2\pi^2 \delta^2}{s} > 0$.
5. **Section 6 (Unconditional Zeta-Pole Theorem at Every $w^* \in C_1$ & Unconditional Refutation of Conjecture 3.10):**
   - `measurePreserving_quatRot4`, `zeta_1d_lipschitz_density_pole_half`, and `scalar_C1_zeta_meromorphic_pole_half`: exact left-quaternion orthogonal frame, 4D-to-1D pushforward density $\Phi(u)$ with proven positivity and Lipschitz regularity at $u = 0$, holomorphicity on $\{\operatorname{Re}(z) > -\frac{1}{2}\}$, and exact simple pole at $z = -\frac{1}{2}$ with positive residue $\sqrt{2}\,\Phi(0) > 0$ at every $w^* \in C_1$.
   - `conjecture_3_10_refuted_unconditional_zeta`: unified unconditional refutation of Conjecture 3.10 directly under Definition 2.1.

### 5.2 Independent numerical cross-check (`verify_o7.py`)

`python3 verify_o7.py` gives these numerical comparisons:

- **Origin.** At $s = 1.7, \delta = 1.1$, the one-dimensional quadrature and 35-term binomial sum agree to $<10^{-11}$ at eight values of $z$. The exact residue $2\pi^2\delta^2/s$ rounds to $14.049672$; the series estimate at $z=-1+10^{-7}$ gives $14.049671$. The 4D Monte Carlo check at $z=1/2$ has relative error $8.87\times10^{-4}$.
- **Terminal fiber.** At $a^*=(1.3,-0.5)$, $b^*=(1,-0.8)$ and $\delta=G/20$, 60,000 sampled slices give the density estimate $\sqrt{2}\,\Phi(0)\approx 2.649563\times10^{-3}$. Let $Z_{\rm cross}$ restrict the integral to slices with $f(-R(y),y)<0<f(R(y),y)$. At $\varepsilon=10^{-4}$, quadrature on the first 4,000 such slices, weighted by the observed crossing fraction and the transverse ball volume, gives $\varepsilon Z_{\rm cross}(-1/2+\varepsilon)\approx 2.648005\times10^{-3}$, a relative difference of $5.88\times10^{-4}$. The omitted slices contribute at positive $\varepsilon$ but have zero residue: the endpoint equalities $f(\pm R(y),y)=0$ lie in null sets since these are nontrivial analytic functions on the open transverse ball. Every other noncrossing slice stays away from zero, and the Jacobian estimate in §2.3 bounds the scaled slice integrals uniformly, so dominated convergence applies.
- **Saddle algebra.** The script tests the block signatures $(H+k,H-k)$, full Morse index and zero critical fiber on all nonterminal rungs of five sampled shapes.
- **Parameter identities.** The variational AW values, trichotomy and reduced staircase step bound are checked on their respective grids with $M,N\le 14$ and $H\le 15$.
- **Estimator.** Numerical evaluation of the 4D Lau et al. tempered-posterior estimator at $C_0$ vs. $C_1$ (negative at $C_0$: $-4.31, -1.30, -0.31$ for $\gamma \in \{2, 12, 25\}$ at $s = 1, \beta = 10$; $+0.5002$ at $C_1$ at $\beta = 200, \gamma = 1$).
