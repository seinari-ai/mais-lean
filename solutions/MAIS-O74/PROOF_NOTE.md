# MAIS-O74 — Eyring–Kramers Prefactor for a Singular Well and Morse Gate(s)

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O74.md) · [A7, §3.2, Conjecture 3.5](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A7/MAIS-A7.tex#L264) · [Lean](MAIS_O74.lean) · [Numerics](verify_o74.py)

---

## Executive Summary

We resolve **MAIS-O74** (`MAIS-A7`, Conjecture 3.5) in full generality and establish four main results:

1. **Unconditional real-analytic well-mass expansion and exact two-term logarithmic refinement (Theorem 1).** For every real-analytic $L \colon \mathbb{T}^d \to [0, \infty)$ with zero set $W_0 = K_A \sqcup K_B$ (two disjoint compact connected components), Hironaka's resolution of singularities and Mellin analysis of the Igusa local zeta function $\zeta_A(z) = \int_{U_A} L(w)^z \, dw$ unconditionally yield the sublevel-volume and Gibbs-mass asymptotics with quantitative remainders:
   $$V_A(s) = a_A s^{\lambda_A} \bigl(\log \tfrac1s\bigr)^{m_A - 1} \bigl(1 + R_V(s)\bigr), \qquad M_A(\varepsilon) = a_A \Gamma(\lambda_A + 1)\, \varepsilon^{\lambda_A} \bigl(\log \tfrac1\varepsilon\bigr)^{m_A - 1} \bigl(1 + R_M(\varepsilon)\bigr),$$
   where $(\lambda_A, m_A)$ equals the component RLCT datum $\bigl(\min_{w \in K_A} \lambda(w),\, \max\{m(w) : w \in K_A, \lambda(w) = \lambda_A\}\bigr)$, $a_A = c_{\mathrm{res}} / \bigl(\lambda_A (m_A - 1)!\bigr) > 0$ is given explicitly by the leading Laurent coefficient $c_{\mathrm{res}} = \lim_{z \to -\lambda_A} (z + \lambda_A)^{m_A} \zeta_A(z)$, and the remainder satisfies $R_M(\varepsilon) = O\bigl((\log \tfrac1\varepsilon)^{-1}\bigr)$ for $m_A \ge 2$ and $R_M(\varepsilon) = O(\varepsilon^{\delta_A/2})$ ($\delta_A > 0$ rational) for $m_A = 1$. When $m_A \ge 2$, the exact next-order logarithmic term is explicit via the digamma function $\psi = \Gamma'/\Gamma$:
   $$M_A(\varepsilon) = a_A \Gamma(\lambda_A + 1)\, \varepsilon^{\lambda_A} \bigl(\log \tfrac1\varepsilon\bigr)^{m_A - 1} \left[ 1 + \frac{\tilde b_A / a_A - (m_A - 1)\psi(\lambda_A + 1)}{\log(1/\varepsilon)} + O\!\left(\frac{1}{(\log(1/\varepsilon))^2}\right) \right].$$

2. **Full solution to MAIS-O74 with sharp $O(\varepsilon)$ capacity error and full-component uniformity (Theorem 2).** Under the unique-Morse-gate condition at communication height $h > 0$ (saddle $z^*$ with Hessian $H_{z^*} = \nabla^2 L(z^*)$ and unique negative eigenvalue $-\mu_- < 0$), for any fixed closed neighborhood $T \subset U_B$ of $K_B$ (in particular $B_\rho$ for small $\rho > 0$) and uniformly for $x$ in every compact subset $Q \subset U_A$ (the connected component of $\{L < h\}$ containing $K_A$, containing $\operatorname{int}(\mathcal{B}_A \cap \{L < h\})$ and including positive-level local minima inside $U_A$),
   $$\mathbb{E}_x[\tau_T] = C\, \varepsilon^{\lambda_A - d/2} \bigl(\log \tfrac1\varepsilon\bigr)^{m_A - 1} e^{h/\varepsilon} \bigl(1 + R(\varepsilon)\bigr), \qquad C = \frac{a_A\, \Gamma(\lambda_A + 1)\, \sqrt{|\det H_{z^*}|}}{\mu_-\, (2\pi)^{d/2 - 1}},$$
   where the capacity satisfies the **sharp** expansion $\operatorname{cap}_\varepsilon(A^*, B) = c_{z^*} \varepsilon^{d/2} e^{-h/\varepsilon}\bigl(1 + O(\varepsilon)\bigr)$ (proved via Schur-complement reduction, odd-parity cancellation of linear metric distortion, and conical-ray anchoring at scale $r(\varepsilon) = K\sqrt{\varepsilon \log(1/\varepsilon)}$), and the transition-time remainder satisfies $R(\varepsilon) = O\bigl((\log \tfrac1\varepsilon)^{-1}\bigr)$ if $m_A \ge 2$ and $R(\varepsilon) = O(\varepsilon^\gamma)$ ($\gamma > 0$) if $m_A = 1$.

3. **General multi-gate Morse-saddle networks (Theorem 3).** Extending beyond a single saddle to an arbitrary finite network $\mathcal{G} = (V, E, c)$ of nondegenerate index-one saddles $\{z_e^*\}_{e \in E}$ at height $h$ connecting the strict sublevel components $\mathcal{U}_1, \dots, \mathcal{U}_M$ of $\{L < h\}$ in the critical component $C_0$ of $\{L \le h\}$ ($\mathcal{U}_1 = U_A$, $\mathcal{U}_M = U_B$), the capacity satisfies
   $$\operatorname{cap}_\varepsilon(A^*, B) = C_{\mathrm{eff}}(\mathcal{G}; 1, M)\, \varepsilon^{d/2} e^{-h/\varepsilon}\bigl(1 + O(\varepsilon)\bigr), \qquad C_{\mathrm{eff}}(\mathcal{G}; 1, M) := \min_{\substack{V_1 = 1,\ V_M = 0}} \sum_{e = \{u, v\} \in E} c_e (V_u - V_v)^2,$$
   where $c_e = \mu_{-,e} (2\pi)^{d/2 - 1} / \sqrt{|\det H_{z_e^*}|}$. In particular, $N$ parallel Morse gates yield $C_{\mathrm{eff}} = \sum_{j=1}^N c_j$, $N$ Morse gates in series yield $C_{\mathrm{eff}} = \bigl(\sum_{j=1}^N c_j^{-1}\bigr)^{-1}$, and Theorem 2 holds verbatim with $c_{z^*}$ replaced by $C_{\mathrm{eff}}(\mathcal{G}; 1, M)$.

4. **Exact monomial-well closed form and global real-analytic torus benchmarks (Theorem 4).** For the monomial target $P(x) = \gamma \prod_{i=1}^d |x_i|^{2k_i}$ on $[-\delta, \delta]^d$, an exact hypoexponential tail identity yields $\lambda = 1/(2k^*)$, $m = \#\{i : k_i = k^*\}$, and $a(\delta)$ in closed form. Globally on $\mathbb{T}^2$, the explicit real-analytic monomial-crossing potential
   $$L_{\mathrm{mon}}(x_1, x_2) = (1 - \cos x_1)(1 - \cos x_2)(2 + \cos x_1 + \cos x_2)\Bigl(1 + \tfrac14(1 + \cos x_1) + \tfrac14(1 + \sin x_2)\Bigr)$$
   realizes $K_A = (\{0\} \times \mathbb{T}) \cup (\mathbb{T} \times \{0\})$ ($L_{\mathrm{mon}} \sim \frac74 x_1^2 x_2^2$ at $(0,0)$), $K_B = \{(\pi, \pi)\}$, exact communication height $h = 2$, unique Morse saddle $z^* = (\pi, -\pi/2)$ with diagonal Hessian $\operatorname{diag}(3/2, -7/2)$, and exact prefactor $C = 2\sqrt{3\pi}/7$ (zero transcendental equations). Removing the tilt gives the 4-parallel-gate benchmark $L_0$ with $C_{\mathrm{eff}} = 8$ and $C_0 = \sqrt{\pi}/8$.

### Relation to Prior Work

The potential-theoretic framework is due to Bovier–Eckhoff–Gayrard–Klein [BEGK04] (restricted there to isolated nondegenerate minima), the singular equilibrium theory to Watanabe [W09], semianalytic topology to Bierstone–Milman [BM88], and degenerate Witten Laplacian / normal-form analyses to Berglund–Gentz [BG10], Assal–Bony–Michel [ABM25], and Delande [Del26] (*Ann. Henri Poincaré*, 2026). The recent unrefereed preprint of Wang and Zhu (`arXiv:2611.14603v1`, November 2026) directly proves the single-Morse-gate formula with $(1 + o(1))$ error under a standing sublevel-volume hypothesis `(1.8)`. The present work independently verifies and closes every step of that proof while removing the standing hypothesis `(1.8)` unconditionally in the real-analytic category, upgrading the capacity error from $o(1)$ to sharp $O(\varepsilon)$, deriving the quantitative transition-time remainder and exact two-term digamma expansion, resolving the multi-gate Morse-saddle network problem left open in Wang–Zhu Section 3, providing explicit algebraic global monomial-crossing benchmarks, and machine-checking the integral and algebraic identities in Lean 4.33.0.

---

## 1. Setting and Notation

Let $\mathbb{T}^d = (\mathbb{R}/2\pi \mathbb{Z})^d$ ($d \ge 1$) carry the flat Euclidean metric and volume element $dw$, and let $L \colon \mathbb{T}^d \to [0, \infty)$ be real-analytic with zero set

$$W_0 := L^{-1}(0) = K_A \sqcup K_B,$$

where $K_A, K_B \subset \mathbb{T}^d$ are nonempty, disjoint, compact, connected subsets (possibly positive-dimensional and singular). The overdamped Langevin diffusion at temperature $\varepsilon > 0$ solves

$$dX_t = -\nabla L(X_t)\, dt + \sqrt{2\varepsilon}\, dB_t, \qquad \mathcal{L}_\varepsilon = \varepsilon \Delta - \nabla L \cdot \nabla = \varepsilon w_\varepsilon^{-1} \operatorname{div}(w_\varepsilon \nabla \cdot),$$

with unnormalized Gibbs weight $w_\varepsilon(w) := e^{-L(w)/\varepsilon}$ and invariant probability measure $\pi_\varepsilon(dw) = Z_\varepsilon^{-1} w_\varepsilon(w)\, dw$.

Let $\mathcal{P} := \{\gamma \in C([0,1]; \mathbb{T}^d) : \gamma(0) \in K_A,\ \gamma(1) \in K_B\}$ and define the **communication height**

$$h := \inf_{\gamma \in \mathcal{P}} \max_{t \in [0,1]} L(\gamma(t)) > 0.$$

Positivity of $h$ follows immediately by separating $K_A$ and $K_B$ by disjoint open neighborhoods whose compact complement carries a strictly positive minimum of $L$. Let $U_A$ and $U_B$ denote the connected components of $\{L < h\}$ containing $K_A$ and $K_B$, respectively; they are disjoint by the definition of $h$. Let $\mathcal{P}_h := \{\gamma \in \mathcal{P} : \max_{t \in [0,1]} L(\gamma(t)) = h\}$. By semianalytic topology (Lemma 3.1 below), $\mathcal{P}_h \neq \emptyset$.

For disjoint smooth closed sets $A, B \subset \mathbb{T}^d$, define the unnormalized Dirichlet form and capacity

$$\mathcal{E}_\varepsilon(f, g) := \varepsilon \int_{\mathbb{T}^d} \nabla f \cdot \nabla g\, w_\varepsilon\, dw, \qquad \operatorname{cap}_\varepsilon(A, B) := \inf\bigl\{\mathcal{E}_\varepsilon(f, f) : f \in H^1(\mathbb{T}^d),\ f|_A = 1,\ f|_B = 0\bigr\}.$$

Strict convexity and $H^1$-coercivity yield a unique minimizer (the equilibrium potential) $q_{A,B} \in H^1(\mathbb{T}^d)$ with $0 \le q_{A,B} \le 1$, satisfying $\mathcal{L}_\varepsilon q_{A,B} = 0$ on $\mathbb{T}^d \setminus (A \cup B)$ and $q_{A,B} \in C^\infty(\mathbb{T}^d \setminus (A \cup B))$.

For any closed neighborhood $T \subset U_B$ of $K_B$ (in particular $B_\rho := \{w \in \mathbb{T}^d : \operatorname{dist}(w, K_B) \le \rho\}$ for sufficiently small $\rho > 0$), let $\tau_T := \inf\{t \ge 0 : X_t \in T\}$.

---

## 2. Theorem 1: Unconditional Real-Analytic Volume, Igusa Zeta Residue, and Gibbs Mass

**Theorem 1 (Unconditional real-analytic well-mass and two-term digamma expansion).** Let $L \colon \mathbb{T}^d \to [0, \infty)$ be real-analytic with $L^{-1}(0) = K_A \sqcup K_B$. Fix any open neighborhood $U_A'$ of $K_A$ with $\overline{U_A'} \cap W_0 = K_A$, and set $V_A(s) := \operatorname{Vol}\{w \in U_A' : L(w) < s\}$ and $M_A(\varepsilon) := \int_{U_A'} e^{-L(w)/\varepsilon}\, dw$.

1. *(Automatic volume law and component RLCT identification)* There exist a rational $\lambda_A \in \mathbb{Q}_{>0}$, an integer $m_A \in \{1, \dots, d\}$, and a constant $a_A > 0$, all independent of $U_A'$, such that
   $$(\lambda_A, m_A) = \bigl(\min_{w \in K_A} \lambda(w),\ \max\{m(w) : w \in K_A,\ \lambda(w) = \lambda_A\}\bigr),$$
   where $(\lambda(w), m(w))$ is the local learning coefficient and multiplicity at $w$, and as $s \downarrow 0$,
   $$V_A(s) = s^{\lambda_A} \sum_{j=0}^{m_A - 1} a_{A, j} \bigl(\log \tfrac1s\bigr)^j + O\bigl(s^{\lambda_A + \delta_A} (\log \tfrac1s)^{d - 1}\bigr)$$
   with $a_A := a_{A, m_A - 1} > 0$ and an explicit rational gap $\delta_A > 0$.
2. *(Exact Igusa zeta residue formula)* The Igusa local zeta function $\zeta_A(z) := \int_{U_A'} L(w)^z\, dw$ (holomorphic for $\operatorname{Re} z > 0$) admits a meromorphic continuation to $\mathbb{C}$ whose poles lie in $\mathbb{Q}_{< 0}$. Its rightmost pole is at $z = -\lambda_A$ of order $m_A$, with leading Laurent coefficient
   $$c_{\mathrm{res}} := \lim_{z \to -\lambda_A} (z + \lambda_A)^{m_A} \zeta_A(z) = \lambda_A\, (m_A - 1)!\, a_A > 0.$$
3. *(Gibbs mass and two-term digamma refinement)* Setting $c_A := a_A \Gamma(\lambda_A + 1) = \frac{\Gamma(\lambda_A)}{(m_A - 1)!} c_{\mathrm{res}}$,
   $$M_A(\varepsilon) = c_A\, \varepsilon^{\lambda_A} \bigl(\log \tfrac1\varepsilon\bigr)^{m_A - 1} \bigl(1 + R_M(\varepsilon)\bigr),$$
   where $R_M(\varepsilon) = O(\varepsilon^{\delta_A / 2})$ when $m_A = 1$, and when $m_A \ge 2$ (writing $\tilde b_A := a_{A, m_A - 2}$ and $\psi = \Gamma'/\Gamma$),
   $$M_A(\varepsilon) = c_A\, \varepsilon^{\lambda_A} \bigl(\log \tfrac1\varepsilon\bigr)^{m_A - 1} \left[ 1 + \frac{\tilde b_A / a_A - (m_A - 1)\psi(\lambda_A + 1)}{\log(1/\varepsilon)} + O\!\left(\frac{1}{(\log(1/\varepsilon))^2}\right) \right].$$

### Proof of Theorem 1

**Step 1 (Hironaka resolution of singularities along $K_A$).** Since $K_A$ is compact and $L$ is real-analytic and nonnegative with $L^{-1}(0) \cap \overline{U_A'} = K_A$, Hironaka's real-analytic resolution of singularities (Bierstone–Milman 1997; Atiyah 1970; Watanabe [W09, Theorem 2.3]) provides a proper real-analytic resolution $g\colon Y\to U_A'$ that is an isomorphism over $U_A'\setminus K_A$. Properness makes $g^{-1}(K_A)$ compact. Cover it by finitely many coordinate charts $(W_\alpha,u)$ centered on this preimage, absorbing the positive analytic unit into one coordinate with positive exponent by a local analytic root. In these coordinates

$$(L \circ g)(u) = u_1^{2k_{\alpha, 1}} \cdots u_d^{2k_{\alpha, d}}, \qquad |\det Dg(u)| = b_\alpha(u)\, |u_1|^{h_{\alpha, 1}} \cdots |u_d|^{h_{\alpha, d}},$$

with integers $k_{\alpha, i}, h_{\alpha, i} \ge 0$ (not all $k_{\alpha, i} = 0$) and strictly positive real-analytic $b_\alpha(u) > 0$. Choose a smooth nonnegative partition of unity $\{\rho_\alpha\}$ on a neighborhood of $g^{-1}(K_A)$ positive at the respective chart centers and subordinate to $\{W_\alpha\}$, with $\sum_\alpha \rho_\alpha \equiv 1$ near $g^{-1}(K_A)$ and $\operatorname{supp}(\rho_\alpha) \subset [-\delta_\alpha, \delta_\alpha]^d \subset W_\alpha$. Outside the region where the cutoffs sum to one, compactness and isolation of the zeros give $L \ge c_0 > 0$, contributing zero to $V_A(s)$ for $s < c_0$ and $O(e^{-c_0/\varepsilon})$ to $M_A(\varepsilon)$.

**Step 2 (Exact local zeta continuation and inverse Mellin expansion per chart).** For each chart $\alpha$ and each coordinate $i$ with $k_{\alpha, i} \ge 1$, define the ratio $\lambda_{\alpha, i} := (h_{\alpha, i} + 1)/(2 k_{\alpha, i}) \in \mathbb{Q}_{>0}$. Let $\lambda_\alpha := \min_{k_{\alpha, i} \ge 1} \lambda_{\alpha, i}$ and let $I_\alpha := \{i : k_{\alpha, i} \ge 1,\ \lambda_{\alpha, i} = \lambda_\alpha\}$ with cardinality $m_\alpha := |I_\alpha| \in \{1, \dots, d\}$. Write $f_\alpha=b_\alpha\rho_\alpha$. Taylor-expand successively in each coordinate with $k_{\alpha,i}>0$, applying each next expansion to all coefficients and remainders. In each such variable we integrate a monomial or retain a factor $u_i^{N+1}$ times a smooth function. Thus the remainders gain integrability in every variable left unexpanded in a term, while the monomial integrations give possible poles $-(h_{\alpha,i}+1+n)/(2k_{\alpha,i})$, $n\ge0$. Letting $N$ increase gives meromorphic continuation to the plane and, at the first candidate pole,

$$\zeta_\alpha(z) := \int_{W_\alpha} \rho_\alpha(u)\, (u^{2k_\alpha})^z\, b_\alpha(u) |u^{h_\alpha}|\, du = \frac{c_{\mathrm{res}, \alpha}}{(z + \lambda_\alpha)^{m_\alpha}} + \sum_{j=1}^{m_\alpha - 1} \frac{c_{\alpha, j}}{(z + \lambda_\alpha)^j} + H_\alpha(z),$$

where $H_\alpha$ is holomorphic to the right of the next distinct candidate pole. The leading coefficient is

$$c_{\mathrm{res}, \alpha} = \left(\prod_{i \in I_\alpha} \frac{1}{k_{\alpha, i}}\right) \int_{\{u_i = 0,\, i \in I_\alpha\}} \rho_\alpha(0, u')\, b_\alpha(0, u') \prod_{i \notin I_\alpha} |u_i|^{h_{\alpha, i} - 2 k_{\alpha, i} \lambda_\alpha}\, du' \ge 0,$$

with strict positivity whenever $\rho_\alpha$ does not vanish identically on the minimal-RLCT stratum $\{u_i = 0 : i \in I_\alpha\}$. This holds by the choice of cutoffs. All exponents on the remaining coordinates exceed $-1$.

Summing over the finite cover $\{\alpha\}$, set $\lambda_A := \min_\alpha \lambda_\alpha$ and $m_A := \max\{\,m_\alpha : \lambda_\alpha = \lambda_A,\ c_{\mathrm{res}, \alpha} > 0\,\}$. Because each chart contributes a nonnegative leading coefficient at $(\lambda_A, m_A)$ and the partition of unity sums to $1$ on $g^{-1}(K_A)$, no cancellation can occur: $c_{\mathrm{res}} = \sum_{(\lambda_\alpha, m_\alpha) = (\lambda_A, m_A)} c_{\mathrm{res}, \alpha} > 0$. By compactness of $K_A$, this global minimum of $\lambda$ and maximum of $m$ agrees with the pointwise component datum $(\min_{w \in K_A} \lambda(w), \max_{w \in K_A, \lambda(w)=\lambda_A} m(w))$.

For contour shifts we need vertical decay of the **full** $\zeta_\alpha$. Split into orthants, write $x_i=|u_i|$ and $a_i=2k_{\alpha,i}z+h_{\alpha,i}$. Integrating by parts $N$ times in each variable with $k_{\alpha,i}>0$ replaces $x_i^{a_i}$ by $(-1)^N x_i^{a_i+N}/\prod_{j=1}^N(a_i+j)$ and differentiates the smooth amplitude $N$ times in that variable. The outer boundary terms vanish by compact support, the inner ones initially for $\Re z>0$. By continuation the formula holds wherever the new integral converges, away from the denominator zeros. On any fixed vertical strip take $N$ arbitrarily large so the integral is uniformly bounded and the denominators give rapid decay as $|\Im z|\to\infty$. This estimate applies before subtraction of principal parts.

**Step 3 (Volume and Gibbs-mass asymptotics).** For each cutoff chart, Mellin inversion of the indicator $L<s$ gives $V_\alpha(s)=(2\pi i)^{-1}\int_{\Re z=\sigma} s^{-z}(-\zeta_\alpha(z)/z)\,dz$ for $-\lambda_A<\sigma<0$. Positive level sets have volume zero in these charts. Choose $\delta_A$ to be half the gap from $\lambda_A$ to the next larger candidate exponent over the finite cover. Shift to $\Re z=-\lambda_A-\delta_A$; this line lies strictly inside the pole gap. The decay estimate bounds the shifted integrals by $O(s^{\lambda_A+\delta_A})$. For small $s$ the cutoffs account for the entire sublevel volume, and the residues give

$$V_A(s) = s^{\lambda_A} \sum_{j=0}^{m_A - 1} a_{A, j} \bigl(\log \tfrac1s\bigr)^j + O\bigl(s^{\lambda_A + \delta_A} (\log \tfrac1s)^{d - 1}\bigr),$$

where the leading coefficient satisfies $c_{\mathrm{res}} = \int_0^1 s^z \, d(a_A s^{\lambda_A} (\log \frac1s)^{m_A - 1}) \cdot (z + \lambda_A)^{m_A}\big|_{z \to -\lambda_A} = \lambda_A (m_A - 1)! a_A$ (the Lean theorem `igusa_residue_to_gibbs_mass` verifies the resulting identity $a_A \Gamma(\lambda_A + 1) = \frac{\Gamma(\lambda_A)}{(m_A - 1)!} c_{\mathrm{res}}$).

For the Gibbs mass, Tonelli's theorem gives $M_A(\varepsilon) = \varepsilon^{-1} \int_0^\infty e^{-s/\varepsilon} V_A(s)\, ds = \int_0^\infty e^{-u} V_A(\varepsilon u)\, du$. Splitting the integral at $u = s_0 / \varepsilon$ (the tail is $\le \operatorname{Vol}(U_A') e^{-s_0/\varepsilon}$), substituting the exact expansion of $V_A(\varepsilon u)$, and expanding $(\log \frac{1}{\varepsilon u})^j = (\log \frac1\varepsilon - \log u)^j$ gives, for $r := m_A - 1 \ge 1$,

$$\int_0^\infty e^{-u} u^{\lambda_A} \Bigl[ a_A \bigl(\log \tfrac1\varepsilon - \log u\bigr)^r + \tilde b_A \bigl(\log \tfrac1\varepsilon - \log u\bigr)^{r-1} \Bigr]\, du$$
$$= \Gamma(\lambda_A + 1) a_A \bigl(\log \tfrac1\varepsilon\bigr)^r \left[ 1 + \frac{\tilde b_A / a_A - r\, \psi(\lambda_A + 1)}{\log(1/\varepsilon)} + O\!\left(\frac{1}{(\log(1/\varepsilon))^2}\right) \right],$$

using $\int_0^\infty e^{-u} u^{\lambda_A} \log u\, du = \Gamma'(\lambda_A + 1) = \Gamma(\lambda_A + 1)\psi(\lambda_A + 1)$. When $m_A = 1$ ($r = 0$), the error integral is $O\bigl(\varepsilon^{\lambda_A + \delta_A} (\log \frac1\varepsilon)^{d-1}\bigr) = O(\varepsilon^{\lambda_A + \delta_A / 2})$. Independence of $U_A'$ follows because $(U_A' \setminus \widetilde{U}_A) \cup (\widetilde{U}_A \setminus U_A')$ lies at positive distance from $W_0$, so its Gibbs mass is $O(e^{-c/\varepsilon})$. $\square$

---

## 3. Theorem 2: Unique Morse Gate with Sharp $O(\varepsilon)$ Capacity Error

### 3.1 Gate Topology and Analytic Morse Coordinates

Recall [BEGK04, Definition 1.1]: a **level cut** is a set $G \subset \{L = h\}$ meeting $\gamma([0,1])$ for every $\gamma \in \mathcal{P}_h$, and a **gate** is an inclusion-minimal level cut.

**Lemma 3.1 (Semianalytic topology and existence of optimal paths).** On the compact real-analytic torus $\mathbb{T}^d$:
1. Every bounded semianalytic set (in particular every compact semianalytic set $X$ and every open sublevel set $\{L < h\} \cap C_0$) has finitely many connected components, each semianalytic and path-connected (and compact when $X$ is compact), and every compact semianalytic set is locally path-connected ([BM88, Cor. 2.7–2.8, Thm. 6.10]).
2. $\mathcal{P}_h \neq \emptyset$: there exists a continuous path $\gamma \colon [0, 1] \to \{L \le h\}$ from $K_A$ to $K_B$.

*Proof.* (1) is a direct consequence of [BM88] via the real-analytic embedding $\mathbb{T}^d \hookrightarrow \mathbb{R}^{2d}$. For (2), let $X_n$ be the connected component of $\{L \le h + 1/n\}$ containing $K_A$; by the definition of $h$, $K_B \subset X_n$ for every $n \ge 1$. The nested compact connected sets $X_1 \supset X_2 \supset \cdots$ have compact connected intersection $X_\infty := \bigcap_{n \ge 1} X_n \subset \{L \le h\}$ containing $K_A \cup K_B$, which by (1) lies in a single path-connected component of $\{L \le h\}$, yielding $\gamma \in \mathcal{P}_h$. $\square$

**Assumption 3.2 (Unique Morse gate).** There is a nondegenerate index-one critical point $z^*$ of $L$ at height $h$ ($L(z^*) = h$, $\nabla L(z^*) = 0$, and $H_{z^*} := \nabla^2 L(z^*)$ has one negative eigenvalue $-\mu_- < 0$ and $d - 1$ positive eigenvalues forming the positive-definite block $H_+$ in an orthonormal eigenframe) such that $\{z^*\}$ is a level cut in $\{L = h\}$ and there exists an optimal path $\tilde\gamma \in \mathcal{P}_h$ with $\tilde\gamma([0, 1]) \cap \{L = h\} = \{z^*\}$. In particular, every level cut must meet $\tilde\gamma$ at $z^*$, so $\{z^*\}$ is the unique gate in $\{L = h\}$.

**From the conjecture to Assumption 3.2.** Interpret the single critical pass as uniqueness of the critical point at height $h$. In fact it suffices that $z^*$ be the unique critical point of $L$ at height $h$ on $\bigcup_{\gamma \in \mathcal{P}_h} \gamma([0, 1])$; other critical points at this level off that union are harmless. Fix any $\gamma \in \mathcal{P}_h$ (Lemma 3.1(2)) and flow its entire image by the negative gradient flow $\phi_t$ for one fixed time $t > 0$, setting $\tilde\gamma(s) := \phi_t(\gamma(s))$. The endpoints lie in the zero set $W_0$ (where $\nabla L = 0$) and stay fixed. Since $\frac{d}{dt} L(\phi_t(x)) = -\|\nabla L(\phi_t(x))\|^2$, every regular point at height $h$ drops strictly below $h$, all lower points stay below $h$, and all critical points are fixed. By the definition of the communication height $h$ and compactness, $\tilde\gamma \in \mathcal{P}_h$ must still attain $h$. Its level-$h$ intersection is therefore exactly $\{z^*\}$, and the original path $\gamma$ passed through $z^*$ as well. Thus $\{z^*\}$ meets every optimal path and $\tilde\gamma([0, 1]) \cap \{L = h\} = \{z^*\}$, verifying Assumption 3.2.

Using the first and last visit times of $\tilde\gamma$ at $z^*$,
$$s_- := \min\{s \in [0, 1] : \tilde\gamma(s) = z^*\}, \qquad s_+ := \max\{s \in [0, 1] : \tilde\gamma(s) = z^*\},$$
we have $0 < s_- \le s_+ < 1$ (since $L(\tilde\gamma(0)) = L(\tilde\gamma(1)) = 0 < h = L(z^*)$). On $[0, s_-)$, $\tilde\gamma(s) \neq z^*$, so $\tilde\gamma([0, s_-)) \subset \{L < h\}$ is connected and starts at $\tilde\gamma(0) \in K_A \subset U_A$; hence $\tilde\gamma([0, s_-)) \subset U_A$ and letting $s \uparrow s_-$ gives $z^* = \tilde\gamma(s_-) \in \overline{U_A} \setminus U_A = \partial U_A$. Likewise, $\tilde\gamma((s_+, 1]) \subset \{L < h\}$ is connected and ends at $\tilde\gamma(1) \in K_B \subset U_B$, so $\tilde\gamma((s_+, 1]) \subset U_B$ and letting $s \downarrow s_+$ gives $z^* = \tilde\gamma(s_+) \in \overline{U_B} \setminus U_B = \partial U_B$. Thus $z^* \in \partial U_A \cap \partial U_B$. In orthonormal coordinates centered at $z^*$ with $H_{z^*} = \operatorname{diag}(-\mu_-, H_+)$, the analytic Morse lemma (via $T(x) = (H^{-1} A(x))^{1/2}$ from Taylor's integral formula $L(x) - h = \frac12 x^\top A(x) x$) yields a local real-analytic diffeomorphism $w = \Phi(s, y)$ with $\Phi(0, 0) = z^*$, $D\Phi(0, 0) = I$, and

$$L(\Phi(s, y)) = h - \frac12 \mu_- s^2 + \frac12 y^\top H_+ y.$$

The two local descending lobes $L_\pm := \Phi(\{y^\top H_+ y < \mu_- s^2,\ \pm s > 0\})$ are connected components of $\{L < h\}$ inside the Morse neighborhood; for $s \uparrow s_-$ we have $\tilde\gamma(s) \in U_A \cap (L_- \sqcup L_+)$ and for $s \downarrow s_+$ we have $\tilde\gamma(s) \in U_B \cap (L_- \sqcup L_+)$. Because $U_A \cap U_B = \emptyset$ (as $h > 0$), the two lobes lie in $U_A$ and $U_B$ respectively; orienting $s$ gives $L_- \subset U_A$ and $L_+ \subset U_B$. In these coordinates, for $\tilde f = f \circ \Phi$,

$$\mathcal{E}_{\varepsilon, \Phi(E)}(f, f) = \varepsilon \int_E (\nabla \tilde f)^\top G(s, y) (\nabla \tilde f)\, e^{-L(\Phi(s, y))/\varepsilon}\, ds\, dy, \qquad G := |\det D\Phi|\, (D\Phi)^{-1} (D\Phi)^{-\top},$$

with $G(0, 0) = I$ and $G$ real-analytic near $(0, 0)$.

### 3.2 Anchored Energy Estimate and Conical-Ray Propagation

**Lemma 3.3 (Anchored oscillation bound, cf. Wang–Zhu Lemma 2.7).** Let $D \subset \mathbb{T}^d \setminus B$ be a smooth connected domain with $\max_{\overline{D}} L \le b$, $D_0 \Subset D$, and $S \subset A \cap D$ measurable with $|S| > 0$. Then for $q = q_{A,B}$ and small $\varepsilon$,

$$\|1 - q\|_{L^2(D)} \le C_D \bigl(1 + |S|^{-1/2}\bigr) \bigl(\varepsilon^{-1} e^{b/\varepsilon} \operatorname{cap}_\varepsilon(A, B)\bigr)^{1/2}, \qquad \sup_{D_0}(1 - q) \le C_{D, D_0} \varepsilon^{-d/2} \bigl(1 + |S|^{-1/2}\bigr) \bigl(\varepsilon^{-1} e^{b/\varepsilon} \operatorname{cap}_\varepsilon(A, B)\bigr)^{1/2}.$$

The same holds for $q$ on $D \subset \mathbb{T}^d \setminus A$ anchored on $S_B \subset B \cap D$, and for $|q - \bar q_D|$ on any smooth connected domain $D \subset \mathbb{T}^d \setminus (A \cup B)$ (replacing $1 + |S|^{-1/2}$ by $1$ via the mean-zero Poincaré inequality).

*Proof.* The $L^2$ bound follows from the mean-zero Poincaré inequality on $D$ and $\int_D |\nabla q|^2 \le \varepsilon^{-1} e^{b/\varepsilon} \operatorname{cap}_\varepsilon(A, B)$. Since $v = 1 - q$ (or $(q - \bar q_D)_\pm$) is a nonnegative weak subsolution of $\operatorname{div}(w_\varepsilon \nabla v) \ge 0$ in $D$, rescaling to $B_2$ via $\hat v(\xi) = v(y + \varepsilon \xi)$ yields uniformly elliptic coefficients $a_{\varepsilon, y}(\xi) = e^{-(L(y+\varepsilon \xi) - L(y))/\varepsilon} \in [e^{-2\|\nabla L\|_\infty}, e^{2\|\nabla L\|_\infty}]$, and Moser iteration gives $\sup_{B_\varepsilon(y)} v \le C \varepsilon^{-d/2} \|v\|_{L^2(B_{2\varepsilon}(y))}$. $\square$

**Lemma 3.4 (Conical-ray anchoring down to scale $r(\varepsilon) = K\sqrt{\varepsilon \log(1/\varepsilon)}$).** In dimension one omit the stable coordinates, their eigenvalue conditions and their tails throughout. Fix $r_0 > 0$ small inside the Morse chart and choose $0<\beta<1/2$ with $\lambda_{\max}(H_+) \beta^2 < \mu_- / 8$. Suppose $\operatorname{cap}_\varepsilon(A^*, B) \le C_0 \varepsilon^{d/2} e^{-h/\varepsilon}$ and let $F_{r, \pm} := \Phi(\{\pm r\} \times B_{\beta r}^{d-1})$. The fixed anchoring patches are $P_{r_0,\pm}:=\Phi(\{\pm r_0\}\times\overline B_{2\beta r_0}^{d-1})$, compactly contained in the corresponding descending lobes. Norms of chart functions on these faces use the flat face coordinates before applying $\Phi$. For any $p \ge 1$, choosing $K > 0$ sufficiently large (depending only on $d, \mu_-, p$) and setting $r = r(\varepsilon) := K\sqrt{\varepsilon \log(1/\varepsilon)}$ yields

$$\sup_{w \in F_{r(\varepsilon), -}} (1 - q_{A^*, B}(w)) + \sup_{w \in F_{r(\varepsilon), +}} q_{A^*, B}(w) = O(\varepsilon^p).$$

*Proof.* Consider the truncated cone $\mathcal{K}_r := \{(-\rho, \rho \theta) : \rho \in [r/2, r_0],\ \theta \in B_{2\beta}^{d-1}\} \subset C_{r_0}$ (for $d = 1$, $[-r_0, -r/2]$). Everywhere on $\mathcal{K}_r$, $L(\Phi(-\rho, \rho\theta)) - h \le -\frac12 \mu_- \rho^2 + 2\lambda_{\max}(H_+)\beta^2 \rho^2 < -\frac14 \mu_- \rho^2 \le -\frac{1}{16}\mu_- r^2$. For $v := (1 - q_{A^*, B}) \circ \Phi$, integrating along each ray $t \in [\rho, r_0] \mapsto (-t, t\theta)$ gives $v(-\rho, \rho\theta) = v(-r_0, r_0\theta) - \int_\rho^{r_0} \frac{d}{dt} v(-t, t\theta)\, dt$. Squaring, applying Cauchy–Schwarz with weight $t^{d-1}$, and integrating against the Jacobian $\rho^{d-1}\, d\rho\, d\theta$ yields

$$\|v\|_{L^2(\mathcal{K}_r)}^2 \le \frac{2 r_0}{d} \|v\|_{L^2(P_{r_0,-})}^2 + \frac{2(1 + 4\beta^2) r_0^d}{d} \left(\int_{r/2}^{r_0} t^{-(d-1)}\, dt\right) \|\nabla v\|_{L^2(\mathcal{K}_r)}^2.$$

On the fixed face $P_{r_0,-} \Subset U_A$, Lemma 3.3 gives $\sup_{P_{r_0,-}} |v| \le C \varepsilon^{-N} e^{-\delta_{r_0}/(2\varepsilon)}$. On $\mathcal{K}_r$, $\|\nabla v\|_{L^2(\mathcal{K}_r)}^2 \le C \varepsilon^{-1} e^{(h - \frac{1}{16}\mu_- r^2)/\varepsilon} \operatorname{cap}_\varepsilon(A^*, B) \le C \varepsilon^{d/2 - 1} e^{-\frac{1}{16}\mu_- r^2/\varepsilon}$, while $\int_{r/2}^{r_0} t^{-(d-1)}\, dt \le C r^{-d}$. Since every $w \in F_{r(\varepsilon), -}$ has $B_{2\varepsilon}(w) \subset \Phi(\mathcal{K}_r)$ for small $\varepsilon$ by local bi-Lipschitz continuity and $\varepsilon=o(r)$, the local Moser $L^2 \to L^\infty$ estimate from Lemma 3.3 gives

$$\sup_{F_{r(\varepsilon), -}} (1 - q) \le C \varepsilon^{-d/2} \|v\|_{L^2(\mathcal{K}_r)} \le C \varepsilon^{-N'} e^{-\delta_{r_0}/(2\varepsilon)} + C \varepsilon^{\mu_- K^2 / 32 - d/2 - 1/2} = O(\varepsilon^p)$$

for $\mu_- K^2 / 32 \ge d/2 + 1/2 + p$. The identical argument on the positive cone bounds $\sup_{F_{r(\varepsilon), +}} q$. $\square$

### 3.3 Sharp $O(\varepsilon)$ Morse-Saddle Capacity Theorem

**Proposition 3.5 (Sharp Morse-saddle capacity for arbitrary analytic singular wells).** Under Assumption 3.2, for any fixed smooth closed neighborhoods $A^* \subset U_A$ of $K_A$ and $B \subset U_B$ of $K_B$,

$$\operatorname{cap}_\varepsilon(A^*, B) = c_{z^*}\, \varepsilon^{d/2} e^{-h/\varepsilon}\bigl(1 + O(\varepsilon)\bigr), \qquad c_{z^*} := \frac{\mu_-\, (2\pi)^{d/2 - 1}}{\sqrt{|\det H_{z^*}|}}.$$

*Proof.* Fix $r_0 > 0$ small, $R > 1$ with $\lambda_{\min}(H_+) R^2 > 4\mu_-$, and boxes $C_{r_0} = [-r_0, r_0] \times \overline B_{Rr_0}^{d-1}$, $D_{r_0} = \Phi(C_{r_0})$, $C_{r_0}^{\mathrm{out}} = (-2r_0, 2r_0) \times B_{2Rr_0}^{d-1}$. Take the outer box disjoint from $A^*\cup B$. Define the closed end faces at height at most $h$ by $E_{r_0,\pm}=\Phi(\{(\pm r_0,y): y^\top H_+y\le\mu_- r_0^2\})$. Each point joins its face center at level at most $h$ by radial contraction, and the center joins the corresponding well in $\{L<h\}$. For anchoring we use the smaller patches $P_{r_0,\pm}\subset E_{r_0,\pm}$ strictly below $h$. By Lemma 3.1(1), $S_{r_0} := \{L \le h\} \setminus \operatorname{int} D_{r_0}$ decomposes into finitely many compact path-connected components $S_{r_0, j}$. Because $\{z^*\}$ is a level cut and $S_{r_0}$ misses the lateral boundary of $D_{r_0}$ (where $L - h \ge \frac12(\lambda_{\min}(H_+)R^2 - \mu_-) r_0^2 > 0$), no component $S_{r_0, j}$ can meet both $A^* \cup E_{r_0, -}$ and $B \cup E_{r_0, +}$. Let $F_1$ be the union of components meeting $A^* \cup E_{r_0, -}$ and $F_0 = S_{r_0} \setminus F_1 \supset B \cup E_{r_0, +}$. Pick $v \in C^\infty(\mathbb{T}^d; [0, 1])$ equal to $1$ near $F_1$ and $0$ near $F_0$, and a fixed cutoff $\chi \in C_c^\infty(\Phi(C_{r_0}^{\mathrm{out}}); [0, 1])$ equal to $1$ near $D_{r_0}$.

*Upper bound.* Set $r = r(\varepsilon) := K\sqrt{\varepsilon \log(1/\varepsilon)} < r_0$ and define the 1D optimal profile $g_\varepsilon(s)$ equal to $1$ for $s \le -r$, $0$ for $s \ge r$, and $I_r^{-1} \int_s^r e^{-\mu_- t^2/(2\varepsilon)}\, dt$ on $(-r, r)$, where $I_r := \int_{-r}^r e^{-\mu_- t^2/(2\varepsilon)}\, dt$. Set $f_\varepsilon := v + \chi(g_\varepsilon \circ s - v)$ inside $\Phi(C_{r_0}^{\mathrm{out}})$ and $f_\varepsilon := v$ outside.
- *Outside $D_{r_0}$:* On $C_{r_0}^{\mathrm{out}} \setminus C_{r_0}$, any point with $L \le h$ has $|s| \ge r_0 > r$, so $g_\varepsilon(s) \in \{0, 1\}$ agrees with $v$ nearby: shrinking $y$ to zero and then reducing $|s|$ to $r_0$ connects the point to its labeled face in $S_{r_0}$. Hence $\mathcal{E}_{\varepsilon, \mathbb{T}^d \setminus D_{r_0}}(f_\varepsilon, f_\varepsilon) \le C_{r_0} \varepsilon^{-1} e^{-(h + \eta_{r_0})/\varepsilon}$.
- *On $D_{r_0} \setminus D_{r(\varepsilon)}$:* Here $\chi \equiv 1$ so $\tilde f_\varepsilon(s, y) = g_\varepsilon(s)$, whose gradient vanishes for $|s| \ge r(\varepsilon)$. On $\{|s| < r(\varepsilon),\ |y| \ge R r(\varepsilon)\}$, integrating $e^{-y^\top H_+ y / (2\varepsilon)}$ over $|y| \ge R r(\varepsilon)$ contributes $O(e^{-\frac14 \lambda_{\min}(H_+) R^2 K^2 \log(1/\varepsilon)}) = O(\varepsilon^2)$ relative to $c_{z^*} \varepsilon^{d/2} e^{-h/\varepsilon}$ for large $K$. Indeed, bound one half of the Gaussian exponent on the tail and integrate the other half over the entire stable space. Increase $K$ to obtain the same relative estimate at the smaller radius $\beta r(\varepsilon)$ below.
- *On $D_{r(\varepsilon)}$:* Here $(\nabla \tilde f_\varepsilon)^\top G (\nabla \tilde f_\varepsilon) = G_{ss}(s, y) |g_\varepsilon'(s)|^2$. Expand $G_{ss}(s, y) = 1 + g_s s + g_y \cdot y + R_2(s, y)$ with $|R_2(s, y)| \le C(s^2 + |y|^2)$. Because $|g_\varepsilon'(s)|^2 e^{\mu_- s^2/(2\varepsilon)} e^{-y^\top H_+ y / (2\varepsilon)}$ is even in $s$ and even in $y$ on the centered box $[-r, r] \times B_{Rr}^{d-1}$, the linear terms $g_s s$ and $g_y \cdot y$ **integrate identically to zero** (Lean: `odd_interval_integral_zero`). The quadratic remainder integrates to $O(\varepsilon)$ relative, and the Gaussian truncation tails at scale $r(\varepsilon)$ are $O(\varepsilon^2)$ for large $K$. Evaluating the exact Gaussian ratio (Lean: `morse_capacity_prefactor`) yields $\operatorname{cap}_\varepsilon(A^*, B) \le c_{z^*} \varepsilon^{d/2} e^{-h/\varepsilon}(1 + C\varepsilon)$.

*Lower bound.* On the inner box $\widehat{C}_{r(\varepsilon)} = [-r(\varepsilon), r(\varepsilon)] \times B_{\beta r(\varepsilon)}^{d-1}$, write $G = \begin{pmatrix} G_{ss} & G_{sy} \\ G_{ys} & G_{yy} \end{pmatrix}$ and form its Schur complement $S_{ss}(s, y) := G_{ss}(s, y) - G_{sy}(s, y) G_{yy}(s, y)^{-1} G_{ys}(s, y)$. Pointwise, $(\nabla \tilde q)^\top G (\nabla \tilde q) \ge S_{ss}(s, y) |\partial_s \tilde q|^2$ (Lean: `schur_complement_lower_bound`). Since $G(0,0) = I$, $G_{sy}(s, y) = O(|s| + |y|)$, so $G_{sy} G_{yy}^{-1} G_{ys} = O(s^2 + |y|^2)$ and therefore $S_{ss}(s, y)^{-1} = 1 - g_s s - g_y \cdot y + \tilde R_2(s, y)$ with $|\tilde R_2(s, y)| \le C(s^2 + |y|^2)$. For each $|y| \le \beta r(\varepsilon)$, weighted Cauchy–Schwarz in $s \in [-r, r]$ gives

$$\int_{-r}^r S_{ss}(s, y) |\partial_s \tilde q(s, y)|^2 e^{\mu_- s^2/(2\varepsilon)}\, ds \ge \frac{\bigl[\tilde q(-r, y) - \tilde q(r, y)\bigr]^2}{J_\varepsilon(y)}, \qquad J_\varepsilon(y) := \int_{-r}^r S_{ss}(s, y)^{-1} e^{-\mu_- s^2/(2\varepsilon)}\, ds.$$

By oddness of $-g_s s$ on $[-r, r]$, $J_\varepsilon(y) = I_r \bigl(1 - g_y \cdot y + O(\varepsilon + |y|^2)\bigr)$, and hence for small $\varepsilon$,

$$J_\varepsilon(y)^{-1} \ge I_r^{-1} \bigl(1 + g_y \cdot y - C(\varepsilon + |y|^2)\bigr).$$

By Lemma 3.4 (with $p = 2$), $\tilde q(-r, y) - \tilde q(r, y) \ge 1 - O(\varepsilon^2)$ uniformly on $|y| \le \beta r(\varepsilon)$. Integrating against $e^{-y^\top H_+ y / (2\varepsilon)}$ over $|y| \le \beta r(\varepsilon)$, the linear term $g_y \cdot y$ again integrates identically to zero by oddness, the $O(\varepsilon + |y|^2)$ term gives $O(\varepsilon)$ relative, and the Gaussian tail is $O(\varepsilon^2)$ for large $K$. Thus $\operatorname{cap}_\varepsilon(A^*, B) \ge c_{z^*} \varepsilon^{d/2} e^{-h/\varepsilon}(1 - C\varepsilon)$. $\square$

### 3.4 Pointwise Transition Law and Full-Component Uniformity

**Theorem 2 (Singular-well Eyring–Kramers formula — full resolution of MAIS-O74).** Let $L \colon \mathbb{T}^d \to [0, \infty)$ be real-analytic with $W_0 = K_A \sqcup K_B$ satisfying Assumption 3.2. Let $T \subset U_B$ be any closed neighborhood of $K_B$ (in particular $B_\rho$ for sufficiently small $\rho > 0$). Then uniformly for $x$ in every nonempty compact subset $Q \subset U_A$,

$$\mathbb{E}_x[\tau_T] = C\, \varepsilon^{\lambda_A - d/2} \bigl(\log \tfrac1\varepsilon\bigr)^{m_A - 1} e^{h/\varepsilon} \bigl(1 + R(\varepsilon)\bigr), \qquad C = \frac{a_A\, \Gamma(\lambda_A + 1)\, \sqrt{|\det H_{z^*}|}}{\mu_-\, (2\pi)^{d/2 - 1}},$$

where $R(\varepsilon) = O\bigl((\log \frac1\varepsilon)^{-1}\bigr)$ if $m_A \ge 2$ (refined to $O\bigl((\log \frac1\varepsilon)^{-2}\bigr)$ by including the digamma correction of Theorem 1(3)), and $R(\varepsilon) = O(\varepsilon^\gamma)$ for an explicit $\gamma > 0$ if $m_A = 1$.

*Proof.* Fix smooth closed neighborhoods $A^* \subset U_A$ of $K_A$ and $B \subset U_B$ of $K_B$. For any compact $Q \subset U_A$, choose connected smooth domains $A^* \cup Q \subset D \Subset D' \Subset U_A$ with $b := \max_{\overline{D'}} L < h$. By Lemma 3.3 and Proposition 3.5, $\sup_D(1 - q_{A^*, B}) = O(\varepsilon^{-N} e^{-(h-b)/(2\varepsilon)})$, giving $\operatorname{cap}_\varepsilon(D, B) = (1 + O(e^{-c/\varepsilon})) \operatorname{cap}_\varepsilon(A^*, B)$. For $x \in Q$ and $A_{\varepsilon, x} := \overline{B_{\varepsilon^2}(x)} \subset D$, monotonicity bounds $\operatorname{cap}_\varepsilon(A_{\varepsilon, x}, B) \le \operatorname{cap}_\varepsilon(D, B)$; applying Lemma 3.3 to $q_x := q_{A_{\varepsilon, x}, B}$ on $D'$ with anchor $A_{\varepsilon, x}$ (volume $\omega_d \varepsilon^{2d}$) gives $\sup_D(1 - q_x) = O(\varepsilon^{-N'} e^{-(h-b)/(2\varepsilon)})$ uniformly in $x \in Q$, hence $\operatorname{cap}_\varepsilon(A_{\varepsilon, x}, B) = (1 + O(e^{-c/\varepsilon})) \operatorname{cap}_\varepsilon(A^*, B)$ uniformly in $x \in Q$.

Because $L \ge c_1 > 0$ on the compact complement $\mathbb{T}^d \setminus (D \cup \operatorname{int} B)$ (every positive-level trap outside $U_A \cup U_B$, regardless of its surrounding barrier height, is exponentially suppressed by $e^{-L/\varepsilon} \le e^{-c_1/\varepsilon}$), we obtain $\int_{\mathbb{T}^d \setminus B} q_x w_\varepsilon\, dw = M_A(\varepsilon) + O(e^{-c_2/\varepsilon})$ uniformly in $x \in Q$. By the equilibrium-measure identity for $u_\varepsilon(x) := \mathbb{E}_x[\tau_B]$ (the unique classical solution of $-\mathcal{L}_\varepsilon u_\varepsilon = 1$ on $\Omega = \mathbb{T}^d \setminus B$, $u_\varepsilon|_{\partial B} = 0$),

$$\int_{\partial A_{\varepsilon, x}} u_\varepsilon(y)\, \hat\nu_x(dy) = \frac{\int_\Omega q_x w_\varepsilon\, dw}{\operatorname{cap}_\varepsilon(A_{\varepsilon, x}, B)},$$

where $\hat\nu_x := \nu_x / \operatorname{cap}_\varepsilon(A_{\varepsilon, x}, B)$ is a probability measure on $\partial A_{\varepsilon, x}$. Lifting $u_\varepsilon$ by one auxiliary variable $W_{\varepsilon, x}(y, t) := u_\varepsilon(x + \varepsilon y) + \frac12 \varepsilon t^2$ turns $-\mathcal{L}_\varepsilon u_\varepsilon = 1$ into the homogeneous elliptic equation $(\Delta_y + \partial_t^2 - \nabla L(x + \varepsilon y) \cdot \nabla_y) W_{\varepsilon, x} = 0$ on $B_8^{d+1}$ with uniformly bounded drift. Harnack's inequality and De Giorgi–Nash–Moser Hölder continuity yield $|u_\varepsilon(y) - u_\varepsilon(x)| \le C \varepsilon^\alpha u_\varepsilon(x)$ for $y \in \overline{B_{\varepsilon^2}(x)}$ uniformly on $Q$, for an explicit $\alpha \in (0, 1)$ depending only on $d, \|\nabla L\|_\infty$. Combining this with Theorem 1 and Proposition 3.5 proves the asymptotic for $B$, with quantitative remainder $O(\max(\varepsilon^\alpha, \varepsilon, |R_M(\varepsilon)|))$. Finally, sandwiching any closed neighborhood $T \subset U_B$ of $K_B$ between smooth neighborhoods $B_- \subset \operatorname{int} T \subset T \subset \operatorname{int} B_+ \subset U_B$ and applying Lemma 3.3 on $U_B$ shows $\operatorname{cap}_\varepsilon(A^*, B_\pm) = (1 + O(e^{-c/\varepsilon})) \operatorname{cap}_\varepsilon(A^*, B)$, so $\tau_{B_+} \le \tau_T \le \tau_{B_-}$ transfers the exact asymptotic to $\tau_T$. $\square$

**Remark 3.6 (Uniformity domain and clarification of the `MAIS-A7` basin remark).** Since $L$ decreases along gradient flow, every $x \in \mathcal{B}_A \cap \{L < h\}$ connects to $K_A$ within $\{L < h\}$, so $\mathcal{B}_A \cap \{L < h\} \subset U_A$. In fact, Theorem 2 holds uniformly on **every** compact $Q \subset U_A$, including neighborhoods of positive-level local minima $w_1 \in U_A$ (with $0 < L(w_1) < h$). Contrary to the parenthetical remark in `MAIS-A7` Problem 3.4, a positive-level local minimum inside $U_A$ cannot alter the exit exponent or prefactor when $L(K_A) = 0$: choosing a smooth domain $D' \Subset U_A$ containing $A^* \cup \{w_1\}$ with $b := \max_{\overline{D'}} L < h$, the proof of Theorem 2 shows that trajectories starting at $w_1$ hit any fixed smooth neighborhood $A^* \subset U_A$ of $K_A$ before reaching $B$ with probability $q_{A^*, B}(w_1) = 1 - O(\varepsilon^{-N} e^{-(h-b)/(2\varepsilon)})$, and $\mathbb{E}_{w_1}[\tau_T]$ satisfies the same asymptotic as starting near $K_A$. (A different exit exponent only occurs for a local minimum lying *outside* $U_A$, or when $L(K_A) > 0$.) Test 1 of `verify_o74.py` confirms this directly to 6+ digits.

---

## 4. Theorem 3: General Multi-Gate Morse-Saddle Networks

The single-gate proof extends directly to an arbitrary finite network of competing nondegenerate index-one saddles at height $h$—resolving the multi-gate open problem noted in Wang–Zhu (Section 3) in both parallel and arbitrary series–parallel / multigraph topologies.

Let $C_0$ be the connected component of $\{L \le h\}$ containing $K_A \cup K_B$. By Lemma 3.1(1), $\{L < h\} \cap C_0$ is semianalytic and decomposes into finitely many connected components $\mathcal{U}_1, \dots, \mathcal{U}_M$, ordered with $\mathcal{U}_1 = U_A$ (containing $K_A$) and $\mathcal{U}_M = U_B$ (containing $K_B$).

**Assumption 4.1 (Finite Morse-saddle network).** Either:
- **(Parallel case)** There is a finite level cut $\mathcal{S} = \{z_1^*, \dots, z_N^*\} \subset \partial U_A \cap \partial U_B$ consisting of nondegenerate index-one critical points at height $h$ whose two descending lobes lie in $U_A$ and $U_B$ respectively (then we set $M = 2$, $V = \{1, 2\}$ with $N$ parallel edges connecting $1$ and $2$, and as in Proposition 3.5 no component of $S_{r_0}$ meets both $A^* \cup \bigcup_e E_{r_0, e, -}$ and $B \cup \bigcup_e E_{r_0, e, +}$); or
- **(General network case)** There is a finite set $\mathcal{S} = \{z_1^*, \dots, z_N^*\} \subset \{L = h\} \cap C_0$ of nondegenerate index-one critical points such that no connected component of $C_0 \setminus \mathcal{S}$ meets two distinct components $\mathcal{U}_i \neq \mathcal{U}_j$ (in particular, this holds automatically whenever $\{w \in C_0 : L(w) = h,\ \nabla L(w) = 0\} = \mathcal{S}$, by flowing any curve in $C_0 \setminus \mathcal{S}$ along the negative gradient flow $\phi_t$ for small $t > 0$ into $\{L < h\}$).

At each saddle $z_e^* \in \mathcal{S}$ ($e \in E := \{1, \dots, N\}$), its two local descending lobes lie in components $\mathcal{U}_{u(e)}$ and $\mathcal{U}_{v(e)}$ ($u(e), v(e) \in \{1, \dots, M\}$). Assign edge conductance

$$c_e := \frac{\mu_{-, e}\, (2\pi)^{d/2 - 1}}{\sqrt{|\det H_{z_e^*}|}} > 0,$$

forming the finite weighted multigraph $\mathcal{G} = (\{1, \dots, M\}, E, c)$ with **effective conductance**

$$C_{\mathrm{eff}}(\mathcal{G}; 1, M) := \min\left\{ \sum_{e \in E} c_e \bigl(V_{u(e)} - V_{v(e)}\bigr)^2 : V \in \mathbb{R}^M,\ V_1 = 1,\ V_M = 0 \right\}.$$

In the network case take an optimal path and split it at its visits to the finitely many saddles, deleting loops between repeated visits to the same saddle. This can be done successively by skipping from the first to the last visit of each saddle still present. Between consecutive saddles the path lies in one component of $C_0\setminus\mathcal S$ and near either endpoint joins the corresponding strict lobe by shrinking $y$ at fixed nonzero $s$. Assumption 4.1 gives the same vertex label at the two ends; the initial and terminal pieces carry labels $1,M$. Hence, as also in the parallel case, vertices $1$ and $M$ lie in the same connected component of $\mathcal{G}$, so $C_{\mathrm{eff}}(\mathcal{G}; 1, M) > 0$ and the minimum is uniquely attained on that component by the discrete harmonic potential $V^* \in [0, 1]^M$.

**Theorem 3 (Multi-gate Morse-saddle network Eyring–Kramers law).** Let $L \colon \mathbb{T}^d \to [0, \infty)$ be real-analytic with $W_0 = K_A \sqcup K_B$ satisfying Assumption 4.1. Then:
1. For any fixed smooth closed neighborhoods $A^* \subset U_A$ and $B \subset U_B$,
   $$\operatorname{cap}_\varepsilon(A^*, B) = C_{\mathrm{eff}}(\mathcal{G}; 1, M)\, \varepsilon^{d/2} e^{-h/\varepsilon}\bigl(1 + O(\varepsilon)\bigr).$$
2. For any closed neighborhood $T \subset U_B$ of $K_B$ and uniformly for $x$ in every compact $Q \subset U_A$,
   $$\mathbb{E}_x[\tau_T] = \frac{a_A\, \Gamma(\lambda_A + 1)}{C_{\mathrm{eff}}(\mathcal{G}; 1, M)}\, \varepsilon^{\lambda_A - d/2} \bigl(\log \tfrac1\varepsilon\bigr)^{m_A - 1} e^{h/\varepsilon}\bigl(1 + R(\varepsilon)\bigr),$$
   with the same quantitative remainder rates as Theorem 2. In particular:
   - For $N$ parallel Morse saddles between $U_A$ and $U_B$, $C_{\mathrm{eff}} = \sum_{j=1}^N c_j$ (Lean: `parallel_gates_conductance`).
   - For $N$ Morse saddles in series separated by $N - 1$ intermediate sublevel components, $C_{\mathrm{eff}} = \bigl(\sum_{j=1}^N c_j^{-1}\bigr)^{-1}$ (Lean: `series_gates_lower_bound`, `series_gates_attained`).

*Proof.* Choose pairwise disjoint Morse boxes $D_{r_0, e} = \Phi_e(C_{r_0, e})$ around each $z_e^*$ ($e \in E$). Label the finitely many compact components of $S_{r_0}:=C_0\setminus\bigcup_e\operatorname{int}D_{r_0,e}$ as follows. In the general network case each meets at most one $\mathcal U_i$ by Assumption 4.1; give it voltage $V_i^*$ if it meets that component and zero otherwise. Every end face carries its lobe's voltage by radial contraction. In the parallel case use the two cut labels of Proposition 3.5: assign one to components meeting $A^*$ or a negative end face and zero to all others. A connection to $B$ or a positive face from a component labeled one would bypass the entire cut. Give every other component of $\{L\le h\}$ outside $C_0$ voltage zero.
- *Upper bound:* Choose a smooth exterior function with the assigned constant values on disjoint fixed neighborhoods of these compact components. Inside each box $D_{r_0, e}$, glue the 1D optimal profile $V_{v(e)}^* + (V_{u(e)}^* - V_{v(e)}^*) g_{\varepsilon, e}(s)$ at scale $r(\varepsilon) = K\sqrt{\varepsilon \log(1/\varepsilon)}$. Exactly as in Proposition 3.5, exterior energy is $O(\varepsilon^{-1}e^{-(h+\eta_{r_0})/\varepsilon})$, each box $D_{r(\varepsilon), e}$ contributes $c_e (V_{u(e)}^* - V_{v(e)}^*)^2 \varepsilon^{d/2} e^{-h/\varepsilon}(1 + O(\varepsilon))$, and summing over $e \in E$ gives $\operatorname{cap}_\varepsilon(A^*, B) \le C_{\mathrm{eff}}(\mathcal{G}; 1, M) \varepsilon^{d/2} e^{-h/\varepsilon}(1 + C\varepsilon)$.
- *Lower bound:* Let $q := q_{A^*, B}$. On every intermediate component $\mathcal{U}_i$ ($2 \le i \le M-1$), choose a connected smooth domain $D_i \Subset D_i' \Subset \mathcal{U}_i$ containing all fixed anchoring patches $P_{r_0, e, \pm} \subset \mathcal{U}_i$, and set $V_i(\varepsilon) := |D_i'|^{-1} \int_{D_i'} q\, dw \in [0, 1]$, together with $V_1(\varepsilon) := 1$ and $V_M(\varepsilon) := 0$. Applying the mean-zero branch of Lemma 3.3 on $D_i'$ and conical-ray propagation (Lemma 3.4) inside each descending cone of $z_e^*$ yields
  $$\sup_{F_{r(\varepsilon), e, -}} |q - V_{u(e)}(\varepsilon)| + \sup_{F_{r(\varepsilon), e, +}} |q - V_{v(e)}(\varepsilon)| = O(\varepsilon^2)$$
  for every $e \in E$. Summing the Schur-complement + odd-parity lower bound of Proposition 3.5 over the pairwise disjoint inner boxes $\widehat{D}_{r(\varepsilon), e}$ ($e \in E$) gives
  $$\operatorname{cap}_\varepsilon(A^*, B) \ge (1 - C\varepsilon)\, \varepsilon^{d/2} e^{-h/\varepsilon} \sum_{e \in E} c_e \bigl(|V_{u(e)}(\varepsilon) - V_{v(e)}(\varepsilon)| - O(\varepsilon^2)\bigr)_+^2.$$
  By Cauchy–Schwarz, $\bigl(|a| - \delta\bigr)_+^2 \ge a^2 - 2\delta |a| \ge (1 - \varepsilon) a^2 - \varepsilon^{-1} \delta^2$, and $\sum_{e \in E} c_e (V_{u(e)}(\varepsilon) - V_{v(e)}(\varepsilon))^2 \ge C_{\mathrm{eff}}(\mathcal{G}; 1, M)$ by definition of $C_{\mathrm{eff}}$. Since $\varepsilon^{-1} \delta^2 = O(\varepsilon^3)$, we obtain $\operatorname{cap}_\varepsilon(A^*, B) \ge C_{\mathrm{eff}}(\mathcal{G}; 1, M) \varepsilon^{d/2} e^{-h/\varepsilon}(1 - C'\varepsilon)$.
- *Transition time:* Every intermediate component $\mathcal{U}_2, \dots, \mathcal{U}_{M-1}$ avoids $W_0 = K_A \sqcup K_B$, so $\min_{\overline{\mathcal{U}_i}} L > 0$ and its Gibbs mass is $O(e^{-c/\varepsilon})$. Theorem 2's pointwise reduction (which uses only the capacity asymptotic) then completes the proof. $\square$

---

## 5. Theorem 4: Monomial Wells and Global Real-Analytic Benchmarks

### 5.1 Exact Hypoexponential Closed Form for Monomial Wells

**Proposition 5.1 (Monomial normal form $\prod_{i=1}^d |x_i|^{2k_i}$).** Let $P(x) = \gamma \prod_{i=1}^d |x_i|^{2k_i}$ on $[-\delta, \delta]^d$ with $\gamma, \delta > 0$, integers $k_i \ge 0$ not all zero, $k^* := \max_i k_i \ge 1$, $m := \#\{i : k_i = k^*\}$, and $K := \sum_{i=1}^d k_i$. Under $x_i = \pm \delta e^{-t_i}$, the variables $t_i \sim \operatorname{Exp}(1)$ are i.i.d. under normalized Lebesgue measure on $[-\delta, \delta]^d$, yielding the exact tail identity

$$V(s) := \operatorname{Vol}\bigl\{x \in [-\delta, \delta]^d : P(x) < s\bigr\} = (2\delta)^d\, \mathbb{P}\!\left(\sum_{i=1}^d 2 k_i E_i > \log\frac{\gamma \delta^{2K}}{s}\right), \qquad E_i \stackrel{\text{i.i.d.}}{\sim} \operatorname{Exp}(1).$$

Inverting the rational Laplace transform $\mathbb{E}[e^{-z \sum 2k_i E_i}] = \prod_{i=1}^d (1 + 2 k_i z)^{-1}$ by partial fractions around its rightmost pole $z = -1/(2 k^*)$ (of multiplicity $m$) yields $\lambda = 1/(2 k^*)$, multiplicity $m$, and exact leading volume coefficient

$$a(\delta) = \frac{2^d\, \gamma^{-1/(2k^*)}}{(m - 1)!\, (2 k^*)^{m - 1}} \prod_{i : k_i < k^*} \frac{\delta^{1 - k_i / k^*}}{1 - k_i / k^*}.$$

In particular:
- When $m = d$ (all $k_i = k^*$), $a(\delta) = \frac{2^d \gamma^{-1/(2k^*)}}{(d - 1)! (2 k^*)^{d - 1}}$ is **independent of $\delta$**, and for $d = 2, k_1 = k_2 = 1, \gamma = 1$, exact quadrant integration gives $V(s) = 2\sqrt{s}\log(1/s) + 4\sqrt{s}(1 + 2\log\delta)$ for $0 < s < \delta^4$ (Lean: `monomial_2d_quadrant_volume`).
- When $m < d$, $a(\delta) \to 0$ as $\delta \downarrow 0$, demonstrating that while $(\lambda_A, m_A)$ is read off the most degenerate point, the global constant $a_A$ is an integral over the entire minimal-$\lambda$ stratum (as given explicitly in Step 2 of Theorem 1).

### 5.2 Global Real-Analytic Monomial-Crossing Torus Benchmarks (Zero Transcendental Equations)

Define on $\mathbb{T}^2$:

$$L_0(x_1, x_2) := (1 - \cos x_1)(1 - \cos x_2)(2 + \cos x_1 + \cos x_2),$$
$$L_{\mathrm{mon}}(x_1, x_2) := L_0(x_1, x_2)\Bigl(1 + \tfrac14(1 + \cos x_1) + \tfrac14(1 + \sin x_2)\Bigr).$$

**Theorem 4 (Exact global monomial-crossing benchmarks, machine-checked in `MAIS_O74.lean`).**
1. Both $L_0$ and $L_{\mathrm{mon}}$ are nonnegative real-analytic functions on $\mathbb{T}^2$ with exact zero set $W_0 = K_A \sqcup K_B$, where $K_A = (\{0\} \times \mathbb{T}) \cup (\mathbb{T} \times \{0\})$ and $K_B = \{(\pi, \pi)\}$ (`Lmon_eq_zero_iff`).
2. Near $(0, 0)$, $L_0(x_1, x_2) = x_1^2 x_2^2(1 + O(|x|^2))$ and $L_{\mathrm{mon}}(x_1, x_2) = \frac74 x_1^2 x_2^2(1 + O(|x|))$, while away from $(0,0)$ along $K_A$ both vanish quadratically ($\lambda = 1/2, m = 1$, contributing $O(\sqrt{s})$). Hence $\lambda_A = 1/2$, $m_A = 2$, $a_{A, 0} = 2$ ($c_{A, 0} = \sqrt{\pi}$), and $a_{A, \mathrm{mon}} = 4/\sqrt{7}$ ($c_{A, \mathrm{mon}} = 2\sqrt{\pi/7}$).
3. On the separating curve $\Gamma := \{\cos x_1 + \cos x_2 = -1\}$ separating $K_A$ from $K_B$, $L_0(x_1, x_2) = 2 - \cos x_1(\cos x_1 + 1) \ge 2$ (`L0_separating_curve_bound`), with equality **if and only if** $(x_1, x_2) \in \{(\pi, \pm \pi/2), (\pm \pi/2, \pi)\}$. For $L_{\mathrm{mon}}$, $L_{\mathrm{mon}}|_{\Gamma} \ge 2$ with equality **if and only if** $(x_1, x_2) = z^* := (\pi, -\pi/2)$ (`Lmon_separating_curve_unique`).
4. Along the path $\gamma_*(t) = (\pi, -\pi t)$ ($t \in [0, 1]$) from $(\pi, 0) \in K_A$ to $(\pi, \pi) \in K_B$, $L_{\mathrm{mon}}(\gamma_*(t)) \le 2$ with equality **if and only if** $t = 1/2$ (`Lmon_attaining_path_unique`). Thus $h = 2$, $\{z^*\}$ is the unique gate of $L_{\mathrm{mon}}$, and the four points $\{(\pi, \pm\pi/2), (\pm\pi/2, \pi)\}$ form the unique 4-parallel-gate set of $L_0$.
5. At $z^* = (\pi, -\pi/2)$, $\nabla L_{\mathrm{mon}}(z^*) = 0$ and $\nabla^2 L_{\mathrm{mon}}(z^*) = \operatorname{diag}(3/2, -7/2)$ (`Lmon_saddle_grad_and_hessian`), giving $\mu_- = 7/2$, $|\det H_{z^*}| = 21/4$, $c_{z^*} = \sqrt{7/3}$, and by Theorem 2 (`Lmon_exact_prefactor`):
   $$\mathbb{E}_x[\tau_{B_\rho}] = \frac{2\sqrt{3\pi}}{7}\, \varepsilon^{-1/2} \log\!\left(\frac1\varepsilon\right) e^{2/\varepsilon} \left(1 + O\!\left(\frac{1}{\log(1/\varepsilon)}\right)\right).$$
   For $L_0$, each of the four saddles has Hessian eigenvalues $\{+1, -4\}$ ($c_j = 2$), giving $C_{\mathrm{eff}} = 8$ and by Theorem 3 (`L0_four_gate_exact_prefactor`):
   $$\mathbb{E}_x[\tau_{B_\rho}] = \frac{\sqrt{\pi}}{8}\, \varepsilon^{-1/2} \log\!\left(\frac1\varepsilon\right) e^{2/\varepsilon} \left(1 + O\!\left(\frac{1}{\log(1/\varepsilon)}\right)\right).$$

---

## 6. Verification Summary

### 6.1 Lean 4.33.0 Formalization (`MAIS_O74.lean`)

[MAIS_O74.lean](MAIS_O74.lean) contains 26 named theorem declarations. Lean 4.33.0 + Mathlib checks the algebra, integrals, network inequalities and benchmark identities; the note supplies the topology, diffusion estimates and asymptotic arguments. The following 21 selected results have explicit `#print axioms` queries, reporting axioms from `[propext, Classical.choice, Quot.sound]`:
- *Morse Gaussian capacity & $O(\varepsilon)$ remainder mechanics:* `morse_unstable_integral`, `morse_stable_integral_prod`, `morse_capacity_prefactor`, `schur_complement_lower_bound`, `odd_interval_integral_zero`.
- *Igusa residue, classical reduction, reversibility & period scaling:* `igusa_residue_to_gibbs_mass`, `classical_eyring_kramers_reduction`, `reversibility_ratio_cancellation`, `period_rescaling_invariance`.
- *Multi-gate resistor network variational laws:* `parallel_gates_conductance`, `series_gates_lower_bound`, `series_gates_attained`, `rayleigh_energy_monotone`.
- *Exact 2D monomial integral & global benchmarks $L_{\mathrm{mon}}, L_0$:* `monomial_2d_quadrant_volume`, `Lmon_eq_zero_iff`, `L0_separating_curve_bound`, `Lmon_separating_curve_unique`, `Lmon_attaining_path_unique`, `Lmon_saddle_grad_and_hessian`, `Lmon_exact_prefactor`, `L0_four_gate_exact_prefactor`.

### 6.2 High-Precision Numerical Suite (`verify_o74.py`, runtime 1.1 s)

| Test | Target / Regime | Measured vs. Predicted |
| --- | --- | --- |
| 1a | 1D quartic well ($\lambda_A = 1/4$) + Morse saddle | `E_0[tau]/asymp = 1.010267` at $\varepsilon = 0.0025$ |
| 1b | Strict positive local min inside $U_A$ ($L = 0.0412 < 0.0615 < h = 0.7437$) | `E_0` and `E_locmin` agree to `0.00e+00`, ratio `1.010359` |
| 2 | 1D 3-saddle series–parallel network ($c_1, c_2$ in series $\parallel c_3$) | `1.01637 -> 1.00798 -> 1.00394 -> 1.00196` ($O(\varepsilon)$ error, `0.20%` at $\varepsilon = 0.0025$) |
| 3 | Monomial $x_1^2 x_2^2$: 1-term vs. 2-term digamma mass | At $\varepsilon = 10^{-5}$: 1-term err `+14.57%`, 2-term digamma err `+1.84e-16`; at $10^{-60}$: 1-term `+1.40%` vs. $O(e^{-1/\varepsilon})$ |
| 4 | 2D elliptic PDE capacity on $L_{\mathrm{mon}}$ ($c_{z^*} = \sqrt{7/3}$) and $L_0$ ($C_{\mathrm{eff}} = 8$) | At $\varepsilon = 0.065, N = 256$: `L_mon` ratio `1.00782` (`+0.78%`), `L_0` ratio `1.03831` |
| 5 | 2D global Gibbs mass $M_A(\varepsilon)$ on $L_{\mathrm{mon}}$ and $L_0$ ($\varepsilon \in [10^{-10}, 10^{-4}]$) | $1/\log(1/\varepsilon)$ Richardson limit `0.999999` on both (predicted `1.000000`) |

---

## References

- **[ABM25]** M. Assal, J.-F. Bony, and L. Michel, *Metastable diffusions with degenerate drifts*, Ann. Inst. Fourier 75 (2025), 1–33.
- **[BEGK04]** A. Bovier, M. Eckhoff, V. Gayrard, and M. Klein, *Metastability in reversible diffusion processes I: sharp asymptotics for capacities and exit times*, J. Eur. Math. Soc. 6 (2004), 399–424.
- **[BG10]** N. Berglund and B. Gentz, *The Eyring–Kramers law for potentials with nonquadratic saddles*, Markov Process. Related Fields 16 (2010), 549–598.
- **[BM88]** E. Bierstone and P. D. Milman, *Semianalytic and subanalytic sets*, Publ. Math. IHÉS 67 (1988), 5–42.
- **[Del26]** L. Delande, *Sharp spectral gap for some degenerate Witten Laplacians*, Ann. Henri Poincaré (2026), doi:10.1007/s00023-026-01673-4.
- **[W09]** S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*, Cambridge University Press, 2009.
- **[WZ26]** Y. Wang and L. Zhu, *An Eyring–Kramers Formula for Singular Wells*, arXiv:2611.14603v1 (November 2026).
