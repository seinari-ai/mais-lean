# MAIS-O73: Full Resolution — Universal Mass-Over-Capacity Factorization, Multi-Gate and Singular-Gate Laws, and Refutation of the Integer Logarithmic-Exponent Ansatz

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

*Target:* [MAIS-O73](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O73.md) ([MAIS-A7, Problem 3.4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A7/MAIS-A7.tex#L248)).

---

## Executive Summary

Open Problem **MAIS-O73** asks, for an arbitrary nonnegative real-analytic potential $L \colon \mathbb{T}^d \to [0, \infty)$ whose zero set $W_0 = L^{-1}(0) = K_A \sqcup K_B$ has two disjoint compact connected components (possibly positive-dimensional and singular) separated by a communication height $h > 0$, to derive the uniform Eyring–Kramers expansion
$$\mathbb{E}_x[\tau_{B_\rho}] \;=\; C\,\varepsilon^{\alpha}\bigl(\log\tfrac{1}{\varepsilon}\bigr)^q e^{h/\varepsilon}\bigl(1 + o(1)\bigr), \qquad \varepsilon \downarrow 0,$$
with **rational** $\alpha \in \mathbb{Q}$, **integer** $q \in \mathbb{Z}$, and explicit $C > 0$, uniformly for $x$ in compact subsets of $\operatorname{int}(\mathcal{B}_A \cap \{L < h\})$, from a finite resolution of $L$ along $K_A$ and the leading local capacity data at the minimizing gate.

The single-Morse-gate specialization (**MAIS-O74**, Conjecture 3.5) was recently treated in the preprint of Wang and Zhu ([arXiv:2611.14603v1](https://arxiv.org/abs/2611.14603)) under a standing sublevel-volume hypothesis `(1.8)`. The requested integer logarithmic exponent fails for one explicit gate. The mass-over-capacity formula applies to arbitrary gates:

1. **Unconditional Mass-Over-Capacity Factorization (Theorem 1 — Universal Positive Law).**
   For **every** real-analytic $L \colon \mathbb{T}^d \to [0, \infty)$ with $W_0 = K_A \sqcup K_B$ and $h > 0$, with **no assumptions on the wells and no assumptions on the minimizing gate** (allowing arbitrary singular wells, degenerate or positive-dimensional gates, and multiple competing gates):
   - **Universal capacity bounds:** For any smooth closed neighborhoods $A^* \subset U$ and $B \subset U_B$ of $K_A$ and $K_B$ (where $U, U_B$ are the connected components of $\{L < h\}$ containing $K_A, K_B$),
     $$c_1\,\varepsilon^d e^{-h/\varepsilon} \;\le\; \operatorname{cap}_\varepsilon(A^*, B) \;\le\; C_1\,\varepsilon^{-1} e^{-h/\varepsilon}.$$
   - **Unconditional resolution formula for well mass:** A single finite real-analytic log resolution $\pi \colon Y \to U_A$ of the principal ideal $(L)$ along $K_A$ unconditionally yields
     $$M_A(\varepsilon) := \int_{U_A} e^{-L(w)/\varepsilon}\,dw \;=\; c_A\,\varepsilon^{\lambda_A}\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{m_A - 1}\bigl(1 + o(1)\bigr),$$
     with $\lambda_A \in \mathbb{Q}_{>0}$, $m_A \in \{1, \dots, d\}$, and $c_A = a_A \Gamma(\lambda_A + 1) > 0$ explicitly expressed as a finite sum of principal-value/Mellin residue integrals over minimal-ratio normal-crossing faces (removing Wang–Zhu's standing volume assumption).
   - **Universal uniform crossing-time factorization:** Uniformly for $x$ in every compact $Q \subset U$ (which contains $\mathcal{B}_A \cap \{L < h\}$) and for every closed neighborhood $T \subset U_B$ containing $K_B$ in its interior (in particular $B_\rho$ for small $\rho > 0$),
     $$\mathbb{E}_x[\tau_T] \;=\; \frac{M_A(\varepsilon)}{\operatorname{cap}_\varepsilon(A^*, B)}\,\bigl(1 + o(1)\bigr) \;=\; \frac{c_A\,\varepsilon^{\lambda_A}\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{m_A - 1}}{\operatorname{cap}_\varepsilon(A^*, B)}\,\bigl(1 + o(1)\bigr).$$
   - **Universal reversibility ratio:** Regardless of how degenerate the gate is, the gate capacity cancels identically in the ratio of crossing times:
     $$\frac{\mathbb{E}_x[\tau_{B_\rho}]}{\mathbb{E}_y[\tau_{A_\rho}]} \;=\; \frac{c_A}{c_B}\,\varepsilon^{\lambda_A - \lambda_B}\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{m_A - m_B}\bigl(1 + o(1)\bigr),$$
     uniformly on compact $Q_A \subset U$ and $Q_B \subset U_B$.

2. **Refutation of the Literal Integer-Logarithmic Ansatz $q \in \mathbb{Z}$ (Theorem 2).**
   The literal claim in MAIS-O73 that every real-analytic potential admits an expansion with **integer** logarithmic exponent $q \in \mathbb{Z}$ is **FALSE**, even when the minimizing gate is a **single isolated point** and $\{L < h\}$ has no spurious local minima. On $\mathbb{T}^6$, the explicit nonnegative trigonometric polynomial
   $$L(s, y_1, y_2, y_3, w, z) \;=\; \bigl(1 - 4 u_s^3 + 3 u_s^4\bigr) \;+\; \bigl(\Sigma_y - 2 u_s\bigr)^2 \;+\; 4 u_w(u_s + u_z) \;+\; 8 u_z^3 \;+\; 8 u_w^3,$$
   where $u_\theta := 1 - \cos\theta$ and $\Sigma_y := 2\sum_{i=1}^3 u_{y_i}$, satisfies every hypothesis of MAIS-O73 with $W_0 = K_A \sqcup K_B$ (two disjoint compact connected smooth $2$-spheres at $s = \pm\pi/2$ with $(\lambda_A, m_A) = (5/3, 1)$), communication height $h = 1$, $\{L < 1\} = U \sqcup U_B$, and **unique isolated minimizing gate** $\{0\} \subset \mathbb{T}^6$. Yet its exact capacity and mean crossing time satisfy
   $$\operatorname{cap}_\varepsilon(A^*, B) \;=\; C_G\,\varepsilon^{2}\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{-1/2} e^{-1/\varepsilon}\bigl(1 + o(1)\bigr),$$
   $$\mathbb{E}_x[\tau_{B_\rho}] \;=\; \frac{c_A}{C_G}\,\varepsilon^{-1/3}\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{1/2} e^{1/\varepsilon}\bigl(1 + o(1)\bigr), \qquad q = \frac{1}{2} \notin \mathbb{Z},$$
   uniformly on compact $Q \subset U$, with exact closed-form constants
   $$C_G \;=\; 2\pi^2\sqrt{3\sqrt{2}\log(1 + \sqrt{2})} \;\approx\; 38.1705030048, \qquad c_A \;=\; \frac{\pi^{3/2}\Gamma(\tfrac{1}{6})}{6\sqrt{3}}\,I_S \;\approx\; 35.7935924326,$$
   where $I_S = \int_{\Sigma_y = 2} |\nabla \Sigma_y|^{-1}\,d\mathcal{H}^2 \approx 12.0011951993$, giving $C_{\mathrm{EK}} = c_A/C_G \approx 0.9377291263$.
   **Mechanism:** Whereas Hironaka resolution of a volume integral only ever yields integer powers of $\log(1/\varepsilon)$, the Dirichlet capacity is a variational PDE invariant. Across the nested logarithmic scales $\varepsilon^{1/4} \ll \rho \ll \varepsilon^{1/6}$ around the cone-pinched gate, radial diffusion $\int K |w'(t)|^2\,dt$ competes with the logarithmic angular bottleneck $\int \frac{w(t)^2}{2t}\,dt$, yielding a square-root Dirichlet-to-Neumann scaling $L^{-1/2} = (\frac{1}{12}\log\frac{1}{\varepsilon})^{-1/2}$.

3. **Positive results for gate classes and networks (Theorem 3).**
   Under the local boundary and valley hypotheses of §4 and power-log edge laws with rational powers and integer logarithmic exponents, the expansion with $\alpha \in \mathbb{Q}$ and $q \in \mathbb{Z}$ holds with explicit constants:
   - **(a) Multiple Competing Gates (Finite Valley-Network Reduction):** For finitely many disjoint local gates connecting the finitely many semianalytic components $U_0 = U, U_1, \dots, U_M, U_{M+1} = U_B$ of $\{L < h\}$, $\operatorname{cap}_\varepsilon(A^*, B)$ equals $(1+o(1))$ times the effective conductance of the finite electrical network with edge conductances $c_{ij}(\varepsilon) = \operatorname{cap}_\varepsilon^{\mathrm{loc}}(G_{ij})$ (parallel sum for direct passes; harmonic mean for series passes; general Dirichlet network minimum for arbitrary graphs).
   - **(b) Separable Singular Gates** $L(\Phi(s, y)) = h - a s^{2k} + g(y)$ with arbitrary real-analytic $g \ge 0$ having resolution data $(c_{\mathrm{stab}}, \lambda_{\mathrm{stab}}, m_{\mathrm{stab}})$:
     $$\alpha \;=\; \lambda_A - \lambda_{\mathrm{stab}} - 1 + \frac{1}{2k} \;\in\; \mathbb{Q}, \qquad q \;=\; m_A - m_{\mathrm{stab}} \;\in\; \mathbb{Z}, \qquad C \;=\; \frac{2 c_A \Gamma(1 + \frac{1}{2k})}{c_{\mathrm{stab}} a^{1/(2k)}}.$$
     In particular, **$q$ can be negative**: a Morse well ($m_A = 1$) crossing a gate with a transverse normal crossing as in §4, Class I, in $d = 3$ ($\lambda_{\mathrm{stab}} = \frac12$, $m_{\mathrm{stab}} = 2$) has $\alpha = \frac12$ and $q = -1$.
   - **(c) Morse–Bott Smooth Submanifold Gates** $M^k \subset \{L = h\}$: $\alpha = \lambda_A - \frac{d-k}{2}$, $q = m_A - 1$, and $C = c_A \big/\int_{M^k} \frac{\mu(\theta)(2\pi)^{(d-k)/2 - 1}}{\sqrt{|\det H_\perp(\theta)|}}\,d\mathcal{H}^k(\theta)$.
   - **(d) Non-Separable Homogeneous Isolated Gates** $L(\Phi(w)) = h + P_m(w) + O(|w|^{m+1})$ (e.g., monkey saddle $P_3(x,y) = x^3 - 3xy^2$): $\alpha = \lambda_A - 1 - \frac{d-2}{m}$, $q = m_A - 1$, and $C = c_A / \mathcal{C}_{\mathrm{hom}}(P_m; \mathcal{S}_A, \mathcal{S}_B)$ where $\mathcal{C}_{\mathrm{hom}} > 0$ is the renormalized capacity of the homogeneous blow-up PDE $\operatorname{div}(e^{-P_m}\nabla F) = 0$ on $\mathbb{R}^d$.

`MAIS_O73.lean` verifies the algebraic, divergence, scalar profile, exponent-exclusion and network identities listed in §6. The manuscript constructs the two tests, estimates their full six-dimensional weighted integrals, and proves the capacity and hitting-time limits. High-precision numerical checks are in `verify.py`.

---

## 1. Setup and Notation

Let $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$ carry the flat metric, and let $L \colon \mathbb{T}^d \to [0, \infty)$ be real-analytic with $W_0 = L^{-1}(0) = K_A \sqcup K_B$, where $K_A, K_B$ are disjoint nonempty compact connected subsets. Let
$$h := \inf_{\gamma \in \mathcal{P}} \max_{t \in [0,1]} L(\gamma(t)) > 0, \qquad \mathcal{P} := \{\gamma \in C([0,1]; \mathbb{T}^d) : \gamma(0) \in K_A,\; \gamma(1) \in K_B\}.$$
Write $U$ and $U_B$ for the connected components of $\{L < h\}$ containing $K_A$ and $K_B$, respectively (they are disjoint by definition of $h$). For $\varepsilon > 0$, let $(X_t)_{t \ge 0}$ solve $dX_t = -\nabla L(X_t)\,dt + \sqrt{2\varepsilon}\,dB_t$ with generator $\mathcal{L}_\varepsilon = \varepsilon\Delta - \nabla L \cdot \nabla$ and unnormalized Gibbs weight $w_\varepsilon(w) := e^{-L(w)/\varepsilon}$. For disjoint closed sets $A, B \subset \mathbb{T}^d$ with smooth boundaries (or general compact sets with nonempty interior), the unnormalized Dirichlet form and capacity are
$$\mathcal{E}_\varepsilon(f, g) := \varepsilon \int_{\mathbb{T}^d} \nabla f \cdot \nabla g \, w_\varepsilon\,dw, \qquad \operatorname{cap}_\varepsilon(A, B) := \inf\bigl\{\mathcal{E}_\varepsilon(f, f) : f \in H^1(\mathbb{T}^d),\; f|_A = 1,\; f|_B = 0\bigr\},$$
with unique minimizer $q_{A,B} \in H^1(\mathbb{T}^d)$ satisfying $0 \le q_{A,B} \le 1$ and $\mathcal{L}_\varepsilon q_{A,B} = 0$ on $\mathbb{T}^d \setminus (A \cup B)$. For a measurable region $D \subset \mathbb{T}^d$, write $\mathcal{E}_{\varepsilon, D}(f, f) := \varepsilon \int_D |\nabla f|^2 w_\varepsilon\,dw$.

---

## 2. Theorem 1: Universal Unconditional Mass-Over-Capacity Factorization

### Theorem 1 (Universal Factorization for Arbitrary Real-Analytic Potentials)

*Let $L \colon \mathbb{T}^d \to [0, \infty)$ be real-analytic with $W_0 = K_A \sqcup K_B$ and $h > 0$. Let $A^* \subset U$ and $B \subset U_B$ be any fixed smooth closed neighborhoods of $K_A$ and $K_B$, and let $U_A \subset \mathbb{T}^d$ be any open neighborhood of $K_A$ with $\overline{U_A} \cap W_0 = K_A$. Then:*

1. *(Universal capacity bounds.) There exist constants $0 < c_1 \le C_1 < \infty$ (depending only on $L, A^*, B, d$) such that for all sufficiently small $\varepsilon > 0$,*
   $$c_1\,\varepsilon^d e^{-h/\varepsilon} \;\le\; \operatorname{cap}_\varepsilon(A^*, B) \;\le\; C_1\,\varepsilon^{-1} e^{-h/\varepsilon}. \tag{2.1}$$
2. *(Unconditional resolution formula for well mass.) Let $\pi \colon Y \to U_A$ be a finite real-analytic log resolution of the principal ideal $(L)$ on a neighborhood of $K_A$, with normal-crossing exceptional/strict-transform divisors $\{E_i\}$ having pullback vanishing orders $N_i \ge 1$ for $L \circ \pi$ and Jacobian orders $A_i \ge 0$ for $\det D\pi$. Set $r_i := (A_i + 1)/N_i$. Then*
   $$\lambda_A = \min\bigl\{r_i : \pi(E_i) \cap K_A \neq \emptyset\bigr\} \in \mathbb{Q}_{>0}, \qquad m_A = \max\Bigl\{|I| : \forall i \in I,\, r_i = \lambda_A \text{ and } \bigcap_{i \in I} E_i \cap \pi^{-1}(K_A) \neq \emptyset\Bigr\} \in \{1, \dots, d\},$$
   *and there is an explicit constant $c_A = a_A \Gamma(\lambda_A + 1) > 0$ determined by the leading coefficients of $L \circ \pi$ and $\det D\pi$ along the minimal-ratio strata such that*
   $$M_A(\varepsilon) := \int_{U_A} e^{-L(w)/\varepsilon}\,dw \;=\; c_A\,\varepsilon^{\lambda_A}\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{m_A - 1}\bigl(1 + o(1)\bigr), \qquad \varepsilon \downarrow 0. \tag{2.2}$$
3. *(Universal uniform crossing-time law.) For every nonempty compact $Q \subset U$ (in particular every compact subset of $\operatorname{int}(\mathcal{B}_A \cap \{L < h\})$) and every closed neighborhood $T \subset U_B$ of $K_B$ with $K_B \subset \operatorname{int}(T)$ (in particular $B_\rho$ for sufficiently small $\rho > 0$),*
   $$\lim_{\varepsilon \downarrow 0} \sup_{x \in Q} \left| \frac{\operatorname{cap}_\varepsilon(A^*, B)\,\mathbb{E}_x[\tau_T]}{M_A(\varepsilon)} - 1 \right| \;=\; 0. \tag{2.3}$$
4. *(Unconditional reversibility ratio.) For any compact $Q_A \subset U$ and $Q_B \subset U_B$ and sufficiently small $\rho > 0$,*
   $$\lim_{\varepsilon \downarrow 0} \sup_{(x,y) \in Q_A \times Q_B} \left| \frac{\mathbb{E}_x[\tau_{B_\rho}] / \mathbb{E}_y[\tau_{A_\rho}]}{(c_A / c_B)\,\varepsilon^{\lambda_A - \lambda_B}(\log\tfrac{1}{\varepsilon})^{m_A - m_B}} - 1 \right| \;=\; 0. \tag{2.4}$$

### Proof of Theorem 1

**Part 1 (Universal capacity bounds).**
*Upper bound:* Since $U$ is open, $A^* \subset U$, $B \subset U_B$, and $U \cap U_B = \emptyset$, the compact sets $\overline{U}$ and $B$ satisfy $\operatorname{dist}(B, \overline{U}) =: \delta_0 > 0$. For $0 < \varepsilon < \delta_0$, define the $W^{1,\infty}(\mathbb{T}^d) \subset H^1(\mathbb{T}^d)$ test function
$$f_\varepsilon(w) := \max\!\left(0,\, 1 - \frac{\operatorname{dist}(w, U)}{\varepsilon}\right).$$
Then $f_\varepsilon \equiv 1$ on $U \supset A^*$, $f_\varepsilon \equiv 0$ on $B$, and $|\nabla f_\varepsilon| \le \varepsilon^{-1}$ almost everywhere, with $\nabla f_\varepsilon = 0$ almost everywhere outside $S_\varepsilon := \{w \in \mathbb{T}^d \setminus \overline{U} : 0 < \operatorname{dist}(w, U) < \varepsilon\}$. For any $w \in S_\varepsilon$, let $p \in \partial U$ attain $\operatorname{dist}(w, \overline{U}) < \varepsilon$. Because $U$ is a connected component of $\{L < h\}$, continuity gives $L(p) = h$. By the mean value theorem, $L(w) \ge h - \|\nabla L\|_\infty \varepsilon$, so $w_\varepsilon(w) \le e^{\|\nabla L\|_\infty} e^{-h/\varepsilon}$ on $S_\varepsilon$. Hence
$$\operatorname{cap}_\varepsilon(A^*, B) \;\le\; \varepsilon \int_{S_\varepsilon} |\nabla f_\varepsilon|^2 w_\varepsilon\,dw \;\le\; \varepsilon \cdot \varepsilon^{-2} \cdot e^{\|\nabla L\|_\infty} e^{-h/\varepsilon} \operatorname{Vol}(\mathbb{T}^d) \;=\; C_1\,\varepsilon^{-1} e^{-h/\varepsilon}.$$
*(Remark: Because $\partial U$ is compact semianalytic of dimension $\le d - 1$, $\operatorname{Vol}(S_\varepsilon) = O(\varepsilon)$, which sharpens the upper bound to $O(e^{-h/\varepsilon})$; the elementary $\varepsilon^{-1}$ bound above already suffices for Part 3.)*

*Lower bound:* The compact connected components of $\{L\le h+1/n\}$ containing $K_A$ also contain $K_B$ by the definition of $h$. Their nested intersection is connected and contained in $\{L\le h\}$. By subanalytic path connectedness [BM88] there is a rectifiable subanalytic arc $\gamma$ there from $K_A$ to $K_B$. Parametrize by arclength on $[0,\ell]$. It is a finite union of arcs on which one coordinate has derivative of fixed sign and absolute value at least $1/\sqrt d$: partition the regular pieces by the largest tangent component using subanalytic finiteness. Thus the length in any sufficiently small ball of radius $u$ is at most $Cu$. Translate the arc by every $v\in B_\varepsilon(0)$; endpoints stay in the electrode interiors. For almost every translation, Cauchy–Schwarz along the translated arc gives $1\le \ell\int_0^\ell|\nabla f(\gamma(t)+v)|^2dt$ for each admissible $H^1$ function. This follows first for smooth functions and then by smooth approximation and Fubini, with convergence in $H^1([0,\ell])$ along almost every translate after extraction. Integrating in $v$ and using the ball-length bound gives
$$c\varepsilon^d\le C\ell\varepsilon\int_{\{L\le h+\|\nabla L\|_\infty\varepsilon\}}|\nabla f|^2.$$
Multiplying the last integral by the minimum Gibbs weight there and by $\varepsilon$ proves (2.1).

**Part 2 (Unconditional well-mass resolution formula).**
Because $K_A$ is a compact connected component of $W_0$ and $\overline{U_A} \cap W_0 = K_A$, let $U_0 \Subset U_A$ be a relatively compact open neighborhood of $K_A$. On $U_A \setminus U_0$, $L\ge c_0>0$ by compactness of its closure, contributing at most $\operatorname{Vol}(U_A) e^{-c_0/\varepsilon}$. By Hironaka's real-analytic resolution of singularities [Hir64] (in its canonical functorial form [BM97]), there exists a proper real-analytic modification in finitely many steps $\pi \colon Y \to U_0$ that is an isomorphism over $U_0 \setminus K_A$ and transforms $(L)$ into a normal-crossing monomial ideal: in each chart $W_\alpha \subset Y$ of a finite open cover of the compact set $\pi^{-1}(K_A)$, with nonnegative chart weights $\{\rho_\alpha\}$ summing to the pullback of a smooth cutoff $\chi$ supported in the covered region and equal to one near $K_A$,
$$(L \circ \pi)(u) = u_1^{N_1} \cdots u_d^{N_d}\, \psi_\alpha(u), \qquad |\det D\pi(u)| = |u_1|^{A_1} \cdots |u_d|^{A_d}\, \phi_\alpha(u),$$
with $\psi_\alpha > 0$, $\phi_\alpha > 0$ real-analytic, $N_j \in \mathbb{Z}_{\ge 0}$, $A_j \in \mathbb{Z}_{\ge 0}$ (with $N_j \ge 1$ whenever $E_j$ meets $W_\alpha$). With a cutoff equal to one near the zero fiber, the discarded term is entire. Evaluating the localized Mellin transform
$$Z_A(z) := \int_{U_0} \chi(w)L(w)^z\,dw = \sum_\alpha \int_{W_\alpha} \rho_\alpha(u)\,\psi_\alpha(u)^z \phi_\alpha(u) \prod_{j=1}^d |u_j|^{N_j z + A_j}\,du$$
by standard integration by parts (Watanabe [Wat09, Theorem 2.4 & §4.3]; Arnold–Gusein-Zade–Varchenko [AGV88, Chapter 7]), $Z_A(z)$ extends meromorphically to $\mathbb{C}$ with largest pole at $z = -\lambda_A = -\min_i \frac{A_i + 1}{N_i}$ of order $m_A = \max\{|I| : \forall i \in I,\, r_i = \lambda_A,\; \bigcap_{i \in I} E_i \cap \pi^{-1}(K_A) \neq \emptyset\}$ (no cancellation is possible because $\rho_\alpha \psi_\alpha^{-\lambda_A} \phi_\alpha \ge 0$ and at each point over $K_A$ some chart weight is strictly positive). Passing from the pole residue of $Z_A(z)$ to the sublevel volume $V_A(s) = \operatorname{Vol}\{w \in U_0 : L(w) < s\}$ via the Mellin inversion / Tauberian theorem (or directly substituting $t = u_1^{N_1}\cdots u_d^{N_d} \psi_\alpha(u)/\varepsilon$ in each chart) gives $V_A(s) = a_A s^{\lambda_A}(\log\frac{1}{s})^{m_A - 1}(1 + o(1))$ with $a_A > 0$ given by $a_A=\lim_{z\downarrow -\lambda_A}(z+\lambda_A)^{m_A} Z_A(z)/(\lambda_A(m_A-1)!)$. Indeed integration by parts against the volume function gives that normalization. Each minimal-ratio variable contributes $2/N_i$ times evaluation at zero in the leading Laurent coefficient, leaving an absolutely integrable chart integral in the other variables. Finally, Tonelli's theorem $M_A(\varepsilon) = \int_0^\infty e^{-u} V_A(\varepsilon u)\,du+O(e^{-c_0/\varepsilon})$ gives $M_A(\varepsilon) = c_A \varepsilon^{\lambda_A} (\log\frac{1}{\varepsilon})^{m_A - 1}(1 + o(1))$ with $c_A = a_A \Gamma(\lambda_A + 1) > 0$.

**Part 3 (Universal uniform crossing-time law).**
Fix any nonempty compact $Q \subset U$. Choose connected smooth domains $D, D'$ with $A^* \cup Q \subset D \Subset D' \Subset U$, and set $b := \max_{\overline{D'}} L < h$. We invoke the anchored Moser-iteration estimate and scale-$\varepsilon^2$ Harnack/Hölder flatness estimate of Wang–Zhu [WZ26, Lemmas 2.7 and 2.8], observing that neither lemma uses any assumption on the minimizing gate (Lemma 2.7 requires only $L \in C^1$, and Lemma 2.8 requires only $L \in C^3$):
- For $q_* = q_{A^*, B}$ anchored on a positive-volume subset of $A^*$, Lemma 2.7 together with the **universal upper bound** (2.1) gives
  $$\sup_{w \in D} (1 - q_*(w)) \;\le\; C \varepsilon^{-d/2}\bigl(\varepsilon^{-1} e^{b/\varepsilon} \operatorname{cap}_\varepsilon(A^*, B)\bigr)^{1/2} \;\le\; C' \varepsilon^{-(d+2)/2} e^{-(h - b)/(2\varepsilon)} =: \eta_\varepsilon = o(1).$$
  Because $h - b > 0$, the exponential factor $e^{-(h-b)/(2\varepsilon)}$ absorbs any polynomial prefactor in $\operatorname{cap}_\varepsilon(A^*, B)$.
- Admissibility of $\min\{q_*/(1 - \eta_\varepsilon), 1\}$ gives $\operatorname{cap}_\varepsilon(A^*, B) \le \operatorname{cap}_\varepsilon(D, B) \le (1 - \eta_\varepsilon)^{-2}\operatorname{cap}_\varepsilon(A^*, B)$.
- For every $x \in Q$, let $A_{\varepsilon, x} := B_{\varepsilon^2}(x) \subset D$ and $q_x := q_{A_{\varepsilon, x}, B}$. Then $\operatorname{cap}_\varepsilon(A_{\varepsilon, x}, B) \le \operatorname{cap}_\varepsilon(D, B) \le 2 C_1 \varepsilon^{-1} e^{-h/\varepsilon}$. Applying Lemma 2.7 on $D'$ with anchor $S = A_{\varepsilon, x}$ (volume $\omega_d \varepsilon^{2d}$) gives
  $$\sup_{x \in Q}\sup_{w \in D}(1 - q_x(w)) \;\le\; C'' \varepsilon^{-3d/2 - 1} e^{-(h - b)/(2\varepsilon)} =: r_\varepsilon = o(1),$$
  whence $(1 - r_\varepsilon)^2 \operatorname{cap}_\varepsilon(A^*, B) \le \operatorname{cap}_\varepsilon(A_{\varepsilon, x}, B) \le (1 - \eta_\varepsilon)^{-2} \operatorname{cap}_\varepsilon(A^*, B)$ uniformly in $x \in Q$.
- Because $\mathbb{T}^d \setminus (D \cup \operatorname{int} B)$ is compact and disjoint from $W_0 = K_A \sqcup K_B$, $L \ge c_0 > 0$ there. By Part 2, $M_A(\varepsilon) \asymp \varepsilon^{\lambda_A}(\log\frac{1}{\varepsilon})^{m_A - 1}$, so both $r_\varepsilon \operatorname{Vol}(D)$ and $\operatorname{Vol}(\mathbb{T}^d) e^{-c_0/\varepsilon}$ are $o(M_A(\varepsilon))$. Hence $\int_{\mathbb{T}^d \setminus B} q_x w_\varepsilon\,dw = M_A(\varepsilon)(1 + o(1))$ uniformly in $x \in Q$.
- Combining the exact equilibrium-measure identity $\int_{\partial A_{\varepsilon, x}} \mathbb{E}_y[\tau_B]\,d\hat\nu_x(y) = \frac{\int_{\mathbb{T}^d \setminus B} q_x w_\varepsilon\,dw}{\operatorname{cap}_\varepsilon(A_{\varepsilon, x}, B)}$ with Lemma 2.8 ($\sup_{y \in B_{\varepsilon^2}(x)} |\mathbb{E}_y[\tau_B] - \mathbb{E}_x[\tau_B]| \le C\varepsilon^\alpha \mathbb{E}_x[\tau_B]$ uniformly on $Q$) proves (2.3) for $T = B$.
- Replacing $B$ by any closed neighborhood $T \subset U_B$ with $K_B \subset \operatorname{int}(T)$ follows identically to [WZ26, Corollary 2.9], sandwiching $B_- \Subset \operatorname{int}(B) \cap \operatorname{int}(T)$ and $B \cup T \Subset \operatorname{int}(B_+) \subset U_B$ and using only the universal upper bound (2.1) to equate $\operatorname{cap}_\varepsilon(A^*, B_-)$, $\operatorname{cap}_\varepsilon(A^*, B)$, and $\operatorname{cap}_\varepsilon(A^*, B_+)$ up to $1 + o(1)$.
- Finally, if $x \in \mathcal{B}_A \cap \{L < h\}$, the negative gradient trajectory $\phi_t(x)$ has nonincreasing loss $L(\phi_t(x)) \le L(x) < h$ and enters a neighborhood of $K_A$ inside $U$ in finite time, so $\mathcal{B}_A \cap \{L < h\} \subset U$.

**Part 4 (Unconditional reversibility ratio).**
Interchanging $A$ and $B$ in Part 3 and using $\operatorname{cap}_\varepsilon(B^*, A) = \operatorname{cap}_\varepsilon(A, B^*)$ (together with the neighborhood invariance of capacity established above) yields (2.4) by `MAISO73.PositiveSide.reversibility_ratio_cancel`. $\square$

---

## 3. Theorem 2: Explicit $\mathbb{T}^6$ Counterexample with Half-Integer Log Exponent $q = \frac{1}{2} \notin \mathbb{Z}$

### Theorem 2 (Refutation of the Literal Integer-$q$ Expansion)

*Define $u(\theta) := 1 - \cos\theta$, $V(s) := 1 - 4 u(s)^3 + 3 u(s)^4$, $\Sigma_y(y_1, y_2, y_3) := 2\bigl(u(y_1) + u(y_2) + u(y_3)\bigr)$, and the nonnegative trigonometric polynomial $L \colon \mathbb{T}^6 \to [0, \infty)$ by*
$$L(s, y_1, y_2, y_3, w, z) \;:=\; V(s) \;+\; \bigl(\Sigma_y(y) - 2 u(s)\bigr)^2 \;+\; 4 u(w)\bigl(u(s) + u(z)\bigr) \;+\; 8 u(z)^3 \;+\; 8 u(w)^3. \tag{3.1}$$
*Then:*
1. *$L$ is real-analytic and nonnegative on $\mathbb{T}^6$, and its zero set is $W_0 = K_A \sqcup K_B$ where*
   $$K_A = \{-\tfrac{\pi}{2}\} \times S \times \{0\} \times \{0\}, \qquad K_B = \{+\tfrac{\pi}{2}\} \times S \times \{0\} \times \{0\}, \qquad S := \{y \in [-\tfrac{\pi}{2}, \tfrac{\pi}{2}]^3 : \Sigma_y(y) = 2\},$$
   *are two disjoint compact connected smooth $2$-spheres with local learning data $(\lambda_A, m_A) = (\lambda_B, m_B) = (\frac{5}{3}, 1)$ and exact Gibbs mass*
   $$M_A(\varepsilon) \;=\; c_A\,\varepsilon^{5/3}\bigl(1 + o(1)\bigr), \qquad c_A \;=\; \frac{\pi^{3/2}\Gamma(\tfrac{1}{6})}{6\sqrt{3}}\,I_S, \qquad I_S := \int_S \frac{d\mathcal{H}^2(y)}{|\nabla \Sigma_y(y)|} \;\approx\; 12.0011951993.$$
2. *The communication height is $h = 1$, $\{L < 1\} = U \sqcup U_B$ has exactly two connected components, and the unique minimizing gate is the single isolated point $\{0\} \subset \mathbb{T}^6$.*
3. *For any smooth closed neighborhoods $A^* \subset U$ and $B \subset U_B$ of $K_A$ and $K_B$, the capacity satisfies*
   $$\operatorname{cap}_\varepsilon(A^*, B) \;=\; C_G\,\varepsilon^{2}\,\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{-1/2}\,e^{-1/\varepsilon}\,\bigl(1 + o(1)\bigr), \qquad C_G := 2\pi^2\sqrt{3\sqrt{2}\log(1 + \sqrt{2})}. \tag{3.2}$$
4. *Consequently, uniformly for $x$ in every compact subset $Q \subset U$ (in particular of $\operatorname{int}(\mathcal{B}_A \cap \{L < 1\})$, which is a nonempty neighborhood of $K_A$ by the Łojasiewicz gradient inequality) and sufficiently small $\rho > 0$,*
   $$\mathbb{E}_x[\tau_{B_\rho}] \;=\; \frac{c_A}{C_G}\,\varepsilon^{-1/3}\,\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{1/2}\,e^{1/\varepsilon}\,\bigl(1 + o(1)\bigr). \tag{3.3}$$
   *In particular, there exist **no** constants $C > 0$, $\alpha \in \mathbb{R}$, and **integer** $q \in \mathbb{Z}$ such that $\mathbb{E}_x[\tau_{B_\rho}] = C\,\varepsilon^\alpha(\log\tfrac{1}{\varepsilon})^q e^{1/\varepsilon}(1 + o(1))$.*

### Proof of Theorem 2

#### Step 1: Global geometry, zero set, barrier height, and unique gate
The named trigonometric identities below are machine-checked in `MAISO73.Counterexample`. The topology is proved here:
- **Factorization and nonnegativity:** $V(s) = (1 - u(s))^2(1 + 2 u(s) + 3 u(s)^2) \ge 0$ (`V_eq_factor`, `V_nonneg`), and every other summand in (3.1) is nonnegative (`L_nonneg`).
- **Zero set:** $L = 0 \iff V(s) = 0 \land \Sigma_y = 2 u(s) \land u(w) = 0 \land u(z) = 0 \iff \cos s = 0 \land \Sigma_y = 2 \land w = 0 \land z = 0$ (`L_eq_zero_iff`). On $\mathbb{T}^3$, $\Sigma_y(y) = 2 \iff \sum_{i=1}^3(1 - \cos y_i) = 1$, forcing $1 - \cos y_i \le 1$ (so $y_i \in [-\pi/2, \pi/2]$) and $\nabla_y \Sigma_y = 2(\sin y_1, \sin y_2, \sin y_3) \neq 0$ everywhere on $S$. By Morse theory on $\mathbb T^3$ (the unique minimum of $\Sigma_y$ is at $0$ with value $0$ and no other critical values lie in $(0, 4)$), $S$ is diffeomorphic to $S^2$, hence compact and connected. Thus $W_0 = K_A \sqcup K_B$ consists of two disjoint compact connected smooth $2$-spheres.
- **Barrier $h = 1$ and unique gate $\{0\}$:** Since $V(s) \le 1 \iff u(s) \le \frac{4}{3}$ (`V_le_one_iff`, with $V(\pi) = 17 > 1$), every point in $\{L \le 1\}$ has $|s| \le \arccos(-1/3) < \pi$, so no path in $\{L \le 1\}$ can wrap across $s = \pi$. Every path in $\{L \le 1\}$ from $K_A$ ($s = -\pi/2$) to $K_B$ ($s = +\pi/2$) must cross $s = 0$. On $\{s = 0\}$, $L(0, y, w, z) = 1 + \Sigma_y^2 + 4 u_w u_z + 8 u_z^3 + 8 u_w^3 \ge 1$ with equality iff $(y, w, z) = (0, 0, 0)$ (`gate_ge_one_at_s_zero`, `gate_uniqueness_at_s_zero`). Conversely, the explicit path
  $$\gamma_*(t) = \bigl(t,\, y_*(t),\, y_*(t),\, y_*(t),\, 0,\, 0\bigr), \qquad y_*(t) := \arccos\bigl(1 - \tfrac{1 - \cos t}{3}\bigr), \qquad t \in [-\tfrac{\pi}{2}, \tfrac{\pi}{2}],$$
  connects $K_A$ to $K_B$ with $L(\gamma_*(t)) = V(t) \le 1$ and $L(\gamma_*(t)) = 1 \iff t = 0$ (`optimal_path_barrier`). Hence $h = 1$ and $\{0\}$ is the unique minimizing gate.
- **Exact connectedness of $\{L < 1\} = U \sqcup U_B$:** On $\{L < 1\}$, $0 < u(s) < 4/3$, so $\{L < 1\} = U_- \sqcup U_+$ where $U_\pm = \{L < 1,\, \pm s \in (0, \arccos(-1/3))\}$. From any $(s, y, w, z) \in U_+$, shrinking $w, z \to 0$ monotonically reduces $L$, moving $|y_i|$ monotonically to bring $\Sigma_y(y)$ to $2 u(s) \in (0, 8/3)$ reduces $(\Sigma_y - 2 u(s))^2$ to $0$, and moving $s \to \pi/2$ along the smooth sphere family $\{\Sigma_y = 2 u(s)\}$ (diffeomorphic to $S^2$ since $2 u(s) < 4$) reduces $V(s)$ monotonically to $0$ into $K_B$. Thus $U_- = U$ and $U_+ = U_B$ are each connected, and $\overline{U} \cap \overline{U_B} = \{0\}$.

#### Step 2: Exact well mass $M_A(\varepsilon)$
Near $K_A = \{-\pi/2\} \times S \times \{0\} \times \{0\}$, write $s = -\pi/2 + \delta s$. Then $u(s) = 1 - \sin(\delta s) = 1 - \delta s + O(\delta s^3)$, so $V(s) = 6(\delta s)^2 + O(\delta s^3)$, $4 u(w)(u(s) + u(z)) + 8 u(w)^3 = 2 w^2 + O(\delta s w^2 + z^2 w^2 + w^4)$, $8 u(z)^3 = z^6 + O(z^8)$, and in a tubular neighborhood $y = y_0 + \nu \frac{\nabla \Sigma_y(y_0)}{|\nabla \Sigma_y(y_0)|}$ ($y_0 \in S$), $\Sigma_y(y) - 2 u(s) = |\nabla \Sigma_y(y_0)|\nu + 2 \delta s + O(\nu^2 + \delta s^2)$. Applying Laplace's method (integrating $\nu$ first eliminates the $+2\delta s$ shift by translation invariance):
$$M_A(\varepsilon) \;\sim\; \sqrt{\frac{\pi\varepsilon}{6}} \cdot \sqrt{\frac{\pi\varepsilon}{2}} \cdot 2\Gamma\!\left(\tfrac{7}{6}\right)\varepsilon^{1/6} \cdot \int_S \frac{\sqrt{\pi\varepsilon}}{|\nabla\Sigma_y(y_0)|}\,d\mathcal{H}^2(y_0) \;=\; \frac{\pi^{3/2}\Gamma(\tfrac{1}{6})}{6\sqrt{3}}\,I_S\,\varepsilon^{5/3}.$$
Hence $\lambda_A = 5/3$, $m_A = 1$, and $c_A = \frac{\pi^{3/2}\Gamma(1/6)}{6\sqrt{3}} I_S$.

#### Step 3: Exact local coordinates and the two scales

Use the local change of variables $x\mapsto 2\sin(x/2)$ in each of the six coordinates. Reuse $s,y,w,z$ for the new coordinates. In the fixed box $B_r=\{|s|,|z|,|w|\le r,\ |y|\le2r\}$, chosen disjoint from the electrodes, this gives the **exact** identity
$$L-1=U(s,z)+(r_y^2-s^2)^2+w^2(s^2+z^2)+w^6,\qquad U=-s^6/2+3s^8/16+z^6,\quad r_y=|y|.$$
The coefficient matrix in the Dirichlet form (including the Jacobian) and its inverse in the dual form both lie between $(1-Cr^2)I$ and $(1+Cr^2)I$: each coordinate derivative is $\sqrt{1-x_{\rm new}^2/4}$. We work with Euclidean coordinate integrals and carry this multiplicative error until $r\downarrow0$. A vector density in these coordinates pairs with the coordinate gradient under ordinary Lebesgue measure, so its divergence and face flux below are also Euclidean.

Set $\eta=\varepsilon^{1/4}$, $M_1=\log(1/\varepsilon)$, $h_0=M_1\eta$, $R=\varepsilon^{1/6}/M_2$ with $M_2>2$ fixed, and
$$T=\log(R/h_0)=L_\varepsilon-\log(M_1M_2),\qquad L_\varepsilon=\tfrac1{12}\log(1/\varepsilon),\qquad T/L_\varepsilon\to1.$$
The growing $M_1$ lets us discard Gaussian tails at cost $O(e^{-cM_1^4})$ even after polynomial factors in $1/\varepsilon$.

#### Step 4: Angular weight and a shared finite-energy profile

In a first quadrant $(X,z)=\rho(\cos\theta,\sin\theta)$, $0\le\theta\le\pi/2$, write $t=\log(\rho/h_0)$. The primal uses $X=(s+r_y)/\sqrt2$ on $s\ge0$; the dual uses $X=\sqrt2 s$. Their common angular weight and integral are
$$a(\theta)=\frac{\cos\theta}{\sqrt{2(1+\sin^2\theta)}},\qquad K=\int_0^{\pi/2}a(\theta)\,d\theta=\frac{\log(1+\sqrt2)}{\sqrt2}.$$
Indeed $a(\pi/2-\phi)=\phi/2+O(\phi^3)$. In logarithmic polar coordinates $|\nabla f|^2\,dX\,dz=(f_t^2+f_\theta^2)\,dt\,d\theta$.

Put $\alpha=\sqrt{2/K}$, $p(t)=\exp(\alpha(\sqrt t-\sqrt T))$ on $[0,T]$, $b=p(T/2)$, and use the following **clipped** profile in both tests:
$$P(t)=\begin{cases}0,&t\le T/2,\\ (p(t)-b)/(1-b),&T/2<t\le T.\end{cases}$$
It is Lipschitz for fixed $T>0$, has matching traces at $T/2$, and satisfies $P(T)=1$. On the active half $P'=p'/(1-b)$, $0\le P\le p/(1-b)$ and $p'=\alpha p/(2\sqrt t)$. For any $0\le C_T=o(T)$,
$$\int_{T/2}^T\left(\frac{P^2}{K}+(2t+C_T)P'^2\right)dt
\le \frac{1+C_T/T}{(1-b)^2}\int_0^T\frac{2}{K}p^2\,dt
\le (1+o(1))\sqrt{2T/K}.\tag{D}$$
The first inequality uses $2t\ge T$ (`clipped_profile_cost`) and $p^2/K+2t p'^2=2p^2/K$. With $u=\sqrt t$ the last integral equals $\sqrt{2T/K}-(1-e^{-2\alpha\sqrt T})/2$ (`dual_profile_integral_exact`). In particular $\int P'^2=O(T^{-1/2})$ and $\int P^2=O(\sqrt T)$. In the primal direction,
$$\int_{T/2}^T\left(KP'^2+\frac{P^2}{2t}\right)dt\le (1+o(1))\sqrt{K/(2T)}.\tag{P}$$
Indeed the integrand is bounded by $K/(2t)$ times the integrand of (D) with $C_T=0$. On $[T-T^{3/4},T]$ this factor is $(1+o(1))K/(2T)$, and on the earlier active interval $p\le e^{-cT^{1/4}}$. In (D) the constant in the derivative weight is retained. Using $(p(t)-p(0))/(1-p(0))$ all the way down to zero would give a nonintegrable $1/t$ term there.

#### Step 5: Matching capacity upper bound

On $s,z\ge0$ set $X=(s+r_y)/\sqrt2$, $Y=(r_y-s)/\sqrt2$. For $t\ge T/2$ define
$$B(\theta)=\int_0^\theta a(v)^{-1}\,dv,\qquad H(t)=B(\arccos(e^{-t})),\qquad E_t(\theta)=\min\{1,B(\theta)/H(t)\}.$$
At the endpoint $\theta=\pi/2$ take $E_t=1$. Here $H(t)=2t+O(1)$, $H'(t)=O(1)$, $\int a B^2<\infty$ by the angular expansion, and
$$\int a|\partial_\theta E_t|^2=1/H(t),\qquad \int a|\partial_t E_t|^2=O(t^{-4}),\qquad \int a E_t^2=O(t^{-2}),$$
where the integrals run over the first quadrant's angle. These follow by differentiating on $B<H$; at the moving interface the values agree. Choose a smooth cutoff $\chi$ equal to one up to $1$ and zero from $2$ on, valued in $[0,1]$. Put
$$Q(X,z)=\begin{cases}
0,&\rho\le\sqrt{h_0R},\\
P(t)(1-E_t(\theta)),&\sqrt{h_0R}<\rho<R,\\
1-\chi(X/R)E_T(\theta),&\rho\ge R.
\end{cases}$$
The traces agree at both circles since $P(T/2)=0$, $P(T)=1$ and $X\le R$ on the outer circle. Also $Q=0$ for $X\le h_0$ (in the exterior $X/\rho\le h_0/R$ there), and $Q=1$ for $X\ge2R$.

In the box take
$$f=\tfrac12\left[1-\operatorname{sgn}(s)\,\zeta(|s|/h_0)\,Q((|s|+r_y)/\sqrt2,|z|)\right],$$
where $\zeta$ is zero up to $1/8$ and one from $1/4$ on. This is continuous across the axes and belongs to $H^1$. Where $\zeta'$ acts and $Q\ne0$, $r_y^2-s^2\ge c h_0^2$ and $s^6/\varepsilon=o(1)$, so the entire contribution there, after removing the barrier factor, is smaller than every power of $\varepsilon$. Derivatives of $Q$ are bounded by a polynomial in $1/\varepsilon$, since on its angular transition $X\ge h_0$. For the global extension choose a smooth function constant $1$ and $0$ respectively near the two compact sign pieces of $\{L\le1\}\setminus\operatorname{int}B_{r/2}$. On a fixed neighborhood of those pieces in the shell $B_r\setminus B_{r/2}$, $|s|$ is bounded below, so our formula has exactly these values for small $\varepsilon$. Interpolate with a fixed cutoff in this shell. The extra gradients are supported at $L\ge1+c_r$, and both electrode values are correct.

We now bound the transverse integral on the support of $\nabla Q$, where $h_0\le X\le2R$, $|Y|\le X$. The change to $X,Y$ is orthogonal, $(r_y^2-s^2)^2=4X^2Y^2$ and $4\pi r_y^2=2\pi(X+Y)^2$. For $|Y|>X/M_1$ the transverse exponential is at most $e^{-4M_1^2}$, which absorbs every polynomial cost; $s\le\sqrt2 X$ here. On the rest $s=X(1+O(1/M_1))/\sqrt2$ and $r_y=X(1+O(1/M_1))/\sqrt2$. Integrating $e^{-4X^2Y^2/\varepsilon}$ over the line gives $\sqrt{\pi\varepsilon}/(2X)$ and the $w$ integral is at most $\sqrt{\pi\varepsilon}/\sqrt{s^2+z^2}$. Therefore the integrated density, with $e^{-1/\varepsilon}$ removed, is bounded above by
$$ (1+o(1))\,\frac{\pi^2\varepsilon X}{\sqrt{X^2/2+z^2}} e^{C/M_2^6-z^6/\varepsilon}
=(1+o(1))\,2\pi^2\varepsilon\,a(\theta)e^{C/M_2^6-z^6/\varepsilon},$$
up to tails bounded by $O(\varepsilon^{-C}e^{-4M_1^2})=o(\varepsilon^N)$ for every fixed $N$, since $M_1=\log(1/\varepsilon)$. The four reflected quadrants cancel the squared factor $1/4$ from $f$. In the active annulus the angular energy is $\int P^2/H(t)\,dt=\int P^2/(2t)\,dt+O(T^{-3/2})$. The radial derivative is $P'(1-E_t)-P\partial_t E_t$; the second term has squared weighted norm $O(T^{-7/2})$, and Cauchy–Schwarz bounds the cross term by $o(T^{-1/2})$. Thus (P) bounds the annular energy in the reduced variables.

In the exterior the angular part from $E_T$ costs $O_{M_2}(1/T)$: on its support after multiplication by $\chi$, $X\le2R$, and for $\rho\ge4R$ one has $z\ge\rho/2$, so $\int_R^\infty e^{-z^6/\varepsilon}d\rho/\rho$ on that support is $O_{M_2}(1)$. The derivative of $\chi$ costs $O_{M_2}(T^{-2})$ using $\int a E_T^2=O(T^{-2})$ and the same integral with an extra factor $(\rho/R)^2$. Including the Dirichlet factor $\varepsilon$ and letting $\varepsilon\downarrow0$, then $M_2\to\infty$, $r\downarrow0$, gives
$$\limsup_{\varepsilon\downarrow0}\frac{\operatorname{cap}_\varepsilon(A^*,B)}{\varepsilon^2e^{-1/\varepsilon}/\sqrt{\log(1/\varepsilon)}}\le2\pi^2\sqrt{6K}=C_G.\tag{3.4}$$

#### Step 6: Matching capacity lower bound by a six-dimensional flow

Let $q=q_{A^*,B}$. We use a square-integrable vector density $\mathbf J$ in $B_r$ with zero distributional divergence, zero lateral flux and unit positive through-flux at the two ends $s=\pm r$, supported there in fixed compact subsets of the two valleys. The flatness estimate of Theorem 1 gives
$$1-o(1)=\int_{s=-r}qJ_s-\int_{s=r}qJ_s=-\int_{B_r}\nabla q\cdot\mathbf J.$$
Cauchy–Schwarz and the metric bound of Step 3 give
$$\operatorname{cap}_\varepsilon(A^*,B)\ge\frac{(1-o(1))\varepsilon e^{-1/\varepsilon}}{(1+Cr^2)\int_{B_r}|\mathbf J|^2e^{(L-1)/\varepsilon}}.\tag{3.5}$$

**Planar stream and joins.** Write $X=\sqrt2s$, $\rho=\sqrt{X^2+z^2}$ and $\rho_0=\sqrt{s^2+z^2}$. Put $A(\theta)=K^{-1}\int_0^\theta a(v)\,dv$ and $D(u)=\operatorname{arsinh}(u)/(\sqrt2 K)$ for $0\le u\le1$, so $D(\sin\theta)=A(\theta)$, $D(1)=1$ and $D'$ is bounded and nonnegative. In the first quadrant define
$$\Psi(s,z)=\tfrac12\begin{cases}
0,&\rho\le\sqrt{h_0R},\\
A(\theta)P(t),&\sqrt{h_0R}<\rho<R,\\
D(\min\{z/R,1\}),&\rho\ge R.
\end{cases}$$
Extend evenly in $s$, oddly in $z$, and set $J_1=\partial_z\Psi$, $J_2=-\partial_s\Psi$. The stream is Lipschitz for each $\varepsilon$: both circle traces agree, it vanishes on $z=0$, and $A'(\pi/2)=0$. It is constant across the outer strip edge $z=R$ in trace. Thus mixed derivatives commute distributionally; the normal flux through each join is the tangential derivative of the common trace, with consistent orientation. Its integral through any vertical section is $\Psi(s,r)-\Psi(s,-r)=1$. At $s=\pm r$ the density $J_1$ is nonnegative and supported on $|z|\le R$.

**Lift.** Fix $R_0>2$, $c_0=(R_0+1)^2$, $\sigma(s)=\sqrt{s^4+c_0\varepsilon}$. Take smooth compactly supported densities $g,\chi_0$ on $(-R_0,R_0)$, obtained by truncating and normalizing $e^{-x^2}/\sqrt\pi$, each with $\int g^2 e^{x^2}dx$ (respectively $\chi_0$) at most $(1+o_{R_0}(1))/\sqrt\pi$ as $R_0\to\infty$. Set
$$\xi=(r_y^2-\sigma)/\sqrt\varepsilon,\qquad u=w\rho_0/\sqrt\varepsilon,\qquad H_0=\frac{\rho_0\,g(\xi)\chi_0(u)}{2\pi r_y\varepsilon}.$$
On the planar support put
$$J_s=H_0J_1,\quad J_z=H_0J_2,\quad J_y=\frac{\sigma'(s)}{2r_y}\frac{y}{r_y}J_s,\quad J_w=-H_0\frac{w}{\rho_0}\frac{sJ_1+zJ_2}{\rho_0},$$
with zero extension. Here $r_y\ge\eta$, $\rho_0\ge h_0/\sqrt2$ and $|w|\le R_0\sqrt\varepsilon/\rho_0$. There is no lateral flux since $r_y<2r$, $|w|<r$ and the planar field vanishes near $|z|=r$. For fixed $(\xi,u,\omega)$, $\omega\in S^2$, parametrize $y=\omega\sqrt{\sigma+\sqrt\varepsilon\xi}$, $w=\sqrt\varepsilon u/\rho_0$. The pullback of $\nabla q\cdot\mathbf J$ times the volume element is exactly the planar field applied to the pulled-back $q$, times $g(\xi)\chi_0(u)d\xi\,du\,d\omega/(4\pi)$ and $ds\,dz$. This is the chain rule with the two transport components above. Integrating by parts for each sheet proves weak divergence cancellation and flux matching for the full lift. In particular $\int J_s\,dy\,dw=J_1$. At the two ends $r_y\to r$, $w,z\to0$ uniformly, so $L-1\to-r^6/2+3r^8/16<0$ there. The face supports and signs therefore satisfy (3.5).

**Complete transverse cost.** Changing variables as above, the weighted squared norm integrated in $y,w$ equals
$$\frac{\rho_0 e^{U/\varepsilon}}{2\pi\varepsilon}\int\frac{g(\xi)^2\chi_0(u)^2}{r_y}\exp\left((\xi+d_s)^2+u^2+w^6/\varepsilon\right)
\left[\left(1+\frac{\sigma'^2}{4r_y^2}\right)J_1^2+J_2^2+\frac{w^2}{\rho_0^2}\left(\frac{sJ_1+zJ_2}{\rho_0}\right)^2\right]d\xi\,du,$$
where $d_s=(\sigma-s^2)/\sqrt\varepsilon$. Here $w^6/\varepsilon=O_{R_0}(\sqrt\varepsilon/M_1^6)$ and $w^2/\rho_0^2=O_{R_0}(M_1^{-4})$. Split at $|s|=m\eta$ with $m$ large compared with $R_0$.

* On $|s|\ge m\eta$, rationalizing $\sigma-s^2$ gives $d_s=O_{R_0}(m^{-2})$, $r_y/|s|=1+O_{R_0}(m^{-2})$, and $1+\sigma'^2/(4r_y^2)=2+O_{R_0}(m^{-2})$. Thus, apart from $e^{U/\varepsilon}/(2\pi^2\varepsilon)$, the cost is bounded above by
$$\bigl(1+o_{R_0}(1)+O_{R_0}(m^{-2})+o_\varepsilon(1)\bigr)\frac{\rho_0}{|s|}(2J_1^2+J_2^2).$$
* On $|s|<m\eta$, use instead $r_y\ge\eta$, $d_s\le R_0+1$, $|\sigma'|\le2|s|$. The corresponding bound is $C_{m,R_0}(\rho_0/\eta)(2J_1^2+J_2^2)$. This keeps the shift and the actual sheet metric at the axis.

**Annular cost.** We have $2J_1^2+J_2^2=2|\nabla_{X,z}\Psi|^2$ and $ds\,dz=dX\,dz/\sqrt2$. Thus the first region gives the weight $\sqrt2\rho_0/|s|=1/a(\theta)$, and the second a bound $C_{m,R_0}\rho/\eta$. Also $e^{U/\varepsilon}\le e^{M_2^{-6}}$. The four quadrants cancel the factor $1/4$ from $\Psi$. On the first region the angular coefficient satisfies $\int A'^2/a\le1/K$. The radial coefficient satisfies
$$\int_{\cos\theta\ge\sqrt2 m\eta/\rho}\frac{A^2}{a}\,d\theta\le 2\log(\rho/\eta)+O_m(1)=2t+2\log M_1+O_m(1),$$
by the expansion of $a$. On the second region the angular width is $O_m(\eta/\rho)$ and $A'=O_m(\eta/\rho)$, $|A|\le1$. Its contributions to the two coefficients are respectively $O_{m,R_0}((\eta/\rho)^2)$ and $O_{m,R_0}(1)$. Since $\rho\ge h_0$ on the support, the first of these is $o(1)$ uniformly. Apply (D) with the **whole** additive weight $C_T=2\log M_1+C_{m,R_0}=o(T)$. Thus after removing $e^{M_2^{-6}}/(2\pi^2\varepsilon)$, the cost is at most
$$\bigl(1+o_{R_0}(1)+O_{R_0}(m^{-2})+o_\varepsilon(1)\bigr)\sqrt{2T/K}.$$

**Exterior cost.** On $\rho\ge R$ one has $J_2=0$, $|J_1|\le C/R$, $|z|\le R$ on the support and $e^{U/\varepsilon}\le e^{M_2^{-6}-c s^6/\varepsilon}$. The two transverse bounds above are jointly bounded by $C_{m,R_0}\rho_0/|s|$ times the quadratic form for $s\ne0$. For $0<X<R$ the admissible vertical width is $R-\sqrt{R^2-X^2}\le X^2/R$, so the corner contributes at most $C_{m,R_0}\int_0^R(R/X)R^{-2}(X^2/R)\,dX=O_{m,R_0}(1)$. For $X\ge R$ the ratio $\rho_0/|s|$ is bounded, and the contribution is $O_{m,R_0}(R^{-1}\int_0^\infty e^{-cs^6/\varepsilon}ds)=O_{m,R_0,M_2}(1)$. These estimates use the same removed prefactor. This is $o(\sqrt T)$ at fixed auxiliary parameters.

Inserting the bounds into (3.5), letting $\varepsilon\downarrow0$ first and then $m\to\infty$, $R_0,M_2\to\infty$ and $r\downarrow0$, yields
$$\liminf_{\varepsilon\downarrow0}\frac{\operatorname{cap}_\varepsilon(A^*,B)}{\varepsilon^2e^{-1/\varepsilon}/\sqrt{\log(1/\varepsilon)}}\ge2\pi^2\sqrt{6K}=C_G.\tag{3.6}$$

#### Step 7: Conclusion and exclusion of integer $q$
Combining (3.4) and (3.6) proves (3.2). Combining (3.2) with Theorem 1(3) and Step 2 proves (3.3). Finally, `MAISO73.NoIntegerLogExponent.no_integer_log_exponent` shows that no triple $(C, \alpha, q) \in (0,\infty) \times \mathbb{R} \times \mathbb{Z}$ can match (3.3). $\square$

---

## 4. Additional positive results: networks and three gate classes

The counterexample settles the question independently of this section. Here are sufficient hypotheses for a local computation to give the global prefactor. We distinguish two local boundary problems so that the upper tests really glue and the lower tests require flatness on compact subsets of the valleys.

### Theorem 3A (Finite valley networks)

Let $U_0=U,\ldots,U_{M+1}=U_B$ be the finitely many components of $\{L<h\}$, by compact semianalytic topology [BM88]. Choose finitely many disjoint closed Lipschitz gate boxes with disjoint neighborhoods avoiding the electrodes. Each box $D$ is assigned two distinct labels $i,j$. Assume:

1. In the complement of the box interiors, $\{L\le h\}$ is covered by disjoint compact sets $F_i$ containing the exterior parts of $U_i$, respectively. On $\partial D$, the low set $\{L\le h\}$ has neighborhoods assigned the two corresponding constant values by $F_i,F_j$. The graph of boxes connects $0$ to $M+1$.
2. Choose fixed compact face patches of positive surface measure $E_i\subset\partial D\cap U_i$ and $E_j\subset\partial D\cap U_j$. Let $c_D^-$ be the infimum of the weighted energy in $D$ with traces one and zero there and free remaining boundary. Let $c_D^+$ use a fixed Lipschitz trace between zero and one, equal to the respective constants on the patches and on neighborhoods of the two low boundary pieces. Assume the two costs are asymptotic to a common $c_D$, with $\varepsilon^N e^{-h/\varepsilon}\lesssim c_D\lesssim\varepsilon^{-N}e^{-h/\varepsilon}$. Equivalently for the proof, it suffices to bound $c_D^-$ below and $c_D^+$ above by that scale with relative errors tending to zero. One can also use a family of boxes shrinking to the gate, taking the limsup of relative errors first in $\varepsilon$ and then sending the box radius to zero.

Write $c_{ij}=\sum_{D:i,j}c_D$. Then
$$\operatorname{cap}_\varepsilon(A^*,B)=(1+o(1))\min_{v_0=1,\ v_{M+1}=0}\sum_{i<j}c_{ij}(v_i-v_j)^2.\tag{4.1}$$
This gives addition for parallel passes and $(c_1^{-1}+c_2^{-1})^{-1}$ for two passes in series (`series_network_capacity`).

**Proof.** Clip the minimizing vector to $[0,1]$. In each box take the upper test, scaled by $v_i-v_j$ and shifted by $v_j$. On the exterior use the prescribed traces and value $v_i$ on a small fixed closed neighborhood of each $F_i$. These data are uniformly Lipschitz on their union: each trace is already constant in a neighborhood of the corresponding low boundary, and the other compact pieces have positive separation. A Lipschitz extension gives a global $H^1$ test with the additional exterior gradients confined to $L\ge h+\eta$ for some $\eta>0$. The ratio of the extra cost to the network minimum is $O(\varepsilon^{1-N}e^{-\eta/\varepsilon})=o(1)$: the minimum is at least the least edge cost along a fixed connecting path divided by its length, by Cauchy–Schwarz.

For the lower bound take the global minimizer $q$. In each valley its oscillation on the finitely many compact patches is exponentially small, say $\le\eta_\varepsilon$. Indeed enclose the patches in a connected domain compactly contained in the valley and use the estimate of Theorem 1 on electrode valleys. Elsewhere Poincaré with the domain mean and (2.1) bound the $L^2$ deviation by a polynomial times $e^{-(h-\max L)/(2\varepsilon)}$ on this domain. The interior mean-value estimate for the harmonic equation on balls of radius $\varepsilon$ multiplies this by at most $C\varepsilon^{-d/2}$, since the rescaled drift is bounded. Take these means for $v_i$, with $v_0=1$, $v_{M+1}=0$. In each box truncate and rescale $q$ between the two nearest ends of the patch value intervals, obtaining a lower bound $c_D^-(|v_i-v_j|-2\eta_\varepsilon)_+^2$. Summing, the absolute error from dropping $2\eta_\varepsilon$ is $O(\eta_\varepsilon\sum_D c_D^-)$, exponentially small relative to the minimum. This proves (4.1).

If every edge cost after removing $e^{-h/\varepsilon}$ has a power and integer-log leading term, so does the effective conductance. Eliminate each interior vertex with incident conductances $c_i$ by adding $c_i c_j/\sum_l c_l$ between neighbors, the result of minimizing over that vertex. Omit isolated vertices. All these operations preserve positive leading terms without cancellation.

---

### Theorem 3B (Local capacity for three gate classes)

*In the setting of Theorem 1 with the local boundary conventions of Theorem 3A, let $K$ be a local minimizing gate component between $U_i$ and $U_j$ admitting an analytic coordinate chart $\Phi$ with $D\Phi = I$ on $K$ (or Riemannian metric tensor $G$ satisfying $(1 - \omega(r)) I \preceq G \preceq (1 + \omega(r)) I$ on shrinking neighborhoods $D_r$ of $K$). Here $\operatorname{cap}_\varepsilon^{\mathrm{loc}}$ denotes the leading scale common to the two boundary problems in the shrinking-box sense of Theorem 3A. The local formulas are:*

1. **Class I — Separable Singular Gates (Degenerate Unstable + Arbitrary Real-Analytic Singular Stable Part):**
   Suppose $L(\Phi(s, y)) = h - a s^{2k} + g(y)$ on $(-r, r) \times \Omega_y$, where $k \in \mathbb{Z}_{\ge 1}$, $a > 0$, and $g \colon \Omega_y \to [0, \infty)$ is **any** real-analytic nonnegative function with compact nonempty zero set $g^{-1}(0) \Subset \Omega_y$ having resolution data $(c_{\mathrm{stab}}, \lambda_{\mathrm{stab}}, m_{\mathrm{stab}})$ (so $\int_{\Omega_y} e^{-g(y)/\varepsilon}\,dy = c_{\mathrm{stab}}\,\varepsilon^{\lambda_{\mathrm{stab}}}(\log\frac{1}{\varepsilon})^{m_{\mathrm{stab}} - 1}(1 + o(1))$ unconditionally by Theorem 1(2)). Then
   $$\operatorname{cap}_\varepsilon^{\mathrm{loc}}(K) \;=\; \frac{c_{\mathrm{stab}}\,a^{1/(2k)}}{2\Gamma(1 + \frac{1}{2k})}\,\varepsilon^{1 - \frac{1}{2k} + \lambda_{\mathrm{stab}}}\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{m_{\mathrm{stab}} - 1} e^{-h/\varepsilon}\bigl(1 + o(1)\bigr). \tag{4.2}$$
   For a unique gate of Class I, Theorem 1(3) yields
   $$\mathbb{E}_x[\tau_{B_\rho}] \;=\; \frac{2 c_A \Gamma(1 + \frac{1}{2k})}{c_{\mathrm{stab}}\,a^{1/(2k)}}\,\varepsilon^{\lambda_A - \lambda_{\mathrm{stab}} - 1 + \frac{1}{2k}}\,\bigl(\log\tfrac{1}{\varepsilon}\bigr)^{m_A - m_{\mathrm{stab}}}\,e^{h/\varepsilon}\bigl(1 + o(1)\bigr). \tag{4.3}$$
   *Special cases (`MAISO73.PositiveSide`):*
   - *Morse gate* ($k = 1$, $a = \mu_-/2$, $g(y) = \frac{1}{2} y^\top H_+ y$): $\lambda_{\mathrm{stab}} = \frac{d-1}{2}$, $m_{\mathrm{stab}} = 1$, $c_{\mathrm{stab}} = (2\pi)^{(d-1)/2}/\sqrt{\det H_+}$, recovering Wang–Zhu [WZ26, Theorem 2.3] ($\alpha = \lambda_A - d/2$, $q = m_A - 1$).
   - *Diagonal monomial gate* ($g(y) = \sum_{j=1}^{d-1} b_j y_j^{2\ell_j}$): $\lambda_{\mathrm{stab}} = \sum_{j=1}^{d-1} \frac{1}{2\ell_j}$, $m_{\mathrm{stab}} = 1$, recovering Delande's exponents [Del26] directly for **mean transition times** (with arbitrary singular wells!).
   - *Negative logarithmic power:* A local crossing $g=y_1^2y_2^2$ has stable exponent $1/2$ and multiplicity two. The zero axes continue to the boundary of a planar chart, so for an example with compact transverse zero set use $g(y)=(y_1^2+y_2^2-1)^2((y_1-1)^2+y_2^2-1)^2$ in a disk of radius three. The two circles meet transversely at two points. Those charts give $m_{\rm stab}=2$, whereas the regular circle arcs give $m_{\rm stab}=1$ at the same exponent. With a Morse source and a quadratic unstable direction in three dimensions the exponents from (4.3) are $\alpha=1/2$ and $q=-1$. This is a local capacity calculation conditional on the indicated well and gate geometry.

2. **Class II — Morse–Bott Smooth Submanifold Gates:**
   Suppose $K = M^k \subset \{L = h\}$ is a compact connected smooth $k$-dimensional submanifold ($0 \le k \le d - 1$) along which the transverse Hessian $H_\perp(\theta) = \operatorname{diag}(-\mu(\theta), H_+(\theta))$ has one strictly negative eigenvalue $-\mu(\theta) < 0$ and $d - k - 1$ strictly positive eigenvalues uniformly over $\theta \in M^k$. Then
   $$\operatorname{cap}_\varepsilon^{\mathrm{loc}}(M^k) \;=\; \varepsilon^{(d-k)/2} e^{-h/\varepsilon} \left(\int_{M^k} \frac{\mu(\theta)(2\pi)^{(d-k)/2 - 1}}{\sqrt{|\det H_\perp(\theta)|}}\,d\mathcal{H}^k(\theta)\right)\bigl(1 + o(1)\bigr), \tag{4.4}$$
   yielding $\alpha = \lambda_A - \frac{d-k}{2} \in \mathbb{Q}$ and $q = m_A - 1 \in \mathbb{Z}_{\ge 0}$.

3. **Class III — Non-Separable Homogeneous Isolated Gates:**
   Suppose $K = \{z^*\}$ is an isolated gate point where $L(z^* + w) = h + P_m(w) + O(|w|^{m+1})$ with $P_m$ a homogeneous polynomial of degree $m \ge 2$ on $\mathbb{R}^d$ such that $P_m$ is nondegenerate on $\{P_m = 0\} \cap S^{d-1}$ (i.e., $\nabla P_m \neq 0$ on $\{P_m = 0\} \cap S^{d-1}$), so $\{P_m < 0\} \cap S^{d-1}$ decomposes into finitely many smooth spherical sectors $\mathcal{S}_A \sqcup \mathcal{S}_B$ connected to $U_i$ and $U_j$ respectively. Rescaling $w = \varepsilon^{1/m} W$ gives
   $$\operatorname{cap}_\varepsilon^{\mathrm{loc}}(\{z^*\}) \;=\; \mathcal{C}_{\mathrm{hom}}(P_m; \mathcal{S}_A, \mathcal{S}_B)\,\varepsilon^{1 + \frac{d-2}{m}}\,e^{-h/\varepsilon}\,\bigl(1 + o(1)\bigr), \tag{4.5}$$
   where the renormalized harmonic capacity
   $$\mathcal{C}_{\mathrm{hom}}(P_m; \mathcal{S}_A, \mathcal{S}_B) \;:=\; \inf\left\{\int_{\mathbb{R}^d} |\nabla F(W)|^2 e^{-P_m(W)}\,dW : F \in H^1_{\mathrm{loc}}(\mathbb{R}^d),\; \lim_{R\to\infty} F(R\omega) = \mathbf{1}_{\mathcal{S}_A}(\omega) \text{ on } \mathcal{S}_A \cup \mathcal{S}_B\right\} \;\in\; (0, \infty)$$
   is strictly positive and finite. For a unique gate of Class III, $\alpha = \lambda_A - 1 - \frac{d-2}{m} \in \mathbb{Q}$ and $q = m_A - 1 \in \mathbb{Z}_{\ge 0}$, while $C = c_A / \mathcal{C}_{\mathrm{hom}}$ is intrinsically PDE-spectral (e.g., for the planar monkey saddle $P_3(x,y) = x^3 - 3xy^2$ in $d = 2$, $\beta = 1 + 0 = 1$, $\alpha = \lambda_A - 1$).

### Proof of Theorem 3B

Here a local capacity asymptotic means matching bounds for the two tests of Theorem 3A as the box shrinks. The two sides or groups of sectors are assumed to enter the indicated valleys. For a global conclusion impose the exterior hypothesis of Theorem 3A. The metric and volume distortion is $1+o_r(1)$ relative to the product metric in the coordinates used below.

**Class I.** Take the box $[-r,r]\times\Omega_{y,r}$, enclosing the stable zero set with $g>2ar^{2k}$ on the lateral boundary, for example by a small regular sublevel. Write
$$I_\varepsilon=\int_{-r}^r e^{-a t^{2k}/\varepsilon}dt\sim 2\Gamma(1+1/(2k))(\varepsilon/a)^{1/(2k)}.$$
The profile $I_\varepsilon^{-1}\int_s^r e^{-a t^{2k}/\varepsilon}dt$ has energy $\varepsilon e^{-h/\varepsilon}\int e^{-g/\varepsilon}dy/I_\varepsilon$ in the product metric. Keep its exact end values. In a fixed lateral collar lying strictly above $h$ interpolate to a fixed Lipschitz function of $s$ with those end values. The derivative costs there are polynomial times an exponentially smaller weight. Conversely impose the two end traces on the compact patches $g\le ar^{2k}/2$, where $L<h$. Drop the stable derivatives and use weighted Cauchy–Schwarz on each such longitudinal segment. This gives the same expression with the stable integral restricted to the patches; the discarded tail is exponentially small. This proves (4.2), hence (4.3).

**Class II.** The negative line bundle is oriented by the two distinct valley labels. Use normal coordinates $(\theta,s,y)$, with $\theta\in M$, $|s|\le r$ and $|y|\le Br$ in the positive bundle. With $B$ sufficiently large the lateral boundary is uniformly above $h$ for each fixed small $r$, and with $b>0$ sufficiently small the end patches $|y|\le br$ lie strictly below $h$. The Taylor formula is
$$L-h=-\mu(\theta)s^2/2+\langle H_+(\theta)y,y\rangle/2+O(r)(s^2+|y|^2).$$
For the upper bound use the preceding Gaussian profile with $a=\mu(\theta)/2$, $k=1$, and the same lateral interpolation. Its derivative in $s$ is bounded by $C\varepsilon^{-1/2}e^{-\mu s^2/(2\varepsilon)}$. Its base derivatives are bounded by $C(1+|s|/\sqrt\varepsilon)e^{-\mu s^2/(2\varepsilon)}$ by differentiating the shorter Gaussian tail and its normalization. Thus after squaring, multiplying by the Gibbs weight and scaling $s,y$ by $\sqrt\varepsilon$, both bounds have an integrable Gaussian majorant after taking out their indicated powers of $\varepsilon$, uniformly on the compact base. The tangential contribution is lower order. The transverse one gives, per unit base volume,
$$\varepsilon e^{-h/\varepsilon}\frac{(2\pi\varepsilon)^{(d-k-1)/2}}{\sqrt{\det H_+}}\sqrt{\frac{\mu}{2\pi\varepsilon}}.$$
For the lower bound integrate the reciprocal of $\int_{-r}^r e^{(L-h)/\varepsilon}ds$ on the end patches by the segment inequality. Bound $L-h$ above by replacing $\mu$ by $\mu-Cr$ and $H_+$ by $H_++CrI$ in the quadratic form, and enlarge the longitudinal Gaussian integral to the real line. This yields the displayed constant with those replacements. The errors vanish with $r$. These estimates are intrinsic on the positive bundle, since they use its norm, volume and quadratic form. This proves (4.4).

**Class III.** Write $p(\omega)=P_m(\omega)$. Interpret the ray limits in (4.5) almost everywhere, using the absolutely continuous radial representative on compact annuli. We give the approximation detail at infinity because the weight grows exponentially inside each negative sector. Work in $d\ge2$; in one dimension an isolated pass has negative even leading term and the two serial rays give the segment integral of Class I with no stable variables.

Choose $a>0$ small so $[-3a,3a]$ is a regular band of $p$, and each negative component has an open core $p<-2a$. The low sectors extend disjointly across this band by the flow of $\nabla_S p/|\nabla_S p|^2$. Choose a smooth angular function $G$ in $[0,1]$ equal to the assigned constants $c=0,1$ on the extended sectors up to $p\le 2a$. Use a small physical ball of radius $r$, trace $G$ on its boundary for the upper problem and closed patches $p\le-a$ for the lower one. The remainder in the potential on the whole ball is bounded by $Cr|w|^m$ with $Cr<a/2$, so these are admissible. Scaling $w=\varepsilon^{1/m}W$ extracts $\varepsilon^{1+(d-2)/m}e^{-h/\varepsilon}$, and the weights converge uniformly on compact sets to $e^{-P_m}$. An extension of $G$ smoothed off near the origin has finite energy, since $\nabla_S G$ is supported where $p\ge 2a$.

For the lower bound clip competitors to $[0,1]$ and consider a sequence of bounded rescaled energy. Local weak $H^1$ compactness, strong $L^2$ compactness and weak lower semicontinuity on increasing balls give a limit $F$ of finite homogeneous energy, bounded by the liminf. For core directions $p\le-a$, weighted radial Cauchy–Schwarz from radius $R$ to the outer patch bounds the squared $L^2$ distance to $c$ on those directions by the rescaled energy times
$$\int_R^\infty u^{1-d}e^{-a u^m/2}du.$$
This passes to the limit for almost every $R$ by annular compactness. Finite energy gives an almost-everywhere ray limit on $p<0$ by the same inequality on each fixed negative ray. It equals $c$ on the cores. It is constant throughout each negative component: on any connected compactly contained angular ball the integral of $|\nabla_S F|^2$ on spheres tends to zero along radii tending to infinity by the exponential weight. Poincaré on that ball and bounded convergence identify the limit as constant there. Overlapping balls propagate this through each component. This proves admissibility. The same compactness argument applied to a sequence of whole-space tests with energy tending to zero would give a constant limit with different values on the two groups of cores. Thus the infimum is positive.

For the upper bound it suffices to approximate each clipped whole-space competitor by one equal to $G$ outside a finite ball. Interpolate on $R<|W|<2R$ with derivative $O(1/R)$; the gradient tails of both functions go to zero. Write $u=|W|$. On $p\le-a$, radial Cauchy–Schwarz to infinity gives
$$e^{-u^m p}|F(u,\omega)-c|^2\le C u^{2-d-m}\int_u^\infty |F_v(v,\omega)|^2 v^{d-1} e^{-v^m p}dv,$$
using $v^m-u^m\ge u^{m-1}(v-u)$. Thus the cutoff energy on the core is $O(R^{-m})$ times the energy tail. On $p\ge a$ it tends to zero by exponential decay. On the regular band use the flow coordinates $(p,\beta)$ above, whose volume densities and coordinate derivatives are bounded on the compact band, with volume densities bounded below. For $-a\le p\le a$ compare $F-c$ to its value at $p_0\in[-2a,-a]$ on the same flow line. By the fundamental theorem of calculus, Cauchy–Schwarz and $e^{-u^m p}\le e^{-u^m v}$ for $p_0\le v\le p$, averaging in $p_0$ yields
$$\int_{|p|\le a}|F-G|^2 e^{-u^m p}d\omega\le C\int_{-2a\le p\le-a}|F-c|^2e^{-u^m p}d\omega+C\int_{|p|\le 2a}|\nabla_S F|^2e^{-u^m p}d\omega.$$
Multiplying by $u^{d-1}/R^2$ and integrating on the annulus gives the core error plus a constant times the angular energy tail. This proves the approximation. Now insert a fixed approximant into the scaled physical ball. On compact sets use uniform convergence; beyond its cutoff the derivative is supported in $p\ge 2a$, with a uniform integrable tail $C u^{d-3}e^{-a u^m}du$. Taking the energy infimum proves (4.5). $\square$

---

## 5. Summary Classification Table

| Well $K_A$ | Minimizing Gate | Capacity $\operatorname{cap}_\varepsilon e^{h/\varepsilon}$ | Crossing Time $\mathbb{E}_x[\tau_{B_\rho}] e^{-h/\varepsilon}$ | $(\alpha,\, q)$ |
|---|---|---|---|---|
| Morse ($\lambda_A = d/2, m_A = 1$) | Single Morse saddle | $c_z\,\varepsilon^{d/2}$ | $C$ | $(0,\, 0)$ |
| Arbitrary singular $(\lambda_A, m_A)$ | Single Morse saddle (MAIS-O74) | $c_z\,\varepsilon^{d/2}$ | $C\,\varepsilon^{\lambda_A - d/2}(\log\tfrac{1}{\varepsilon})^{m_A - 1}$ | $(\lambda_A - \frac{d}{2},\, m_A - 1)$ |
| Arbitrary singular $(\lambda_A, m_A)$ | Separable singular $-a s^{2k} + g(y)$ | $c_G\,\varepsilon^{1 - \frac{1}{2k} + \lambda_{\mathrm{stab}}}(\log\tfrac{1}{\varepsilon})^{m_{\mathrm{stab}}-1}$ | $C\,\varepsilon^{\lambda_A - \lambda_{\mathrm{stab}} - 1 + \frac{1}{2k}}(\log\tfrac{1}{\varepsilon})^{m_A - m_{\mathrm{stab}}}$ | $(\mathbb{Q},\, \mathbb{Z}\text{; can be } < 0)$ |
| Arbitrary singular $(\lambda_A, m_A)$ | Morse–Bott submanifold $M^k$ | $c_M\,\varepsilon^{(d-k)/2}$ | $C\,\varepsilon^{\lambda_A - \frac{d-k}{2}}(\log\tfrac{1}{\varepsilon})^{m_A - 1}$ | $(\lambda_A - \frac{d-k}{2},\, m_A - 1)$ |
| Arbitrary singular $(\lambda_A, m_A)$ | Homogeneous isolated $P_m$ | $\mathcal{C}_{\mathrm{hom}}\,\varepsilon^{1 + \frac{d-2}{m}}$ | $C\,\varepsilon^{\lambda_A - 1 - \frac{d-2}{m}}(\log\tfrac{1}{\varepsilon})^{m_A - 1}$ | $(\lambda_A - 1 - \frac{d-2}{m},\, m_A - 1)$ |
| Arbitrary singular $(\lambda_A, m_A)$ | Finite network of disjoint gates | Network conductance $e^{h/\varepsilon}\min_v \sum c_{ij}(v_i-v_j)^2$ | $e^{-h/\varepsilon}M_A(\varepsilon)/\operatorname{cap}_{\mathrm{net}}(\varepsilon)$ | Dominant cut/path exponents |
| Smooth $2$-spheres on $\mathbb{T}^6$ ($\lambda_A = 5/3, m_A = 1$) | Isolated cone-pinched gate $\{0\}$ (Thm 2) | $C_G\,\varepsilon^2 (\log\tfrac{1}{\varepsilon})^{-1/2}$ | $\frac{c_A}{C_G}\,\varepsilon^{-1/3}(\log\tfrac{1}{\varepsilon})^{1/2}$ | $(-\frac{1}{3},\, \mathbf{+\frac{1}{2} \notin \mathbb{Z}})$ |

---

## 6. Machine-Checked Lean 4.33.0 & Numerical Verification

### Lean 4.33.0 Formalization (`MAIS_O73.lean`)
The following supporting results are verified in Lean 4.33.0 + Mathlib with zero `sorry` and clean axioms (`[propext, Classical.choice, Quot.sound]`):
- `MAISO73.Counterexample`: `V_eq_factor`, `V_nonneg`, `V_eq_zero_iff`, `V_le_one_iff`, `V_at_pi`, `L_nonneg`, `L_eq_zero_iff`, `gate_ge_one_at_s_zero`, `gate_uniqueness_at_s_zero`, `optimal_path_barrier`.
- `MAISO73.ThomsonFlow`: `hyperboloid_div_cancel`, `scaling_density_cancel`, `cone_metric_cs`, `cone_dual_cs`.
- `MAISO73.BesselVariational`: `pointwise_young_duality`, `clipped_profile_cost`, `dual_profile_integrand`, `dual_profile_integral_exact`, `dual_profile_integral_lt`, `primal_profile_integrand`, `primal_profile_integral_bound`.
- `MAISO73.NoIntegerLogExponent`: `half_sub_int_ne_zero`, `log_rpow_not_bounded_away`, `power_log_not_bounded_away`, `no_integer_log_exponent`.
- `MAISO73.PositiveSide`: `reversibility_ratio_cancel`, `series_network_capacity`, `separable_singular_exponents`, `morse_reduction`, `singular_well_morse_gate`, `negative_log_exponent_witness`.

### Numerical Verification (`verify.py`)
Running `python3 verify.py` checks:
1. Global nonnegativity, zero set, barrier $h = 1$, optimal path $\gamma_*$, and uniqueness of the gate $\{0\}$ on $2.5 \times 10^5$ points of $\mathbb{T}^6$.
2. Numerical well integral $I_S \approx 12.0011951993$ via two independent 2D reduction formulas (agreement $0.00 \times 10^0$), yielding $c_A = 35.7935924326$, $C_G = 38.1705030048$, and $C_{\mathrm{EK}} = c_A/C_G = 0.9377291263$.
3. Conformal $(t, v)$ 2D finite-volume PDE solver at $L = 2560, 10240$ ($N = 240, 480$): Richardson-extrapolated $E(L)\sqrt{L} = 0.559742$ matches the exact Bessel optimum $0.559769$ (relative error $4.81 \times 10^{-5}$), converging to $\sqrt{K/2} = 0.558223$.
4. The scalar profile checks include the clipped derivative with its additive weight and the auxiliary one-dimensional model integrals.
5. Positive-side checks: one-dimensional scale/speed quadrature on a quartic-well / sextic-saddle periodic potential ($\alpha = -7/12$, ratios converging to $1.0059$ at $\varepsilon = 3 \times 10^{-5}$) and the 3D singular transverse gate $y_1^2 y_2^2$ ($q = -1$, two-term expansion matching to $1.22 \times 10^{-16}$).

---

## References

- [AGV88] V. I. Arnold, S. M. Gusein-Zade, and A. N. Varchenko, *Singularities of Differentiable Maps, Vol. II*, Birkhäuser, 1988.
- [ABM25] M. Assal, J.-F. Bony, and L. Michel, *Metastable diffusions with degenerate drifts*, Ann. Inst. Fourier **75** (2025), 1–33.
- [BEGK04] A. Bovier, M. Eckhoff, V. Gayrard, and M. Klein, *Metastability in reversible diffusion processes I: sharp asymptotics for capacities and exit times*, J. Eur. Math. Soc. **6** (2004), 399–424.
- [BG10] N. Berglund and B. Gentz, *The Eyring–Kramers law for potentials with nonquadratic saddles*, Markov Process. Related Fields **16** (2010), 549–598.
- [BM88] E. Bierstone and P. D. Milman, *Semianalytic and subanalytic sets*, Publ. Math. IHÉS **67** (1988), 5–42.
- [BM97] E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing up the maximum strata of a local invariant*, Invent. Math. **128** (1997), 207–302.
- [Del26] L. Delande, *Sharp spectral gap for some degenerate Witten Laplacians*, arXiv:2410.21899 (2026).
- [Hir64] H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic zero I, II*, Ann. of Math. **79** (1964), 109–326.
- [Wat09] S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*, Cambridge University Press, 2009.
- [WZ26] Y. Wang and L. Zhu, *An Eyring–Kramers formula for singular wells*, arXiv:2611.14603v1 (2026).
