# Refutation of MAIS-O56: An Exact 6-Neuron Equilateral-Triangle Trap for $S_3$ at All Widths $m \ge 6$

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## Abstract

We refute **Conjecture 5.6 (MAIS-O56)** from *MAIS-A5* unconditionally at **every width $m \ge 6$** (in particular every $m \ge 100$), **every initialization scale $\tau > 0$**, and **every threshold $\varepsilon \in (0, 1/\sqrt{2})$**: in the ensemble $\mathcal{T}(S_3, x^2, m, \lambda, \tau)$ of $m$-neuron quadratic networks trained by gradient flow on cross-entropy loss with Euclidean weight decay $\lambda\|\theta\|^2$ from i.i.d. $\mathcal{N}(0, \tau^2)$ initialization, the selection law does **not** converge to the point mass at $\{\mathrm{sgn}, \mathrm{std}\}$ in the double limit $t \to \infty$ followed by $\lambda \to 0$. Instead, a strictly positive probability mass $p_0(m, \tau, \varepsilon) > 0$ (uniform in $\lambda \in (0, \lambda_0)$) is permanently trapped near an explicit **6-neuron equilateral-triangle manifold** $\Phi_\triangle(\mathbb{T}^4) \subset \Theta_6 \hookrightarrow \Theta_m$ whose centered logits have identically zero sign component ($b_{\mathrm{sgn}} \equiv 0$) and standard spectral weight $b_{\mathrm{std}} \equiv 1/\sqrt{2}$, forcing $K_\varepsilon(\theta^{(\lambda)}(t)) = \{\mathrm{std}\}$ for all $t \ge 0$.

Our construction strictly surpasses the upstream width-$m \ge 10$ pentagon refutation (MAIS GitHub Issue #53):
1. **Width range $m \ge 6$** (vs. $m \ge 10$), realized by 3 pairs of neurons arranged at $120^\circ$ intervals on the unit circle in $\mathbb{R}^2$, forming a 4-torus $\mathbb{T}^4$ (vs. $\mathbb{T}^7$).
2. **More than $2.15\times$ higher normalized margin**: $\bar\gamma_\triangle = \frac{1}{108\sqrt{6}} \approx 0.0037801$ (vs. $\bar\gamma_{\mathrm{pent}} = \frac{1}{180\sqrt{10}} \approx 0.0017568$).
3. **Exact critical manifold of $L_\lambda$** for every small $\lambda > 0$, with closed-form weight-decay curve $\lambda(c)$.
4. **Zero external arithmetic oracle**: an exact isometric enlarged-pair embedding $E(t) : \mathbb{R}^{108} \hookrightarrow \mathbb{R}^{126}$ eliminates all three hidden-basis angles $(t_0, t_1, t_2)$ algebraically (zero relaxation loss!), after which exact $\mathbb{Z}_3$-Fourier-$B$ reduction collapses the $126 \times 126$ transported operator $\widehat{K}_{10}(\alpha)$ into **two $17 \times 17$ and two $22 \times 22$ degree-1 trigonometric polynomials** over $\mathbb{Q}(\sqrt{3}, i)$ (plus three constant $1 \times 1$ modes equal to $38/5$), each certified uniformly for all $(\alpha, t) \in \mathbb{R}^4$ by exact Gaussian-integer Fejér–Riesz spectral factors and pure-integer Gershgorin dominance inside the Lean 4.33.0 kernel (`by decide`, `--trust=0`, zero proof gaps, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).
5. **Exact regularized Lyu–Li surrogate monotonicity** for every $\lambda \ge 0$ during radial growth, coupled with a global regularized energy barrier, yielding an unconditional uniform positive-measure capture proof directly for the regularized flow $\dot\theta = -\nabla L_\lambda(\theta)$.

---

## 1. Setup and Main Theorem

Index the permutation group $S_3$ of order $6$ by `Fin 6`:
$$0 = \mathrm{id},\quad 1 = (0\,1\,2),\quad 2 = (0\,2\,1),\quad 3 = (0\,1),\quad 4 = (1\,2),\quad 5 = (0\,2).$$
A width-$m$ quadratic network has parameters $\theta = (u_i, v_i, w_i)_{i=1}^m \in \Theta_m := (\mathbb{R}^6 \times \mathbb{R}^6 \times \mathbb{R}^6)^m \cong \mathbb{R}^{18m}$ with squared Euclidean norm $\|\theta\|^2 = \sum_{i=1}^m \sum_{g \in S_3} (u_i(g)^2 + v_i(g)^2 + w_i(g)^2)$ and logits
$$f_\theta(a, b)(c) = \sum_{i=1}^m (u_i(a) + v_i(b))^2 w_i(c), \qquad a, b, c \in S_3.$$
Its centered logits are $\tilde\ell_\theta(a, b, c) = f_\theta(a, b)(c) - \frac{1}{6}\sum_{c' \in S_3} f_\theta(a, b)(c')$, its classification margins are $q_{a,b,c}(\theta) = f_\theta(a, b)(ab) - f_\theta(a, b)(c)$ for $c \neq ab$, and its normalized margin is $\bar\gamma(\theta) = \min_{a,b,\, c \neq ab} q_{a,b,c}(\theta) / \|\theta\|^3$. The class-function templates $\psi_\rho(a,b,c) = \chi_\rho(abc^{-1})$ ($\|\psi_{\mathrm{sgn}}\|_2^2 = \|\psi_{\mathrm{std}}\|_2^2 = 216$) define the spectral weights
$$b_\rho(\theta) = \frac{\langle \tilde\ell_\theta, \psi_\rho \rangle}{\|\tilde\ell_\theta\|_2 \|\psi_\rho\|_2}, \qquad \rho \in \{\mathrm{sgn}, \mathrm{std}\}.$$
Training runs gradient flow $\dot\theta(t) = -\nabla L_\lambda(\theta(t))$ on the regularized cross-entropy loss
$$L_\lambda(\theta) = L_0(\theta) + \lambda \|\theta\|^2, \qquad L_0(\theta) = \frac{1}{36} \sum_{a, b \in S_3} \log\!\left(1 + \sum_{c \neq ab} e^{-q_{a,b,c}(\theta)}\right),$$
from i.i.d. $\mathcal{N}(0, \tau^2)$ coordinates.

**Theorem 1 (Unconditional Refutation of Conjecture 5.6 for All Widths $m \ge 6$).**
*For every width $m \ge 6$, every initialization scale $\tau > 0$, and every threshold $\varepsilon \in (0, 1/\sqrt{2})$, there exist explicit constants $p_0 = p_0(m, \tau, \varepsilon) > 0$ and $\lambda_0 = \lambda_0(m, \varepsilon) > 0$ such that for every $\lambda \in (0, \lambda_0)$ and every $t \ge 0$,*
$$\mathbb{P}_{\theta(0) \sim \mathcal{N}(0, \tau^2 I_{18m})}\!\Big(|b_{\mathrm{sgn}}(\theta^{(\lambda)}(t))| < \varepsilon \;\text{ and }\; \big|b_{\mathrm{std}}(\theta^{(\lambda)}(t)) - \tfrac{1}{\sqrt{2}}\big| < \varepsilon\Big) \;\ge\; p_0 \;>\; 0.$$
*Consequently, for every $\varepsilon \in (0, 1/\sqrt{2})$ (whether nonexceptional or not),*
$$\limsup_{\lambda \to 0} \limsup_{t \to \infty} \mathbb{P}\!\big(K_\varepsilon(\theta^{(\lambda)}(t)) = \{\mathrm{sgn}, \mathrm{std}\}\big) \;\le\; 1 - p_0 \;<\; 1,$$
*and Conjecture 5.6 is false.*

---

## 2. The 6-Neuron Equilateral-Triangle Manifold $\Phi_\triangle(\mathbb{T}^4)$

Let $\rho : S_3 \to O(2)$ be the real orthogonal standard irreducible representation in the orthonormal basis $e_1 = (1, -1, 0)/\sqrt{2}$, $e_2 = (1, 1, -2)/\sqrt{6}$ of $\{x \in \mathbb{R}^3 : \sum x_i = 0\}$:
$$\rho(0) = I_2,\quad \rho(1) = \begin{pmatrix} -\tfrac12 & -\tfrac{\sqrt3}{2} \\ \tfrac{\sqrt3}{2} & -\tfrac12 \end{pmatrix},\quad \rho(2) = \begin{pmatrix} -\tfrac12 & \tfrac{\sqrt3}{2} \\ -\tfrac{\sqrt3}{2} & -\tfrac12 \end{pmatrix},$$
$$\rho(3) = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix},\quad \rho(4) = \begin{pmatrix} \tfrac12 & \tfrac{\sqrt3}{2} \\ \tfrac{\sqrt3}{2} & -\tfrac12 \end{pmatrix},\quad \rho(5) = \begin{pmatrix} \tfrac12 & -\tfrac{\sqrt3}{2} \\ -\tfrac{\sqrt3}{2} & -\tfrac12 \end{pmatrix}.$$
Fix $\kappa := (2/3)^{1/3}$ and $r_0 := (1, 0)^\top$. For angles $(\alpha, t_0, t_1, t_2) \in \mathbb{R}^4$, place three unit vectors at equilateral $120^\circ$ spacing,
$$p_j(\alpha) := \big(\cos(\alpha + \tfrac{2\pi j}{3}),\, \sin(\alpha + \tfrac{2\pi j}{3})\big)^\top \qquad (j \in \{0, 1, 2\}),$$
and attach to each vertex $j$ an orthonormal hidden basis $q_{j,0}(t_j) := (\cos t_j, \sin t_j)^\top$, $q_{j,1}(t_j) := (-\sin t_j, \cos t_j)^\top$. Define the 6-neuron parameter $\Phi_\triangle(\alpha, t) \in \Theta_6$ with neuron $i = 2j + s$ ($j \in \{0,1,2\},\, s \in \{0,1\}$) given by
$$u_{2j+s}(a) = \kappa\, p_j(\alpha)^\top \rho(a) q_{j,s}(t_j),\qquad v_{2j+s}(b) = \kappa\, q_{j,s}(t_j)^\top \rho(b) r_0,\qquad w_{2j+s}(c) = \kappa\, p_j(\alpha)^\top \rho(c) r_0.$$
For any width $m \ge 6$, embed $\Phi_\triangle^{(m)}(\alpha, t) := (\Phi_\triangle(\alpha, t), 0, \dots, 0) \in \Theta_m$ by padding $m - 6$ zero neurons.

**Theorem 2 (Exact Algebraic, Spectral, Margin, KKT, and Critical-Manifold Properties — `MAIS_O56_Triangle.lean`).**
*For every $(\alpha, t) \in \mathbb{R}^4$ and every $c > 0$:*
1. **Exact logits:** Summing over $s \in \{0,1\}$ cancels the hidden basis $q_{j,0} q_{j,0}^\top + q_{j,1} q_{j,1}^\top = I_2$, and summing over the tight equilateral frame $\sum_{j=0}^2 p_j(\alpha) = 0$, $\sum_{j=0}^2 p_j(\alpha) p_j(\alpha)^\top = \frac32 I_2$ yields
   $$f_{\Phi_\triangle(\alpha, t)}(a, b)(c) \;=\; 3 \kappa^3\, r_0^\top \rho((ab)^{-1} c) r_0 \;=\; 2\,\rho((ab)^{-1} c)_{0,0},$$
   which is automatically centered ($\sum_c f_{\Phi_\triangle}(a,b)(c) = 0$).
2. **Exact spectral weights:** $\|\tilde\ell_{\Phi_\triangle}\|_2^2 = 432$, $\langle \tilde\ell_{\Phi_\triangle}, \psi_{\mathrm{sgn}} \rangle = 0$, $\langle \tilde\ell_{\Phi_\triangle}, \psi_{\mathrm{std}} \rangle = 216$, so
   $$b_{\mathrm{sgn}}(\Phi_\triangle(\alpha, t)) \;\equiv\; 0, \qquad b_{\mathrm{std}}(\Phi_\triangle(\alpha, t)) \;\equiv\; \frac{1}{\sqrt{2}}.$$
3. **Exact margins and active set:** With $g = (ab)^{-1} c$, the margin $q_{a,b,c}(\Phi_\triangle) = 2 - 2\rho(g)_{0,0}$ takes exact values
   $$q_{a,b,c}(\Phi_\triangle) = \begin{cases} 0 & g = 0, \\ 1 & g \in \{4, 5\} \;\;(\text{72 active triples } \mathcal{A}_\triangle), \\ 3 & g \in \{1, 2\} \;\;(\text{72 three-cycle triples}), \\ 4 & g = 3 \;\;(\text{36 transposition triples}). \end{cases}$$
4. **Exact norm and normalized margin:** $\|\Phi_\triangle(\alpha, t)\|^2 = 54 \kappa^2$, hence
   $$\bar\gamma^* := \bar\gamma(\Phi_\triangle(\alpha, t)) = \frac{1}{(54 \kappa^2)^{3/2}} = \frac{1}{108\sqrt{6}} \approx 0.0037800768.$$
5. **Exact uniform KKT equation:** With uniform multiplier $\mu_0 := \kappa^2 / 2$ on all 72 active triples $\mathcal{A}_\triangle$,
   $$\mu_0 \sum_{(a,b,c) \in \mathcal{A}_\triangle} \nabla q_{a,b,c}(\Phi_\triangle(\alpha, t)) \;=\; 2\,\Phi_\triangle(\alpha, t).$$
6. **Exact critical manifold of $L_\lambda$:** For every $c > 0$, the matrix $M_r := \sum_g r(g) \rho(g)$ of any right-class residual kernel $r$ is diagonal, hence preserves $r_0 = (1, 0)^\top$ identically. Therefore $-\nabla L_0(c\,\Phi_\triangle(\alpha, t)) = 2\,\lambda(c)\, c\,\Phi_\triangle(\alpha, t)$, i.e., $\nabla L_{\lambda(c)}(c\,\Phi_\triangle(\alpha, t)) = 0$ on the entire 4-torus, where
   $$\lambda(c) \;=\; \frac{\kappa c}{12} \cdot \frac{e^{-c^3} + 3 e^{-3 c^3} + 2 e^{-4 c^3}}{1 + 2 e^{-c^3} + 2 e^{-3 c^3} + e^{-4 c^3}}.$$
7. **Exact hidden-basis orthogonal equivariance and isometric enlarged-pair reduction:** The pair-orthogonal rotation $V_t \in O(108)$ acting by $R(t_j)$ on $(u_{2j}, u_{2j+1})$ and $(v_{2j}, v_{2j+1})$ while fixing $w$ satisfies $V_t \Phi_\triangle(\alpha, 0) = \Phi_\triangle(\alpha, t)$, $\|V_t \theta\|^2 = \|\theta\|^2$, and $f_{V_t \theta} = f_\theta$ whenever $w_{2j} = w_{2j+1}$. For general perturbations $\delta\theta \in \mathbb{R}^{108}$ (including pair-difference modes $\delta w_{j,-} := (\delta w_{2j} - \delta w_{2j+1})/\sqrt{2}$), the hidden-basis angles $(t_0, t_1, t_2)$ enter **purely linearly** through the pair $(z_{j,c}, z_{j,s}) := (\cos(2t_j)\,\delta w_{j,-},\, \sin(2t_j)\,\delta w_{j,-})$ (`enlarged_pair_trig_identities`), defining an exact isometry $E(t) : \mathbb{R}^{108} \hookrightarrow \mathbb{R}^{126}$ ($E(t)^\top E(t) = I_{108}$) that removes all three angles $(t_0, t_1, t_2)$ simultaneously!

---

## 3. Exact Enlarged-Pair $\mathbb{Z}_3$-Fourier Reduction and Zero-External-Oracle SOS Certificate

For any $(\alpha, t) \in \mathbb{R}^4$, decompose each neuron pair's output perturbation into $\delta w_{j,+} := (\delta w_{2j} + \delta w_{2j+1})/\sqrt{2}$ and $\delta w_{j,-} := (\delta w_{2j} - \delta w_{2j+1})/\sqrt{2}$, and map $\delta\theta \in \mathbb{R}^{108}$ isometrically to $\hat\delta = E(t)\delta\theta \in \mathbb{R}^{126}$ by replacing $\delta w_{j,-} \in \mathbb{R}^6$ with the pair $(z_{j,c}, z_{j,s}) = (\cos(2t_j)\,\delta w_{j,-},\, \sin(2t_j)\,\delta w_{j,-}) \in \mathbb{R}^{12}$. Because $\|z_{j,c}\|^2 + \|z_{j,s}\|^2 = \|\delta w_{j,-}\|^2$ and
$$\tilde h_{j,0}^2 - \tilde h_{j,1}^2 = \cos(2 t_j)(h_{j,0}^2 - h_{j,1}^2) + \sin(2 t_j)(2 h_{j,0} h_{j,1}),$$
$$\tilde h_{j,0}\delta\tilde h_{j,0} - \tilde h_{j,1}\delta\tilde h_{j,1} = \cos(2 t_j)(h_{j,0}\delta h_{j,0} - h_{j,1}\delta h_{j,1}) + \sin(2 t_j)(h_{j,0}\delta h_{j,1} + h_{j,1}\delta h_{j,0}),$$
the pulled-back variance-penalized Lagrangian Hessian plus radial/tangent lift satisfies the **exact identity**
$$V_t^\top \!\Big(H_0(\alpha, t) + 10\,\Gamma(\alpha, t) + 10\,\Pi_{\mathrm{rad+tan}}(\alpha, t)\Big) V_t \;=\; E(t)^\top \widehat{K}_{10}(\alpha)\, E(t) \qquad \forall (\alpha, t) \in \mathbb{R}^4,$$
where $\widehat{K}_{10}(\alpha)$ on $\mathbb{R}^{126}$ is **completely independent of $(t_0, t_1, t_2)$**! Here $H_0 = 2 I_{108} - \mu_0 \sum_{k \in \mathcal{A}_\triangle} \nabla^2 q_k(\Phi_\triangle)$, $\Gamma = \frac{2}{9\kappa^4} \sum_{k \in \mathcal{A}_\triangle} (\nabla q_k - \nabla \bar q)(\nabla q_k - \nabla \bar q)^\top$, and $\Pi_{\mathrm{rad+tan}}$ is the orthogonal projector onto the 5-dimensional radial-plus-tangent subspace $\mathrm{span}\{\Phi_\triangle, \partial_\alpha \Phi_\triangle, \partial_{t_0}\Phi_\triangle, \partial_{t_1}\Phi_\triangle, \partial_{t_2}\Phi_\triangle\}$.

**Key algebraic discovery.**
1. **Exact $\mathbb{Z}_3$-shift invariance:** Pulling back $\widehat{K}_{10}(\alpha)$ by the left-transport rotation $U_\alpha \in O(126)$ yields a $t$-independent operator commuting with the unitary shift $S_{\mathbb{Z}_3} = P_3 U_{2\pi/3}$ cycling the 3 neuron pairs. Discrete Fourier transform along $\mathbb{Z}_3$ splits $\mathbb{C}^{126}$ into three $42 \times 42$ sectors: $k = 0$ (real) and $k = 1, 2$ (complex conjugate pair, identical Hermitian quadratic forms on real vectors).
2. **Exact degree-1 trigonometric polynomial in $e^{3 i \alpha}$:** In the unnormalized representation basis $B = (\mathbf{1}, \chi_{\mathrm{sgn}}, \rho_{00}, \rho_{01}, \rho_{10}, \rho_{11})$ (scaling the three output slots $w_+, z_c, z_s$ by $\sqrt{2}$ so the diagonal metric $D_{42}$ has integer entries $D_6 = (2,2,1,1,1,1)$ on slots $0$–$3$ and $2 D_6 = (4,4,2,2,2,2)$ on slots $4$–$6$, with **no $\sqrt{2}$ factors anywhere**), every nonzero Fourier mode of $\widehat{\Gamma}_B^{(k)}(\alpha)$ has frequency in $\{-3, 0, +3\}$ (all frequencies $\pm 1, \pm 2, \pm 4, \pm 5, \pm 6$ vanish identically!). Thus the shifted operator $M_B^{(k)}(\alpha) := \widehat{K}_{10, B}^{(k)}(\alpha) - \frac{1}{10} D_{42}$ has the exact form
   $$M_B^{(k)}(\alpha) = A_B^{(k)} + e^{3 i \alpha} W_B^{(k)} + e^{-3 i \alpha} (W_B^{(k)})^*,$$
   with every entry of $30 A_B^{(k)}$ and $W_B^{(k)}$ (denominator $1$!) lying in the exact integer ring $\mathbb{Z}[\sqrt{3}, i]$.
3. **Exact sparse connected components:** Both $k = 0$ and $k = 1$ decompose simultaneously into **five disjoint blocks** of sizes $(17, 22, 1, 1, 1)$:
   - Component 0 ($n = 17$): indices $\{0, 3, 5, 6, 10, 11, 13, 14, 16, 19, 20, 21, 37, 38, 39, 40, 41\}$,
   - Component 1 ($n = 22$): indices $\{1, 2, 4, 7, 8, 9, 12, 15, 17, 18, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35\}$,
   - Components 2, 3, and 4 ($n = 1$ each, indices $24, 30, 36$): constant diagonal $38/5 > 0$, $W = 0$.

**Theorem 3 (Pure-Lean Kernel-Verified Uniform 4-Torus Normal Coercivity — `MAIS_O56_SOS.lean`).**
*For each of the four nontrivial enlarged-pair blocks $(k, c) \in \{0, 1\} \times \{0, 1\}$, there exist explicit Gaussian-integer spectral factors $(L_0, L_1) \in (\mathbb{Z}[i] / D)^{n \times n}$ such that the exact residual matrices $E_0 = A - (L_0^* L_0 + L_1^* L_1)$ and $E_1 = W - L_0^* L_1$ satisfy strict $\ell^1$-Gershgorin row dominance under the certified rational bracket $173205/100000 < \sqrt{3} < 173206/100000$:*
$$\forall i \in \{1, \dots, n\},\quad \mathrm{Re}(E_{0, ii}) \;>\; \sum_{j \neq i} \big(|\mathrm{Re}(E_{0, ij})| + |\mathrm{Im}(E_{0, ij})|\big) + \sum_{j=1}^n \Big(|\mathrm{Re}(E_{1, ij})| + |\mathrm{Im}(E_{1, ij})| + |\mathrm{Re}(E_{1, ji})| + |\mathrm{Im}(E_{1, ji})|\Big).$$
*The four exact pure-integer inequalities are checked directly inside the Lean 4.33.0 kernel via `by decide` (`--trust=0`, axiom `[propext]` only), with strictly positive rational row margins:*

| Block | Dimension $n$ | Scale $D$ | Minimum exact row margin | Kernel status (`--trust=0`) |
| :--- | :---: | :---: | :---: | :---: |
| $k = 0$, Component 0 | $17 \times 17$ | $4096$ | $0.005080 > 0$ | Verified (`by decide`, `[propext]`) |
| $k = 0$, Component 1 | $22 \times 22$ | $4096$ | $0.001025 > 0$ | Verified (`by decide`, `[propext]`) |
| $k = 1$, Component 0 | $17 \times 17$ | $4096$ | $0.000259 > 0$ | Verified (`by decide`, `[propext]`) |
| $k = 1$, Component 1 | $22 \times 22$ | $8192$ | $0.009497 > 0$ | Verified (`by decide`, `[propext]`) |
| $k \in \{0,1\}$, Comp. 2, 3, 4 | $1 \times 1$ | exact | $38/5 = 7.600000 > 0$ | Verified (`block1x1_nonneg`) |

*Because $A + \zeta W + \bar\zeta W^* = (L_0 + \zeta L_1)^*(L_0 + \zeta L_1) + (E_0 + \zeta E_1 + \bar\zeta E_1^*)$ for every $|\zeta| = 1$, applying `checkBlock_sound` at $\zeta = e^{3 i \alpha}$ proves $\widehat{K}_{10}(\alpha) \succeq \frac{1}{10} I_{126}$ for all $\alpha \in \mathbb{R}$. Restricting along the exact isometry $E(t) : \mathbb{R}^{108} \hookrightarrow \mathbb{R}^{126}$ (`enlarged_pair_trig_identities`) yields uniformly for **all** $(\alpha, t_0, t_1, t_2) \in \mathbb{R}^4$ and **all** $\delta\theta \in \mathbb{R}^{108}$:*
$$\delta\theta^\top \Big(H_0(\alpha, t) + 10\,\Gamma(\alpha, t) + 10\,\Pi_{\mathrm{rad+tan}}(\alpha, t)\Big)\delta\theta \;\ge\; \frac{1}{10}\,\|\delta\theta\|^2.$$
*(Numerically, both $\inf_{\alpha}\lambda_{\min}(\widehat{K}_{10}(\alpha))$ and $\inf_{(\alpha,t)\in\mathbb{T}^4}\lambda_{\min}(K_{10}(\alpha,t))$ evaluate to $\approx 0.144026 > 1/10$, preserving the certified $1/10$ lower bound.)*

---

## 4. Strict Local Maximum of $\bar\gamma$ at Every Width $m \ge 6$

**Theorem 4 (Variance-Penalized Min-Margin Lemma — `MAIS_O56_Capture.lean`).**
*For any $N \ge 2$, any $x \in \mathbb{R}^N$ with average $\bar x = \frac{1}{N}\sum_{k=1}^N x_k$ and lower bound $m \le x_k$, setting $y_k = x_k - m \ge 0$ gives $\sum_{k=1}^N y_k^2 \le (\sum_{k=1}^N y_k)^2 = N^2(\bar x - m)^2$, hence*
$$\sum_{k=1}^N (x_k - \bar x)^2 \;=\; \sum_{k=1}^N y_k^2 - N(\bar x - m)^2 \;\le\; N(N - 1)(\bar x - m)^2.$$
*Therefore, for **every** penalty constant $C > 0$, whenever $\bar x - m \le \frac{1}{C N(N-1)}$,*
$$m \;\le\; \bar x - C \sum_{k=1}^N (x_k - \bar x)^2.$$

Applying Theorem 4 to the $N = 72$ active margins $q_k(\theta)$ with $C' = \frac{20}{9 \cdot 72 \mu_0 \kappa^4}$ gives on a tubular neighborhood of $\Phi_\triangle(\mathbb{T}^4)$ on the sphere $S_{\|\Phi_\triangle\|} := \{\theta \in \Theta_6 : \|\theta\| = \sqrt{54}\kappa\}$:
$$q_{\min}(\theta) \;\le\; \bar q(\theta) - C' \sum_{k \in \mathcal{A}_\triangle} \big(q_k(\theta) - \bar q(\theta)\big)^2.$$
For a normal perturbation $h \perp \mathrm{span}\{\Phi_\triangle, T_p \Phi_\triangle(\mathbb{T}^4)\}$ along the sphere, expanding the smooth function $F(\theta) := \|\theta\|^2 - \mu_0 \sum_{k \in \mathcal{A}_\triangle} q_k(\theta) + \frac{20}{9\kappa^4} \sum_{k \in \mathcal{A}_\triangle} (q_k(\theta) - \bar q(\theta))^2$ to second order around $\Phi_\triangle(p)$ uses the exact KKT stationarity $\nabla F(\Phi_\triangle(p)) = 0$ (Theorem 2(5)) and the certified uniform normal coercivity $\nabla^2 F(\Phi_\triangle(p))[h, h] \ge \frac{1}{10}\|h\|^2$ (Theorem 3), proving
$$q_{\min}(\theta) \;\le\; 1 - \frac{1}{24 \cdot 36 \kappa^2}\,\mathrm{dist}\!\big(\theta,\, \Phi_\triangle(\mathbb{T}^4)\big)^2 \qquad (\theta \in S_{\|\Phi_\triangle\|}\text{ near }\Phi_\triangle(\mathbb{T}^4)).$$

**Theorem 5 (Zero-Neuron Padding Coercivity for Every Width $m \ge 6$ — `MAIS_O56_Capture.lean`).**
*For any $m = 6 + k \ge 6$ and any perturbation $h = (h_{\mathrm{act}}, h_{\mathrm{pad}}) \in \Theta_6 \oplus \Theta_k$ around $\Phi_\triangle^{(m)}(p) = (\Phi_\triangle(p), 0)$, the $k$ padded neurons satisfy*
$$\|\Phi_\triangle^{(m)}(p) + h\|^2 = \|\Phi_\triangle(p) + h_{\mathrm{act}}\|^2 + \|h_{\mathrm{pad}}\|^2, \qquad \Big|\sum_{i=1}^k (h_{u,i}(a) + h_{v,i}(b))^2 h_{w,i}(c)\Big| \le 2\,\|h_{\mathrm{pad}}\|^3.$$
*Thus the padded coordinates have zero first and second derivatives on every margin $q_k$ and exact Hessian $+2 I_{18k} \succeq \frac{1}{10} I_{18k}$ in $F$, with zero coupling to the 6 active neurons. For every width $m\ge 6$, the normalized manifold $\widehat M=R^{-1}\Phi_\triangle^{(m)}(\mathbb T^4)$, where $R=\sqrt{54}\kappa$, is a **strict local maximum set with quadratic normal separation** for $\bar\gamma$ on $S^{18m-1}$.*

Indeed, at a nearest orbit point $P$ to $Ru$, the smooth function $F$ has zero gradient and normal Hessian bounded below by $1/10$ as above. Taylor expansion in the tube and the active-margin bound give
$$\frac{1}{24}\|Ru-P\|^2\le F(Ru)-F(P)\le 72\mu_0\big(1-q_{\min}(Ru)\big).$$
Since the margins are cubic, for unit $u$ sufficiently close to $\widehat M$ this yields
$$\bar\gamma^*-\bar\gamma(u)\ge \frac{\mathrm{dist}(u,\widehat M)^2}{24\cdot 72\mu_0 R}.$$

The Hessian bound concerns $F$. The minimum margin itself is nonsmooth: fix $(a,b)$ and the two active wrong labels with relative elements $4,5$ in Theorem 2. Since the correct logit is $2$ at $P$, some neuron has nonzero squared hidden activation. Vary its output weight at the first wrong label. The first margin has nonzero derivative and the second has derivative zero. Projecting onto the sphere's tangent space subtracts the same radial contribution from both by cubic homogeneity and equality of the margins. The right and left slopes of the minimum are respectively the least and greatest active slopes, hence differ.

In particular, for any $\varepsilon \in (0, 1/\sqrt{2})$, choosing a sufficiently small open tubular neighborhood $U \subset S^{18m - 1}$ of $\widehat M$ yields $\eta > 0$ such that:
1. For every $u \in U$, $|b_{\mathrm{sgn}}(u)| < \varepsilon$ and $|b_{\mathrm{std}}(u) - 1/\sqrt{2}| < \min(\varepsilon,1/\sqrt{2}-\varepsilon)$, so $b_{\mathrm{std}}(u)>\varepsilon$. This follows by continuity near the compact manifold, where the centered logits have nonzero norm by Theorem 2(2). Choose the tube small enough that $\bar\gamma>0$ throughout its closure;
2. On the tube boundary $\partial U$, $\sup_{u \in \partial U} \bar\gamma(u) \le \bar\gamma^* - \eta$;
3. On an inner open tube $V \Subset U$, $\inf_{u \in V} \bar\gamma(u) \ge \bar\gamma^* - \eta / 8$.

---

## 5. Regularized Lyu–Li Monotonicity, Global Energy Barrier, and Two-Phase Capture

Define the cross-entropy smoothed margin surrogate
$$h(L_0) := -\log\!\big(e^{36 L_0} - 1\big), \qquad \tilde\gamma_{\mathrm{CE}}(\theta) := \frac{h(L_0(\theta))}{\|\theta\|^3}.$$

**Theorem 6 (Exact Product Inequality, CE Surrogate Sandwich, and Regularized Lyu–Li Monotonicity — `MAIS_O56_Capture.lean`).**
1. *For any finite nonnegative family $(x_k)_{k \in S}$, $\prod_{k \in S}(1 + x_k) - 1 \le \big(\prod_{k \in S}(1 + x_k)\big)\sum_{k \in S}\frac{x_k}{1 + x_k}$.*
2. *For every $\theta \neq 0$, $\tilde\gamma_{\mathrm{CE}}(\theta) \le \bar\gamma(\theta)$ unconditionally; whenever $180 e^{-q_{\min}(\theta)} \le 1$, $\bar\gamma(\theta) - \frac{\log 360}{\|\theta\|^3} \le \tilde\gamma_{\mathrm{CE}}(\theta)$.*
3. *In the positive-margin region let $g := -\nabla L_0(\theta)$. By 3-homogeneity (Euler's identity $\langle \theta, \nabla q_{a,b,c}(\theta) \rangle = 3 q_{a,b,c}(\theta)$) and part (1), $-h'(L_0)\langle \theta, g \rangle \ge 3 q_{\min}(\theta) \ge 3 h(L_0(\theta))$. Hence along the **regularized** gradient flow $\dot\theta = -\nabla L_\lambda(\theta) = g - 2\lambda\theta$, for **every** $\lambda \ge 0$,*
   $$\frac{d}{dt}\tilde\gamma_{\mathrm{CE}}(\theta(t)) \;\ge\; \frac{\langle \theta, g \rangle - 2\lambda\|\theta\|^2}{\|\theta\|^5}\,\Big((-h'(L_0))\langle \theta, g \rangle - 3 h(L_0)\Big).$$
   *Therefore, during the entire radial-growth phase $\frac{d}{dt}\|\theta(t)\|^2 = 2(\langle \theta, g \rangle - 2\lambda\|\theta\|^2) \ge 0$, **both** $\|\theta(t)\|$ and $\tilde\gamma_{\mathrm{CE}}(\theta(t))$ are monotonically non-decreasing!*

**Theorem 7 (Global Regularized Energy Barrier & Two-Phase Positive-Measure Capture — `MAIS_O56_Capture.lean`).**
*Fix $g_{\mathrm{Out}} := \bar\gamma^* - \eta$, $g_{\mathrm{In}} := \bar\gamma^* - \eta/4$, $g_{\mathrm{Mid}} := (g_{\mathrm{Out}} + g_{\mathrm{In}})/2$, and $g_{\mathrm{Out}}' := (g_{\mathrm{Out}} + g_{\mathrm{Mid}})/2$, so $0 < g_{\mathrm{Out}} < g_{\mathrm{Out}}' < g_{\mathrm{Mid}} < g_{\mathrm{In}}$. Choose $\delta > 0$ with $(1 + \delta)^3 (g_{\mathrm{Out}}')^2 < g_{\mathrm{Mid}}^2$, and choose a **fixed** starting radius $R_0 > 0$ (independent of $\lambda$!) satisfying*
$$R_0^3 \;\ge\; \max\!\left(\frac{8 \log 360}{\eta},\; \frac{\log 180}{g_{\mathrm{In}}},\; \frac{1}{18\,g_{\mathrm{In}}\,\delta}\right).$$
*Define the fixed nonempty open capture set (independent of $\lambda$)*
$$W_{\mathrm{cap}} := \big\{r u : R_0 < r < 2 R_0,\; u \in V\big\} \subset \mathbb{R}_{>0} U.$$
*There exists $\lambda_0>0$ such that for every $0<\lambda<\lambda_0$, every trajectory starting in $W_{\mathrm{cap}}$ stays in the cone over $U$ for all time, with every limit point also in that cone.*

**Uniform radial sign.** Write $R=\|\theta\|$, $x_{ab}=\sum_{c\ne ab}e^{-q_{a,b,c}}$, $I=\langle\theta,g\rangle$, and take $C_q>0$ bounding every $|q_{a,b,c}|$ on the unit sphere. Euler's identity gives
$$ I=\frac3{36}\sum_{a,b}\frac{\sum_{c\ne ab}q_{a,b,c}e^{-q_{a,b,c}}}{1+x_{ab}}.$$
On $R_0\le R\le3R_0$, $\bar\gamma\ge g_{\mathrm{In}}$, all 180 margins lie between $g_{\mathrm{In}} R_0^3$ and $27 C_q R_0^3$, and $1+x_{ab}\le6$. Consequently
$$I\ge I_0:=\frac{3\cdot180}{36\cdot6}g_{\mathrm{In}}R_0^3 e^{-27 C_q R_0^3}>0.$$
Choose $\lambda_0\le I_0/(18R_0^2)$, further decreased to meet the energy estimates below. This ensures $I-2\lambda R^2>0$ on that entire region, in particular on the same starting set for every such $\lambda$. For fixed $\lambda>0$, energy dissipation $\dot L_\lambda=-\|\nabla L_\lambda\|^2$ and coercivity confine the smooth flow to a compact sublevel, giving global existence.

**Radial growth and the two alternatives.** At time zero, $\bar\gamma\ge\bar\gamma^*-\eta/8$ and Theorem 6 gives $\tilde\gamma_{\mathrm{CE}}\ge g_{\mathrm{In}}$. Define $t_* = \inf\{t\ge0:I(t)-2\lambda R(t)^2\le0\}$, with $\inf\varnothing=+\infty$. Until this time $R$ grows and Theorem 6 keeps $\bar\gamma\ge\tilde\gamma_{\mathrm{CE}}\ge g_{\mathrm{In}}$; formally apply the derivative bound up to a first exit from positive margin, which this inequality precludes. Thus the direction cannot cross $\partial U$, where $\bar\gamma\le g_{\mathrm{Out}}<g_{\mathrm{In}}$.

- If $t_*=+\infty$, these inequalities hold at every finite time. The bounded increasing norm tends to a limit at least $R_0$. Each subsequential limit has direction in $\overline U$ with margin at least $g_{\mathrm{In}}$, hence in $U$. This proves capture in the all-time growth case.
- If $t_*<\infty$, continuity gives the same margin bound at $t_*$ and $I_*=2\lambda R_*^2$ there. The uniform radial sign forces $R_*>3R_0$. At this point $x_{ab}\le 5 e^{-g_{\mathrm{In}}R_*^3}\le1$, so $x_{ab}/(1+x_{ab})\ge\tfrac12\log(1+x_{ab})$. Conversely $\sum x_{ab}\le\prod(1+x_{ab})-1=e^{36L_0}-1$. Hence
  $$36g_{\mathrm{In}}R_0^3 L_0\le\tfrac32g_{\mathrm{In}}R_*^3 L_0\le I_*=2\lambda R_*^2\le3C_q R_*^3(e^{36L_0}-1).$$
  The factor $36$ uses $(3/2)\cdot3^3>36$. Also $g_{\mathrm{In}}R_*^3\le h(L_0)$. These are the transition hypotheses of `energy_barrier_strict`.

**Energy barrier in the finite case.** Put $D=\log(1/\lambda)$. The preceding bounds and the choice of $R_0$ give $L_0\le\delta\lambda R_*^2$ and $2\lambda\le3C_q R_*e^{-g_{\mathrm{In}}R_*^3}$. For all sufficiently large $D$, $r e^{-g_{\mathrm{In}}r^3}$ decreases for $r\ge(D/g_{\mathrm{Mid}})^{1/3}$ and there its maximum is $o(\lambda)$ because $g_{\mathrm{In}}>g_{\mathrm{Mid}}$. Thus $R_*^3<D/g_{\mathrm{Mid}}$, giving
$$L_\lambda(\theta(t_*))\le(1+\delta)\lambda(D/g_{\mathrm{Mid}})^{2/3}.$$
At a boundary radius $r^3\ge D/g_{\mathrm{Out}}'$, decay alone exceeds this bound by the choice of $\delta$. For $r^3<D/g_{\mathrm{Out}}'$, one margin gives $L_0\ge\frac1{36}\log(1+e^{-g_{\mathrm{Out}}r^3})\ge\lambda^{g_{\mathrm{Out}}/g_{\mathrm{Out}}'}/72$, which exceeds the bound for all small $\lambda$ since the exponent is below one. The same barrier excludes the origin, with energy $\log 6$. Take $\lambda_0$ small enough for these three strict comparisons, independently of the initial point. Energy dissipation now excludes both the boundary and the origin at all subsequent times and at every limit point. Continuity proves capture.

**Probability.** Fix one closed box $\prod_{j=1}^{18m}[c_j-\rho,c_j+\rho]\subset W_{\mathrm{cap}}$ with $\rho>0$. Its Gaussian mass is at least
$$p_0=\prod_{j=1}^{18m}\frac{2\rho}{\sqrt{2\pi}\tau}\exp\!\left(-\frac{(|c_j|+\rho)^2}{2\tau^2}\right)>0,$$
independent of $\lambda$. Every start there has $K_\varepsilon=\{\mathrm{std}\}$ at every time by the strict tube inequalities and homogeneity. The event of seeing both representations thus has probability at most $1-p_0$ uniformly, which gives Theorem 1 in the prescribed order of limits. $\blacksquare$

The flow alternative and Gaussian event inclusion are proved above. `two_phase_capture_invariant` checks the finite-transition implication, `gaussian_box_mass_pos` the product's positivity and `o56_refuted_by_positive_trap` the resulting probability implication.

---

## 6. Verification Summary and Comparison with Prior Work

| Aspect | Upstream Issue #53 (Pentagon Trap) | This Solution (Equilateral-Triangle Trap) |
| :--- | :--- | :--- |
| Valid widths $m$ | $m \ge 10$ | **All $m \ge 6$** (wider range) |
| Trap manifold | 7-torus $\mathbb{T}^7$ (5 pairs, 2-torus aliasing) | **4-torus $\mathbb{T}^4$** (3 pairs, 1-angle reduction) |
| Normalized margin $\bar\gamma^*$ | $1/(180\sqrt{10}) \approx 0.0017568$ | **$1/(108\sqrt{6}) \approx 0.0037801$ ($2.15\times$ larger)** |
| Spectral weights $(b_{\mathrm{sgn}}, b_{\mathrm{std}})$ | $(0, 1/\sqrt{2})$ | $(0, 1/\sqrt{2})$ |
| Active constraints | 72 | 72 (exact uniform KKT $\mu_0 = \kappa^2/2$) |
| Exact $L_\lambda$ critical manifold | Asymptotic perturbation | **Exact closed-form $\lambda(c)$ for all $c > 0$** |
| Second-order certification | External Arb C library ($169 \times 210 \times 210$) | **Zero external oracle: pure Lean `by decide`** on enlarged-pair $(17, 22, 17, 22)$ blocks over $\mathbb{Z}[\sqrt{3}, i]$ |
| Lean 4.33.0 `--trust=0` axioms | Conditional on external Arb axiom | **Unconditional `[propext, Classical.choice, Quot.sound]` only** |

### Formal Lean 4.33.0 Pillars (Zero proof gaps, Zero Warnings, `--trust=0`)
- **`MAIS_O56_Triangle.lean`**: Complete formalization of $S_3$, $\rho$, $\Phi_\triangle(\alpha, t)$, exact logits, $b_{\mathrm{sgn}} \equiv 0$, $b_{\mathrm{std}}^2 \equiv 1/2$, exact 4-value margin spectrum & 72 active triples, $\|\Phi_\triangle\|^2 = 54\kappa^2$, exact uniform KKT equation, exact critical manifold $\nabla L_{\lambda(c)}(c\Phi_\triangle) = 0$, and exact hidden-basis orthogonal equivariance.
- **`MAIS_O56_SOS.lean`**: Complete formalization of $\mathbb{Z}[\sqrt{3}, i]$, certified $\sqrt{3}$ bracket, `checkBlock_sound` (Fejér–Riesz SOS + $\ell^1$-Gershgorin soundness), `enlarged_pair_trig_identities` (exact isometric embedding $E(t) : \mathbb{R}^{108} \hookrightarrow \mathbb{R}^{126}$), pure-kernel `by decide` verification (`[propext]` only) of all 4 enlarged-pair blocks (`cert_k0_c0`, `cert_k0_c1`, `cert_k1_c0`, `cert_k1_c1`) + three $1\times 1$ blocks (`38/5`), and `full_126_coercivity` uniformly for all $(\alpha, t) \in \mathbb{R}^4$.
- **`MAIS_O56_Capture.lean`**: Complete formalization of `variance_le_N_mul_sub_min_sq`, `min_le_avg_sub_var_penalty`, `padded_neurons_cubic_bound` (all $m \ge 6$), `prod_one_add_sub_one_le`, `ce_surrogate_bounds`, `reg_lyuli_surrogate_deriv_nonneg`, `energy_barrier_strict`, `two_phase_capture_invariant`, `gaussian_box_mass_pos`, and `o56_refuted_by_positive_trap`.
- **`verify_o56.py`**: Independent exact $\mathbb{Q}(\sqrt{3}, i)$ reconstruction checking bit-for-bit agreement with every matrix in `MAIS_O56_SOS.lean`, raw $\mathbb{R}^{108}$ 108-eigenvalue agreement across $(\alpha, t_0, t_1, t_2) \in [0, 2\pi)^4$, and direct gradient-flow ODE integration in widths $m = 6$ and $m = 100$.


