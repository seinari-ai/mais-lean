# MAIS-O57: Affirmative Resolution — Simultaneous Multistability of All 8 Representation Subsets of {sgn, std, ρ_(2,2,1)} for Width-128 ReLU Gradient Flow on S_5

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## 1. Main Theorem

Consider the width-128 single-hidden-layer ReLU MLP on $G = S_5$ ($N = |S_5| = 120$),
$$f_\theta(a, b)(c) = \sum_{\nu=1}^{128} \mathrm{ReLU}\bigl(u_\nu(a) + v_\nu(b)\bigr)\, w_\nu(c), \qquad \theta = (u_\nu, v_\nu, w_\nu)_{\nu=1}^{128} \in (\mathbb{R}^{120} \times \mathbb{R}^{120} \times \mathbb{R}^{120})^{128},$$
trained by Clarke gradient flow $\dot{\theta}(t) \in -\partial^C L_\lambda(\theta(t))$ (for any measurable selection of trajectories) on the full-table cross-entropy plus weight decay objective
$$L_\lambda(\theta) = \frac{1}{N^2}\sum_{a,b \in S_5}\left(\log\sum_{c \in S_5} e^{f_\theta(a,b)(c)} - f_\theta(a,b)(ab)\right) + \lambda \|\theta\|_2^2$$
from independent $N(0, \tau^2)$ initial coordinates. Let $\mathcal{R}(S_5) = \{\mathrm{sgn}, \mathrm{std}, \mathrm{std}\otimes\mathrm{sgn}, \rho_{(2,2,1)}, \rho_{(3,1,1)}, \rho_{(3,2)}\}$ be the six nontrivial irreducible representations of $S_5$, and write $\psi_\rho(a,b,c)=\chi_\rho(abc^{-1})$. Center the logits by subtracting their mean over $c$ for each $(a,b)$, obtaining $\tilde f_\theta$. Following A5, the key set is $K_\varepsilon(\theta)=\{\rho\in\mathcal R(S_5): b_\rho(\theta)\ge\varepsilon\}$, where
$$b_\rho(\theta)=\frac{|\langle\tilde f_\theta,\psi_\rho\rangle|}{\|\tilde f_\theta\|_2\,\|\psi_\rho\|_2}$$
for nonzero centered logits. If $\tilde f_\theta=0$, all weights are zero and $K_\varepsilon(\theta)=\emptyset$ for every $\varepsilon>0$.

**Theorem 1 (Affirmative Resolution of MAIS-O57 at 8-Subset Strength).**
Set $\lambda = \frac{1}{2000\sqrt{2}}$ (equivalently $\kappa = N\sqrt{2}\,\lambda = \frac{3}{50}$). For every initialization scale $\tau > 0$, every threshold $\varepsilon \in (0, \tfrac{1}{20})$, every measurable selection of Clarke gradient-flow trajectories, and every one of the eight subsets
$$S \subseteq \{\mathrm{sgn},\ \mathrm{std},\ \rho_{(2,2,1)}\},$$
there exists a nonempty open basin $U_{S,\varepsilon} \subset (\mathbb{R}^{120})^3{}^{128}$ such that every Clarke trajectory starting in $U_{S,\varepsilon}$ stays in a neighborhood where $K_\varepsilon(\theta(t)) = S$ for all $t \ge 0$. Consequently,
$$\liminf_{t \to \infty} \mu_t(\{S\}) \ge \mathbb{P}_{N(0,\tau^2 I)}(U_{S,\varepsilon}) > 0 \qquad \forall S \subseteq \{\mathrm{sgn},\ \mathrm{std},\ \rho_{(2,2,1)}\}.$$
In particular, all six faithful subsets
$$\{\mathrm{std}\},\ \{\mathrm{sgn},\mathrm{std}\},\ \{\rho_{(2,2,1)}\},\ \{\mathrm{sgn},\rho_{(2,2,1)}\},\ \{\mathrm{std},\rho_{(2,2,1)}\},\ \{\mathrm{sgn},\mathrm{std},\rho_{(2,2,1)}\}$$
are realized simultaneously at the same $(\lambda, m) = (\frac{1}{2000\sqrt{2}}, 128)$ with $100\%$ classification accuracy across all $14{,}400$ products $(a,b) \in S_5 \times S_5$ and certified logit margin $> 0.17$, alongside the partial parity circuit $\{\mathrm{sgn}\}$ and the zero-logit cone $\emptyset$.

**Theorem 2 (Exact Sharp Critical Weight-Decay Threshold on $S_5$).**
The critical threshold below which non-trivial circuits beat the origin is exactly
$$\lambda_{\mathrm{crit}}(S_5) = \frac{1}{480\sqrt{2}} \qquad \bigl(\kappa_{\mathrm{crit}} = \tfrac{1}{4}\bigr).$$
Specifically, for every width $m \ge 1$, every $\lambda > 0$, and every parameter vector $\theta = (u_\nu, v_\nu, w_\nu)_{\nu=1}^m$,
$$L_\lambda(\theta) \ge \log 120 + \left(\lambda - \frac{1}{480\sqrt{2}}\right)\|\theta\|_2^2$$
(`dc_relu_variance_bound`, `s5_sharp_critical_threshold`, `s5_global_collapse_above_threshold`), so for every $\lambda > \frac{1}{480\sqrt{2}}$ the origin $\theta = 0$ is the unique global minimizer of $L_\lambda$. Conversely, for every $0 < \lambda < \frac{1}{480\sqrt{2}}$ and every width $m \ge 1$, scaling the $A_5$ parity neuron $(u_1, v_1, w_1) = (t\,\chi_{\mathrm{sgn}}, t\,\chi_{\mathrm{sgn}}, t\sqrt{2}\,\chi_{\mathrm{sgn}})$ (with $q_0 = \sqrt{2}/2$, $\|\theta_0\|_2^2 = 480$, $q_0/\|\theta_0\|_2^2 = 1/(480\sqrt{2})$) gives $L_\lambda(t\theta_0) \le \log 120 + 480(\lambda - \frac{1}{480\sqrt{2}})t^2 + O(t^4) < \log 120 = L_\lambda(0)$ for small $t > 0$ (`a5_parity_attains_critical_threshold`, `a5_parity_beats_origin_below_threshold`).

---

## 2. Relation to Prior Work

Minrui Xu's [MAIS issue #67](https://github.com/Math-for-AI-Safety/MAIS/issues/67) describes positive splitting into 128 detectors that each fire on some input, local minimality under unrestricted parameter perturbations, and the exact static threshold $\lambda_{\mathrm{crit}}=1/(480\sqrt{2})$. [Xu's revised preprint](https://doi.org/10.5281/zenodo.25295591) reports Lean verification of four width-128 basins at two subcritical decay rates: two classifiers with strict full-table margins at one rate and two predictors with top-score ties at the other.

Theorem 1 realizes **all eight subsets** of $\{\mathrm{sgn},\mathrm{std},\rho_{(2,2,1)}\}$ at **one decay** $\lambda=1/(2000\sqrt{2})$ and width 128. Six classifiers have margin $>0.17$ on every one of the 14,400 products. C2 and C6 realize the two patterns suggested in MAIS-A5 Problem 5.7, with $\rho_{(2,2,1)}$ as the five-dimensional representation in C6. Positive splitting makes all 128 neurons live in `C1`–`C7`, including the parity predictor `C7`. In `C8` every neuron is inactive.

---

## 3. Architecture of the Proof

### 3.1. 2-Double-Coset Subgroup Circuits & Exact Full-Space Stationarity

A subgroup $H \le S_5$ of index $d = 120 / |H| \ge 2$ is a **2-double-coset subgroup** (`TwoDCSubgroup`) if $S_5 = H \sqcup H x_0 H$ for a single non-identity representative $x_0 \notin H$, equivalently $(d-1) \mid |H|$ and the double-coset intersection count $\#\{h_1 \in H : g^{-1} h_1^{-1} g_0 \in H\}$ equals $|H|$ when $g_0, g \in H$, $|H|/(d-1)$ when $g_0, g \notin H$, and $0$ otherwise. In $S_5$, three conjugacy classes of subgroups have this property and fit inside width $m = 128$:
- $A_5$ (index $d = 2$, $|H| = 60$, $d^2 = 4$ coset cells, character span $\{\mathrm{sgn}\}$);
- $S_4^{(i)} = \mathrm{Stab}(i)$ for $i \in \{0,\dots,4\}$ (index $d = 5$, $|H| = 24$, $d^2 = 25$ cells each, character span $\{\mathrm{std}\}$);
- $F_{20}^{(j)}$ for $j \in \{0,1,2\}$ (affine group $\mathrm{AGL}(1,5)$ and conjugates, index $d = 6$, $|H| = 20$, $d^2 = 36$ cells each, character span $\{\rho_{(2,2,1)}\}$).

Every other nontrivial subgroup either fails width-128 faithfulness ($S_2 \times S_3$ has $d^2 = 100$, $A_4$ has $d^2 = 100$; proved in `no_faithful_S2xS3_width128`, `no_faithful_A4_width128`) or has more than two double cosets.

Given a collection $(H_s)_{s=1}^r$ of 2-double-coset subgroups with total cell count $C = \sum_{s=1}^r d_s^2 \le 128$ and positive scalar amplitudes $\alpha_s > 0$, define the centered logit function on the group
$$F_\alpha(g) = \sum_{s=1}^r \alpha_s \left(\mathbf{1}_{H_s}(g) - \frac{1}{d_s}\right), \qquad p_\alpha(g) = \frac{e^{F_\alpha(g)}}{\sum_{g' \in S_5} e^{F_\alpha(g')}}.$$
For each coset cell $(s, xH_s, H_s y)$ (there are $d_s^2$ distinct left-right coset pairs $(xH_s, H_s y)$), split the cell across $k \ge 1$ width-128 neurons with positive shares $\sum_{j=1}^k \gamma_j = 1$, $\gamma_j > 0$ so that each of the $128$ neurons fires on some input. Each neuron $\nu$ with share $\gamma > 0$ has parameters
$$u_\nu(a) = \sqrt{\gamma}\,t_s (2\mathbf{1}_{xH_s}(a) - 1), \quad v_\nu(b) = \sqrt{\gamma}\,t_s (2\mathbf{1}_{H_s y}(b) - 1), \quad w_\nu(c) = \sqrt{\gamma}\,\frac{\alpha_s}{2 t_s}\left(\mathbf{1}_{xH_s y}(c) - \frac{1}{d_s}\right),$$
where $t_s > 0$ satisfies the optimal norm balance $t_s^4 = \frac{\alpha_s^2 (d_s - 1)}{8 d_s^2}$ (`face_norm_completion`).

1. **Exact 3D-to-1D logit reduction:** Summing over all neurons produces $f_{\theta^*}(a,b)(c) = F_\alpha(a^{-1} c b^{-1})$.
2. **Exact full-space output gradient vanishing (`two_double_cosets_sum`, `full_space_output_grad_zero`):** Because $H_s$ has two double cosets, the unrestricted output gradient $\nabla_{w_\nu} L_\lambda(\theta^*)$ collapses to a scalar multiple of the 1D stationarity residual
   $$1 - P_{\mathrm{in}}(H_s) = \kappa\, d_s \sqrt{d_s - 1}, \qquad P_{\mathrm{in}}(H_s) = \sum_{g \in H_s} p_\alpha(g), \quad \kappa = 120\sqrt{2}\,\lambda.$$
   When this $r$-dimensional convex system holds, $\nabla_{w_\nu} L_\lambda(\theta^*) = 0$ identically on all $128 \times 120$ output coordinates.
3. **Exact full-space Clarke input stationarity with strictly interior slopes (`full_space_clarke_input_grad_zero`):** Let
   $$D^*_\nu(a,b) = \frac{1}{N^2}\sum_{c \in S_5}\bigl(p_\alpha(a^{-1} c b^{-1}) - \mathbf{1}_{c = ab}\bigr) w_\nu(c).$$
   On the active block $L_\nu \times R_\nu = xH_s \times H_s y$, $u_\nu(a) + v_\nu(b) = 2\sqrt{\gamma} t_s > 0$ so $\sigma_\nu = 1$; on the inactive block $L_\nu^c \times R_\nu^c$, $u_\nu(a) + v_\nu(b) = -2\sqrt{\gamma} t_s < 0$ so $\sigma_\nu = 0$. On every tied gate $(a,b) \in (L_\nu \times R_\nu^c) \cup (L_\nu^c \times R_\nu)$ where $u_\nu(a) + v_\nu(b) = 0$, the true label $c = ab$ lies outside $x H_s y$ (since $x^{-1} a b y^{-1} \notin H_s$), giving strictly positive tied gradient weights
   $$D^*_\nu(a,b) = \begin{cases} \dfrac{\sqrt{\gamma}\,\alpha_s}{2 t_s N^2}\, P(H_s y b^{-1}) > 0 & (a \in L_\nu,\ b \notin R_\nu), \\[8pt] \dfrac{\sqrt{\gamma}\,\alpha_s}{2 t_s N^2}\, P(a^{-1} x H_s) > 0 & (a \notin L_\nu,\ b \in R_\nu), \end{cases}$$
   where $P(H_s y b^{-1}) = \sum_{g : g b y^{-1} \in H_s} p_\alpha(g)$ and $P(a^{-1} x H_s) = \sum_{g : x^{-1} a g \in H_s} p_\alpha(g)$ arise from $x^{-1} a g b y^{-1} \in H_s$. Setting
   $$\sigma_\nu(a,b) = \begin{cases} \dfrac{1 - P_{\mathrm{in}}(H_s)}{d_s\, P(H_s y b^{-1})} & (a \in L_\nu,\ b \notin R_\nu), \\[8pt] \dfrac{1 - P_{\mathrm{in}}(H_s)}{d_s\, P(a^{-1} x H_s)} & (a \notin L_\nu,\ b \in R_\nu) \end{cases}$$
   satisfies $\sum_b \sigma_\nu(a,b) D^*_\nu(a,b) + 2\lambda u_\nu(a) = 0$ and $\sum_a \sigma_\nu(a,b) D^*_\nu(a,b) + 2\lambda v_\nu(b) = 0$ identically. Whenever the strict coset inequalities
   $$1 - P_{\mathrm{in}}(H_s) < \frac{9}{10}\, d_s \min_{z \notin H_s}\bigl(P(H_s z),\ P(z H_s)\bigr)$$
   hold (applied at $z = y b^{-1} \notin H_s$ and $z = a^{-1} x \notin H_s$), every tied-gate slope is strictly interior: $0 < \sigma_\nu(a,b) < \frac{9}{10} < 1$, and $D^*_\nu(a,b) > 0$.
4. **Exact 3D-to-1D spectral identity (`spectral_weight_3d_eq_1d`):** Take $\chi=\chi_\rho$ for any of the six nontrivial irreducible characters of $S_5$. Then $\chi(ag^{-1}a^{-1})=\chi(g)$ (`charByFix_conj_inv`) and $\sum_g\chi(g)^2=120$ (`chiInt_orthogonality`). For fixed $a,b$, the substitution $g=a^{-1}cb^{-1}$ permutes $S_5$ and gives $abc^{-1}=ag^{-1}a^{-1}$. Since $\sum_g F_\alpha(g)=0$, the circuit logits are already row-centered. With counting measure, $\|\psi_\rho\|_2^2=120^2\cdot120$, so for `C1`–`C7` the absolute correlation reduces to
   $$b_\rho(\theta^*)=\frac{\left|\sum_{a,b,c} f_{\theta^*}(a,b)(c)\,\chi(abc^{-1})\right|}{\|f_{\theta^*}\|_2\,\|\psi_\rho\|_2} = \frac{\left|\sum_{g \in S_5} F_\alpha(g)\,\chi(g)\right|}{\sqrt{\sum_g F_\alpha(g)^2}\,\sqrt{120}}.$$

### 3.2. Rigorous Certified Existence & Spectral Separation of All 8 Circuits

The 1D stationarity equations are the exact optimality conditions $\nabla \Phi(\alpha) = 0$ of the strictly convex objective
$$\Phi(\alpha) = \log\sum_{g \in S_5} e^{F_\alpha(g)} - F_\alpha(e) + \sum_{s=1}^r \kappa\, d_s \sqrt{d_s - 1}\,\alpha_s.$$
In `MAIS_O57_Faithful.lean`, we implement verified integer interval arithmetic (`SCALE = 10^{10}`, degree-13 Taylor quartic-squaring bounds for $\exp$ in `expBoundsInt`, rational $LDL^T$ Gram lower bounds `gram_lower_of_ldlt`, and the strong-convexity ball-trapping theorem `certify_scalar_circuit`) to prove rigorously, with zero floating-point assumptions, the existence of the exact root $\alpha^* \in B_2(\hat{\alpha}, 10^{-4})$ for each of the seven nonzero circuits at $\kappa=3/50$.

**Certified bounds.** The minimum margin exceeds $0.17$ for `C1`–`C6`. For `C1`–`C7`, every tied gate satisfies $0<\sigma<0.9$ and $D>0$, every active spectral weight exceeds $0.05$, and every inactive weight is exactly zero. In `C8` all weights vanish by the zero-logit convention.

**Numerical values.** The table rounds margins, slope extrema and active weights to four decimal places. Slope pairs report approximate minima and maxima, rather than enclosing intervals. The `C7` accuracy uses the script's first-index tie rule.

| Circuit | Subgroups | Cells / 128 | Key Set $K_\varepsilon$ ($0<\varepsilon<1/20$) | Accuracy | Min margin (approx.) | Tied $\sigma$ min, max (approx.) | Active weights (approx.) | Inactive weights |
| :--- | :--- | ---: | :--- | ---: | ---: | :--- | :--- | ---: |
| `C1_5S4` | $5 \times S_4$ | 125 / 128 | $\{\mathrm{std}\}$ | 100% | $+1.3926$ | $0.8000, 0.8000$ | $\mathrm{std}: 1.0000$ | $0$ (exact) |
| `C2_4S4_A5` | $4 \times S_4 + A_5$ | 104 / 128 | $\{\mathrm{sgn}, \mathrm{std}\}$ | 100% | $+1.5001$ | $0.5000, 0.8603$ | $\mathrm{sgn}: 0.8346,\ \mathrm{std}: 0.5055$ | $0$ (exact) |
| `C3_3F20` | $3 \times F_{20}$ | 108 / 128 | $\{\rho_{(2,2,1)}\}$ | 100% | $+0.1766$ | $0.8208, 0.8528$ | $\rho_{(2,2,1)}: 0.7454$ | $0$ (exact) |
| `C4_3F20_A5` | $3 \times F_{20} + A_5$ | 112 / 128 | $\{\mathrm{sgn}, \rho_{(2,2,1)}\}$ | 100% | $+0.1751$ | $0.5000, 0.8524$ | $\mathrm{sgn}: 0.9931,\ \rho_{(2,2,1)}: 0.0873$ | $0$ (exact) |
| `C5_S4_2F20` | $S_4 + 2 \times F_{20}$ | 97 / 128 | $\{\mathrm{std}, \rho_{(2,2,1)}\}$ | 100% | $+0.1812$ | $0.7997, 0.8594$ | $\mathrm{std}: 0.4853,\ \rho_{(2,2,1)}: 0.1494$ | $0$ (exact) |
| `C6_S4_2F20_A5` | $S_4 + 2 \times F_{20} + A_5$ | 101 / 128 | $\{\mathrm{sgn}, \mathrm{std}, \rho_{(2,2,1)}\}$ | 100% | $+0.1715$ | $0.5000, 0.8564$ | $\mathrm{sgn}: 0.9272,\ \mathrm{std}: 0.1823,\ \rho_{(2,2,1)}: 0.0532$ | $0$ (exact) |
| `C7_A5` | $A_5$ | 4 / 128 | $\{\mathrm{sgn}\}$ | ≈1.7% | $0.0000$ | $0.5000, 0.5000$ | $\mathrm{sgn}: 1.0000$ | $0$ (exact) |
| `C8_empty` | Open cone $U_\emptyset$ | 0 / 128 | $\emptyset$ | — | $0.0000$ | All gates $< 0$ | None | $0$ (exact) |

### 3.3. Global Face Minimality & Exact Full-Space Local Minimality

1. **Global minimality on the tied-gate face (`global_face_minimality`):** Restricting $(u, v)$ to the tied-gate face $u_\nu = t_\nu(2\mathbf{1}_{L_\nu} - 1)$, $v_\nu = t_\nu(2\mathbf{1}_{R_\nu} - 1)$ with $t_\nu \ge 0$, the AM-GM identity
   $$240\lambda t_\nu^2 + \lambda\|w_\nu\|_2^2 \ge \lambda\sqrt{240}\,(2t_\nu)\|w_\nu\|_2 = \lambda\sqrt{240}\,\|z_\nu\|_2$$
   rewrites $L_\lambda$ via convex lower bounds as a convex functional of the products $z_\nu = 2t_\nu w_\nu$, whose exact global minimizer over all $t_\nu \ge 0$ and unrestricted $w_\nu \in \mathbb{R}^{120}$ is attained at $\theta^*$ (with zero gap across any positive neuron split).
2. **Exact full-space local minimality (`full_space_local_minimizer`):** Take any full-space point $\theta = (u, v, w)$ in the $\ell^\infty$ ball $B_\infty(\theta^*, \rho) \subset (\mathbb{R}^{120})^3{}^{128}$. Project each neuron $\nu$ onto the tied-gate face via its quadrant means:
   $$m_{L,\nu} = \frac{1}{|L_\nu|}\sum_{a \in L_\nu} u_\nu(a), \quad m_{R,\nu} = \frac{1}{|R_\nu|}\sum_{b \in R_\nu} v_\nu(b), \quad t_\nu = \frac{m_{L,\nu} + m_{R,\nu}}{2}, \quad s_\nu = \frac{m_{L,\nu} - m_{R,\nu}}{2},$$
   setting $u_\nu^{\mathrm{face}} = t_\nu(2\mathbf{1}_{L_\nu} - 1)$, $v_\nu^{\mathrm{face}} = t_\nu(2\mathbf{1}_{R_\nu} - 1)$, $\delta u_\nu = u_\nu - (u_\nu^{\mathrm{face}} + s_\nu)$, and $\delta v_\nu = v_\nu - (v_\nu^{\mathrm{face}} - s_\nu)$. Then $\sum_{L_\nu} \delta u_\nu = 0$, $\sum_{R_\nu} \delta v_\nu = 0$, and $u_\nu(a) + v_\nu(b) = (u_\nu^{\mathrm{face}}(a) + v_\nu^{\mathrm{face}}(b)) + (\delta u_\nu(a) + \delta v_\nu(b))$ identically.
   - By exact convexity of cross-entropy (`crossEntropy_subgrad_le`),
     $$L_\lambda(u,v,w) - L_\lambda(u^{\mathrm{face}}, v^{\mathrm{face}}, w) \ge \sum_{\nu=1}^{128}\left[\sum_{a,b} D^{\mathrm{face}}_\nu(a,b)\Delta\mathrm{ReLU}_\nu(a,b) + \lambda\bigl(\|u_\nu\|_2^2 + \|v_\nu\|_2^2 - \|u_\nu^{\mathrm{face}}\|_2^2 - \|v_\nu^{\mathrm{face}}\|_2^2\bigr)\right].$$
   - Because $|L_\nu| = |R_\nu| = |H_s|$, the linear shift term $2s_\nu(\sum_a u_\nu^{\mathrm{face}}(a) - \sum_b v_\nu^{\mathrm{face}}(b))$ vanishes identically.
   - Using exact Clarke stationarity at $\theta^*$, every linear term in $(\delta u_\nu, \delta v_\nu)$ cancels at $(D^*, u^*, v^*)$, leaving the sharp tied-gate kink excess (`relu_kink_lb`):
     $$\sum_{(a,b)\text{ tied}} D^*_\nu(a,b)\bigl(\max(\delta u_\nu(a) + \delta v_\nu(b), 0) - \sigma^*_\nu(a,b)(\delta u_\nu(a) + \delta v_\nu(b))\bigr) \ge c_{\mathrm{sharp}} \sum_{(a,b)\text{ tied}} |\delta u_\nu(a) + \delta v_\nu(b)|,$$
     where $c_{\mathrm{sharp}} = \min_{\nu,\,(a,b)\text{ tied}} D^*_\nu(a,b)\min(\sigma^*_\nu(a,b), 1 - \sigma^*_\nu(a,b)) > 0$.
   - By the exact triangle-inequality $\ell^1$ coercivity lemma (`tied_l1_coercive`), $\sum_{L_\nu} \delta u_\nu = 0$ and $\sum_{R_\nu} \delta v_\nu = 0$ imply
     $$\sum_{(a,b)\text{ tied}} |\delta u_\nu(a) + \delta v_\nu(b)| \ge \frac{1}{3}\bigl(\|\delta u_\nu\|_1 + \|\delta v_\nu\|_1\bigr).$$
   - Meanwhile, the softmax Lipschitz bound (`softmax_abs_diff_le`) gives $|D^{\mathrm{face}}_\nu(a,b) - D^*_\nu(a,b)| \le K_2 \rho$, so the total perturbation error from $(D^{\mathrm{face}} - D^*)$ and the $O(\rho)$ weight-decay cross-terms is bounded by $(120 K_2 + 4\lambda)\rho(\|\delta u_\nu\|_1 + \|\delta v_\nu\|_1)$. Choosing $\rho \le \frac{c_{\mathrm{sharp}}}{6(120 K_2 + 4\lambda + 1)}$ forces $L_\lambda(u, v, w) \ge L_\lambda(u^{\mathrm{face}}, v^{\mathrm{face}}, w) \ge L_\lambda(u^*, v^*, w^*)$ on the entire open ball $B_\infty(\theta^*, \rho)$.

### 3.4. Dynamical Basin Trapping for Every Clarke Trajectory

1. **All-inactive basin $U_\emptyset$ (`all_inactive_cone_invariant`):** On the nonempty open cone $U_\emptyset = \{(u,v,w) : \forall \nu,a,b,\ u_\nu(a) + v_\nu(b) < 0\}$, every ReLU gate is strictly negative, so $L_\lambda(\theta) = \log 120 + \lambda\|\theta\|_2^2$ is smooth with exact gradient-flow solution $\theta(t) = e^{-2\lambda t}\theta(0) \in U_\emptyset$ for all $t \ge 0$. Thus $f_{\theta(t)} \equiv 0$ and $K_\varepsilon(\theta(t)) = \emptyset$ for all $t \ge 0$ and every $\varepsilon > 0$.
2. **Nonzero circuit basins $U_{S,\varepsilon}$ ($S \in \{C_1, \dots, C_7\}$):** Let $\theta^*_S$ be a positively split width-128 realization of circuit $S$ (zero dead neurons), and let $\rho_S > 0$ be the radius from `full_space_local_minimizer` so that $L_\lambda(\theta) \ge L_\lambda(\theta^*_S)$ on $B_\infty(\theta^*_S, \rho_S)$. Since every active irrep $\rho \in S$ has spectral weight strictly $> \tfrac{1}{20}$ at $\theta^*_S$ and every inactive irrep $\rho \notin S$ has spectral weight identically $0$ at $\theta^*_S$, continuity of the spectral weights yields $r_S(\varepsilon) \in (0, \rho_S]$ such that $K_\varepsilon(\theta) = S$ for all $\theta \in B_2(\theta^*_S, r_S(\varepsilon))$.

   Now $L_\lambda : \mathbb{R}^{46080} \to \mathbb{R}$ is locally Lipschitz and definable in the o-minimal structure $\mathbb{R}_{\exp}$ (Wilkie 1996). Hence:
   - **Definable Clarke chain rule** (Bolte–Daniilidis–Lewis–Shiota 2007, Corollary 9; Davis–Drusvyatskiy–Kakade–Lee 2020, Theorem 5.8): along any absolutely continuous Clarke trajectory $\dot{\theta}(t) \in -\partial^C L_\lambda(\theta(t))$, for Lebesgue-a.e. $t$, every $v \in \partial^C L_\lambda(\theta(t))$ satisfies $\frac{d}{dt} L_\lambda(\theta(t)) = \langle v, \dot{\theta}(t)\rangle$. Taking $v = -\dot{\theta}(t)$ yields $\frac{d}{dt} L_\lambda(\theta(t)) = -\|\dot{\theta}(t)\|_2^2 \le 0$ and $\|\dot{\theta}(t)\|_2 = \mathrm{dist}(0, \partial^C L_\lambda(\theta(t)))$ a.e.
   - **Definable Kurdyka–Łojasiewicz (KL) inequality** (Bolte–Daniilidis–Lewis–Shiota 2007, Theorem 14): there exist $r_1 \in (0, r_S(\varepsilon)]$, $\eta > 0$, and a continuous desingularizing function $\varphi : [0, \eta) \to [0, \infty)$ with $\varphi(0) = 0$, $\varphi \in C^1(0, \eta)$, $\varphi' > 0$, such that
     $$\varphi'\bigl(L_\lambda(\theta) - L_\lambda(\theta^*_S)\bigr)\,\mathrm{dist}\bigl(0, \partial^C L_\lambda(\theta)\bigr) \ge 1 \qquad \forall \theta \in B_2(\theta^*_S, r_1) \text{ with } 0 < L_\lambda(\theta) - L_\lambda(\theta^*_S) < \eta.$$
   - **Finite-arc-length trapping:** By continuity of $L_\lambda$ at $\theta^*_S$ and $\varphi(0) = 0$, choose $r_0 \in (0, r_1/2)$ such that $0 \le L_\lambda(\theta_0) - L_\lambda(\theta^*_S) < \eta$ and $\varphi(L_\lambda(\theta_0) - L_\lambda(\theta^*_S)) < r_1/4$ for all $\theta_0 \in U_{S,\varepsilon} := B_2(\theta^*_S, r_0)$. For any Clarke trajectory $\theta(t)$ with $\theta(0) = \theta_0 \in U_{S,\varepsilon}$, let $T = \inf\{t \ge 0 : \|\theta(t) - \theta^*_S\|_2 \ge r_1\}$. Suppose $T<\infty$. On $[0, T)$, $L_\lambda(\theta(t)) \ge L_\lambda(\theta^*_S)$ by `full_space_local_minimizer`. Let $T_1 = \inf\{t \in [0, T] : L_\lambda(\theta(t)) = L_\lambda(\theta^*_S)\}$ (or $T$ if never hit). If $T_1<T$, monotonicity, local minimality and continuity force $L_\lambda(\theta(t))=L_\lambda(\theta^*_S)$ throughout $[T_1,T]$. Thus $\|\dot{\theta}(t)\|_2=0$ a.e. there, and $\theta$ is constant on that interval. If $T_1=0$, this already rules out exit. Otherwise, on $[0, T_1)$, the KL inequality and definable chain rule give
     $$-\frac{d}{dt}\varphi\bigl(L_\lambda(\theta(t)) - L_\lambda(\theta^*_S)\bigr) = \varphi'\bigl(L_\lambda(\theta(t)) - L_\lambda(\theta^*_S)\bigr)\,\|\dot{\theta}(t)\|_2\,\mathrm{dist}\bigl(0, \partial^C L_\lambda(\theta(t))\bigr) \ge \|\dot{\theta}(t)\|_2 \quad \text{a.e.}$$
     Integrating over $[0, T_1 - \delta]$ and letting $\delta \downarrow 0$ yields
     $$\|\theta(T) - \theta(0)\|_2 = \|\theta(T_1) - \theta(0)\|_2 \le \int_0^{T_1} \|\dot{\theta}(t)\|_2\,dt \le \varphi\bigl(L_\lambda(\theta_0) - L_\lambda(\theta^*_S)\bigr) < \frac{r_1}{4}.$$
     Hence $\|\theta(T) - \theta^*_S\|_2 < \frac{r_1}{4} + \frac{r_1}{2} = \frac{3r_1}{4} < r_1$, contradicting $T < \infty$. Therefore $T = \infty$: every Clarke trajectory starting in $U_{S,\varepsilon}$ remains in $B_2(\theta^*_S, r_1) \subset B_2(\theta^*_S, r_S(\varepsilon))$ for all $t \ge 0$, so $K_\varepsilon(\theta(t)) = S$ for all $t \ge 0$.

   Because every $U_{S,\varepsilon}$ is a nonempty open set in $\mathbb{R}^{46080}$, $\mathbb{P}_{N(0,\tau^2 I)}(U_{S,\varepsilon}) > 0$ for every $\tau > 0$. This proves Theorem 1 in full generality.

---

## 4. Formal Verification Scope, Paper Bridges & Lean 4.33.0 Inventory

All algebraic, combinatorial, spectral, interval-certified existence, full-space stationarity, positive width-128 assembly, global face minimality ($t_\nu \ge 0$), exact width-128 full-space local minimality for `C1`–`C7`, explicit open-cone trajectory verification for `C8`, and both sides of the sharp global collapse threshold (Theorem 2) are formalized and verified in Lean 4.33.0 with `lake env lean --trust=0` (zero proof holes, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):

- **`MAIS_O57_Algebra.lean`**:
  - Explicit computable $S_5$ group operations (`mul120`, `inv120`, `permEquiv`), all 7 irreducible characters with exact orthogonality (`chiInt_orthogonality`), subgroup cell counts, and faithful width-128 obstructions (`width_128_cell_counts`, `no_faithful_S2xS3_width128`, `no_faithful_A4_width128`, `trivial_inter_C1_5S4` .. `trivial_inter_C6_S4_2F20_A5`).
  - Optimal face norm balance (`face_norm_completion`), positive neuron splitting (`positive_split_invariance`), double-coset block cancellation (`double_coset_block1_cancellation`), character projection table (`subgroup_indicator_char_projections`), and complete two-sided proof of Theorem 2 at $\lambda_{\mathrm{crit}}(S_5) = \frac{1}{480\sqrt{2}}$ ($\kappa_{\mathrm{crit}} = \tfrac{1}{4}$): `dc_relu_variance_bound`, `s5_sharp_critical_threshold`, `a5_parity_attains_critical_threshold`, `s5_global_collapse_above_threshold`, and `a5_parity_beats_origin_below_threshold`.
- **`MAIS_O57_Faithful.lean`**:
  - Verified degree-13 integer interval arithmetic for $\exp$ (`expBoundsInt`, `expQuarterSumBounds`), softmax Lipschitz bounds (`softmax_ratio_lo`, `softmax_abs_diff_le`), rational $LDL^T$ Gram positivity (`quadForm_nonneg_of_ldlt`, `gram_lower_of_ldlt`), and strong-convexity ball trapping (`certify_scalar_circuit`).
  - Exact 2-double-coset full-space output gradient vanishing (`two_double_cosets_sum`, `full_space_output_grad_zero`), exact full-space Clarke input stationarity with strictly interior slopes $\sigma \in (0, 9/10)$ and $D > 0$ on tied gates (`full_space_clarke_input_grad_zero`), 3D-to-1D character spectral identity (`spectral_weight_3d_eq_1d`), and global face minimality for all $t_\nu \ge 0$ (`global_face_minimality`).
  - Certified existence, margins, interior Clarke slopes, active weights $> 1/20$, and exact zero inactive weights for all seven nonzero circuits (`cert_C1_5S4` .. `cert_C7_A5`, `full_space_C1_5S4` .. `full_space_C7_A5`).
  - Exact full-space local minimality (`tied_l1_coercive`, `relu_kink_lb`, `crossEntropy_subgrad_le`, `full_space_local_minimizer`), exact coset-partition width-128 positive-split assembly (`assemble_width128_local_minimizer`, `width128_of_coset_partitions`), end-to-end width-128 full-space local minimizers with zero dead neurons, margins $> 0.17$ on `C1`–`C6`, and 3D spectral weights on the actual width-128 MLP (`width128_local_min_C1_5S4` .. `width128_local_min_C7_A5`), explicit open-cone exponential-decay path and derivatives (`all_inactive_cone_invariant`), and the aggregate conjunction `MAIS_O57_all_eight_subsets_at_common_decay` carrying all 7 width-128 local-minimizer certificates and the width-128 open-cone trajectory theorem.

**Paper mathematics bridges (outside Lean/Mathlib):**
1. *Smooth ODE uniqueness on the all-inactive open cone $U_\emptyset$:* `all_inactive_cone_invariant` verifies that $\theta(t) = e^{-2\lambda t}\theta(0)$ stays in $U_\emptyset$, satisfies $f_{\theta(t)} \equiv 0$, and has derivative $-2\lambda \theta(t)$; uniqueness of the gradient-flow solution on the open set $U_\emptyset$ where $L_\lambda(\theta) = \log 120 + \lambda \|\theta\|_2^2$ is $C^\infty$ quadratic is a standard ODE step.
2. *Definable KL trapping & Gaussian mass of basins:* Section 3.4 converts each Lean-certified width-128 full-space local minimizer (`width128_local_min_C1_5S4` .. `width128_local_min_C7_A5`) into a nonempty open basin $U_{S,\varepsilon}$ of positive $N(0, \tau^2 I)$ mass for every measurable selection of Clarke trajectories via the standard published $\mathbb{R}_{\exp}$ o-minimal Kurdyka–Łojasiewicz inequality and definable Clarke chain rule (Wilkie 1996; Bolte–Daniilidis–Lewis–Shiota 2007, Theorem 14 & Corollary 9; Davis–Drusvyatskiy–Kakade–Lee 2020, Theorem 5.8).

**Standalone numerical corroboration:** `scripts/verify_mais_o57.py` checks the width-128 realizations of `C1`–`C7` on the full $120\times120\times120$ table. It tests gradient residuals $<10^{-14}$, tied slopes $0<\sigma<0.9$ and $D>0$, numerical 3D spectral weights $>0.05$ on active representations and $<10^{-12}$ on inactive ones, and perfect accuracy with margin $>0.17$ for `C1`–`C6`. It evaluates a `C8` trajectory at $t=0,1,10$ and compares the parity neuron's loss at scale $0.1$ with the origin at $\kappa=3/16$ and $3/8$, on opposite sides of $\kappa_{\mathrm{crit}}=1/4$.

## References

- J. Bolte, A. Daniilidis, A. Lewis, and M. Shiota, *Clarke subgradients of stratifiable functions*, SIAM J. Optim. 18(2):556–572, 2007.
- B. Chughtai, L. Chan, and N. Nanda, *A toy model of universality: reverse engineering how networks learn group operations*, ICML 2023.
- D. Davis, D. Drusvyatskiy, S. Kakade, and J. D. Lee, *Stochastic subgradient method converges on tame functions*, Found. Comput. Math. 20:119–154, 2020.
- D. Drusvyatskiy, A. D. Ioffe, and A. S. Lewis, *Curves of descent*, SIAM J. Control Optim. 53(1):114–138, 2015.
- A. J. Wilkie, *Model completeness results for expansions of the ordered field of real numbers by restricted Pfaffian functions and the exponential function*, J. Amer. Math. Soc. 9(4):1051–1094, 1996.
- M. Xu, [*Weight decay and selection of accurate ReLU circuits on finite multiplication tables*](https://doi.org/10.5281/zenodo.25295591), version 2, Zenodo, 2026.
