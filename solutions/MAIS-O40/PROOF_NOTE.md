# Regular Pentagon as Global Minimizer of a ReLU Autoencoder (MAIS-O40)

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## 1. Main Theorem

Fix $m = 5$ features, $n = 2$ latent dimensions, and sparsity parameter $p \in (0, 1)$. Let $x \in \mathbb{R}^5$ have independent coordinates $x_i = z_i \omega_i$ with $z_i \sim \mathrm{Bernoulli}(p)$ and $\omega_i \sim \mathrm{Unif}[0, 1]$, and define the ReLU autoencoder loss
$$
L_p(W, b) \;=\; \mathbb{E}\!\left[\,\bigl\lVert x - \mathrm{ReLU}(W^\top W x + b) \bigr\rVert_2^2\,\right],
\qquad W = (w_1, \dots, w_5) \in \mathbb{R}^{2 \times 5},\;\; b \in \mathbb{R}^5.
$$
Expanding by the number $k = |\{i : z_i = 1\}|$ of active features gives the exact polynomial decomposition
$$
L_p(W, b) \;=\; (1 - p)^5 L_0(b) \;+\; p(1 - p)^4 L_1(W, b) \;+\; \sum_{k=2}^5 \binom{5}{k} p^k (1 - p)^{5-k} L_k(W, b),
$$
where $L_0(b) = \sum_{i=1}^5 \max(b_i, 0)^2$ and $L_1(W, b) = \sum_{i=1}^5 \mathbb{E}\bigl[\|x - \mathrm{ReLU}(W^\top W x + b)\|_2^2 \mid \mathrm{supp}(x) = \{i\}\bigr]$.

**Theorem 1 (Full Resolution of MAIS-O40, MAIS-O42, and MAIS-O47(1)).**
Let $u^* = \cos(2\pi/5) = \frac{\sqrt{5}-1}{4}$, let $t^* \in (0.206060, 0.206061)$ be the unique root in $(0, u^*)$ of
$$
P(t, u^*) \;=\; t^4 u^* + 2t^4 - 11t^3 u^* + 2t^3 + 10t^2 (u^*)^2 - 5t^2 u^* + 4t^2 - 4t(u^*)^3 + 10t(u^*)^2 - 9tu^* - 4(u^*)^3 + 4(u^*)^2 = 0,
$$
and set $D^* = (1 - t^*)^3 + \frac{2(u^* - t^*)^3}{u^*}$, $a^* = \frac{(1 - t^*)^2(2 + t^*)}{2D^*} \approx 1.369976$, $r^* = \sqrt{a^*} \approx 1.170460$, and $b^* = -a^* t^* \approx -0.282297$. Denote by $\mathcal{O}^* = \{(Q W^* P, P^\top b^*) : Q \in O(2),\, P \in S_5\}$ the $O(2) \times S_5$ orbit of the regular-pentagon configuration $w_i^* = r^*(\cos \frac{2\pi i}{5}, \sin \frac{2\pi i}{5})^\top$, $b_i^* = b^*$.

1. **Exact $L_1$ Global Optimality and Uniqueness (MAIS-O42).**
   For every $(W, b) \in \mathbb{R}^{2 \times 5} \times \mathbb{R}^5$,
   $$
   L_1(W, b) \;\ge\; 5\Phi^* \;=\; 5\Psi(t^*, u^*) \;\approx\; 0.0791281354,
   $$
   with equality if and only if $(W, b) \in \mathcal{O}^*$.
2. **Global Quadratic Stability of $L_1$.**
   There is an explicit constant $C_{\mathrm{stab}} < 14$ (specifically $C_{\mathrm{stab}}^2 < 175$) such that whenever $L_1(W, b) \le 5\Phi^* + \varepsilon$ with $\varepsilon \le 10^{-7}$,
   $$
   \mathrm{dist}_2\bigl((W, b), \mathcal{O}^*\bigr) \;\le\; C_{\mathrm{stab}}\sqrt{\varepsilon}.
   $$
3. **Transverse Hessian Strict Positivity.**
   At $(W^*, b^*)$, the $15 \times 15$ Hessian $H_1 = \nabla^2 L_1(W^*, b^*)$ has 1-dimensional kernel spanned by the infinitesimal $SO(2)$ rotation $v_{\mathrm{rot}}$, and on $v_{\mathrm{rot}}^\perp$ satisfies
   $$
   H_1\big|_{v_{\mathrm{rot}}^\perp} \;\succ\; \frac{1}{3}\, I_{14}.
   $$
4. **Explicit Small-$p$ Regular-Pentagon Global Optimality and Uniqueness (MAIS-O40 & MAIS-O47(1)).**
   Set $p_0 = 10^{-9}$. For every $p \in (0, p_0]$, there exists a unique optimal regular-pentagon parameter pair $(a^*(p), b^*(p))$ with $a^*(p) > 0$, $b^*(p) < 0$, satisfying $(a^*(p), b^*(p)) \to (a^*, b^*)$ as $p \to 0^+$, such that the regular-pentagon orbit $\mathcal{O}^*(p) = \{(Q W^*(p) P, P^\top b^*(p)) : Q \in O(2),\, P \in S_5\}$ is the **exact set of global minimizers** of $L_p(W, b)$ over all $(W, b) \in \mathbb{R}^{2 \times 5} \times \mathbb{R}^5$.
5. **Proper-Subinterval Obstruction.**
   The regular pentagon is **not** a global minimizer on all of $(0, 1)$. For the competing $4{+}1$ square-plus-dead-feature configuration $w_1 = e_1$, $w_2 = -e_1$, $w_3 = e_2$, $w_4 = -e_2$, $w_5 = 0$, $b_1 = \dots = b_4 = 0$, $b_5 = p/2$, the exact loss is
   $$
   L_p(\mathrm{sq}_{4+1}) \;=\; \frac{p}{3} + \frac{5}{12} p^2 \qquad \forall\, p \in (0, 1).
   $$
   At both $p = 2/5$ and $p = 3/10$, exact rational branch-and-bound certifies
   $$
   \inf_{a \ge 0,\, b \in \mathbb{R}} L_{2/5}\bigl(\mathrm{pent}(a, b)\bigr) \ge 0.200005 > 0.2 = L_{2/5}(\mathrm{sq}_{4+1}),
   $$
   $$
   \inf_{a \ge 0,\, b \in \mathbb{R}} L_{3/10}\bigl(\mathrm{pent}(a, b)\bigr) \ge 0.137502 > 0.1375 = L_{3/10}(\mathrm{sq}_{4+1}).
   $$
   Let $I_0$ be the connected component of the set of pentagon-optimal parameters containing $(0,10^{-9}]$. Since $3/10$ is excluded and $I_0$ is an interval, $I_0\subseteq (0,3/10)$ and $\sup I_0\le 3/10$.

---

## 2. Exact 1D Integrals, Scale Elimination, and Directed Decomposition of $L_1$

When a single feature $i \in \{1, \dots, 5\}$ is active with amplitude $\omega \sim \mathrm{Unif}[0, 1]$, the pre-activation at output neuron $j$ is $g_{ji} \omega + b_j$, where $g_{ji} = \langle w_j, w_i \rangle$ and $a_i = g_{ii} = \|w_i\|_2^2$. Integrating over $\omega \in [0, 1]$ decomposes $L_1(W, b)$ into diagonal and cross-talk integrals:
$$
L_1(W, b) \;=\; \sum_{i=1}^5 D(a_i, b_i) \;+\; \sum_{i \neq j} C(g_{ij}, b_j),
$$
where
$$
D(a, b) = \int_0^1 \bigl(\omega - \max(a\omega + b, 0)\bigr)^2 \, d\omega,
\qquad
C(g, b) = \int_0^1 \max(g\omega + b, 0)^2 \, d\omega.
$$

**Lemma 2.1 (Closed-form 1D Integrals; Lean: `D_diag`, `C_cross`, `D_diag_eq_integral_pos`, `D_diag_eq_integral_neg`, `C_cross_eq_integral_neg_pos`).**
For $a \ge 0$ and $b \in \mathbb{R}$:
- $D(a, b) = \frac{1}{3}$ if $a + b \le 0$;
- $D(a, b) = \frac{(1-a)^2}{3} - (1-a)b + b^2$ if $b \ge 0$;
- $D(a, b) = \frac{1}{3} + \frac{(a+b)^2(a^2 + ab - 2a + b)}{3a^2}$ if $-a < b < 0$.

For $g, b \in \mathbb{R}$:
- $C(g, b) = 0$ if $g + b \le 0$ and $b \le 0$;
- $C(g, b) = \frac{(g+b)^3}{3g}$ if $g > 0$ and $-g < b < 0$;
- $C(g, b) = \frac{g^2}{3} + gb + b^2$ if $g \ge 0$ and $b \ge 0$.

Note that $L_1(W, b) = \sum_{i=1}^5 \bigl[ D(a_i, b_i) + \sum_{j \neq i} C(g_{ij}, b_i) \bigr]$ groups terms **by the output row $i$** (since $g_{ji} = g_{ij}$).

**Lemma 2.2 (Exact Scale Elimination; Lean: `quad_elim_identity`, `Psi_eq_nonneg_form`).**
Fix $u > 0$ and $t \in [0, 1)$, and set $b = -at$ with $a > 0$. Then
$$
D(a, -at) + 2 C(au, -at) \;=\; \frac{1}{3} - \frac{(1-t)^2(2+t)}{3}\, a + \frac{D(t, u)}{3}\, a^2,
$$
where $D(t, u) = (1-t)^3 + \frac{2\max(u-t, 0)^3}{u} > 0$. Minimizing this convex quadratic over $a > 0$ yields the unique optimal scale $a_{\mathrm{opt}}(t, u) = \frac{(1-t)^2(2+t)}{2 D(t, u)}$ and the exact minimum value
$$
\Psi(t, u) \;:=\; \frac{1}{3} - \frac{(1-t)^4(2+t)^2}{12 D(t, u)} \;=\;
\begin{cases}
\dfrac{t^2(3+t)(1-t)^3 u + 8(u-t)^3}{12\bigl(u(1-t)^3 + 2(u-t)^3\bigr)}, & 0 \le t \le u, \\[8pt]
\dfrac{t^2(3+t)}{12}, & u \le t < 1.
\end{cases}
$$

**Lemma 2.3 (Positive-Bias Sum-of-Squares Lower Bounds; Lean: `R_1_sos_identity`, `Q_1_sos_identity`, `R_u_ge_half_Phi_sat`, `Q_u_ge_two_ninths_of_ge_one`, `Q_u_ge_Phi_sat_of_le_one`).**
Define $\Phi_{\mathrm{sat}}(u) = \frac{2u^2}{3(1 + 2u^2)}$. For all $a \ge 0$, $b \ge 0$:
1. $D(a, b) + C(au, b) \ge \frac{1}{2}\Phi_{\mathrm{sat}}(u)$ for all $u \ge 0$, with strict inequality whenever $b > 0$ or $u \ge 1$.
2. $D(a, b) + 2C(au, b) \ge \frac{2}{9}$ for all $u \ge 1$ (since $Q_1(a, b) = \frac{2}{9} + (a + \frac{3}{2}b - \frac{1}{3})^2 + \frac{3}{4}b^2$).
3. For $0 \le u \le 1$, $D(a, b) + 2C(au, b) \ge \Phi_{\mathrm{sat}}(u) = \Psi(0, u)$ directly from the exact Sum-of-Squares identity
   $$3(1 + 2u^2)\bigl[D(a, b) + 2C(au, b) - \Phi_{\mathrm{sat}}(u)\bigr] = \bigl((1 + 2u^2)a + \tfrac{3}{2}(1 + 2u)b - 1\bigr)^2 + \frac{3}{4}b^2\bigl(12(u - \tfrac{1}{2})^2 + 6\bigr) + 6u(1 - u)b \ge 0,$$
   with strict inequality whenever $b > 0$.

**Lemma 2.4 (Directed Pairing via Cyclic Ordering).**
Suppose $w_1, \dots, w_5 \in \mathbb{R}^2 \setminus \{0\}$ with norms $r_i = \|w_i\|_2 > 0$ and polar angles ordered cyclically around the circle so that the consecutive angular gaps $\delta_1, \dots, \delta_5 \in [0, 2\pi)$ satisfy $\sum_{i=1}^5 \delta_i = 2\pi$. For each vertex $i$, let $i^-$ and $i^+$ be its two cyclic neighbors with angles $\delta_{i^-}, \delta_i$, and define the directed scaled inner products
$$
u_i^+ \;=\; \frac{r_{i^+}}{r_i}\cos \delta_i,
\qquad
u_i^- \;=\; \frac{r_{i^-}}{r_i}\cos \delta_{i^-}.
$$
Notice that for every cyclic edge $e = (i, i^+)$ with $\cos \delta_e > 0$,
$$
u_i^+ \cdot u_{i^+}^- \;=\; \frac{r_{i^+}}{r_i}\cos\delta_e \cdot \frac{r_i}{r_{i^+}}\cos\delta_e \;=\; \cos^2 \delta_e,
$$
so taking logarithms cancels all five radii $r_1, \dots, r_5$ identically:
$$
\sum_{i=1}^5 \bigl(\log u_i^+ + \log u_i^-\bigr) \;=\; 2 \sum_{e=1}^5 \log\cos\delta_e.
$$
By dropping non-adjacent cross terms (all $C \ge 0$) and splitting each vertex's diagonal term equally between its left and right cyclic neighbors,
$$
L_1(W, b) \;\ge\; \frac{1}{2} \sum_{i=1}^5 \Bigl[\bigl(D(a_i, b_i) + 2 C(a_i u_i^+, b_i)\bigr) + \bigl(D(a_i, b_i) + 2 C(a_i u_i^-, b_i)\bigr)\Bigr].
$$
For $b_i < 0$ with $t_i = -b_i / a_i \in (0, 1)$, each half-vertex term is bounded below by $\frac{1}{2}\Psi(t_i, u_i^\pm)$ (when $u_i^\pm > 0$) or $\frac{1}{2}\Psi(t_i, 0) \ge 0$ (when $u_i^\pm \le 0$).

---

## 3. Log-Coordinate Convex Minorant and Global $L_1$ Proof (MAIS-O42)

Define the tangent slope at the regular pentagon:
$$
\lambda \;:=\; -s^* \,\partial_u \Psi(t^*, u^*) \;=\; -|\lambda| \;\approx\; -0.1088589457,
\qquad s^* = \sin(2\pi/5) = \sqrt{1 - (u^*)^2}.
$$
In log-coordinates $s = \log u \in \mathbb{R}$, set $\phi(s) := \Phi^* + \lambda\bigl(\arccos(e^s) - \tfrac{2\pi}{5}\bigr) = \Phi^* + |\lambda|\bigl(\arcsin(e^s) - \tfrac{\pi}{10}\bigr)$ for $s \le 0$, with endpoint values $\phi(-\log 2) \approx 0.038626$ and $\phi(0) \approx 0.152622$, and secant slope $\alpha := \frac{\phi(0) - \phi(-\log 2)}{\log 2} \approx 0.164461$. Define the global piecewise-$C^1$ minorant $\psi : \mathbb{R} \to \mathbb{R}$ by
$$
\psi(s) \;=\; \begin{cases}
\phi(s), & s \le -\log 2, \\
\phi(-\log 2) + \alpha(s + \log 2), & s > -\log 2.
\end{cases}
$$

**Proposition 3.1 (Global Convexity of $\psi$; Lean: `psi_minorant_convex`).**
For $s < 0$, $\phi'(s) = \frac{|\lambda| e^s}{\sqrt{1 - e^{2s}}}$ is strictly increasing on $(-\infty, 0)$, so $\phi$ is strictly convex on $(-\infty, 0]$. Since $\phi'(-\log 2) = \frac{|\lambda|}{\sqrt{3}} \approx 0.06285 < \alpha \approx 0.16446$, the left slope at the join $s = -\log 2$ is strictly less than the right slope $\alpha$. Hence $\psi$ is globally convex on $\mathbb{R}$, strictly convex on $(-\infty, -\log 2]$, and because its linear piece on $[-\log 2, 0]$ is the secant chord of the convex function $\phi$, it satisfies
$$
\psi(s) \;\ge\; \phi(s) \qquad \forall\, s \in (-\infty, 0],
$$
with equality on $(-\infty, -\log 2]$ and at $s = 0$ (Lean: `psi_minorant_ge_phi_log`).

**Proposition 3.2 (Pointwise Minorant & 2D Quadratic Stability; Lean: `Psi_quad_stability_on_T`, `Psi_gt_psi_on_half_one`, `Psi_gt_psi_on_one_to_five_halves`).**
Let $T = \{(t, u) : 0 < u \le \tfrac{1}{2},\; \tfrac{u}{2} \le t \le \tfrac{4u}{5}\}$. Using homogeneous 2D integer Bernstein polynomials in $(s, u) = (t/u, u)$, we certify eight boxes with zero floating-point arithmetic (all eight verified by kernel `decide` in Lean 4.33.0):

1. **Boxes 1–2 ($t$-monotonicity outside $T$).** Since $\partial_t \Psi(t, u) = -\frac{(1-t)^3(2+t)}{4 D(t,u)^2}\, P(t, u)$ and $P(su, u) = u^2 P_{su}(s, u)$, Box 1 certifies $P_{su}(s, u) > 0$ on $[0, \tfrac{1}{2}] \times [0, \tfrac{1}{2}]$ (so $\Psi(t, u)$ is strictly decreasing in $t$ on $[0, u/2]$) and Box 2 certifies $P_{su}(s, u) < 0$ on $[\tfrac{4}{5}, 1] \times [0, \tfrac{1}{2}]$ (so $\Psi(t, u)$ is strictly increasing in $t$ on $[4u/5, u]$). For $t \in [u, 1)$, $\Psi(t, u) = \frac{t^2(3+t)}{12}$ is strictly increasing in $t$.
2. **Boxes 3–4 (2D strong convexity of $\Psi$ on $T$).** On $T$, the rescaled Hessian entries $B_{tt}(su, u) = u^3 C_{tt}(s, u)$, $B_{tu}(su, u) = u^3 C_{tu}(s, u)$, $B_{uu}(su, u) = u^3 C_{uu}(s, u)$ satisfy the exact identity
   $$
   \bigl(5 C_{tt} - 12 \widehat{D}^3\bigr)\bigl(C_{uu} - 2 \widehat{D}^3\bigr) - 5 C_{tu}^2 \;=\; \widehat{D} \cdot Q_{\det 5},
   $$
   where $\widehat{D}(s, u) = (1 - su)^3 + 2u^2(1 - s)^3 > 0$. Box 3 certifies $5C_{tt} - 12\widehat{D}^3 > 0$ on $[\tfrac{1}{2}, \tfrac{4}{5}] \times [0, \tfrac{1}{2}]$ and Box 4 certifies $Q_{\det 5} > 0$ on the same box. Therefore $\nabla^2 \Psi(t, u) \succ \mathrm{diag}\!\bigl(\tfrac{1}{5}, \tfrac{1}{6}\bigr)$ on $T$. Integrating along the line segment from $(t^*, u^*)$ to $(t, u)$ (using $\partial_t \Psi(t^*, u^*) = 0$) gives
   $$
   \Psi(t, u) \;\ge\; \Phi^* + \partial_u\Psi(t^*, u^*)(u - u^*) + \frac{1}{10}(t - t^*)^2 + \frac{1}{12}(u - u^*)^2 \qquad \forall (t, u) \in T.
   $$
   On $[0, \tfrac{1}{2}]$, elementary calculus (`arcsin_quad_upper_on_half`) gives $\arcsin(u) \le \frac{\pi}{10} + \frac{u - u^*}{s^*} + \frac{2}{5}(u - u^*)^2$, and since $|\lambda| \cdot \frac{2}{5} < \frac{1}{20}$, subtracting yields
   $$
   \Psi(t, u) - \phi(\log u) \;\ge\; \frac{1}{10}(t - t^*)^2 + \frac{1}{30}(u - u^*)^2 \qquad \forall (t, u) \in T.
   $$
3. **Boxes 5–8 (Strict minorant on $u \in [\tfrac{1}{2}, 1]$).** On $[\tfrac{1}{2}, 1]$, $\psi(\log u) \le \frac{33}{100} u - \frac{1}{8}$ (`psi_le_lin_on_half_one`). For $t \ge \tfrac{9}{10}u$, $\Psi(t, u) \ge \frac{(9u/10)^2(3 + 9u/10)}{12} > \frac{33}{100}u - \frac{1}{8}$. For $t = su$ with $s \in [0, \tfrac{9}{10}]$, Boxes 5–8 partition $[0, \tfrac{9}{10}] \times [\tfrac{1}{2}, 1]$ into four rectangles on each of which $Q_{\mathrm{lin}}(s, u) = 25\bigl(100 N_{su} - 12(33u - 12.5)\widehat{D}\bigr) > 0$, certifying $\Psi(t, u) > \psi(\log u)$.
4. **Concavity on $u \in [1, \tfrac{5}{2}]$ and saturation cap for $u \ge \tfrac{5}{2}$.** For all $u \ge 1$ and $t \in [0, 1)$, $\Psi(t, u) \ge \Phi_{\mathrm{sat}}(u)$ (`Psi_ge_Phi_sat_of_ge_one`), and $s \mapsto \Phi_{\mathrm{sat}}(e^s)$ is concave on $[0, \infty)$ (`Phi_sat_exp_concave_on_nonneg`). Checking the two endpoints $\Phi_{\mathrm{sat}}(1) = \frac{2}{9} > \phi(0) = \psi(0)$ and $\Phi_{\mathrm{sat}}(\tfrac{5}{2}) = \frac{25}{81} > \phi(-\log 2) + \alpha \log 5 = \psi(\log \tfrac{5}{2})$ yields $\Psi(t, u) > \psi(\log u)$ on $[1, \tfrac{5}{2}]$.

**Proof of Theorem 1(1) ($L_1(W, b) \ge 5\Phi^*$ with uniqueness).**
Let $(W, b)$ be any configuration with $L_1(W, b) \le 5\Phi^* + \varepsilon$ (where $\varepsilon = 0$ gives Theorem 1(1) and $\varepsilon \le 10^{-7}$ feeds Theorem 1(2)).
- *Zero vector exclusion:* If some $w_i = 0$, then $D(0, b_i) = \frac{1}{3}$ (for $b_i \le 0$) or $\frac{1}{3} - b_i + b_i^2 \ge \frac{1}{12} \approx 0.083333 > 5\Phi^* \approx 0.079128$ (margin $\ge 4.20 \times 10^{-3}$). Thus every $w_i \neq 0$.
- *Large-gap exclusion:* Order $w_1, \dots, w_5$ cyclically with consecutive gaps $\delta_1, \dots, \delta_5 \ge 0$, $\sum_{e=1}^5 \delta_e = 2\pi$. Note that at $\delta = \pi/2$, the affine comparison term is strictly negative:
  $$
  \Phi^* + \lambda\!\left(\frac{\pi}{2} - \frac{2\pi}{5}\right) \;=\; \Phi^* - |\lambda|\frac{\pi}{10} \;\approx\; -0.0183734 < 0 \qquad (\text{Lean: } \texttt{phi\_pi\_half\_neg}).
  $$
  For any edge $e = (i, i^+)$ with $\delta_e \ge \pi/2$, its non-negative half-vertex cost $0$ already exceeds $\Phi^* + \lambda(\delta_e - \frac{2\pi}{5})$ by at least $0.0183734$.
- *Large-$u$ exclusion:* If any directed $u_i^\pm \ge \tfrac{5}{2}$, then its single half-vertex contributes $\ge \frac{1}{2}\Phi_{\mathrm{sat}}(\tfrac{5}{2}) = \frac{25}{162} \approx 0.15432 > 5\Phi^* + 0.075$ (for $b_i < 0$) or $\ge \frac{1}{2}\cdot\frac{2}{9} = \frac{1}{9} \approx 0.11111 > 5\Phi^*$ (for $b_i \ge 0$).
- *Per-edge Jensen collapse:* Every directed parameter on every acute edge ($\delta_e < \pi/2$) lies in $(0, \tfrac{5}{2})$. Grouping the 10 directed half-vertices by edge $e = (i, i^+)$:
  - If $\delta_e < \pi/2$, then $\log u_i^+ + \log u_{i^+}^- = 2\log\cos\delta_e \le 0$. By convexity of $\psi$ and $\psi(s) \ge \phi(s)$ on $(-\infty, 0]$:
    $$
    \frac{1}{2}\psi(\log u_i^+) + \frac{1}{2}\psi(\log u_{i^+}^-) \;\ge\; \psi\!\left(\frac{\log u_i^+ + \log u_{i^+}^-}{2}\right) \;=\; \psi(\log\cos\delta_e) \;\ge\; \phi(\log\cos\delta_e) \;=\; \Phi^* + \lambda\!\left(\delta_e - \frac{2\pi}{5}\right).
    $$
  - If $\delta_e \ge \pi/2$, then the edge contribution is $\ge 0 > \Phi^* + \lambda(\delta_e - \frac{2\pi}{5}) + 0.018373$.

  Summing over all five cyclic edges $e = 1, \dots, 5$, the linear term $\lambda\sum_{e=1}^5 (\delta_e - \frac{2\pi}{5}) = 0$ cancels identically, yielding
  $$
  L_1(W, b) \;\ge\; \sum_{e=1}^5 \Bigl[\Phi^* + \lambda\!\left(\delta_e - \frac{2\pi}{5}\right)\Bigr] \;=\; 5\Phi^*.
  $$
  Equality forces: (i) no zero vector and every $\delta_e < \pi/2$; (ii) every $u_i^\pm \in (0, \tfrac{1}{2}]$ and $(t_i, u_i^\pm) \in T$ with $(t_i, u_i^\pm) = (t^*, u^*)$ (since $\Psi(t, u) > \psi(\log u)$ everywhere outside $\{(t^*, u^*)\}$); (iii) equal norms $r_{i^+}/r_i = \sqrt{u_i^+ / u_{i^+}^-} = 1$ and equal angles $\cos\delta_e = \sqrt{u_i^+ u_{i^+}^-} = u^*$, hence $\delta_e = 2\pi/5$; and (iv) unique optimal scale $a_i = a_{\mathrm{opt}}(t^*, u^*) = a^*$ and $b_i = -a^* t^* = b^*$. Thus $(W, b) \in \mathcal{O}^*$. $\square$

---

## 4. Global Quadratic Stability and Transverse Hessian Positivity

### 4.1 Explicit Quadratic Stability Constant $C_{\mathrm{stab}} < 14$

Suppose $L_1(W, b) \le 5\Phi^* + \varepsilon$ with $\varepsilon \le \varepsilon_{\mathrm{cap}} := 10^{-7}$. We verify in exact rational arithmetic (`verify_o40.py`, Section 4) that every configuration outside the strongly convex regime has excess strictly exceeding $\varepsilon_{\mathrm{cap}}$:
- Any $w_i = 0$: excess $\ge 4.205 \times 10^{-3}$.
- Any $\delta_e \ge \pi/2$: excess $\ge 1.837 \times 10^{-2}$.
- Any $u_i^\pm \ge \tfrac{5}{2}$: excess $\ge \frac{1}{2}\Phi_{\mathrm{sat}}(\frac{5}{2}) - \frac{1}{2}\psi(\log\frac{5}{2}) \ge 1.699 \times 10^{-3}$ (and indeed $\frac{25}{162} - 5\Phi^* > 0.075$).
- Any $b_i \ge 0$ with $u_i^\pm \ge 1$: excess $\ge 3.198 \times 10^{-2}$.
- Any $u_i^\pm \in [1, \tfrac{5}{2}]$: excess $\ge 2.662 \times 10^{-3}$.
- Any $u_i^\pm \in [\tfrac{1}{2}, 1]$: excess $\ge 6.875 \times 10^{-4}$ (from $\frac{1}{2}[\Psi(t,u) - \psi(\log u)]$ on Boxes 5–8 and $t \ge \tfrac{9}{10}u$).
- Any $b_i \ge 0$ with $u_i^\pm \le \tfrac{1}{2}$ (so $t = 0$): excess $\ge 5.315 \times 10^{-5}$.
- Any $(t_i, u_i^\pm)$ with $u_i^\pm \in (0, \tfrac{1}{2}]$ and $t_i \notin [\tfrac{u_i^\pm}{2}, \tfrac{4 u_i^\pm}{5}]$: by Boxes 1–2 monotonicity, the excess is at least the minimum of $\frac{1}{2}\bigl(\frac{1}{10}(t - t^*)^2 + \frac{1}{30}(u - u^*)^2\bigr)$ on the boundary $t \in \{\tfrac{u}{2}, \tfrac{4u}{5}\}$, which exceeds $2.7 \times 10^{-4}$.

Hence every $(t_i, u_i^\pm)$ lies strictly in $T$, and every $b_i < 0$. Keeping the quadratic remainders from both scale elimination and `Psi_quad_stability_on_T` gives
$$
\varepsilon \;\ge\; L_1(W, b) - 5\Phi^* \;\ge\; \frac{1}{2}\sum_{i=1}^5 \sum_{\sigma \in \{+,-\}} \left[\frac{D(t_i, u_i^\sigma)}{3}\bigl(a_i - a_{\mathrm{opt}}(t_i, u_i^\sigma)\bigr)^2 + \frac{1}{10}(t_i - t^*)^2 + \frac{1}{30}(u_i^\sigma - u^*)^2\right].
$$
Letting $\Delta_t^2 = \sum_{i=1}^5 (t_i - t^*)^2$ and $\Delta_u^2 = \sum_{i=1}^5 \bigl((u_i^+ - u^*)^2 + (u_i^- - u^*)^2\bigr)$, we obtain $\Delta_t \le \sqrt{10\varepsilon}$ and $\Delta_u \le \sqrt{60\varepsilon}$. On the resulting neighborhood around $(t^*, u^*)$, exact rational Lipschitz bounds $L_t < 2.972$ and $L_u < 0.564$ on $a_{\mathrm{opt}}(t, u)$ together with $D(t, u) \ge 0.503$ give explicit Euclidean bounds on all parameters (after optimal rotation alignment $\sum_{i=1}^5 \theta_i = 0$):
- $\|\mathbf{a} - a^*\mathbf{1}\|_2 \le 16.202\sqrt{\varepsilon}$, $\|\mathbf{r} - r^*\mathbf{1}\|_2 \le 6.928\sqrt{\varepsilon}$, $\|\mathbf{b} - b^*\mathbf{1}\|_2 \le 7.687\sqrt{\varepsilon}$,
- $\|\boldsymbol{\theta} - \boldsymbol{\theta}^*\|_2 \le \sqrt{K_\theta}\sqrt{\varepsilon}$ with $K_\theta < 49.22$,
- Combining $\|w_i - w_i^*\|_2^2 \le (r_i - r^*)^2 + r_i r^* (\theta_i - \theta_i^*)^2$ gives
  $$
  \mathrm{dist}_2\bigl((W, b), \mathcal{O}^*\bigr)^2 \;\le\; C_{\mathrm{stab}}^2\,\varepsilon, \qquad C_{\mathrm{stab}}^2 \le 174.63 < 196 \;\; (C_{\mathrm{stab}} < 14).
  $$

### 4.2 Exact $C_5$ Fourier Block Diagonalization of $\nabla^2 L_1(W^*, b^*)$

In polar-aligned local coordinates $(\rho_i, \tau_i, \beta_i)$ at vertex $i$ — radial displacement $\rho_i$ along $\hat{e}_i$, tangential displacement $\tau_i$ along $\hat{e}_i^\perp$, and bias perturbation $\beta_i$ — cyclic $C_5$ invariance block-diagonalizes the $15 \times 15$ Hessian $H_1 = \nabla^2 L_1(W^*, b^*)$ into three real $3 \times 3$ blocks $H^{(0)}$, $H^{(1)}$ (multiplicity 2), and $H^{(2)}$ (multiplicity 2) for $k = 0, 1, 2$ with $c_k = \cos(2\pi k/5)$ and $s_k = \sin(2\pi k/5)$:
$$
\begin{aligned}
H^{(k)}_{00} &= 2 D_a + 4 a^* D_{aa} + 4 C_g u^* c_k + 4 C_{gg} a^* (u^*)^2 (1 + c_k), \\
H^{(k)}_{11} &= 2 D_a + 4 C_g u^* c_k + 4 C_{gg} a^* (s^*)^2 (1 - c_k), \\
H^{(k)}_{22} &= D_{bb} + 2 C_{bb}, \\
H^{(k)}_{01} &= 4 C_g s^* s_k + 4 C_{gg} a^* u^* s^* s_k, \\
H^{(k)}_{02} &= 2 r^* D_{ab} + 2 C_{gb} r^* u^* (1 + c_k), \\
H^{(k)}_{12} &= 2 C_{gb} r^* s^* s_k.
\end{aligned}
$$
For $k = 0$ ($c_0 = 1, s_0 = 0$), the tangential row/column vanishes identically ($H^{(0)}_{11} = 2 D_a + 4 C_g u^* = 0$ by first-order optimality, $H^{(0)}_{01} = H^{(0)}_{12} = 0$), giving the 1-dimensional $SO(2)$ rotation zero mode $v_{\mathrm{rot}}$. On $v_{\mathrm{rot}}^\perp$, exact rational Sylvester minor checks (`verify_o40.py`, Section 3; Lean: `pentagon_hessian_sylvester_pos`) certify:
- $H^{(0)}_{\mathrm{red}} - \frac{1}{3}I_2$: $d_1 \in [3.70881, 3.70882]$, $d_2 \in [0.07067, 0.07068]$;
- $H^{(1)} - \frac{1}{3}I_3$: $d_1 \in [3.50355, 3.50356]$, $d_2 \in [3.57881, 3.57882]$, $d_3 \in [0.19260, 0.19261]$;
- $H^{(2)} - \frac{1}{3}I_3$: $d_1 \in [3.17143, 3.17144]$, $d_2 \in [11.69466, 11.69467]$, $d_3 \in [8.91705, 8.91706]$.

Hence $H_1\big|_{v_{\mathrm{rot}}^\perp} \succ \frac{1}{3} I_{14}$.

---

## 5. Explicit Small-$p$ Perturbation Proof ($I = (0, 10^{-9}]$)

Set $\eta_0 = \frac{1}{500}$ and $p_0 = 10^{-9}$. Consider the closed Euclidean ball $B_{\eta_0}(W^*, b^*) \subset \mathbb{R}^{15}$ and its 14-dimensional rotation-normal slice
$$
\mathcal{S}_{\eta_0} \;=\; \bigl\{ (W, b) \in B_{\eta_0}(W^*, b^*) \;:\; \langle (W, b) - (W^*, b^*),\, v_{\mathrm{rot}} \rangle = 0 \bigr\}.
$$
Notice three key properties on $B_{\eta_0}(W^*, b^*)$:

1. **Zero $L_0$ and strict sign-preservation.** Throughout $B_{\eta_0}(W^*, b^*)$, every bias satisfies $b_i \le b^* + \eta_0 < -0.280 < 0$ (so $L_0(b) \equiv 0$ identically), every diagonal and adjacent cross-talk term stays strictly inside the smooth piece ($a_i + b_i > 0$, $g_{i,i\pm 1} + b_i > 0$), and every non-adjacent inner product satisfies $g_{i,i\pm 2} < 0 < -b_i$ (so non-adjacent $C(g_{ij}, b_i) \equiv 0$ identically).
2. **Uniform transverse strong convexity of $L_1$ on $\mathcal{S}_{\eta_0}$.** Bounding all third partial derivatives of $D(a, b)$ and $C(g, b)$ (including $D_{bbb} = \frac{2}{a} + \frac{2}{a^2}$ and $C_{bbb} = \frac{2}{g}$) on $B_{\eta_0}(W^*, b^*)$ yields an exact rational operator-norm bound (`verify_o40.py`, Section 4)
   $$
   \sup_{x \in B_{\eta_0}(x^*)} \bigl\|\nabla^2 L_1(x) - \nabla^2 L_1(x^*)\bigr\|_{\mathrm{op}} \;\le\; 0.27100,
   $$
   hence on the slice $\mathcal{S}_{\eta_0}$,
   $$
   \nabla^2 L_1(x)\big|_{v_{\mathrm{rot}}^\perp} \;\succeq\; \mu_1\, I_{14}, \qquad \mu_1 \;\ge\; \frac{1}{3} - 0.27100 \;>\; 0.06233 \;>\; \frac{1}{20}.
   $$
3. **Uniform $C^2$ Hessian bounds on $L_k$ ($k \ge 2$) via Fubini.** For any subset $S \subset \{1, \dots, 5\}$ of size $k \ge 2$, write $\mathbb{E}[\|x - \mathrm{ReLU}(W^\top W x + b)\|_2^2 \mid \mathrm{supp}(x) = S]$ as a sum over output indices $i \in \{1, \dots, 5\}$:
   - If $i \in S$, conditioning on $(\omega_j)_{j \in S \setminus \{i\}}$ reduces the $\omega_i$-integral to $D(a_i, s_i)$ with $s_i = b_i + \sum_{j \in S \setminus \{i\}} g_{ij}\omega_j$. Direct calculus confirms $D(a, s)$ is $C^1$ everywhere on $a > 0$ and piecewise $C^2$ with continuous second derivatives at $s = 0$ and a bounded jump of magnitude $2/a$ at $s = -a$ (the measure-zero boundary $a_i + s_i = 0$ integrates to a $C^2$ expectation over the remaining uniform variables $(\omega_j)_{j \in S \setminus \{i\}}$, and all second derivatives are bounded explicitly via Fubini).
   - If $i \notin S$, picking any $j_0 \in S$ with $g_{i j_0} \neq 0$ (or integrating directly when $g_{ij}$ has uniform sign) expresses the $\omega_{j_0}$-integral via $C(g_{i j_0}, \tilde{s}_i)$, whose second derivatives are explicitly bounded across all $(W, b)$ entries including cross terms.
   Exact rational arithmetic (`verify_o40.py`, Section 4) bounds the total perturbation Hessian operator norm on $B_{\eta_0}(W^*, b^*)$ for all $p \in (0, p_0]$ by
   $$
   \sum_{k=2}^5 \binom{5}{k}\frac{p^{k-1}}{(1-p)^{k-1}}\,\bigl\|\nabla^2 L_k(x)\bigr\|_{\mathrm{op}} \;\le\; 6.926 \times 10^{-7} \;<\; 0.06233 - 0.0623 \;<\; \mu_1 - 0.0623.
   $$
   Therefore the normalized objective $\widetilde{L}_p(W, b) := \frac{L_p(W, b)}{p(1-p)^4}$ is **strictly convex** on the convex ball $\mathcal{S}_{\eta_0}$ with Hessian $\succeq 0.0623 I_{14} \succ 0$.
4. **Global capture into $\mathcal{S}_{\eta_0}$ and $D_5$-invariance.** Evaluating $L_2(W^*, b^*)$ at the regular pentagon via exact 1D-integral bounds gives $L_2(W^*, b^*) \le 0.61473$ (`verify_o40.py`, Section 4). Fix $0<p\le p_0$. Consider the entire trial sublevel
   $$A_p=\{(W,b):L_p(W,b)\le L_p(W^*,b^*)\}.$$
   It contains the trial point and is closed: the input support is compact and the squared residual is jointly continuous, hence uniformly continuous on any compact parameter neighborhood times that support. The empty-support contribution vanishes at the trial point because $b^*<0$. At every $(W,b)\in A_p$, discard all nonnegative terms except the singleton contribution on the left and divide by $p(1-p)^4>0$. This yields
   $$
   L_1(W, b) - 5\Phi^* \;\le\; \varepsilon(p) \;:=\; \sum_{k=2}^5 \binom{5}{k}\left(\frac{p}{1-p}\right)^{k-1} L_k(W^*, b^*) \;\le\; 6.148 \times 10^{-9} \;<\; 10^{-7}.
   $$
   By Theorem 1(2) (quadratic stability),
   $$
   \mathrm{dist}_2\bigl((W, b), \mathcal{O}^*\bigr) \;\le\; C_{\mathrm{stab}}\sqrt{\varepsilon(p)} \;\le\; 1.037 \times 10^{-3} \;<\; \frac{1}{500} \;=\; \eta_0.
   $$
   The orbit $\mathcal O^*$ is compact as the continuous image of $O(2)\times S_5$. The displayed tube bound makes $A_p$ bounded, hence compact in the finite-dimensional parameter space. The continuous loss attains its minimum on $A_p$, and every point outside $A_p$ has strictly larger loss than the trial. Thus the global minimum exists and every global minimizer lies in this tube. Fix any such minimizer.

   Choosing $(Q, P) \in O(2) \times S_5$ to minimize Euclidean distance from $(Q W P, P^\top b)$ to $(W^*, b^*)$ places the aligned minimizer $x_p = (Q W P, P^\top b)$ in the **interior** of the rotation-normal slice $\mathcal{S}_{\eta_0}$ (first-order optimality over $SO(2)$ gives $\langle x_p - x^*, v_{\mathrm{rot}} \rangle = 0$).
5. **Uniqueness and exact regular-pentagon structure.** Because $\widetilde{L}_p$ is strictly convex on $\mathcal{S}_{\eta_0}$, $x_p$ is the **unique** minimizer of $\widetilde{L}_p$ on $\mathcal{S}_{\eta_0}$. Moreover, the dihedral group $D_5 \subset O(2) \times S_5$ fixes $(W^*, b^*)$, preserves $v_{\mathrm{rot}}$ up to sign, and therefore maps $\mathcal{S}_{\eta_0}$ bijectively onto itself while preserving $\widetilde{L}_p$. By uniqueness of the minimizer on $\mathcal{S}_{\eta_0}$, $x_p$ is fixed by all of $D_5$: its five columns form an exact regular pentagon with common squared norm $a^*(p) > 0$ and common bias $b^*(p) < 0$. This proves Theorem 1(4) (both MAIS-O40 and MAIS-O47(1) on $I = (0, 10^{-9}]$). $\square$

---

## 6. Proper-Subinterval Obstruction and Machine-Checked Verification Map

### 6.1 Exact $4{+}1$ Competitor and Certified Obstruction at $p = 2/5$ and $p = 3/10$

Consider the $4{+}1$ configuration $w_1 = e_1$, $w_2 = -e_1$, $w_3 = e_2$, $w_4 = -e_2$, $w_5 = 0$, $b_1 = \dots = b_4 = 0$, $b_5 = p/2$.
- Features $1, 2$ live on the $e_1$ axis with zero cross-talk to $3, 4, 5$. For neuron 1, pre-activation is $x_1 - x_2$, so $\mathbb{E}[(x_1 - \mathrm{ReLU}(x_1 - x_2))^2]$ is non-zero only when both $z_1 = z_2 = 1$ (probability $p^2$), where $\int_0^1 \int_0^1 (x_1 - \max(x_1 - x_2, 0))^2 dx_1 dx_2 = \frac{1}{6}$ (verified in Lean: `sq4_plus_1_exact_loss`). Summing over $i = 1, 2, 3, 4$ contributes $4 \cdot \frac{1}{6} p^2 = \frac{2}{3} p^2$.
- Feature 5 has $w_5 = 0$ and $b_5 = p/2 = \mathbb{E}[x_5]$, contributing $\mathrm{Var}(x_5) = \mathbb{E}[x_5^2] - (\mathbb{E}[x_5])^2 = \frac{p}{3} - \frac{p^2}{4}$.
- Summing gives $L_p(\mathrm{sq}_{4+1}) = \frac{p}{3} + \frac{5}{12} p^2$ identically for all $p \in (0, 1)$.

For any regular pentagon $\mathrm{pent}(a, b)$ ($a \ge 0, b \in \mathbb{R}$), dihedral invariance gives $L_p(\mathrm{pent}(a, b)) = 5\,\mathbb{E}_{X_+, X_-}\!\bigl[g_p(a, b + a u^* X_+ + a v^* X_-)\bigr]$, where $X_+, X_-$ are independent sums of two i.i.d. $\mathrm{Bernoulli}(p)\cdot\mathrm{Unif}[0,1]$ variables, $v^* = \cos(4\pi/5) = -\frac{\sqrt{5}+1}{4}$, and $g_p(a, s) = (1 - p)\max(s, 0)^2 + p D(a, s)$. Partitioning the exact PDFs of $X_+, X_-$ into $2M+1$ bins (with $M \le 24$) and bounding $g_p$ on every $(a, b)$-box via exact scaled-integer arithmetic (`verify_o40.py`, Section 5) certifies:
- At $p = 2/5$: $\inf_{a \ge 0, b \in \mathbb{R}} L_{2/5}(\mathrm{pent}(a, b)) \ge 0.200005 > 0.200000 = L_{2/5}(\mathrm{sq}_{4+1})$ (2,194 boxes).
- At $p = 3/10$: $\inf_{a \ge 0, b \in \mathbb{R}} L_{3/10}(\mathrm{pent}(a, b)) \ge 0.137502 > 0.137500 = L_{3/10}(\mathrm{sq}_{4+1})$ (5,074 boxes).

### 6.2 Machine-Checked Verification Map

| Pillar | Lean 4.33.0 (`MAIS_O40.lean`, `--trust=0`) | Exact Rational Python (`verify_o40.py`) |
|---|---|---|
| 1D integrals & scale elimination (`D_diag`, `C_cross`, `Psi`) | Complete (`D_diag_eq_integral_pos`, `D_diag_eq_integral_neg`, `C_cross_eq_integral_neg_pos`, `quad_elim_identity`, `zero_col_loss_ge`) | Verified |
| Positive-bias SoS bounds (`R_u`, `Q_u`, `Psi_ge_Phi_sat`) | Complete (`R_1_sos_identity`, `Q_1_sos_identity`, `Phi_sat_exp_concave_on_nonneg`) | Verified |
| Reflective 2D integer Bernstein engine + all 8 boxes | Complete (kernel `decide`, zero float, `cert_box1`..`cert_box8`) | Verified (exact `Fraction`) |
| Global convexity of $\psi$ & minorant $\Psi \ge \psi$ on $(0, 5/2]$ | Complete (`psi_minorant_convex`, `Psi_quad_stability_on_T`, `Psi_gt_psi_on_half_one`, `Psi_gt_psi_on_one_to_five_halves`) | Verified |
| Exact $L_1$ global optimality & uniqueness | Complete (`pentagon_L1_global_lower_bound`) | Verified |
| $C_5$ Fourier Hessian Sylvester minors ($H_1|_{v_{\mathrm{rot}}^\perp} \succ \frac{1}{3}I_{14}$) | Complete (`pentagon_hessian_sylvester_pos`) | Verified |
| Quantitative $p_0 = 10^{-9}$ stability + Fubini perturbation | Analytical derivation in Section 5 | Complete exact rational (`verify_o40.py` §4) |
| Proper-subinterval obstruction ($p = 2/5, 3/10$) | Exact $4{+}1$ loss (`sq4_plus_1_exact_loss`) | Complete exact integer B&B (`verify_o40.py` §5) |

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#33](https://github.com/Math-for-AI-Safety/MAIS/issues/33) (`@26david26`, 2026-09-08): MAIS-O40: candidate complete solution — every global minimizer is a regular pentagon for all sufficiently small activation probability (candidate-solution; also see comment by @tdupu, 2026-12-21).
