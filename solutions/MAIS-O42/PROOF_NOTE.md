# Pentagon Optimality for the One-Active-Feature ReLU Packing Energy (MAIS-O42)

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## 1. Main Results

For $m \ge 1$, let $W \in \mathbb{R}^{2 \times m}$ have columns $w_1, \dots, w_m \in \mathbb{R}^2$ and let $b = (b_1, \dots, b_m) \in \mathbb{R}^m$. Let $x \in \mathbb{R}^m$ be drawn by choosing one active index $k \sim \mathrm{Unif}([m])$ and amplitude $u \sim \mathrm{Unif}[0, 1]$ independently, setting $x = u e_k$. Define the one-active-feature ReLU packing loss
$$L_{1,m}(W, b) := \mathbb{E}\bigl\lVert x - \mathrm{ReLU}(W^{\top} W x + b)\bigr\rVert^2 = \frac{1}{m}\sum_{k=1}^m \int_0^1 \sum_{i=1}^m \bigl(u \delta_{ik} - (\langle w_i, w_k\rangle u + b_i)_+\bigr)^2\,du,$$
where $(t)_+ := \max(t, 0)$, and write $L_1 := L_{1,5}$ for the five-feature problem of MAIS-O42 (`MAIS-A3`, Problem 5.2).

Set $g_5 := \cos(2\pi/5) = (\sqrt{5} - 1)/4$, $f(t) := (1 - t)^2(2 + t)$, and $h(x, t) := (1 - t)^3 + 2(x - t)^3/x$ for $x > 0$. Define the quartic first-order optimality polynomial in $t$ at overlap $x$:
$$p_{\mathrm{FOC}}(x, t) := -t^4(x + 2) + t^3(11x - 2) - t^2(10x^2 - 5x + 4) + t(4x^3 - 10x^2 + 9x) + 4x^3 - 4x^2.$$

**Theorem 1 (Complete Resolution of MAIS-O42).**
Let $\tau^\star \in (0, g_5)$ be the unique root of $p_{\mathrm{FOC}}(g_5, \tau) = 0$ in $(0, g_5)$, equivalently the unique root in $(0.2060600, 0.2060601)$ of the $\mathbb{Q}$-irreducible degree-$8$ polynomial
$$11\tau^8 + 94\tau^7 + 90\tau^6 + 205\tau^5 + 70\tau^4 + 89\tau^3 - 44\tau^2 - 20\tau + 5 = 0.$$
Define
$$a^\star := \frac{f(\tau^\star)}{2 h(g_5, \tau^\star)}, \qquad r^\star := \sqrt{a^\star}, \qquad b^\star := -a^\star \tau^\star, \qquad L_1^\star := \frac{1}{3} - \frac{f(\tau^\star)^2}{12 h(g_5, \tau^\star)}.$$
Numerically, $\tau^\star = 0.2060600559344347\ldots$, $a^\star = 1.369975766757020\ldots$, $r^\star = 1.170459639097821\ldots$, $b^\star = -0.282297283086141\ldots$, and $L_1^\star = 0.015825627074494\ldots$ ($5 L_1^\star = 0.079128135372471\ldots$). Then:

1. **Attainment:** $L_1$ attains its global infimum $L_1^\star$ over $\mathbb{R}^{2 \times 5} \times \mathbb{R}^5$.
2. **Global Pentagon Characterization (MAIS-A3, Conjecture 4.10 sense):** Every global minimizer $(W, b)$ of $L_1$ has nonzero columns of common norm $r^\star$, constant negative bias $b_i = b^\star$ for all $i \in [5]$, and satisfies
   $$\langle w_{\tau(i)}, w_{\tau(j)}\rangle = (r^\star)^2 \cos\bigl(2\pi(i - j)/5\bigr) \qquad \forall\, i, j \in [5]$$
   for some permutation $\tau \in S_5$.
3. **Single Orbit and Compactness:** Writing $W^\star \in \mathbb{R}^{2 \times 5}$ for the canonical regular pentagon with columns $w^\star_k = r^\star (\cos(2\pi k/5), \sin(2\pi k/5))^\top$ and $b^\star \mathbf{1} = (b^\star, \dots, b^\star)$,
   $$\operatorname{argmin} L_1 = \bigl\{\, (O W^\star \Pi,\ b^\star \mathbf{1}) : O \in \mathrm{O}(2),\ \Pi \in S_5 \,\bigr\}.$$
   In particular, $\operatorname{argmin} L_1$ is a single compact $\mathrm{O}(2) \times S_5$ orbit.

**Theorem 2 (General-$m$ Phase Boundaries in $\mathbb{R}^2$).**
1. **$m = 3$ (zero loss, non-unique):** $\min L_{1,3} = 0$, and the global minimizer set contains infinitely many distinct $\mathrm{O}(2) \times S_3$ orbits (for example, both the unit equilateral triangle with Gram off-diagonals $-1/2$ and the configuration $\{(1,0), (0,1), (-\tfrac{\sqrt{2}}{2}, -\tfrac{\sqrt{2}}{2})\}$ with a zero inner product achieve $L_{1,3} = 0$ at $b = 0$).
2. **$m = 4$ (zero loss, unique square orbit):** $\min L_{1,4} = 0$, attained if and only if all four columns have unit norm, $b = 0$, and there exists $\tau \in S_4$ such that $\langle w_{\tau(i)}, w_{\tau(j)} \rangle = \cos(2\pi(i - j)/4)$ for all $i, j \in [4]$ (the unit regular square $\{\pm e_1, \pm e_2\}$ up to $\mathrm{O}(2) \times S_4$).
3. **$m = 5$ (first positive regime):** Theorem 1 (unique regular pentagon orbit, $5 L_1^\star \approx 0.079128$).
4. **$m = 8$ (failure of regular $m$-gon optimality):** No regular octagon $(W_{\mathrm{oct}}(r), b_0 \mathbf{1})$ is globally optimal for $L_{1,8}$. Every constant-norm, constant-bias regular octagon satisfies $8 L_{1,8} > 9/10$ (optimal regular octagon $\approx 0.924367$), whereas a regular heptagon of squared norm $a = 21/10$ and bias $-97/100$ together with one zero column of bias $b_8 = 1/16$ achieves
   $$8 L_{1,8}(W_{7+0}, b_{7+0}) \approx 0.884998 < \frac{9}{10} < \inf_{r, b_0} 8 L_{1,8}\bigl(W_{\mathrm{oct}}(r), b_0 \mathbf{1}\bigr).$$

**Formal Verification.** Every statement in Theorems 1 and 2 is completely machine-checked end to end in Lean 4.33.0 (`PentagonPacking.lean`, compiled with `lake env lean --trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only) directly from the literal integral definition of $L_{1,m}(W, b)$.

---

## 2. Proof of Theorem 1

### Step 1: Row Decoupling and Closed-Form Integrals

Interchanging the finite sums over $k$ and $i$ and using $(W^\top W (u e_k))_i = \langle w_i, w_k\rangle u$ gives, for every $m \ge 1$,
$$m\,L_{1,m}(W, b) = \sum_{i=1}^m \left[ D(\|w_i\|^2, b_i) + \sum_{j \ne i} C(\langle w_i, w_j\rangle, b_i) \right],$$
where
$$D(a, b) := \int_0^1 \bigl(u - (au + b)_+\bigr)^2\,du, \qquad C(g, b) := \int_0^1 \bigl((gu + b)_+\bigr)^2\,du.$$
Both $D(a, b) \ge 0$ and $C(g, b) \ge 0$ identically, and direct polynomial integration yields:
- For $a \ge 0, b \ge 0$: $D(a, b) = \frac{(1 - a)^2}{3} - (1 - a)b + b^2$.
- For $a \ge 0, a + b \le 0$: $D(a, b) = \frac{1}{3}$.
- For $a \ge 0, \tau \in [0, 1]$: $D(a, -a\tau) = \frac{1}{3} - \frac{a(1 - \tau)^2(2 + \tau)}{3} + \frac{a^2(1 - \tau)^3}{3}$.
- For $g \ge 0, b \ge 0$: $C(g, b) = \frac{g^2}{3} + gb + b^2$.
- For $g \le 0, b \le 0$ or $g \ge 0, g + b \le 0$: $C(g, b) = 0$.
- For $g > 0, b \le 0, g + b \ge 0$: $C(g, b) = \frac{(g + b)^3}{3g}$.

### Step 2: Zero-Column Cutoff, Half-Edge Cutoff, and Nonnegative-Bias Elimination

Three elementary inequalities eliminate all degenerate regimes before any optimization begins:

**Lemma 2.1 (Zero-column lower bound).** For every $b \in \mathbb{R}$, $D(0, b) \ge \frac{1}{12}$.
*Proof.* If $b \ge 0$, $D(0, b) = \frac{1}{3} - b + b^2 = \frac{1}{12} + (b - \frac{1}{2})^2 \ge \frac{1}{12}$. If $b < 0$, $D(0, b) = \frac{1}{3} > \frac{1}{12}$. $\square$

**Lemma 2.2 (Universal $x \ge 1$ half-edge cutoff).** For every $a \ge 0$, $x \ge 1$, and **every** $b \in \mathbb{R}$,
$$\frac{1}{2} D(a, b) + C(ax, b) \ge \frac{1}{9}.$$
*Proof.* For $u \in [0, 1]$, since $a \ge 0$ and $x \ge 1$, we have $axu + b \ge au + b$, so $z := (axu + b)_+ \ge (au + b)_+ =: y \ge 0$. Pointwise,
$$\frac{1}{2}(u - y)^2 + z^2 \ge \frac{1}{2}(u - y)^2 + y^2 = \frac{1}{3}u^2 + \frac{3}{2}\Bigl(y - \frac{u}{3}\Bigr)^2 \ge \frac{1}{3}u^2.$$
Integrating over $u \in [0, 1]$ gives $\frac{1}{2}D(a, b) + C(ax, b) \ge \int_0^1 \frac{1}{3}u^2\,du = \frac{1}{9}$. $\square$

**Lemma 2.3 (Elimination of nonnegative biases on $[0, 1]$).** For every $a \ge 0$, $x \in [0, 1]$, and $b \ge 0$,
$$\frac{1}{2} D(a, b) + C(ax, b) \ge \frac{x^2}{3(1 + 2x^2)}.$$
*Proof.* Multiplying the difference by $3(1 + 2x^2) > 0$ gives the exact algebraic identity
$$3(1 + 2x^2)\Bigl(\tfrac{1}{2}D(a, b) + C(ax, b)\Bigr) - x^2 = \tfrac{1}{2}\Bigl((1 + 2x^2)a - 1 + \tfrac{3}{2}(1 + 2x)b\Bigr)^2 + \tfrac{9}{8}\bigl((2x - 1)^2 + 2\bigr)b^2 + 3x(1 - x)b \ge 0. \qquad \square$$

Since $5 L_1^\star = 0.079128\ldots < \frac{8}{100} < \frac{1}{12} < \frac{1}{9}$, Lemma 2.1 immediately forces every column $w_i \ne 0$ whenever $L_1(W, b) \le L_1^\star$, and Lemma 2.2 immediately forces every adjacent half-edge ratio $x_i^\pm < 1$.

### Step 3: Half-Edge Quadratic Support Inequality

Define the tangent constants at $(g_5, \tau^\star)$:
$$B^\star := \frac{(a^\star)^2 (g_5 - \tau^\star)^2 (2g_5 + \tau^\star)}{6 g_5^3} \approx 0.09260095, \qquad A^\star := \frac{L_1^\star}{2} - B^\star g_5^2 \approx -0.00092979.$$
Note that $A^\star < 0$ and $0 < B^\star < \frac{1}{8}$.

**Proposition 3.1 (Half-edge quadratic support).** For all $a > 0$, $b \in \mathbb{R}$, and $x \in (0, 1)$,
$$\frac{1}{2} D(a, b) + C(ax, b) \ge A^\star + B^\star x^2,$$
with equality if and only if $x = g_5$, $a = a^\star$, and $b = b^\star$.

*Proof.* We treat four exhaustive cases for $b$:
1. **$b \ge 0$:** By Lemma 2.3, the left-hand side is at least $\frac{x^2}{3(1 + 2x^2)}$, which satisfies
   $$\frac{x^2}{3(1 + 2x^2)} - (A^\star + B^\star x^2) = \frac{Q(0, x)}{24(x + 2x^3)} > 0$$
   by Proposition 3.2 below (since $0 \ne \tau^\star$).
2. **$b \le -a$:** Then $D(a, b) = \frac{1}{3}$ and $C(ax, b) \ge 0$, so the left-hand side is $\ge \frac{1}{6} > \frac{1}{8} > A^\star + B^\star x^2$.
3. **$-a < b \le -ax$:** Put $\tau := -b/a \in [x, 1)$. Then $C(ax, b) = 0$, and completing the square in $a$ gives
   $$\frac{1}{2} D(a, -a\tau) = \frac{\tau^2(3 + \tau)}{24} + \frac{(1 - \tau)^3}{6}\Bigl(a - \frac{2 + \tau}{2(1 - \tau)}\Bigr)^2 \ge \frac{\tau^2(3 + \tau)}{24} \ge \frac{x^2}{8} > A^\star + B^\star x^2.$$
4. **$-ax < b < 0$:** Put $\tau := -b/a \in (0, x)$ and introduce the normalized coordinate
   $$y := \frac{x - \tau}{1 - \tau} \in (0, 1), \qquad \text{so } x = \tau + y(1 - \tau) \text{ and } h(x, \tau) = (1 - \tau)^3\frac{x + 2y^3}{x}.$$
   Completing the square in $a$ yields the exact identity
   $$\frac{1}{2}D(a, -a\tau) + C(ax, -a\tau) - (A^\star + B^\star x^2) = \frac{h(x, \tau)}{6}\left(a - \frac{f(\tau)}{2 h(x, \tau)}\right)^2 + \frac{Q(\tau, y)}{24(x + 2y^3)},$$
   where, setting $c_A := 4 - 24 A^\star$ and $c_B := 24 B^\star$,
   $$Q(t, y) := (c_A - c_B x^2)(x + 2y^3) - x(1 - t)(2 + t)^2, \qquad x = t + y(1 - t).$$
   The change of variable $y = (x - t)/(1 - t)$ divides out the entire cubic degeneracy $(1 - t)^3$ at $(1, 1)$, leaving a smooth degree-$7$ polynomial $Q(t, y)$ on $[0, 1]^2$ whose sole interior zero is $(\tau^\star, y^\star)$ with $y^\star := (g_5 - \tau^\star)/(1 - \tau^\star)$. Proposition 3.2 gives $Q(\tau, y) \ge 0$ with equality iff $(\tau, y) = (\tau^\star, y^\star)$, forcing $x = g_5$, $a = f(\tau^\star)/(2 h(g_5, \tau^\star)) = a^\star$, and $b = -a^\star \tau^\star = b^\star$. $\square$

**Proposition 3.2 (Global Positivity of $Q(t, y)$ on $[0, 1]^2 \setminus \{(0, 0)\}$).**
For all $(t, y) \in [0, 1]^2$ with $x = t + y(1 - t) > 0$, we have $Q(t, y) \ge 0$, with equality if and only if $(t, y) = (\tau^\star, y^\star)$.

*Proof.* Set $\tilde{c}_A = \frac{402231}{100000} < c_A$, $\tilde{c}_B = \frac{222243}{100000} > c_B$, $\tilde{t} = \frac{20606}{100000}$, $\tilde{y} = \frac{12968}{100000}$, and radius $\rho = \frac{19}{1000}$. Split $[0, 1]^2$ into two regions around $(\tilde{t}, \tilde{y})$:

- **Outer region $(t - \tilde{t})^2 + (y - \tilde{y})^2 \ge \rho^2$:** Define the purely rational polynomial
  $$F_{\mathrm{cert}}(t, y) := (\tilde{c}_A - \tilde{c}_B x^2)(x + 2y^3) - x(1 - t)(2 + t)^2 + \frac{3}{20} x\bigl(\rho^2 - (t - \tilde{t})^2 - (y - \tilde{y})^2\bigr).$$
  Because $c_A > \tilde{c}_A$, $c_B < \tilde{c}_B$, $x + 2y^3 > 0$, and $\rho^2 - (t - \tilde{t})^2 - (y - \tilde{y})^2 \le 0$ on the outer region, we have $Q(t, y) > F_{\mathrm{cert}}(t, y)$. We construct an exact four-weight Putinar sum-of-squares identity over $\mathbb{Q}[t, y]$:
  $$F_{\mathrm{cert}}(t, y) = t\,\sigma_t(t, y) + (1 - t)\,\sigma_{1-t}(t, y) + y\,\sigma_y(t, y) + (1 - y)\,\sigma_{1-y}(t, y),$$
  where each $\sigma_\bullet(t, y)$ is an explicit sum of squares of degree-$\le 3$ rational polynomials with positive rational weights (built from rounded Cholesky factors plus a strictly diagonally dominant exact rational remainder with only 6 off-diagonal terms). The identity holds with zero symbolic residual in $\mathbb{Q}[t, y]$ and is kernel-checked by `ring` in Lean 4.33.0, proving $F_{\mathrm{cert}}(t, y) \ge 0$ on $[0, 1]^2$ and hence $Q(t, y) > 0$ on the outer region.

- **Inner disk $(t - \tilde{t})^2 + (y - \tilde{y})^2 < \rho^2$:** Every point in this disk lies inside the box $B := [\frac{186}{1000}, \frac{226}{1000}] \times [\frac{110}{1000}, \frac{150}{1000}]$, which also contains $(\tau^\star, y^\star)$. Direct algebraic simplification gives $Q(\tau^\star, y^\star) = 0$, $Q_y(\tau^\star, y^\star) = 0$, and
  $$Q_t(\tau^\star, y^\star) = \frac{3(\tau^\star + 2)}{h(g_5, \tau^\star)}\, p_{\mathrm{FOC}}(g_5, \tau^\star) = 0.$$
  On the box $B$, writing $U = 25(t - \frac{186}{1000}) \in [0, 1]$, $U_1 = 1 - U$, $V = 25(y - \frac{110}{1000}) \in [0, 1]$, $V_1 = 1 - V$, explicit 2D Bernstein expansions (12–20 strictly positive terms each) certify
  $$Q_{tt}(t, y) \ge \frac{115}{100}, \qquad Q_{yy}(t, y) \ge \frac{230}{100}, \qquad -\frac{155}{100} \le Q_{ty}(t, y) \le 0,$$
  so the Hessian determinant satisfies $Q_{tt} Q_{yy} - Q_{ty}^2 \ge \frac{115}{100} \cdot \frac{230}{100} - \bigl(\frac{155}{100}\bigr)^2 = \frac{2425}{10000} > 0$. Thus $\nabla^2 Q \succ 0$ everywhere on $B$. For any $(t, y) \in B \setminus \{(\tau^\star, y^\star)\}$, the restriction $\gamma(s) := Q(\tau^\star + s(t - \tau^\star), y^\star + s(y - y^\star))$ has $\gamma(0) = 0$, $\gamma'(0) = 0$, and $\gamma''(s) > 0$ for all $s \in [0, 1]$; two applications of the mean value theorem give $Q(t, y) = \gamma(1) > 0$. $\square$

### Step 4: Global Angular Tangent Bound and Cyclic Assembly

**Lemma 4.1 (Global angular tangent bound).** For every $\alpha \in [0, 2\pi]$,
$$(\cos\alpha)_+^2 \ge g_5^2 - \sin(4\pi/5)\,\Bigl(\alpha - \frac{2\pi}{5}\Bigr),$$
with equality if and only if $\alpha = 2\pi/5$.

*Proof.* For $\alpha \in (\pi/2, 2\pi]$, the right-hand side is bounded above by $g_5^2 - \frac{\pi}{10}\sin(4\pi/5) \approx -0.089 < 0 \le (\cos\alpha)_+^2$. On $[0, \pi/2]$, $\cos\alpha \ge 0$, and the difference $g(\alpha) := \cos^2\alpha - g_5^2 + \sin(4\pi/5)(\alpha - 2\pi/5)$ satisfies $g(2\pi/5) = 0$, $g(0) = 1 - g_5^2 - \frac{2\pi}{5}\sin(4\pi/5) \approx +0.1659 > 0$, and $g'(\alpha) = \sin(4\pi/5) - \sin(2\alpha) = \sin(\pi/5) - \sin(2\alpha)$. Hence:
- $g'(\alpha) \ge 0$ on $[0, \pi/10]$, so $g(\alpha) \ge g(0) > 0$;
- $g'(\alpha) < 0$ on $(\pi/10, 2\pi/5)$, so $g(\alpha) > g(2\pi/5) = 0$ on $[\pi/10, 2\pi/5)$;
- $g'(\alpha) > 0$ on $(2\pi/5, \pi/2)$, so $g(\alpha) > g(2\pi/5) = 0$ on $(2\pi/5, \pi/2]$. $\square$

**Proof of Theorem 1.**
First, direct evaluation of $5 L_1(W^\star, b^\star \mathbf{1})$ gives five equal rows, each with two adjacent inner products $a^\star g_5$ and two non-adjacent inner products $a^\star \cos(4\pi/5) < 0$; since $b^\star < 0$, the non-adjacent cross terms vanish and $L_1(W^\star, b^\star \mathbf{1}) = D(a^\star, b^\star) + 2 C(a^\star g_5, b^\star) = 2(A^\star + B^\star g_5^2) = L_1^\star$.

Now let $(W, b) \in \mathbb{R}^{2 \times 5} \times \mathbb{R}^5$ satisfy $L_1(W, b) \le L_1^\star$. Since $5 L_1^\star < \frac{1}{12}$, Lemma 2.1 ensures every column $w_i \ne 0$. Write $a_i := \|w_i\|^2 > 0$, $r_i := \sqrt{a_i} > 0$, and let $\sigma \in S_5$ sort the polar angles $\theta_i := \arg(w_{\sigma(i)}) \in (-\pi, \pi]$ in nondecreasing order. Set the cyclic gaps $\alpha_i := \theta_{i+1} - \theta_i$ ($i = 0, 1, 2, 3$) and $\alpha_4 := \theta_0 + 2\pi - \theta_4$, so $\alpha_i \in [0, 2\pi]$, $\sum_{i=0}^4 \alpha_i = 2\pi$, and $\langle w_{\sigma(i)}, w_{\sigma(i+1)}\rangle = r_{\sigma(i)} r_{\sigma(i+1)} \cos\alpha_i$ (indices mod $5$).

Dropping the $10$ nonnegative non-adjacent cross terms in the row decoupling and regrouping by the $5$ cyclic edges gives
$$5 L_1(W, b) \ge \sum_{i=0}^4 \Bigl( H_i^+ + H_i^- \Bigr),$$
where $H_i^+ := \frac{1}{2} D(a_{\sigma(i)}, b_{\sigma(i)}) + C(r_{\sigma(i)} r_{\sigma(i+1)} \cos\alpha_i, b_{\sigma(i)})$ and $H_i^- := \frac{1}{2} D(a_{\sigma(i+1)}, b_{\sigma(i+1)}) + C(r_{\sigma(i+1)} r_{\sigma(i)} \cos\alpha_i, b_{\sigma(i+1)})$. Define
$$x_i^+ := \frac{r_{\sigma(i+1)}}{r_{\sigma(i)}}(\cos\alpha_i)_+, \qquad x_i^- := \frac{r_{\sigma(i)}}{r_{\sigma(i+1)}}(\cos\alpha_i)_+.$$
If any $x_i^+ \ge 1$ (or $x_i^- \ge 1$), then $\cos\alpha_i > 0$ so $r_{\sigma(i)} r_{\sigma(i+1)} \cos\alpha_i = a_{\sigma(i)} x_i^+$ and Lemma 2.2 gives $5 L_1(W, b) \ge H_i^+ \ge \frac{1}{9} > 5 L_1^\star$, a contradiction. Thus $x_i^\pm \in [0, 1)$ for all $i$.

For each half-edge:
- If $\cos\alpha_i \le 0$, then $x_i^\pm = 0$ and $H_i^\pm \ge 0 > A^\star = A^\star + B^\star (x_i^\pm)^2$.
- If $\cos\alpha_i > 0$, then $x_i^\pm \in (0, 1)$, $r_{\sigma(i)} r_{\sigma(i+1)} \cos\alpha_i = a_{\sigma(i)} x_i^+$, and Proposition 3.1 gives $H_i^\pm \ge A^\star + B^\star (x_i^\pm)^2$.

Applying AM–GM to $(x_i^+)^2 + (x_i^-)^2 \ge 2 x_i^+ x_i^- = 2(\cos\alpha_i)_+^2$ and Lemma 4.1 across the $5$-cycle (where $\sum_{i=0}^4 (\alpha_i - 2\pi/5) = 0$) yields
$$5 L_1(W, b) \ge \sum_{i=0}^4 \Bigl(2 A^\star + B^\star \bigl((x_i^+)^2 + (x_i^-)^2\bigr)\Bigr) \ge \sum_{i=0}^4 \bigl(2 A^\star + 2 B^\star (\cos\alpha_i)_+^2\bigr) \ge 10 A^\star + 10 B^\star g_5^2 = 5 L_1^\star.$$
Hence $L_1(W, b) \ge L_1^\star$ globally, and $(W^\star, b^\star \mathbf{1})$ attains the global infimum.

If $L_1(W, b) = L_1^\star$, every inequality in the sum must be tight:
1. By Lemma 4.1, $\alpha_i = 2\pi/5$ for every $i \in \mathrm{Fin}\,5$, so $\theta_i = \theta_0 + 2\pi i/5$ and $\cos\alpha_i = g_5 > 0$.
2. By Proposition 3.1 on every half-edge $H_i^+$, $a_{\sigma(i)} = a^\star$ (hence $\|w_i\| = r^\star$ for all $i$) and $b_{\sigma(i)} = b^\star$ (hence $b_i = b^\star$ for all $i$).
3. Therefore $\langle w_{\sigma(i)}, w_{\sigma(j)} \rangle = (r^\star)^2 \cos(2\pi(i - j)/5)$ for all $i, j$, and the rotation matrix $O = \bigl(\begin{smallmatrix}\cos\theta_0 & -\sin\theta_0 \\ \sin\theta_0 & \cos\theta_0\end{smallmatrix}\bigr) \in \mathrm{O}(2)$ satisfies $w_{\sigma(i)} = O w^\star_i$ for all $i$.

Conversely, any $(O W^\star \Pi, b^\star \mathbf{1})$ with $O \in \mathrm{O}(2)$ and $\Pi \in S_5$ preserves all pairwise inner products (up to permutation) and biases, hence attains $L_1^\star$. Finally, $\operatorname{argmin} L_1$ is the finite union over $S_5 \times \{\pm 1\}$ of continuous images of $[0, 2\pi]$, hence compact. $\square$

---

## 3. General-$m$ Phase Boundaries in $\mathbb{R}^2$ (Theorem 2)

- **$m = 3$:** Since $D(a, b) = 0 \iff (a, b) = (1, 0)$ and $C(g, 0) = 0 \iff g \le 0$, any three unit vectors with all pairwise angles in $[\pi/2, \pi]$ achieve $L_{1,3} = 0$ at $b = 0$. In particular, both the regular equilateral triangle (pairwise inner products $-1/2$) and $\{(1,0), (0,1), (-\tfrac{\sqrt{2}}{2}, -\tfrac{\sqrt{2}}{2})\}$ (which has an orthogonal pair with inner product $0$) are global minimizers, so the minimizer set is not a single $\mathrm{O}(2) \times S_3$ orbit.
- **$m = 4$:** $L_{1,4}(W, b) = 0$ forces $D(\|w_i\|^2, b_i) = 0$ (hence $\|w_i\| = 1$ and $b_i = 0$) and $\langle w_i, w_j \rangle \le 0$ for all $i \ne j$. Ordering the four unit vectors cyclically on $S^1$ with gaps $\alpha_0, \alpha_1, \alpha_2, \alpha_3 \ge 0$ summing to $2\pi$, each gap must satisfy $\cos\alpha_i \le 0$ and hence $\alpha_i \ge \pi/2$ (otherwise $\alpha_i > 3\pi/2$ would make the remaining three gaps sum to $< \pi/2$, forcing a positive inner product). Since $\sum_{i=0}^3 \alpha_i = 2\pi$, every $\alpha_i = \pi/2$, so $(W, b)$ is the unit regular square with $b = 0$ (unique $\mathrm{O}(2) \times S_4$ orbit).
- **$m = 5$:** First strictly positive packing regime; Theorem 1 proves unique regular-pentagon optimality.
- **$m = 6, 7$:** Numerical multistart optimization gives $6 L_{1,6}(\text{reg } 6\text{-gon}) \approx 0.289154 < 0.370795$ (5-gon + zero) and $7 L_{1,7}(\text{reg } 7\text{-gon}) \approx 0.582898 < 0.586773$ (6-gon + zero). At $m \ge 6$, both the $x^2$ quadratic support bound and the global tangent bound for $(\cos\alpha)_+^2$ fail, and $6 L_{1,6}^\star > \frac{1}{9}$, so proving global optimality at $m = 6, 7$ requires a genuinely different mechanism.
- **$m = 8$:** Regular $m$-gon optimality fails cleanly. For a regular octagon $(W_{\mathrm{oct}}(r), b_0 \mathbf{1})$ with squared norm $a = r^2$, each row has two adjacent neighbors with cosine $\cos(\pi/4) = \frac{\sqrt{2}}{2}$ and all other cosines $\le 0$, giving $8 L_{1,8} \ge 16\bigl(\frac{1}{2} D(a, b_0) + C(a \frac{\sqrt{2}}{2}, b_0)\bigr) > \frac{9}{10}$ for all $(a, b_0)$ (actual minimum $\approx 0.924367$). By contrast, placing 7 features in a regular heptagon with $a = \frac{21}{10}, b = -\frac{97}{100}$ and setting $w_8 = 0, b_8 = \frac{1}{16}$ yields $8 L_{1,8} = 7\bigl(D(\frac{21}{10}, -\frac{97}{100}) + 2 C(\frac{21}{10}\cos\frac{2\pi}{7}, -\frac{97}{100})\bigr) + \frac{29}{96} \approx 0.884998 < \frac{9}{10}$.

---

## 4. Verification Summary

| Component | Artifact | Method | Result |
| --- | --- | --- | --- |
| Full end-to-end proof of Theorems 1 & 2 | `PentagonPacking.lean` | Lean 4.33.0 (`lake env lean --trust=0`) | Zero `sorry`, zero warnings, standard axioms only |
| Symbolic identities, irreducibility, 2D Bernstein, $m=3..10$, 100-start BFGS | `verify_o42.py` | Python (`sympy`, `mpmath`, `numpy`, `scipy`) | 7/7 checks pass |

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#17](https://github.com/Math-for-AI-Safety/MAIS/issues/17) (`@26david26`, 2026-08-09): MAIS-O42: tentative candidate solution — pentagon optimality for the one-active-feature packing energy (candidate-solution).
