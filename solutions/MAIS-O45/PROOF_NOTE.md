# MAIS-O45: An exact width-indexed recovery test and an explicit transfer

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## 1. Setup and Summary of Main Results

We work in the ReLU toy model of Elhage et al. [EHOS+22] as formulated in MAIS-A4 (Problem 5.5). For integers $1 \le n < m$ and sparsity $S \in (0, 1)$, let $x = (x_1, \dots, x_m) \sim \mathcal{D}_{m,S}$ have independent coordinates with $x_i = 0$ with probability $S$ and $x_i \sim \mathrm{Unif}[0,1]$ with probability $1 - S$. Write $p := 1 - S$, $\mu := \mathbb{E}[x_i] = \frac{1-S}{2}$, and
$$v(S) := \operatorname{Var}(x_i) = \frac{(1-S)(1+3S)}{12}.$$
For $W \in \mathbb{R}^{n \times m}$ with columns $W_1, \dots, W_m \in \mathbb{R}^n$ and $b \in \mathbb{R}^m$, the network is $f_{W,b}(x) = \mathrm{ReLU}(W^\top W x + b)$, with task loss $L(W,b) = \mathbb{E}_x \|x - f_{W,b}(x)\|_2^2$ and interference penalty $R(W) = \sum_{i \neq j} \langle W_i, W_j \rangle^2$. Given activations $h = Wx$, dictionary width $d \ge 1$, and penalty $\alpha = 2\tau > 0$, the sparse-coding estimator minimizes
$$J_{W,S,\alpha}(D) = \mathbb{E}_{x \sim \mathcal{D}_{m,S}} \min_{a \in \mathbb{R}^d_{\ge 0}} \Bigl(\|Wx - Da\|_2^2 + 2\tau \|a\|_1\Bigr)$$
over $\{D \in \mathbb{R}^{n \times d} : \|D_j\|_2 \le 1\ \forall j\}$. Write $N(W) = \{i : W_i \neq 0\}$ and $\widehat{v} = v / \|v\|_2$. A dictionary $D$ **$\varepsilon$-recovers** $W$ if there exists an injective map $\pi : N(W) \to \{1, \dots, d\}$ with $D_{\pi(i)} \neq 0$ and $\langle \widehat{W}_i, \widehat{D}_{\pi(i)} \rangle \ge 1 - \varepsilon$ for all $i \in N(W)$, and $\mathrm{REC}_S(W; d, \alpha, \varepsilon) = 1$ iff every global minimizer of $J_{W,S,\alpha}$ $\varepsilon$-recovers $W$.

### Main Theorems

**Theorem 1 (Antipodal recovery set).** Let $W^*=[e_1,-e_1,e_2,-e_2]$. For each integer $d\ge4$ construct the rational sign test $F_d$ in §3. The answer to Part 1 for each $0<S<1$ is
$$\bigcup_{d=4}^\infty \{d\}\times\{(\alpha,\varepsilon):0<\alpha<2\sqrt2,\quad 0<\varepsilon<1/2,\quad F_d(S,\alpha/2,\varepsilon)\}.$$
The test is a finite algorithm for generating a Boolean combination of polynomial signs in **three real parameters**, before any of the three is supplied. It uses rational arithmetic and real closed field quantifier elimination. It retains ties, including overlapping recovery arcs. In addition, if $\tau<\min(\sqrt2,1/(1-\varepsilon))$, every sufficiently large width recovers (§3.4).

**Theorem 2A (Explicit Scalar Recovery Transfer for All $d \ge 2$ and All $\varepsilon \in (0, \tfrac12)$).**
Set $(m, n, S, \lambda, \alpha) = \bigl(2, 1, \tfrac{1}{20}, 1, \tfrac{19}{10}\bigr)$. Then:
1. Both $\operatorname{argmin}(L + \lambda R)$ and $\operatorname{argmin} L$ are nonempty.
2. $\operatorname{argmin}(L + \lambda R) = \bigl\{((\pm 1, 0), (0, \tfrac{19}{40})),\ ((0, \pm 1), (\tfrac{19}{40}, 0))\bigr\}$, and for every $d \ge 2$ and every $\varepsilon \in (0, \tfrac12)$, every $(W_\lambda, b_\lambda) \in \operatorname{argmin}(L + \lambda R)$ satisfies $\mathrm{REC}_S(W_\lambda; d, \alpha, \varepsilon) = 1$.
3. Every $(W_0, b_0) \in \operatorname{argmin} L$ has two nonzero columns with either $w_1 w_2 > 0$ or $\min(|w_1|, |w_2|) < \tfrac{19}{20} = \alpha/2$, and therefore satisfies $\mathrm{REC}_S(W_0; d, \alpha, \varepsilon) = 0$ for every $d \ge 2$ and every $\varepsilon \in (0, \tfrac12)$.

## 2. Projection and the activation law

### 2.1 Dual projection identity

Fix $W \in \mathbb{R}^{n \times m}$, $\tau = \alpha/2 > 0$, and $D = [D_1, \dots, D_d]$ with $\|D_j\|_2 \le 1$. Define the closed convex dual polyhedron
$$K_\tau(D) := \bigl\{z \in \mathbb{R}^n : \langle z, D_j \rangle \le \tau \text{ for all } j = 1, \dots, d\bigr\}.$$

**Lemma 2.1 (Dual projection identity; Lean: `dual_projection_1d`, `dual_weak_duality`).**
For every $h \in \mathbb{R}^n$,
$$\min_{a \in \mathbb{R}^d_{\ge 0}} \Bigl(\|h - Da\|_2^2 + 2\tau \sum_{j=1}^d a_j\Bigr) = \|h\|_2^2 - \operatorname{dist}\bigl(h, K_\tau(D)\bigr)^2.$$

*Proof.* Let $z^* = \Pi_{K_\tau(D)}(h)$ be the unique Euclidean projection of $h$ onto the closed convex polyhedron $K_\tau(D)$. For any $z \in K_\tau(D)$ and any $a \in \mathbb{R}^d_{\ge 0}$, expanding $\|h - Da - z\|_2^2 \ge 0$ gives
$$\|h\|_2^2 - \|h - z\|_2^2 = 2\langle z, h \rangle - \|z\|_2^2 \le \|h - Da\|_2^2 + 2\sum_{j=1}^d a_j \langle z, D_j \rangle \le \|h - Da\|_2^2 + 2\tau \sum_{j=1}^d a_j.$$
Conversely, by the normal-cone characterization of projection onto a polyhedron, $h - z^* \in N_{K_\tau(D)}(z^*) = \mathrm{cone}\{D_j : \langle z^*, D_j \rangle = \tau\}$, so there exists $a^* \in \mathbb{R}^d_{\ge 0}$ with $Da^* = h - z^*$ and $a_j^*(\tau - \langle z^*, D_j \rangle) = 0$ for every $j$. At $(a^*, z^*)$ both inequalities above are equalities. $\square$

Minimizing $J_{W,S,2\tau}(D)$ is therefore equivalent to **maximizing the expected squared projection gain**
$$G_{W,S,\tau}(D) := \mathbb{E}_{h = Wx}\Bigl[\operatorname{dist}\bigl(h, K_\tau(D)\bigr)^2\Bigr].$$
The maximum is attained: $h$ ranges over a compact set, and for all $D$ comparison with $a=0$ restricts optimal codes to $\sum a_j\le\sup_h\|h\|^2/(2\tau)$. Minimizing a continuous function on this fixed compact domain gives a continuous value, hence a continuous expectation in $D$.

### 2.2 The measure to integrate

For $W^* = [e_1, -e_1, e_2, -e_2]$, the activation is $h = (h_1, h_2) = (x_1 - x_2, x_3 - x_4)$ with $h_1, h_2$ independent and each distributed as
$$\mu_S = S^2 \delta_0 + \rho_S(u)\mathbf{1}_{[-1,1]}(u)\,du, \qquad \rho_S(u) = (1-S)\bigl(1 - (1-S)|u|\bigr).$$
Thus $\operatorname{supp}(h) = [-1, 1]^2$, carrying point mass $S^4$ at $(0,0)$, four 1D axis segments with measure $S^2 \rho_S(|u|)\,du$, and four 2D quadrants with density $\rho_S(|h_1|)\rho_S(|h_2|)\,dh_1\,dh_2$.

Indeed the one-active-coordinate cases give density $S(1-S)$ on each half-interval; two active coordinates give $(1-S)^2(1-|u|)$.

## 3. Construction of the sign test

### 3.1 A list of affine projections

Treat **all** $2d$ entries of $D$ as variables, constrained by $\mathcal D(D):=\bigwedge_j(D_j^TD_j\le1)$. Never divide by the norm of a possibly zero column. List in increasing size, then lexicographic order, the subsets $I\subseteq\{1,\ldots,d\}$ with $|I|\le 2$. For $I=\varnothing$ use $z_I=h$ with an empty multiplier. Otherwise put $M=D_I$ (columns in increasing order), $H=M^TM$; skip this candidate unless $\det H>0$. Compute
$$a_I=H^{-1}(M^T h-\tau\mathbf1),\qquad z_I=h-M a_I.$$
The candidate is valid when $a_I\ge0$ and $D^T z_I\le\tau\mathbf1$. Each test is affine in $h$, with rational coefficients in the parameters and known positive denominators. Set $q_I(h)=\|h-z_I\|^2$ for the first valid candidate.

This list is exhaustive. At a projection, the normal cone in Lemma 2.1 supplies a nonnegative combination of active normals. A dependence among the positively weighted columns allows subtracting a multiple of a dependence vector, oriented to have some positive entry, until the first coefficient becomes zero. Iterating yields independent columns, at most two, or the empty case. Active equalities give the displayed equations for those columns. Conversely $M^Tz_I=\tau\mathbf1$ for any listed nonempty candidate. For every feasible $y$, $(h-z_I)^T(y-z_I)=a_I^TM^T(y-z_I)\le0$, hence $z_I$ is the projection. In particular ties are harmless. Repeated, zero, antiparallel, slack and nonunit columns all follow the same rule.

### 3.2 Eliminate the integral

Here are explicit instructions to produce a piecewise-rational function $G_d(D,S,\tau)$. At every comparison in the instructions branch on the three possible signs, carrying the sign constraints forward and clearing denominators by their known signs (or multiplying by denominator squares). There are finitely many branches at fixed $d$. The independent list tests in §3.1 are performed first.

1. The origin contributes zero. Process each of the four closed axis segments and four closed quadrant squares from §2.2 individually, using respectively one- and two-dimensional Lebesgue integration. Their common boundaries have zero measure for their respective higher-dimensional integrals. Multiply by the density specified there on each piece.
2. In each piece restrict all affine tests from §3.1 to its coordinates. If a test is constant there, decide it once, including the identically zero case. The other tests cut segments at points, or polygons by lines. For a segment sort all distinct interior cuts and use consecutive endpoints. For polygons start with the ordered square and split by each successive line, retaining each full-area half. To clip a convex polygon traverse the ordered edges, retaining vertices on the desired closed side and inserting the affine interpolation point on every strict sign change. Delete duplicate successive vertices and drop zero-area results. Taking both sides doubles boundaries of area zero. All new vertices use rational operations on each sign branch: at a crossing the divisor is the difference of two distinct signed values. Each cut produces at most twice as many polygons with at most twice as many vertices per polygon. Thus these instructions can be unrolled without any search over real points.
3. Use the midpoint or the average of the vertices to pick the first valid index for the relative interior. Integrate the corresponding $q_I$ times the density there. Fan-triangulate each convex polygon from its first vertex, ignoring triangles of zero area. On a triangle $(A,B,C)$ substitute $h=A+s(B-A)+t(C-A)$, multiply by $|\det(B-A,C-A)|$, and replace $s^i t^j$ by $i!j!/(i+j+2)!$ (integrate on $s,t\ge0, s+t\le1$). On an axis segment use the absolute difference of the varying endpoints as Jacobian and $s^i\mapsto1/(i+1)$. The polynomial degrees are at most four and three, respectively. Sum all contributions.

The result equals the expected gain by §3.1. Cutting the axes independently is essential: a planar boundary may carry positive probability. In particular these instructions also work when a constraint is tight on a whole segment. The procedure produces a finite case list of sign conditions and rational values; impossible branches may be discarded by real quantifier elimination.

### 3.3 Eliminate the dictionaries

For $u\in(e_1,-e_1,e_2,-e_2)$ and index $j$, write $r_j=D_j^TD_j$ and
$$C(u,j):=(r_j>0)\land(u^TD_j\ge0)\land((u^TD_j)^2\ge(1-\varepsilon)^2 r_j).$$
Let $H(D,\varepsilon)$ be the disjunction, over all ordered **distinct** indices $(i_1,i_2,i_3,i_4)$, of $\bigwedge_{a=1}^4 C(W_a^*,i_a)$. By positivity of $1-\varepsilon$ this is exactly injective recovery, even if one column lies in two arcs. Form the following Boolean expression, replacing each gain comparison by the finite disjunction over pairs of branches in §3.2:
$$\neg\exists D\;[\mathcal D(D)\land\neg H(D,\varepsilon)\land
   \neg\exists D'\;(\mathcal D(D')\land G_d(D',S,\tau)>G_d(D,S,\tau))].\tag{3.1}$$
Return the result $F_d$ of real closed field quantifier elimination on (3.1), eliminating the $4d$ dictionary coordinates (for example by cylindrical algebraic decomposition, keeping $S,\tau,\varepsilon$ free). This operation terminates on rational polynomial signs by the real quantifier elimination theorem. Thus the test is uniform in $d$, though its size can be large. For algebraic inputs it is a decision algorithm; for arbitrary real inputs it describes the set by signs, with exact sign access required to decide equality computationally.

The outer existential inside the negation finds precisely a nonrecovering global maximizer. Using a strict improvement by $D'$ rather than a comparison of suprema avoids any closure assumption on the bad set. When $\tau\ge\sqrt2$, all $h$ in the square are feasible by Cauchy–Schwarz (`disk_containment_failure`), and the zero dictionary maximizes gain. This proves the stated set formula.

### 3.4 A large-width inclusion

Assume $0<\tau<\min(\sqrt2,1/(1-\varepsilon))$. Choose an angle $\phi$ strictly between $\arccos(\min(1,1/\tau))$ and $\min(\pi/4,\arccos(1-\varepsilon))$. Choose an open arc of positive radius about $u=(\cos\phi,\sin\phi)$, so small that it lies strictly in the recovery arc of $e_1$ and is disjoint from its three quarter-turns. The disk of radius $\tau$ is in every $K_\tau(D)$, so $G_\infty=\mathbb E(\|h\|-\tau)_+^2$ bounds the gain. If no nonzero column points into the chosen arc of radius $\delta<\pi/4$, the point $(\tau+s)u$ is feasible whenever $(\tau+s)\cos\delta\le\tau$. Choose $s>0$ this small with $(\tau+2s)\cos\phi<1$. At $h=(\tau+2s)u$ the disk distance is $2s$ whereas distance to this fixed feasible point is $s$. By continuity the squared-distance gap is uniformly positive on a fixed open ball inside the square, of positive probability. The same reasoning applies to each quarter-turn. Thus missing one of the four arcs costs a fixed positive gain, independent of width. The dictionary of $d$ equally spaced unit columns has $K_\tau$ contained in the disk of radius $\tau/\cos(\pi/d)$, so its gain tends to $G_\infty$. For sufficiently large $d$ every maximizer meets all four disjoint arcs. $\square$

## 4. Scalar transfer

**Lemma 4.1 (1D ReLU slope coercivity; Lean: `coercivity_threshold_21`).**
For any $a > 1$ and $t \in (0, 1)$,
$$\inf_{c \in \mathbb{R}} \int_0^1 \bigl(u - \mathrm{ReLU}(a u + c)\bigr)^2\,du \ge \min\!\left(\frac{t^3}{3},\ \frac{(a - 1)^2 (1 - t)^3}{12}\right).$$

*Proof.* If $a t + c \le 0$, then $\mathrm{ReLU}(a u + c) = 0$ on $[0, t]$, giving $\int_0^t u^2\,du = t^3/3$. If $a t + c > 0$, then $\mathrm{ReLU}(a u + c) = a u + c$ is affine on $[t, 1]$, so $\int_t^1 ((1 - a)u - c)^2\,du \ge (1 - t)\operatorname{Var}(\mathrm{Unif}[t, 1])(a - 1)^2 = (a - 1)^2 (1 - t)^3 / 12$. $\square$

**Lemma 4.2 (1-Lipschitz loss floor; Lean: `relu_shift_bounds`, `pointwise_cov_bound`).**
For any $(m, n, S)$, any $(W, b)$, and any coordinate $i \in \{1, \dots, m\}$ with $r_i := \|W_i\|_2^2$,
$$L_i(W, b) := \mathbb{E}\bigl[(x_i - f_{W,b}(x)_i)^2\bigr] \ge v(S) - C(S)\,r_i,$$
where $C(S) := 2\,\mathbb{E}[(x_i - \mu)_+ x_i] = 2(1 - S)\bigl(\frac{1}{3} - \frac{\mu}{2} + \frac{\mu^3}{6}\bigr)$.

*Proof.* Write $Y = \mathrm{ReLU}(t(x_{-i}) + r_i x_i)$ and $Y_0 = \mathrm{ReLU}(t(x_{-i}))$, where $t(x_{-i}) = \sum_{j \neq i} \langle W_i, W_j \rangle x_j + b_i$ is independent of $x_i$. Since $r_i x_i \ge 0$, `relu_shift_bounds` gives $0 \le Y - Y_0 \le r_i x_i$. Expanding around $\mu = \mathbb{E}[x_i]$ and using $\mathbb{E}[(x_i - \mu)(Y_0 - \mu)] = 0$ (by independence) and `pointwise_cov_bound`:
$$\mathbb{E}[(x_i - Y)^2] = v(S) - 2\mathbb{E}[(x_i - \mu)(Y - Y_0)] + \mathbb{E}[(Y - \mu)^2] \ge v(S) - 2 r_i\,\mathbb{E}[(x_i - \mu)_+ x_i] = v(S) - C(S)\,r_i. \quad \square$$

### 4.2 Proof of Theorem 2A: Explicit Scalar Transfer for All $d \ge 2$ and All $\varepsilon \in (0, \frac12)$

Fix $(m, n, S, \lambda, \alpha) = \bigl(2, 1, \frac{1}{20}, 1, \frac{19}{10}\bigr)$, so $\tau = \frac{19}{20}$, $v(\frac{1}{20}) = \frac{437}{4800} \approx 0.0910417$, and $C(\frac{1}{20}) = \frac{276507}{1280000} \approx 0.2160211$.

1. **Attainment:** At $t = \frac45$ and $a = w_i^2 \ge 16$, $(1 - \frac{1}{20})\min(\frac{64}{375}, \frac{225}{1500}) = \frac{19}{20}\cdot \frac{3}{20} = \frac{57}{400} = 0.1425 > \frac{437}{4800} = v(\frac{1}{20})$ (`coercivity_threshold_21`). Condition on the other coordinate, keep the continuous component of $x_i$, and apply Lemma 4.1 to the resulting affine shift. This forces $|w_1|, |w_2| \le 4$ on $\{L \le v(\frac{1}{20})\}$, and clipping each bias to $[-32,33]$ cannot increase loss: $|(W^TWx)_i|\le32$, so below the lower endpoint the output stays zero and above the upper endpoint it only moves closer to $x_i\le1$. The witness in step 2 achieves the sublevel for both objectives. Continuity on this compact box gives both minima.
2. **Exact characterization of $\operatorname{argmin}(L + R)$:** Storing one feature with $w = (\pm 1, 0)$ and $b = (0, \frac{19}{40})$ achieves $L + R = v(\frac{1}{20})$. For any $(w_1, w_2)$ with $w_1 w_2 \neq 0$, Lemma 4.2 gives $L_i \ge v(S) - C(S) w_i^2$ ($i = 1, 2$):
   - If $w_1^2 \le \frac16$ and $w_2^2 \le \frac16$, then $L_1 + L_2 + 2(w_1 w_2)^2 > 2 v(\frac{1}{20}) - \frac{1}{3} C(\frac{1}{20}) \approx 0.11008 > v(\frac{1}{20})$.
   - If $\max(w_1^2, w_2^2) > \frac16$ (say $w_1^2 > \frac16$), then $L_2 + 2 w_1^2 w_2^2 > v(\frac{1}{20}) + (\frac13 - C(\frac{1}{20})) w_2^2 > v(\frac{1}{20})$ (`regularized_exclusion_21`).
   Hence every $(W_\lambda, b_\lambda) \in \operatorname{argmin}(L + R)$ has $w_1 w_2 = 0$; minimizing the single-feature loss forces the nonzero coordinate to have $|w_i| = 1, b_i = 0$ and the zero coordinate to have $b_j = \frac{19}{40}$.
3. **Recovery of every $(W_\lambda, b_\lambda) \in \operatorname{argmin}(L + R)$:** Without loss of generality $W_\lambda = (1, 0)$, so $h = x_1 \in [0, 1]$ with $\Pr(x_1 > \frac{19}{20}) = \frac{19}{20}\cdot\frac{1}{20} > 0$. By Lemma 2.1 (`dual_projection_1d`), the maximum gain over $D \in [-1, 1]^d$ is achieved iff $\max_j D_j = 1$: the positive endpoint of $K_\tau$ is $\tau/\max_j D_j$ for a positive maximum and infinite otherwise. An endpoint above $\tau$ strictly lowers gain for every $h>\tau$. Thus every global minimizer $D$ contains an atom $D_j = +1$, giving $\langle \widehat{W}_{\lambda,1}, \widehat{D}_j \rangle = 1 \ge 1 - \varepsilon$ for every $d \ge 1$ and every $\varepsilon \in (0, \frac12)$.
4. **Failure of every $(W_0, b_0) \in \operatorname{argmin} L$:**
   - *Two nonzero columns:* The explicit rational witness $(w_1, w_2) = (\frac{15}{16}, -\frac{3}{8})$, $(b_1, b_2) = (\frac{9}{40}, \frac{23}{40})$ has linear feature 2 ($b_2 \ge |w_1 w_2| = \frac{45}{128}$) and a single-triangle ReLU clip on feature 1 ($0 \le b_1 < \frac{45}{128} \le \frac{225}{256} + b_1$), achieving exact loss $L \approx 0.0908519 < 0.0910417 = v(\frac{1}{20})$ (`unregularized_witness_beats_vFloor_21`). For the calculation, put $a=w_1^2$, $c=-w_1w_2$. Each linear-output error has mean square $v[(1-w_i^2)^2+c^2]+[(1-w_i^2+c)\mu-b_i]^2$. For the first coordinate let $q=c x_2-b_1$. When $q>0$ and $0\le x_1<q/a$ the correction is $x_1^2-((1-a)x_1+q)^2$. Integrating at $x_1=0$ and over the continuous triangle gives respectively $-Sp(c-b_1)^3/(3c)$ and $-p^2(1+a)(c-b_1)^4/(12ca^2)$. Hence no global minimizer of $L$ can drop a feature: $w_1 \neq 0$ and $w_2 \neq 0$.
   - *Nuisance-slope bound:* Suppose $w_1 w_2 < 0$ and $|w_1|, |w_2| \ge \frac{19}{20}$, so $c := |w_1 w_2| \ge c_0 := (\frac{19}{20})^2 = \frac{361}{400}$. On the event $\{x_1 > 0, x_2 > 0\}$ (probability $(1 - S)^2 = \frac{361}{400}$), fixing $x_1 \in [0, 1]$ and setting $M = w_1^2 x_1 + b_1$, we have:
     - if $M \le 0$: $\int_0^1 (x_1 - \mathrm{ReLU}(M - c u))^2\,du = x_1^2 $, which dominates the piecewise bound below (for $2x_1>c$, $x_1^2>c^2/4$);
     - if $M \ge c$: $\int_0^1 (x_1 - (M - c u))^2\,du \ge \operatorname{Var}(c U) = \frac{c^2}{12}$;
     - if $0 < M < c$: setting $t = M/c \in (0, 1)$ gives $x_1^2 - c x_1 t^2 + \frac{c^2 t^3}{3}$, which by `nuisance_cubic_min` is at least $x_1^2 - \frac{4 x_1^3}{3c}$ when $2 x_1 \le c$ and at least $\frac{c^2}{12}$ when $2 x_1 > c$.
     The first branch increases to $c^2/12$ at $x_1=c/2$, so the piecewise bound works in all three cases. Integrating over $x_1 \in [0, 1]$ and adding the identical bound for feature 2 yields
     $$L(W_0, b_0) \ge 2(1 - S)^2 \cdot \begin{cases} \dfrac{c^2(4 - c)}{48} & (c_0 \le c \le 2), \\[6pt] \dfrac{1}{3} - \dfrac{1}{3c} & (c > 2). \end{cases}$$
     By `nuisance_slope_beats_vFloor_21`, both branches strictly exceed $v(\frac{1}{20})$ (at $c_0 = \frac{361}{400}$, the bound is $0.0948728 > 0.0910417$).
   - *Failure of injective recovery:* Thus every $(W_0, b_0) \in \operatorname{argmin} L$ satisfies either $w_1 w_2 > 0$ or $\min(|w_1|, |w_2|) < \frac{19}{20} = \tau$. After permuting coordinates and reflecting the scalar output if needed, $w_1 > 0$ and $w_2 \ge -\tau$, so by `scalar_no_negative_activation`, $h = w_1 x_1 + w_2 x_2 \ge -\tau$ everywhere on $[0, 1]^2$. Hence $[-\tau,\tau]\subseteq K_\tau(D)$ for every dictionary, and the best possible pointwise gain $(h-\tau)_+^2$ is attained simultaneously: the single-nonzero-column dictionary $D = [+1, 0, \dots, 0] \in \mathbb{R}^{1 \times d}$ is a global minimizer of $J_{W_0, S, \alpha}$ for every $d \ge 2$. Since $D$ has at most one nonzero column while $|N(W_0)| = 2$, no injective recovery map $\pi : N(W_0) \to \{1, \dots, d\}$ exists. Hence $\mathrm{REC}_{1/20}(W_0; d, \frac{19}{10}, \varepsilon) = 0$ for every $d \ge 2$ and every $\varepsilon \in (0, \frac12)$. $\square$


## 5. Verification scope

The Lean file checks weak duality, the scalar projection, the high-penalty obstruction, the matching sign conversion, the transfer inequalities and the exact witness arithmetic. The projection decomposition, integration, quantifier elimination, expectation and attainment arguments are mathematical proofs above. The companion script checks exact examples of projection and the transfer constants.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#62](https://github.com/Math-for-AI-Safety/MAIS/issues/62) (`@nuodeng33`, 2026-12-10): MAIS-O45: recovery transfer with more interpreter atoms than source features (candidate-solution).
