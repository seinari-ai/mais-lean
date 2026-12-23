# MAIS-O4: A real-root formula for the coherence frontier

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Let $q=1-S$, $\mu=q/2$, $v=q/3-q^2/4$. Each $X_i$ independently equals zero with probability $S$ and is uniform on $[0,1]$ otherwise. Write $G=W^\top W$ and $L=\mathbb E\|X-(GX+b)_+\|^2$. The budget is $G_{ij}^2\le c^2 G_{ii}G_{jj}$ for every $i<j$, including zero columns. We write $P_{m,n,S}(c)$ for the minimum loss and $c^*$ for the first cap attaining the unrestricted minimum.

**Answers to Problem 5.1.** We give algebraic answers in ordered-real-root form. The index of the winning root is a sum of zero tests of explicit matrix signatures. This trades small formulas based on conjectured frame shapes for large, finite determinants. Section 3 also gives both planar curves by a series with certified two-sided errors, independently of the determinants.

* Set $E_j=\sqrt{\mathcal R(j,2,S;c)}$, with the finite arithmetic expression $\mathcal R$ in §2. Write $k=1/\sqrt2$, $p=(1+\sqrt5)/4$. For **every** $0<S<1$ the answer is

$$
\begin{array}{c|cc}
c & P_{3,2,S}(c)&P_{5,2,S}(c)\\\hline
[0,1/2)&v&3v\\
[1/2,k)&E_3&2v+E_3\\
[k,p)&E_3&v+E_4\\
[p,1]&E_3&E_5
\end{array}
$$

* For **all** $m>n\ge2$ the critical cap is
$$\boxed{\quad c^*(m,n,S)=\sqrt{\mathcal R_{\rm cap}(m,n,S;\sqrt{\mathcal R(m,n,S;1)})}.\quad}$$
This takes two ordered-root evaluations. Neither involves solving a continuous optimization problem, a feasibility oracle, formal power series, or a search for a sufficiently small perturbation. Complexity is high even for small dimensions. §2 gives the cell rule including vanishing coefficients, ties and repeated roots.
* The analytic-extension assertion is **false**. The frontier jumps at $1/n$ for every allowed triple and is Nash on finitely many open pieces. The stronger obstruction in §5 concerns a continuous endpoint: for $(3,2)$ and every sufficiently small **fixed** $q>0$, the optimized value has a nonzero $(1-c)^{3/2}$ term at $1$. The proof controls all competitors, including unbalanced bends and either sign of the tilt.

The extra sparse-limit evaluations in §§4 and 6 distinguish the orientation of the columns from the packing of the lines. In particular four equally spaced lines have **two** orientation types; we certify the exact leading loss at their packing threshold by a reciprocal-ratio inequality.

## 1. Exact Population Loss, Compactness, and Universal First-Cap Jump

### 1.1 Exact 4-Term Truncated-Power Representation

For row $i \in \{1, \dots, m\}$, let $a = G_{ii} = \|W_i\|_2^2 \ge 0$ and let $Z_{-i} = b_i + \sum_{j \ne i} G_{ij} X_j$ denote the nuisance preactivation, which is independent of $X_i$. Conditioned on $Z_{-i} = z$, the expected squared error of row $i$ is $S \max(z, 0)^2 + q\,\phi(a, z)$, where $\phi(a, z) := \int_0^1 (x - \mathrm{ReLU}(a x + z))^2\,dx$.

**Theorem 1.1 (Exact 1D own-feature integral; Lean: `integral_phi_eq_phiClosed`).** *For every $a > 0$ and every $z \in \mathbb{R}$,*
$$\phi(a, z) = \frac{1}{3} - \frac{1}{a}\,(z + a)_+^2 + \frac{a + 1}{3 a^2}\Bigl((z + a)_+^3 - z_+^3\Bigr).$$
*For $a = 0$, $\phi(0, z) = \frac{1}{3} - z_+ + z_+^2$, and $S z_+^2 + q\,\phi(0, z) = v(S) + (z_+ - q/2)^2 \ge v(S)$ with equality iff $z_+ = q/2$ (`dropped_feature_floor`).*

*Proof.* Split into the three regimes $z \ge 0$ (active on $[0, 1]$), $z \le -a$ (identically zero on $[0, 1]$), and $-a < z < 0$ (hinge at $t = -z/a \in (0, 1)$). Direct integration over $[0, t]$ and $[t, 1]$ yields $\phi(a, z) = \frac{(1-a)^2}{3} - (1-a)z + z^2 + \frac{a+1}{3a^2}\min(z, 0)^3$ on $-a \le z \le 0$. Expanding $(z+a)^3 - z^3 = 3az^2 + 3a^2 z + a^3$ confirms the single global 4-term identity across all $z \in \mathbb{R}$. $\square$

For explicit integration let $F_j(a,z)$ be obtained from $S z_+^2+q\phi(a,z)$ by replacing $1$ by $z^j/j!$ and every $(z+d)_+^e$ by $e!(z+d)_+^{e+j}/(e+j)!$. If $T$ lists the nonzero nuisance coefficients $g_l$, the row loss is
$$R(a,b;g)=\sum_{J\subseteq T} q^{|J|}S^{|T|-|J|}\frac{\sum_{B\subseteq J}(-1)^{|J|-|B|}F_{|J|}(a,b+\sum_{l\in B}g_l)}{\prod_{l\in J}g_l}.\tag{1}$$
This follows by repeated integration on the active cube, including negative increments. Empty products are 1. For zero own norm the entire Gram row vanishes and the row can instead be assigned the optimal constant $\mu$.

### 1.2 Sharpened Compact Domain, Attainment, and Right-Continuity

**Theorem 1.2 (Compactness radius; Lean: `phiClosed_ge_psi`, `sharp_compactness_radius`).** *For all $a \ge 1$ and all $z \in \mathbb{R}$,*
$$\phi(a, z) \ge \frac{(a - 1)^2}{3(a + 1)^2},$$
*with exact equality at $z = -a(a - 1)/(a + 1)$. Consequently, for every $S \in (0, 1)$ and $q = 1 - S$, every $a > \frac{16}{3q} - 2$ satisfies $q\,\phi(a, z) > v(S)$ for all $z \in \mathbb{R}$.*

*Proof.* On $z \ge 0$, $\phi(a, z) - \frac{(a-1)^2}{3(a+1)^2} = \frac{(a-1)^2(a^2+2a)}{3(a+1)^2} + (a-1)z + z^2 \ge 0$. On $z \le -a$, the difference is $\frac{4a}{3(a+1)^2} \ge 0$. On $-a < z < 0$, direct algebraic factorization gives
$$\phi(a, z) - \frac{(a - 1)^2}{3(a + 1)^2} = \frac{\bigl((a + 1)z + a(a - 1)\bigr)^2 \bigl((a + 1)(z + a) + a\bigr)}{3 a^2 (a + 1)^2} \ge 0.$$
Now $q \frac{(a-1)^2}{3(a+1)^2} > \frac{q}{3} - \frac{q^2}{4} \iff \frac{4a}{(a+1)^2} < \frac{3q}{4} \iff a + 2 + \frac{1}{a} > \frac{16}{3q}$, which holds strictly whenever $a > \frac{16}{3q} - 2$. $\square$

**Corollary 1.3 (Compact attainment, right-continuity, and $c^*$ characterization).** *Set $K := \frac{16}{3q} - 2$ (or $K = \frac{16}{3q}$). For all $m > n \ge 2$, $S \in (0, 1)$, and $c \in [0, 1]$:*
1. *Deleting any column $i$ with $\|W_i\|^2 > K$, setting $b_i = q/2$, and shifting each surviving row $j$'s bias by $G_{ji} t_j$ for a conditional-risk minimizer $t_j \in [0, 1]$ preserves $\mu(W) \le c$ and strictly reduces $L_{m,n,S}$. Clipping each bias to $[-mK, 1 + mK]$ does not increase $L_{m,n,S}$.*
2. *Because the constraint $\mu(W) \le c$ is defined by the closed polynomial inequalities $\langle W_i, W_j \rangle^2 \le c^2 \|W_i\|^2 \|W_j\|^2$ ($i < j$), the feasible region intersected with the compact box $\{\|W_i\|^2 \le K,\; b_i \in [-mK, 1 + mK]\}$ is compact and nonempty. Hence $P_{m,n,S}(c)$ is attained at every $c \in [0, 1]$.*
3. *$c \mapsto P_{m,n,S}(c)$ is nonincreasing and right-continuous on $[0, 1]$, and*
   $$c^*(m, n, S) = \min\bigl\{\mu(W) : (W, b) \in \operatorname{argmin} L_{m,n,S}\bigr\}, \qquad \{c \in [0, 1] : P_{m,n,S}(c) = P_{m,n,S}(1)\} = [c^*(m, n, S), 1].$$

*Proof of the corollary.* After deleting a column, for each surviving row choose the input to that column in $[0,1]$ minimizing its conditional expected loss; this is no worse than averaging. The bias shift implements that choice. The deleted row strictly improves by Theorem 1.2. Repeat and clip: $|(GX)_i|\le mK$, and beyond the indicated bias endpoints the prediction is either always zero or always at least 1. The resulting compact feasible set contains a minimizer by continuity. Taking subsequences of minimizers for decreasing caps proves right continuity; a sequence of optimal budgets decreasing to its infimum gives the critical-cap characterization by the same argument. In what follows all optimizations may use this box. We take $K=16/(3q)$.

### 1.3 Universal First Packing-Cap Jump and Lower Bound $c^*(m, n, S) \ge 1/n$

**Theorem 1.4 (First packing-cap jump; Lean: `welch_bound`, `welch_below_first_cap`, `simplexGram_coherence`, `simplexGram_psd`, `simplex_affine_residual`, `relu_clip_le_affine`, `simplex_clipping_threshold_lt_n`).** *For every $m > n \ge 2$ and every $S \in (0, 1)$:*
1. *$P_{m,n,S}(c) = (m - n)v(S)$ for all $c \in [0, 1/n)$.*
2. *$P_{m,n,S}(1/n) < (m - n)v(S)$ strictly.*
3. *Consequently, $P_{m,n,S}$ is discontinuous at $c = 1/n$ and $c^*(m, n, S) \ge 1/n$.*

*Proof.* (1) By the Welch bound, any $r > n$ unit vectors in $\mathbb{R}^n$ with pairwise coherence $\le c$ satisfy $c^2 \ge \frac{r - n}{n(r - 1)} \ge \frac{1}{n^2}$ (since $(r - n)n^2 - n(r - 1) = n(n - 1)(r - n - 1) \ge 0$). Thus $c < 1/n$ forces $|N(W)| \le n$, leaving at least $m - n$ zero columns each costing $\ge v(S)$; conversely $n$ orthonormal unit columns with zero bias and $m - n$ dropped columns with bias $q/2$ attain $(m - n)v(S)$.

(2) Place the centered rank-$n$ regular simplex projector $G = I_{n+1} - \frac{1}{n+1}\mathbf{1}\mathbf{1}^\top$ on the first $n + 1$ features (realized by $W^\top W = G$ since $x^\top G x = \sum_i (x_i - \bar{x})^2 \ge 0$ and $\ker(G) = \mathbb{R}\mathbf{1}$), with bias $b_i = \mu = (1 - S)/2$ on the block and zero columns (bias $\mu$) on the remaining $m - n - 1$ features. Every distinct pair in the block has normalized inner product $|\frac{-1/(n+1)}{n/(n+1)}| = \frac{1}{n}$. The affine residual on coordinate $i \le n + 1$ is $(G x + \mu\mathbf{1} - x)_i = -\frac{1}{n+1}\sum_{j=1}^{n+1}(x_j - \mu)$, whose expected squared norm summed over $i \le n + 1$ equals $\frac{1}{n+1}\sum_{j=1}^{n+1}\mathrm{Var}(X_j) = v(S)$. Pointwise on $[0, 1]^{n+1}$, $(x_i - \mathrm{ReLU}(y_i))^2 \le (x_i - y_i)^2$, with strict drop $y_i^2 > 0$ whenever $x_i = 0$ and $y_i < 0$. On $\{X_1 = 0,\; \sum_{j=2}^{n+1} X_j > (n + 1)(1 - S)/2\}$, we have $y_1 = \mu - \frac{1}{n+1}\sum_{j=2}^{n+1} X_j < 0$. Because $(n + 1)(1 - S)/2 < n$ for all $S \in (0, 1)$ and $n \ge 1$, this event has strictly positive probability, giving $P_{m,n,S}(1/n) < (m - n - 1)v(S) + v(S) = (m - n)v(S)$. $\square$

## 2. The finite formula and its global exclusion certificate

### 2.1 Build a polynomial list

Use the following list of charts for an input size $(m,n)$. For each $r=n,\ldots,m$ take $r$ columns and biases, assigning $(m-r)v$ to the rest. A solution with fewer than $n$ columns costs more than $(m-n)v$; permuting features preserves the law. By rotating coordinates we can take $W_{ij}=0$ for $i>j$ (extend the flag spanned by successive columns to a flag of dimensions $1,2,\ldots,n$ by orthogonalization, filling dependent steps arbitrarily). For each subset $Z$ of the $\binom r2$ edges omit these edges in every nuisance list $T$ in (1); write $a_i=G_{ii}$, $g_{ij}=G_{ij}$. Form
$$D=\prod_i a_i^2\prod_{i<j,\ ij\notin Z}g_{ij},\qquad N=D\left((m-r)v+\sum_i R(a_i,b_i;g_{T_i})\right).$$
Form $N$ by **formal cancellation** term by term before substituting values. It is a sum of products of polynomials and positive-part powers of exponent at least two. Include a real variable $z$, put $Y=zN$, and form
$$\begin{split}
H={}&(zD-1)^2+\sum_{ij\in Z}g_{ij}^2+\sum_{i<j}(g_{ij}^2-c^2a_i a_j)_+^2\\
 &+\sum_i\big[(a_i-K)_+^2+(-mK-b_i)_+^2+(b_i-1-mK)_+^2\big].
\end{split}$$
For $\mathcal R$ use $J=Y^2$. For $\mathcal R_{\rm cap}$ with argument $w$ make $c$ a further variable, add $(-c)_+^2+(c-1)_+^2+(Y-w)^2$ to $H$, and use $J=c^2$. The required $w$ will be the unrestricted loss.

Let $x$ list the $d=nr-n(n-1)/2+r+1$ variables, plus the extra coordinate in the cap case. Put
$$B=2r^2+6r+11,\qquad F=J+t^{-1}H+t\sum_{i=1}^d x_i^{B+1}.\tag{2}$$
Here $t$ is a polynomial indeterminate, with negative powers allowed. Expand every positive part by the two choices $u>0$ and $u\le0$, using the same choice at repeated occurrences. Keep each resulting polynomial $F_\sigma$ with its sign word $\sigma$; no feasibility filtering is needed. The exponent $B+1$ is even. Indeed $\deg D\le r^2+3r$, $\deg N\le\deg_{\rm bound}D+4$: a $j$-fold primitive adds at most $2j$ in degree and the $j$ nuisance factors cancel that increase, while the largest original degree after denominators is four. Thus $J+t^{-1}H$ has degree at most $B-1$ in $x$. The cap penalty uses degree at most twelve. Concretely, the largest blocks of $E_3,E_4,E_5$ have $(B,d)=(47,9),(67,12),(91,15)$. For $(7,3,1/2)$ the two evaluations use $q=1/2$, $K=32/3$, $v=5/48$, $r=3,\dots,7$ and largest blocks $(151,26)$ then $(151,27)$.

### 2.2 A determinant and a root index, with no auxiliary real unknowns

For each listed polynomial use the $B^d$ monomials $e_\alpha=x^\alpha$, $0\le\alpha_i<B$. Build multiplication matrices $M_i$ column by column: reduce $x_i e_\alpha$ by repeatedly replacing
$$x_j^B\ \longmapsto\ -\frac{\partial_j(J+t^{-1}H)_\sigma}{(B+1)t}.$$
Use the least eligible $j$ for definiteness. Each replacement decreases degree. These are the multiplication matrices modulo $\nabla F_\sigma$: the leading terms for a degree order are relatively prime pure powers, hence give a Gröbner basis (in each pair the two cross substitutions give the same product of the two tails). All entries are Laurent polynomials in $t$.

For another indeterminate $X$ put $s(u)=\operatorname{sgn}u$, $A(s)=(s^2+s)/2$. Form the formal product
$$A(s(X-F_\sigma))\prod_{u>0\text{ chosen}} A(s(u))\prod_{u\le0\text{ chosen}}(1-A(s(u))).\tag{3}$$
Expand it as $\sum_h b_h s(h)$ by multiplying arguments inside signs, using $s(1)=1$ for constants and keeping rational coefficients outside. For each summand build the real trace form
$$T_h=\left[\operatorname{tr}\left(h(M) e_\alpha(M)e_\beta(M)\right)\right]_{\alpha,\beta},\qquad C_h(U)=\det(UI-T_h).$$
For **each coefficient** in $U$ keep the coefficient of its *lowest* power of $t$ that is nonzero as a polynomial in $X$; keep zero for an identically zero coefficient. Use the input parameters before taking lowest powers. Call this polynomial in $U$ with coefficients in $X$ $C_h^0$. Let $V$ count variations in descending coefficients, deleting zeros. Set
$$Z(X)=\sum_{r,Z,\sigma,h} b_h\big[V(C_h^0(U))-V(C_h^0(-U))\big],\tag{4}$$
where coefficients are evaluated at $X$; the $Z$ under the sum denotes the omitted edge set.

Let $\rho_1<\cdots<\rho_s$ be the distinct real roots of the product of all nonzero coefficient polynomials just kept. Use one sample $x_i$ from each open gap, in order $i=0,\ldots,s$: the two extreme roots shifted outward by one, and the midpoints of neighbors. The answer for either input list is the **same fixed expression**
$$\boxed{\displaystyle \mathcal R\ \text{or}\ \mathcal R_{\rm cap}=\rho_{\sum_{i=0}^{s}\mathbf1\{Z(x_i)=0\}}.}\tag{5}$$
In particular an indexed branch $\rho_j$ wins precisely on the cell $Z(x_{j-1})=0<Z(x_j)$. Roots are counted without multiplicity even on boundaries. This is an algebraic formula in the parameters using arithmetic, signs and ordered roots of univariate polynomials. It is intended for exact inputs, with exact sign tests over the field they generate. The sizes explain why evaluating named trial frames can be much cheaper.

### 2.3 Proof of the selection and the lower bound

**Theorem 2.** Formula (5) returns $P_{m,n,S}(c)^2$ in the loss case and $(c^*)^2$ in the cap case. In the latter case the optimum input $w$ is obtained by the first evaluation, even at a tie of geometries.

**Real point count.** Fix real $t>0$ temporarily. The signature (positive inertia minus negative inertia) of $T_h$ equals the sum of $s(h)$ over the distinct real critical points of $F_\sigma$. To see this, extend the finite quotient algebra to the complex numbers and decompose into its local factors at the common zeros. On a local factor of dimension $l$, multiplication by $f$ has trace $l f(\xi)$ since the maximal ideal is nilpotent. Thus the bilinear form on that factor is $l h(\xi) u(\xi)v(\xi)$; nilpotents add zero directions. Evaluation is onto the residue factors by the Chinese remainder theorem. A real point contributes the asserted sign. A conjugate pair gives $2l\operatorname{Re}(h(\xi)uv)$ on one complex coordinate, with one positive and one negative direction if nonzero. This proves the formula even at multiple critical points. Since $T_h$ is real and equal to its transpose, its eigenvalues are real. Descartes' rule applied at both signs is exact here: after removing zero roots the two variation counts sum to at most the degree, by inspecting consecutive nonzero powers, while their respective lower bounds already sum to that degree.

Consequently summing (3) over real critical points counts exactly the critical points on the selected pieces with value strictly below $X$. At any $X$ off the root list, the signs of all characteristic coefficients for sufficiently small positive $t$ are exactly the signs used in (4). This includes the coefficients identically zero. Equation (2) before splitting is continuously differentiable: each truncated power has exponent at least two. Its gradient at a hinge equals the gradient of the assigned piece. Each chart is coercive, so it attains a minimum at a counted stationary point if its minimum is below $X$. Conversely every counted point is an actual point of the chart. Thus with $p_t$ the smallest chart minimum, $Z(X)>0$ iff $p_t<X$ for all sufficiently small $t>0$.

**Capture as $t$ decreases.** Write $p_0$ for the claimed squared answer. An exact minimizing model gives a chart with precisely its nonzero columns, zero edges omitted, $z=1/D$, $H=0$, $J=p_0$. In the cap case use the optimizer at the first free cap from Corollary 1.3. Hence $\limsup p_t\le p_0$. For the reverse inequality consider any sequence of bounded values of (2) as $t\downarrow0$. Pass to one chart. All penalties tend to zero, so $W,b$ and, when variable, $c$ have convergent subsequences with feasible limits. Although $z$ can diverge, $zD\to1$, so $D\ne0$ eventually. On this sequence $Y=(zD)(N/D)$, where $N/D$ is the **actual integrated** loss with the omitted edges set to zero. Those entries tend to zero and the other entries and biases stay bounded. Continuity of the integrated loss on bounded sets gives $Y\to L$ of the limit with the prescribed drops, even when additional columns disappear. This also explains why cancelling denominators without the inverse constraint would fail. In the cap case the limit has loss $w$; its budget is at least $c^*$. In either case $\liminf F\ge p_0$ on a subsequence realizing the lower limit. Apply this to minimizing points to obtain $p_t\to p_0$.

**Exclusion.** On every gap below $p_0$ the count is zero and on every gap above it the count is positive. The count is constant on gaps. Thus $p_0$ is a listed root, including when $p_0=0$, and its index is exactly the number of empty gaps. This proves (5). In particular the empty gap immediately to the left excludes *every* feasible model of smaller cost: such a model would give a recovery path below a threshold in that gap. No stationarity assumption on the original minimizer or constraint qualification entered the proof. The Lean lemmas `strict_sign_indicator`, `sign_count_exclusion`, `penalty_global_exclusion` and `first_occupied_root` formalize the scalar and order arguments used here.

**A small count by hand.** For a dropped row, write the nonnegative constant as $b^2$ and run the same rule directly on its cost $v+(b^2-\mu)^2$ with $B=5$, $H=0$. The monomial basis has five elements and the substitution is $b^5=2(\mu b-b^3)/(3t)$. The critical points are zero and the square roots, of both signs, of the two roots of $3t y^2+2y-2\mu=0$. The negative root contributes a conjugate pair of signature zero. The positive root tends to $\mu$ and its two real points have limiting cost $v$; the origin has cost $v+\mu^2$. Thus the two trace signatures for $h=X-F,(X-F)^2$ sum, after division by two, to $0,2,3$ on the three successive regions cut by $v,v+\mu^2$ away from coefficient zeros. Any further coefficient zeros subdivide constant-count intervals. Formula (5) selects $v$, even though there is a second real stationary level.

**Reading the cells and ties.** The cells in (5) have a finite description even with symbolic parameters: branch on degrees and zero coefficients, order the distinct real roots, and use the two displayed variation tests. Equivalently one may subdivide by univariate Euclidean remainder signs (including with the derivative) to maintain the root list and multiplicities. The signs in a gap are fixed by leading signs and the parity of the multiplicities above it. This gives the whole parameter domain, not a generic-input rule. For branch labels beyond the value one can also extract the following exact active-count mask. For each $j=n,\ldots,m$, take the same list through $r=j$ with the original drop costs, add $(Y-P)^2$ to $H$, where $P$ is the selected value, and take
$$J=(K^j-\prod_{i=1}^{j} a_i)^2$$
with missing slots assigned zero. Use the next odd $B$ strictly larger than the degrees of $H,J$ if needed. The bit for $j$ is one iff some open gap **below** $K^{2j}$ has positive count (include $K^{2j}$ in the root list). This prescription also works for an infeasible restricted problem: a bounded sequence would give a feasible limit by capture. Otherwise the minimum is attained on the closed restricted box, and its product is positive exactly when there is a winning model using all $j$ slots. Each bit is tested independently so ties are retained. More generally a closed polynomial condition on the retained model is tested by adding its squared violation to $H$ with $Y=P$, taking $J=0$ and testing for a positive count between 0 and 1. Use all placements of zero slots for labeled conditions. A strict condition can be detected by maximizing its bounded positive margin as in the product test. This handles, for example, spread columns just below $c=1$ without assuming coincidence. Compact-box tests concern the existence of optimizers; bias clipping preserves active counts.

## 3. Planar evaluation with a direct global error bound

Put $\gamma=\arccos c$. Rotate and sort the projective representatives in $[0,\pi)$, retaining independent column signs and setting the first sign positive by a common rotation. For $r$ nonzero columns the $r$ cyclic projective gaps have sum $\pi$ and must all be at least $\gamma$; this is sufficient too, since both arcs between any pair consist of one or more gaps. At $c=1$ allow ties. Thus $r$ columns fit precisely when $r\gamma\le\pi$. Padding by zeros and deleting forced drops proves the table in the introduction using §2. In particular at a packing threshold we use the newly feasible size. Between successive thresholds the planar value is continuous, including from the left at $1$: the parametrization below has a fixed compact domain per size and varies continuously with the cap. At a threshold the jump is the difference between the smaller-size padded formula **evaluated at** that cap and the new value. This also tests continuity at equality without taking limits numerically.

**Theorem 3 (an independent series for both planar curves).** For $m=3$ or $5$, and each integer $N\ge1$, form the following finite list. For every $2\le r\le m$ with $r\gamma\le\pi$, use
$$\theta_i=(i-1)\gamma+(\pi-r\gamma) y_i,\qquad 0=y_1\le y_2\le\cdots\le y_r\le1.$$
Take all signs as above. Use radii $\sqrt K\,s_i$ and biases $-mK+(1+2mK)w_i$. Take each $y_i,s_i,w_i$ on $\{0,1/N,\ldots,1\}$. Compute (1) and add $(m-r)v$; include zero radii using the constant-row formula. Let $U_N$ be the least list entry. This is a finite arithmetic expression, using $\min(a,b)=(a+b-|a-b|)/2$ in pairs. Even the cosines of the grid differences are algebraic over $c$, by angle division with the indicated ordering. Define
$$M=1+2mK,\quad A=M+mK(2+2\pi),\quad D_2=mK(2+8\pi+4\pi^2),\quad C=m[A^2+(M+1)D_2].$$
Then
$$U_N-C/N^2\le P_{m,2,S}(c)\le U_N,\qquad
P_{m,2,S}(c)=U_1-\sum_{j\ge0}(U_{2^j}-U_{2^{j+1}}).\tag{6}$$
All terms subtracted are nonnegative. The same two-sided bounds hold for each compact subfamily obtained by fixing the size and signs, including its zero-radius faces.

*Proof.* The continuous parameters cover every optimizer by §1 and the gap test. Round each normalized parameter $u$ to $\lfloor Nu+T\rfloor/N$ with the **same** uniform $T\in[0,1)$, preserving order, bounds and means. Along the straight segment to the rounded point an angle changes by at most $\pi/N$. Differentiating the Gram entry $\pm K s_i s_j\cos(\theta_i-\theta_j)$ once and twice gives the bounds $K(2+2\pi)/N$ and $K(2+8\pi+4\pi^2)/N^2$. Thus the preactivation $z$ along this segment has $|z|\le M$, $|z'|\le A/N$, $|z''|\le D_2/N^2$. For fixed target $x\in[0,1]$ the loss $x^2+z_+^2-2xz_+$ has an upper affine expansion at any $z_0$ with slope $2(z_0)_+-2x\mathbf1_{z_0>0}$ and remainder at most $(z-z_0)^2$. Indeed the middle term has 2-Lipschitz derivative and the last is concave. The first-order preactivation increment has zero rounding mean. The second-order remainder costs at most $(M+1)D_2/N^2$ per row after multiplying by the slope bound. Averaging proves the lower bound; feasibility gives the upper bound. Nested grids telescope. This argument is uniform all the way through each permitted cap interval, with no lower bound on a nonzero column length.

For a quick positive lower bound independent of the root and grid sizes, any $n+1$ columns have a null vector $h$ of length $1/2$. Condition on their uniform component and fix the other inputs. The intersection of the cube with its translate by $-h$ has volume $\prod(1-|h_i|)\ge 2^{-n-1}$. At $x,x+h$ the network has the same output; the sum of errors in these coordinates is at least $\|h\|^2/2$ (`null_translation_cost`). Integrate and divide by two for overlap, then average over coordinate subsets. This proves
$$P_{m,n,S}(c)\ge \frac m{n+1}\frac{q^{n+1}}{16\cdot 2^{n+1}}.$$
For example at $S=3/5$ this is $1/1200$ for five planar features at every cap. On the three-column interval the stronger padded bound is $2v+1/2000$. Equation (6) sharpens the lower estimate to any requested accuracy.

## 4. Three columns in the sparse limit

**Theorem 4 (Exact high-sparsity $(3, 2)$ frontier; Lean: `ellipse_isosceles_dominance`, `exact_radical_switching_point`, `pIso_ge_min_endpoints`, `planar_three_exact_limit`).** *For $(m, n) = (3, 2)$:*
1. *For $c \in [0, 1/2)$ and all $q \in (0, 1)$: $P_{3,2,1-q}(c) = v(1 - q) = \frac{q}{3} - \frac{q^2}{4}$.*
2. *For every $c \in [1/2, 1]$,*
   $$\lim_{q \downarrow 0} \frac{P_{3,2,1-q}(c)}{q^2} = \min\!\left(\frac{3}{8},\; P_{\mathrm{iso}}\!\left(\sqrt{\frac{1 - c}{2}}\right)\right) = \begin{cases} \dfrac{3}{8}, & c \in [1/2, c_0], \\[8pt] \dfrac{2}{3}c^2 - \dfrac{1}{3}c^3 + \dfrac{2}{3}(1 - c) - \dfrac{\sqrt{2}}{6}(1 - c)^{3/2}, & c \in [c_0, 1], \end{cases}$$
   *where $P_{\mathrm{iso}}(t) := \frac{1}{3} + \frac{2}{3}t^2 - \frac{2}{3}t^3 - \frac{4}{3}t^4 + \frac{8}{3}t^6$ and the unique switching point $c_0 \in (1/2, 1)$ is the exact nested radical*
   $$s_0 = \frac{-1 + \sqrt{2} + \sqrt{2\sqrt{2} - 1}}{4} = 0.44160175295676293208\ldots, \qquad c_0 = 1 - 2 s_0^2 = \frac{3 - (\sqrt{2} - 1)\sqrt{2\sqrt{2} - 1}}{4} = 0.60997578357102824194\ldots.$$

*Passage to directions.* A feasible unit equilateral frame with zero biases costs $O(q^2)$ by conditioning on the number of active inputs. Thus on minimizing sequences the events with just feature $i$ active force $\phi(a_i,b_i)=O(q)$. This implies $a_i\to1,b_i\to0$: the functions $(a_i x+b_i)_+$ converge in squared mean to $x$, and along an almost-everywhere convergent subsequence their values at two distinct positive points eventually determine the affine coefficients. Apply the argument to any subsequence. The other rows on these events force every limiting off-diagonal entry to be nonpositive. On the events with just $i,j$ active the limiting two-row error for dot product $-d$ is
$$h(d)=2\int_0^1\phi(1,-dy)\,dy=\tfrac23d^2-\tfrac13d^3.$$
The events have probability $q^2(1-q)$ each. Nonnegativity on the other events gives a lower bound after division by $q^2$; any fixed such unit frame with zero biases attains the corresponding limiting sum because the triple event costs $O(q^3)$. Hence it suffices to minimize this sum.

*Energy comparison.* For $c \in [1/2, 1]$, any $O(q^2)$-competitive limit configuration consists of three unit vectors in $\mathbb{R}^2$ with nonpositive pairwise inner products $-c_1, -c_2, -c_3 \in [-c, 0]$. Their rank-2 Gram determinant vanishes:
$$c_1^2 + c_2^2 + c_3^2 + 2 c_1 c_2 c_3 = 1.$$
By relabeling, take $c_1 = \max(c_1, c_2, c_3) \in [1/2, c]$ (if all $c_i < 1/2$, the determinant is strictly positive). If $c_1 = 1$ (so $c = 1$), then $c_2 = c_3 = 0$ and the energy is $1/3 = P_{\mathrm{iso}}(0)$. Otherwise set $t := \sqrt{(1 - c_1)/2} \in [\sqrt{(1 - c)/2},\, 1/2]$, so $c_1 = 1 - 2t^2$, and set $u := c_2 + c_3$, $p := c_2 c_3$. The determinant equation reads $4 t^2 p = u^2 - 4t^2(1 - t^2)$, which combined with $4p \le u^2$ yields $u \le 2t$. Setting $w := u / (2t) \in [0, 1]$ and $s := 2t \in [0, 1]$ gives the exact algebraic identity
$$12 t^2 \bigl(h(c_2) + h(c_3) - 2 h(t)\bigr) = 8 t^2 (1 - w)\, Q(t, w),$$
where $8(Q(t, w) - \frac{1}{8})$ expands in the degree-$(3, 2)$ Bernstein basis on $(s, w) \in [0, 1]^2$ with nonnegative integer coefficients:
$$\begin{aligned}
8\bigl(Q(t, w) - \tfrac{1}{8}\bigr) &= 15(1-s)^3(1-w)^2 + 46(1-s)^3 w(1-w) + 31(1-s)^3 w^2 \\
&\quad + 45 s(1-s)^2(1-w)^2 + 126 s(1-s)^2 w(1-w) + 69 s(1-s)^2 w^2 \\
&\quad + 37 s^2(1-s)(1-w)^2 + 90 s^2(1-s) w(1-w) + 29 s^2(1-s) w^2 \\
&\quad + 8 s^3(1-w)^2 + 16 s^3 w(1-w) \ge 0.
\end{aligned}$$
Hence $h(c_1) + h(c_2) + h(c_3) \ge h(1 - 2t^2) + 2h(t) = P_{\mathrm{iso}}(t)$, with equality iff $c_2 = c_3 = t$.

Next, observe the exact factorization
$$P_{\mathrm{iso}}(t) - \frac{3}{8} = \frac{1}{24}(2t - 1)^2\Bigl((4t^2 + 2t)^2 - (4t + 1)\Bigr).$$
At $t = s_0$, we have $4 s_0^2 + 2 s_0 = \frac{\sqrt{2}}{2}(r + 1)$ where $r = \sqrt{2\sqrt{2} - 1}$, whose square is $\frac{1}{2}(r^2 + 2r + 1) = \sqrt{2} + r = 4 s_0 + 1$; hence $P_{\mathrm{iso}}(s_0) = 3/8$. For $t \in [s_0, 1/2]$, $(4t^2 + 2t)^2 - (4t + 1)$ strictly increases, so $P_{\mathrm{iso}}(t) \ge 3/8$. For $t \in [0, s_0]$ (note $s_0 < 0.45$), the derivative $P'_{\mathrm{iso}}(t) = \frac{2}{3} t(2t - 1)(12 t^3 + 6 t^2 - t - 2)$ is strictly positive on $(0, 0.45)$, so $P_{\mathrm{iso}}(t) \ge P_{\mathrm{iso}}(\sqrt{(1-c)/2})$. Combining both regimes gives $P_{\mathrm{iso}}(t) \ge \min(3/8, P_{\mathrm{iso}}(\sqrt{(1-c)/2}))$, which is attained by the equilateral triangle ($t = 1/2$) and the cap-saturating isosceles triangle ($t = \sqrt{(1-c)/2}$). $\square$

At $c=1$ equality in the limiting bound requires an antipodal pair and an orthogonal singleton: $P_{\rm iso}(0)=1/3$, the polynomial increases strictly to the switch, and the other segment is at least $3/8$. This isolates the limiting orbit. The next argument explicitly accounts for the possible gain in bending the antipodal pair at positive $q$.

## 5. Failure of closed-piece analytic extension

For each fixed $(m,n,S)$, (1) on its finitely many sign and zero strata and compact attainment give a semialgebraic graph by real projection, or one can use (5). One-variable semialgebraic cell decomposition gives finitely many open Nash pieces and algebraic branches have convergent one-sided Puiseux expansions. Theorem 1.4 settles universal continuity negatively. A jump by itself would allow analytic continuation on the two adjacent pieces. We now rule out such continuation even at a continuous endpoint.

**Theorem 5.** For $m=3,n=2$ and every sufficiently small fixed $q>0$, $c^*=1$ and as $\delta\downarrow0$,
$$P(\cos\delta)=P(1)+Q_q\delta^2+C_q\delta^3+o_q(\delta^3),\qquad
\lim_{q\downarrow0}Q_q/q=1/6,\quad \lim_{q\downarrow0}C_q/q^2=1/16.$$
Here and below $P=P_{3,2,1-q}$. We first establish exact unconstrained optimality, then take $\delta\to0$ at fixed $q$ before computing either coefficient's small-$q$ limit.

### 5.1 Internal pair and uniform isolation

Let rows 1,2 have squared lengths $a_i$, intercepts $b_i$, dot product $-d$, $d=\rho\sqrt{a_1a_2}$, with $\rho$ near 1. Excluding the singleton, the row loss is
$$R_i=S^2(b_i)_+^2+qS\phi(a_i,b_i)+qS\,(b_i)_+^3/(3d)+q^2 I(a_i,b_i,d),\quad I(a,b,d)=\int_0^1\phi(a,b-dy)\,dy.\tag{7}$$
This local formula holds for $|b_i|<d$. Write $B_\rho=R_1+R_2$ and $B=B_1$. All neighborhoods here can be taken as small fixed boxes around unit squared lengths, zero biases and $\rho=1$. The function $I$ is $C^2$ with locally Lipschitz second derivatives there: integrating the displayed powers in §1 gives truncated powers of degrees 3 and 4 with smooth denominators. The same regularity holds for $\phi$ near $(1,0)$. Its Hessian there in $(a,b)$ is $\left(\begin{smallmatrix}2/3&1\\1&2\end{smallmatrix}\right)>0$. The Hessian of the cubic-over-$d$ term vanishes at zero bias. Consequently, after subtracting the convex $S^2\sum(b_i)_+^2$, the Hessian of the resulting function divided by $q$ is uniformly positive definite for sufficiently small boxes and $q$. In particular $B$ is strongly convex on this box with modulus at least a constant times $q$.

The pair minimum on the box is interior: the value at its center is $O(q^2)$ and the $qS\phi$ terms alone bound the boundary cost below by a positive multiple of $q$. By exchange of labels it occurs at $(a_i,b_i)=(A,b_*)$ on both rows. In fact
$$A=1+q/8+o(q),\qquad b_*=5q^2/48+o(q^2)>0.\tag{8}$$
For detail, along common squared length $a$ we have at $(1,0)$
$$\partial_a[I(a,b,a)]=-2\int_0^1\!\int_y^1 y(x-y)\,dx\,dy=-1/12,\quad I_b=-2\int_0^1y(1-y)\,dy=-1/3.$$
At fixed $b=0$ the scale minimizer is $1+q/8+o(q)$ by its first derivative equation. The bias derivative per row there is $q^2(1/8-1/3+o(1))<0$, forcing the joint minimum to have positive bias by convexity. Strong convexity and the $O(q^2)$ gradient at the center first give deviations $O(q)$. The bias equation then gives $b_*=O(q^2)$ from $2S^2 b_*$. Substituting in the scale and bias equations gives (8). Write $B_*$ for the value and $H_B$ for the full Hessian there. For use below, $R_i$ is smooth near this point for each fixed small $q$: in the integrated formula the four arguments $b_*,b_*-A,b_*+A,b_*+A-A$ avoid zero.

Let the two other dot products be $g_1,g_2$ and $G_0=g_1^2+g_2^2$. Replace the external inputs in each row by their means, writing $\bar b_i=b_i+\mu g_i$ for the pair and $\bar b_3=b_3+\mu(g_1+g_2)$. In a sufficiently small neighborhood the second derivative in the intercept of the pair row is bounded below by $(2-o(1))q$, in the sense of strong convexity, by (7). The singleton row $S b_+^2+q\phi(a_3,b)$ has the same lower bound by continuity of $\phi_{bb}$ at $(1,0)$. Here the error tends to zero as the box and $q$ shrink. The convexity applies along every shift in the support of the external inputs. Variance improvement in Jensen's inequality on the pair rows and singleton row together gives at least $2(1-o(1))qvG_0\ge(3/5)q^2G_0$ beyond the mean-substituted loss. Meanwhile
$$B_\rho(a,\bar b)\ge B(a,\bar b)-(2/5)q^2(1-\rho).$$
Indeed reducing $d$ increases the cubic-over-$d$ term, and the derivative in $\rho$ of the sum of the $I$ terms is continuous and equals $h'(1)=1/3$ at the center. For the geometry, the sum of squared projections of a unit vector on the two pair directions is at least $1-\rho$ by the two eigenvalues $1\pm\rho$ of the sum of the dyads. Hence $G_0\ge(9/10)(1-\rho)$ near the orbit. Combining,
$$L\ge B_*+\tfrac7{50}q^2(1-\rho).\tag{9}$$
If $L\le B_*$, both $1-\rho$ and $G_0$ vanish (`bent_pair_global_gap`); the internal minimum is unique and zero singleton loss requires $(a_3,b_3)=(1,0)$. By §4 all global minimizers approach this neighborhood up to labeling and rotations as $q\downarrow0$. Thus (9) proves the asserted exact unconstrained orbit for every sufficiently small $q$, and $c^*=1$.

### 5.2 The exact scaled constraint and quadratic minimization

Fix such a $q$. Use the singleton as the vertical direction and the pair directions $(\cos\theta_1,\sin\theta_1)$ and $(-\cos\theta_2,\sin\theta_2)$. This fixes the rotational freedom; near the orbit $\rho=\cos(\theta_1+\theta_2)$. Write
$$\theta_i=\delta z_i,\quad (a_1,a_2,\bar b_1,\bar b_2)=(A,A,b_*,b_*)+\delta p',\quad a_3=1+\delta u,\quad b_3=\delta\beta.$$
On bounded scaled sets the cap is **exactly** $|z_1+z_2|\ge1$ for small $\delta$; the two other constraints are slack. Choosing $z_1=z_2=-1/2$ with the remaining scaled variables zero gives excess $O_q(\delta^2)$ by (7) and the singleton formula. Compactness and uniqueness at the limit now localize all minimizing models to this chart. They have bounded scaled coordinates: the estimate before (9) leaves $q^2G_0(3/5-(2/5)/(9/10))$ in addition to the internal gaps. Hence $g_i=O_q(\delta)$ and so are $\theta_i$. The internal gaps control the squared deviations of the pair variables by strong convexity, and of $a_3,\bar b_3$ by $q\phi$ at its nondegenerate minimum. This also bounds $b_3/\delta$.

Use $R_{bb}, R_{bbb}$ for the intercept derivatives of one pair row at (8), and $B'_\rho$ for the derivative of the block in $\rho$ at that same point and $\rho=1$. Put
$$V=\sqrt A(z_1 X_1+z_2 X_2),\quad Y=\beta+V,\quad K_q=\tfrac12 R_{bb} v A>0.$$
On every bounded scaled set the loss is
$$L=B_*+\delta^2 Q+\delta^3 C+o_q(\delta^3),$$
where $C$ is continuous and
$$\begin{split}
 Q={}&\tfrac12 (p')^\top H_B p'-\tfrac12 B'_\rho(z_1+z_2)^2+K_q(z_1^2+z_2^2)\\
 &+q\big[u^2/3+u\mathbb E Y+\mathbb E Y^2\big]+S\mathbb E Y_+^2.\tag{10}
\end{split}$$
For the pair rows expand (7) in the centered shifts $g_i(X_3-\mu)$ with $g_i=\sqrt{a_i a_3}\sin(\delta z_i)$. The first moment vanishes, the second gives the $K_q$ term. For the singleton use the exact local identity
$$\phi(a,b)=(a-1)^2/3+(a-1)b+b^2+\frac{a+1}{3a^2}\min(b,0)^3.$$
The actual nuisance intercept divided by $\delta$ is $Y+O_q(\delta)$ with a uniform continuous first-order coefficient in the scaled variables and inputs. Since $Y_+^2$ has Lipschitz derivative and the other terms are smooth or cubically truncated, the asserted third-order expansion is uniform, also on atoms at the hinge. These arguments apply at fixed $q$; the smooth neighborhood for the pair may shrink with $q$.

At fixed sum $z_1+z_2$, the two $z_i$ must agree at a minimum: exchange them and average. All singleton terms are convex for fixed $u,\beta$ and invariant in expectation under exchange, and the $K_q$ term strictly improves for unequal entries (`tilt_exchange_gap`). Also $p'=0$. By (7)–(8), $B'_\rho/q^2\to1/3$, $R_{bb}\to2$, so $K_q/q\to1/3$. The first line of (10) is therefore positive for nonzero sum at small $q$, and the second is nonnegative. Positive homogeneity of degree two forces $|z_1+z_2|=1$ at the minimum. Profiling $u$ gives
$$u=-\tfrac32\mathbb E Y,\qquad q\operatorname{Var} V+\tfrac q4(\beta+\mathbb EV)^2+S\mathbb E Y_+^2\tag{11}$$
for the optimizer and the second line (`singleton_profile`). The variance agrees for both signs. For negative tilt setting $\beta=0$ makes the last two terms $O(q^3)$. With positive tilt, $\beta\le-1/8$ costs at least a positive constant times $q$ in the mean square for small $q$; for $\beta>-1/8$ use $X_1\ge3/4$ with probability $q/4$ in the positive-part term. Thus **for each sufficiently small fixed $q$** the unique scaled minimizer has $z_1=z_2=-1/2$. The bias equation of (11) is strictly increasing:
$$2S\mathbb E Y_++(q/2)(\beta-\sqrt A\mu)=0.$$
Its root is positive and $O(q^2)$ by the atom $X_1=X_2=0$. Hence $u/q\to3/4$ and $Q_q=\min Q$ satisfies $Q_q/q\to1/6$.

### 5.3 Cubic coefficient at the true minimizer

At the selected scaled point $g_i=-\sqrt A(\delta/2)(1+\delta u/2)+O_q(\delta^3)$. The pair's internal term depends on $\cos\delta$ and contributes no cubic. With $\kappa_3=\mathbb E(X_3-\mu)^3$, the variance and third-moment terms on the two rows give
$$C_{\rm pair}=\tfrac14 R_{bb}v A u-\tfrac1{24} R_{bbb}\kappa_3 A^{3/2}.$$
In (7), $R_{bbb}=2qS/A+O(q^2)$ since $\phi$ is quadratic at positive intercept and $I$ has bounded third derivatives on the relevant smooth pieces. As $\kappa_3/q\to1/4$, the two terms divided by $q^2$ tend respectively to $1/8$ and $-1/48$.

The singleton intercept is $\delta Y+\delta^2 uV/2+O_q(\delta^3)$. Thus
$$C_{\rm single}=\tfrac u2\mathbb E\big[(q(u+2Y)+2S Y_+)V\big]+\tfrac{2q}3\mathbb E\min(Y,0)^3.$$
The first term is $O(q^3)$ since $V$ is bounded, $\mathbb E|V|=O(q)$, $V\le0$ and $Y_+\le\beta=O(q^2)$. For the second, each of the two single-active events among $X_1,X_2$ contributes $-q/32+o(q)$ to the expectation, by $\int_0^1(-x/2)^3dx=-1/32$. Double activity costs $O(q^2)$ in that expectation; the atom contributes zero. Therefore $C_q/q^2\to1/8-1/48-1/24=1/16$ for the evaluated cubic.

Finally, evaluating the exact scaled minimizer of (10) is feasible at every sufficiently small $\delta$ and gives the desired upper expansion. Bounded minimizing coordinates for the full loss have all cluster points minimizing (10), by dividing the uniform expansion by $\delta^2$ and comparing to this trial. Thus they converge to the selected point. Subtract $B_*+\delta^2 Q_q$ and divide by $\delta^3$: the discarded term $(Q-Q_q)/\delta$ is nonnegative on the **exact** feasible set, and the cubic converges by continuity. This proves the matching lower expansion. Since $\delta^2=2(1-c)+O((1-c)^2)$, the coefficient of $(1-c)^{3/2}$ is $2\sqrt2 C_q>0$. A twice continuously differentiable extension would leave an $O((1-c)^2)$ remainder after its linear part, a contradiction (`no_c2_extension_of_three_halves`). Every finite partition has a final open interval ending at 1. This proves the negative answer. $\square$

## 6. Four oriented lines and additional exact jumps

**Theorem 6.** At $k=1/\sqrt2$ the four-line leading cost is
$$\lim_{q\downarrow0}q^{-1}P_{4,2,1-q}(k)=2g=0.1819159554198\ldots.$$
We give the algebraic definition of $g$ below. This is also the coefficient to add to the one dropped feature in the five-feature problem at $k$.

**Orientations.** The four projective gaps are all $\pi/4$. With directions at $0,45,90,135$ degrees before sign choices, the four consecutive nonzero dot products have signs $+,+,+,-$; the two diagonals vanish. Changing one column sign changes two edge signs, so there are one or three positive edges (`four_line_sign_count`). All patterns of each type are related by cyclic relabeling, since the edge signs determine the column signs up to common reversal. Representatives in ordinary cyclic order have gaps $(90,45,90,135)$ or $(45,45,45,225)$ degrees. The angular sum restrictions in `planar_four_cyclic_gap_rigidity` apply to the first representative, not the second. At arbitrary finite $q$ both orientations enter (5) or (6); the gap identities alone do not decide the loss.

**Reduction to one edge.** Consider a sequence with loss divided by $q$ below $0.19$ (the construction below achieves this eventually). A drop would cost $v/q\to1/3$. The all-zero event implies $(b_i)_+\to0$, and single-active events give $\limsup\phi(a_i,b_i)\le0.19$. Theorem 1.2 bounds $a_i$; $b_i\le-a_i$ would give $1/3$, so the biases are bounded. On any convergent subsequence the limiting squared lengths are positive since $\phi(0,b)=1/3$ for $b\le0$. Thus we can take a limiting configuration with all biases nonpositive. The one-active expected errors at this limit bound the lower limit of $L/q$ from below. Negative dot products on target-zero rows then give zero, and all edge contributions are nonnegative.

For any acute edge between lengths $r_i,r_j$, the directed ratios $u=k r_j/r_i$ and $u'=k r_i/r_j$ have product $k^2$. Put $a=r_i^2$ and $b_i=-at$. Its row's own and neighbor contributions for $0\le t<1$ sum to
$$\phi(a,-at)+\frac{a^2(u-t)_+^3}{3u}\ \ge\ f(u,t)=\frac13-\frac{(1-t)^4(2+t)^2}{12 D},\qquad D=(1-t)^3+(u-t)_+^3/u.$$
The difference is $[2Da-(1-t)^2(2+t)]^2/(12D)$ (`unified_one_active_elimination` on the active piece). At $t\ge1$ the own cost is $1/3$. For $u<t<1$, $f=t^2(3+t)/12$ is increasing, so it suffices to consider $t\le u$.

Take $t_*$ a zero of $f_t(k,t)$ in $[0.366698600112388472030231168946,\ 0.366698600112388472030231168947]$ (opposite endpoint signs), $g=f(k,t_*)$, $\lambda=2k f_u(k,t_*)$. If either ratio is at least $6/5$, use $(u-t)\ge u(1-t)$ for $u\ge1$ and $(1-t)(2+t)^2\le4$ to get $f\ge u^2/[3(1+u^2)]\ge12/61>2g$. Otherwise both ratios lie in $[5/12,6/5]$. On this interval the following support holds:
$$ f(u,t)\ge g+\lambda w-w^3,\qquad w=\frac{u-k}{u+k}.\tag{12}$$
The right sides sum to $2g$ because $w$ changes sign at the reciprocal ratio (`four_line_support_cancellation`). This is already a global lower bound. Three positive edges form a path with two disjoint edges, hence give at least $4g$ in the one-active problem. In the one-edge orientation take both incident squared lengths $(1-t_*)^2(2+t_*)/(2D(k,t_*))$ with biases $-a t_*$, and the remaining two lengths one with zero biases. The all-zero error vanishes and multiple activations cost $O(q^2)$, proving equality.

**Rational certificate for (12).** The accompanying `four_line_certificate.py` uses integer and rational operations for every sign decision. These details specify the certificate and how to reproduce it. Write $B=(u+k)^3$, $R=gB+\lambda(u+k)^2(u-k)-(u-k)^3$. For $1\le u\le6/5$ the preceding simpler lower bound works since $u^2 B-3(1+u^2)R$ has positive Bernstein coefficients there. For $5/12\le u\le1$ put $v'=t/u\in[0,1]$. If $t\ge4/5$, $f\ge t^2(3+t)/12>0.20$ whereas the support is below $0.18$ by $0.456<\lambda<0.457$, $g<0.091$, $-0.26<w<0.172$. Else prove nonnegativity of
$$D_0=(4B-12R)\big[(1-uv')^3+u^2(1-v')^3\big]-(1-uv')^4(2+uv')^2B.$$
On $[.705,.709]\times[.517,.520]$ the lower Bernstein bounds on the two pure second derivatives are positive and their product exceeds the squared upper absolute mixed bound. Thus $D_0$ is strictly convex there. It has a stationary zero at $(k,t_*/k)$, by the definitions of $g,\lambda$ and $w'(k)=1/(2k)$. For the full rectangle $[5/12,1]\times[0,1]$, bisect both axes until each box has positive lower Bernstein coefficients, lies in that convexity box or has $uv'\ge4/5$ throughout. The certificate terminates with **55 leaves, depth 9**. For clarity, on $[a,b]$ the degree-$n$ coefficients of $x^i$ are $\sum_{l\le\min(i,j)}\binom il a^{i-l}(b-a)^l\binom jl/\binom nl$ at index $j$; use products in the two coordinates. These weights are nonnegative. Rational interval arithmetic encloses $k,t_*,g,\lambda$ before conversion. Midpoint averaging subdivides the lower coefficients, clearing a common positive denominator. Nonnegative coefficients suffice because the Bernstein weights of evaluation sum to one. This proves (12) including the contact point. $\square$

### 6.1 Macroscopic Three-Jump Theorem for $P_{5,2,S}(c)$

**Theorem 6.1 (Macroscopic three-jump theorem for $(5, 2)$; Lean: `macroscopic_jump_four_line_bounds`, `macroscopic_jump_pentagon_bounds`).** *For $(m, n) = (5, 2)$, the frontier $P_{5,2,S}(c)$ has strict downward jump discontinuities at:*
1. *$c_3 = 1/2$ for **all** $S \in (0, 1)$ (Theorem 1.4).*
2. *$c_4 = 1/\sqrt{2}$ for **all** $q = 1 - S \in (0, 1/175]$.*
3. *$c_5 = \cos(\pi/5) = \frac{1 + \sqrt{5}}{4}$ for **all** $q = 1 - S \in (0, 1/200]$.*

*Proof.* By §3, $P_{5,2,S}(c_4^-) = 2v(S) + P_{3,2,S}(c_4^-) \ge 2v(S)$ while $P_{5,2,S}(c_4) = v(S) + P_{4,2,S}(c_4)$, so it suffices to exhibit a 4-column frame of coherence $1/\sqrt{2}$ with loss $< v(S)$. Take directions at $0^\circ, 90^\circ, 225^\circ, 315^\circ$, with $(a, b) = (3/2, -1/2)$ on the acute pair $(0^\circ, 315^\circ)$ and $(a, b) = (1, 0)$ on $(90^\circ, 225^\circ)$. The 0-active loss vanishes; the 1-active coefficient is $2(\phi(3/2, -1/2) + \frac{(3\sqrt{2}/4 - 1/2)^3}{9\sqrt{2}/4}) = 0.184846\ldots < \frac{37}{200}$; and for every $x \in [0, 1]^4$, each biased row satisfies $(x_i - y_i)^2 \le \frac{9}{8}$ while each row outside the acute pair satisfies $(x_i - y_i)^2 \le 1$, giving total pointwise error $\le \frac{17}{4}$. Since $\mathbb{P}(\ge 2\text{ active}) \le \binom{4}{2}q^2 = 6q^2$, the loss is at most $\frac{37}{200}q + \frac{51}{2}q^2 < \frac{q}{3} - \frac{q^2}{4} = v(1 - q)$ for all $q \in (0, 1/175]$.*

Similarly, $P_{5,2,S}(c_5^-) = v(S) + P_{4,2,S}(c_5^-) \ge v(S)$, so it suffices to exhibit a 5-column frame of coherence $\cos(\pi/5)$ with loss $< v(S)$. Take the regular pentagon with $(a, b) = (4/3, -1/4)$. The 0-active loss vanishes; the 1-active coefficient is $0.08124884\ldots < \frac{41}{500}$; and on every $x \in [0, 1]^5$, every row satisfies $-1 \le y_i - x_i \le \frac{1}{3} + 2\frac{\sqrt{5}-1}{3} - \frac{1}{4} = \frac{8\sqrt{5}-7}{12} < 1$, so $(x_i - y_i)^2 \le 1$ and total pointwise error is at most $5$. With $\mathbb{P}(\ge 2\text{ active}) \le \binom{5}{2}q^2 = 10q^2$, the loss is at most $\frac{41}{500}q + 50 q^2 < v(1 - q)$ for all $q \in (0, 1/200]$. $\square$


## Verification and references

`CoherenceFrontier.lean` verifies 62 supporting declarations, including the own-coordinate integral, Welch and planar packing inequalities, limiting scalar comparisons, the gap and exchange inequalities in §5, the conditional calculus obstruction, the sign count in §6 and the order rules in §2. The trace-algebra derivation, the compactness and approximation arguments, and the passage from the optimized population loss to the endpoint expansion are mathematical proofs in this note. The exact rational certificate in `four_line_certificate.py` is used in §6. `verify_frontier.py` also checks individual formulas, witnesses and the endpoint trial path. Those numerical examples play no role in selecting a global optimizer.

* Math for AI Safety, *Training for interpretability*, Agenda A4, Problem 5.1 and MAIS-O4. Related public discussions: issues #33, #37 and #63.
* N. Elhage et al., *Toy Models of Superposition* (2022), arXiv:2209.10652.
* L. R. Welch, “Lower bounds on the maximum cross correlation of signals,” IEEE Transactions on Information Theory **20** (1974), 397–399.
* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998 (semialgebraic decomposition).
* S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer, 2006 (trace forms and real sign determination).
