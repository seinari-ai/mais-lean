# MAIS-O51: The regularized phase diagram of the smallest model

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

The [question](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md) specifies $w_2=-w_1$ for the antipodal phase. A broader notion is sharing the dimension in opposite directions. **These give different phase diagrams.** In fact, at unequal importance, $w_2=-w_1\ne0$ is never optimal. At equal importance there are parameters where it wins, and others where both weights are used but their magnitudes must differ. We give both cutoffs.

The answer below is an **algebraic phase diagram**: the regions are specified by finite sign tests, and the surfaces and costs by ordered real roots. This permits a single formula for the whole octant, including coincident roots. The largest matrix in the basic sign test has order $14^3=2744$. Sections 1–3 give the rule, Sections 4–6 prove it, and Section 7 gives exact examples, including a radical cutoff at $I=1$, $S=1/2$.

## 1. Phase rule and costs

Let $X,Y$ be independent with law $S\delta_0+q\,\mathrm{Unif}[0,1]$, where
$$q=1-S,\qquad \mu=q/2,\qquad m=q/3,\qquad V=m-\mu^2,\qquad P=\min(1,I)V.$$
Write $h(a,d,b)=\mathbb E[(X-(aX+dY+b)_+)^2]$. Minimize
$$F=L+\lambda R=h(w_1^2,w_1w_2,b_1)+I h(w_2^2,w_1w_2,b_2)+2\lambda w_1^2w_2^2.$$
Throughout, $I>0$, $0<S<1$, $\lambda\ge0$; we include the zero-penalty face.

**Theorem (global partition).** Use the six polynomial rows in Section 2. A row has a polynomial $H(K,r)$ on a unit cube, with $K$ a test value of $F$ and $r$ a test penalty. In the following formulas $\mathcal P$ is the explicit sign expression in Section 3. Write
$$T(K,r)=\bigvee_{\rm rows}\mathcal P(H(K,r)).$$
The **sharing cutoff** $\lambda_c$ and **optimal penalized cost** $k$ are the following ordered-root expressions. The superscripts $-$ and $+$ mean the sign on the immediately adjacent open interval; equivalently substitute the argument minus or plus a positive infinitesimal.

* If $T(P,0)$ is false, put $\lambda_c=0$. Otherwise take the **unique** root $r\in(0,P)$ in the sign list of $T(P,r)$ with $T(P,r^-)$ true and $T(P,r)$ false.
* If $T(P,\lambda)$ is false, put $k=P$. Otherwise take the **unique** root $K\in[0,P)$ in the sign list of $T(K,\lambda)$ with $T(K,\lambda)$ false and $T(K^+,\lambda)$ true.

A sign list means the univariate polynomials specified in Section 3, with identically zero members discarded. In particular these are root formulas in one variable, with **no optimization over weights or biases** in either prescription.

Take the union of every applicable line below. The resulting sets of labels, including multi-label sets, partition the octant. All configurations are given up to simultaneous reversal of the two weights.

| Label | Exact region | Weights and biases, in feature order |
|:--|:--|:--|
| D: drop feature 2 | $\lambda\ge\lambda_c$, $I\le1$ | $(1,0;0,\mu)$ |
| A: dedicate to feature 2 | $\lambda\ge\lambda_c$, $I\ge1$ | $(0,1;\mu,0)$ |
| B: balanced sharing | $I=1$ and the root test (1) below succeeds | $(\sqrt u,-\sqrt u;ux,ux)$ |
| Uneq: unequal sharing | $\displaystyle\bigvee_{\rm rows}\mathcal P\big(H(k,\lambda)+\delta[t(1-t)-\eta]\big)$ | Section 2, with $0<t<1$ |

Here $0<\delta\ll\eta\ll1$: take the sign for sufficiently small positive $\eta$, then sufficiently small positive $\delta$ depending on $\eta$. Section 3 reduces this to coefficient signs. For $I\ne1$ the last line simplifies: it is true below $\lambda_c$, false above it, and the displayed test decides equality. For $I=1$ both pure labels apply together whenever either applies. Below the cutoff at least one sharing label applies. At the cutoff any sharing labels that pass **coexist** with the indicated pure labels. This includes $\lambda_c=0$. There are no further minimizing geometries.

For B set
$$J(x)=\frac{q^2}{24}(1-x)^4,\quad N(x)=x^2-2\mu x+m-\frac{Sq}{3}(1-x)^3,$$
$$a_0(x)=m+\mu(x-\mu)+J(x),\qquad b_0(x)=m+2\mu(x-\mu)+N(x)-2J(x).$$
The test for B is a real root $0<x<1$ of
$$4a_0(x)^2-2(2m-k)(b_0(x)+\lambda)=0. \tag{1}$$
Use every such root, with $u=a_0(x)/(b_0(x)+\lambda)$. This has degree eight with nonzero leading coefficient. Section 3 gives a direct penalty-axis rule for the **literal antipodal cutoff** $\lambda_{=}$ and all balanced intervals and isolated points. We set $\lambda_{=}=0$ if the balanced set is empty. Membership at zero is given by (1).

The pure costs are $(L,R)=(P,0)$. In either sharing line,
$$R=2u^2t^2,\qquad L=k-2\lambda u^2t^2,$$
where $t=1$ for B. At a tie these formulas give the full set of task costs. For an explicit sign test for any proposed interference $s$, replace $H(k,\lambda)$ in (6) by $-[H(k,\lambda)^2+(2t^2 A^2-sD^2)^2]$, and use reduction exponent 36 instead of 14 as explained in Section 6. This tests the unequal label; the other labels already give a finite list. Exchanging the feature names replaces $(I,\lambda)$ by $(1/I,\lambda/I)$ and multiplies the relabeled objective by $I$; in particular $\lambda_c(I,S)=I\lambda_c(1/I,S)$.

## 2. The six rows

Use both orders $(\alpha,\beta)=(1,I),(I,1)$, keeping track of the corresponding permutation of the features. The first in this order has the larger weight magnitude. For each order, use all three rows M, W, U of the following table. The coordinates $t,x,z$ independently run from zero to one; omit $z$ for U. Define
$$a=m+\mu t(x-\mu)+t^3J(x),\qquad b=m+2\mu t(x-\mu)+t^2N(x)-2t^3J(x).$$
The letters $a,b$ here denote moments, not network biases. For the second feature put $y=1-t+tz$ in M, and $y=(1-t)z$ in W.

| Row | $a'$ | $b'$ | $C$ |
|:--|:--|:--|:--|
| M | $mt^2+\mu t(y-\mu)+t^3J(z)$ | $mt^4+2\mu t^3(y-\mu)+t^2(y^2-2\mu y+m)-t^5[Sq(1-z)^3/3+2J(z)]$ | $(\alpha+\beta)m$ |
| W | $S(mt^2+\mu ty)+q(mt^2y+\mu ty^2/2)+q^2t^3/8$ | $S(mt^4+2\mu t^3y+t^2y^2)+q(mt^4y+\mu t^3y^2+t^2y^3/3)+q^2t^5/12$ | $(\alpha+\beta)m$ |
| U | $Vt^2$ | $V(t^4+t^2)$ | $\alpha m+\beta V$ |

Form the polynomials
$$A=\alpha a+\beta a',\qquad D=\alpha b+\beta b'+2rt^2,\qquad H(K,r)=A^2-(C-K)D. \tag{2}$$
In particular $\deg_{t,x,z}H\le14$. All coefficients are displayed above.

**Recovering every sharing minimizer.** Use the zero sets $H(k,\lambda)=0$ in these cubes with $t>0$. In the chosen order put
$$u=A/D,\quad (w_{\rm large},w_{\rm small})=(\sqrt u,-t\sqrt u),\quad b_{\rm large}=utx,$$
$$b_{\rm small}=\begin{cases}uty &\text{M or W},\\ \mu(1-ut^2+ut)&\text{U}.\end{cases} \tag{3}$$
Undo the permutation. Repeated descriptions denote the same solution. For instance M and W meet at $y=1-t$, and the U row meets M when $b_{\rm small}=ut$. The face $t=0$ is **excluded** in (3); it is used for the sign calculation. The rows allow coincident magnitudes, vanishing normalized biases, and both endpoints of every clipping interval. No rule about the number of stationary tuples is needed.

## 3. The sign expression and the surfaces

Here is an arithmetic specification of $\mathcal P(f)$ for the cube polynomials above. It involves sums, products, determinants and signs. One can use faster exact positivity certificates for particular inputs, as in Section 7.

1. Use all faces of the cube, including its interior and its vertices: in each coordinate choose $0,1$, or free. For a vertex use $f>0$ there. On a face with $n>0$ free coordinates $s_i$, restrict $f$ to that face and set $f_\epsilon=f-\epsilon\sum_i s_i^{15}/15$, with $\epsilon>0$ smaller in order than every earlier positive infinitesimal.
2. Index the basis by the $14^n$ monomials $e$ with each exponent less than 14. Compute multiplication matrices $M_g$ on this basis by multiplying by $g$ and repeatedly replacing
   $$s_i^{14}\longmapsto \epsilon^{-1}\partial_i f.$$
   Define $B(g)_{e,e'}=\operatorname{tr}(M_{gee'})$. Write $\sigma(g)$ for its signature, the positive index minus the negative index. Use $h_0=f$, $h_i=s_i(1-s_i)$ for $1\le i\le n$. The face bit is
   $$\sum_{d\in\{1,2\}^{n+1}}\sigma\left(\prod_{j=0}^n h_j^{d_j}\right)>0. \tag{4}$$
3. $\mathcal P(f)$ is the OR of the face bits. For a sign list use the coefficients of $\det(X\,\mathrm{Id}-B(g))$ in $X$, together with the vertex tests. Count sign variations ignoring zeros, first for this polynomial and then for its value at $-X$; subtract the second count from the first. This gives the signature: all eigenvalues are real, so Descartes' rule is exact for each sign. Indeed the two variation counts sum to at most the degree after stripping powers of $X$, and their lower bounds already sum to that degree.

For the coefficient signs, expand in $\epsilon$ and take the first nonzero coefficient in **increasing** exponent order, including negative exponents. If all vanish, use zero. Evaluate signs of these coefficients the same way in $\delta$ and then $\eta$ when present. For a univariate sign list **keep every coefficient** in these expansions before specializing the variable, so that degree drops are tested too. This convention also applies to signs on an adjacent interval, by Taylor expansion. Constant denominators can be cleared by positive multiples. Thus all signs are signs of explicit polynomials in the ordinary inputs. Root sorting and signs at real roots can for instance be implemented by Sturm's rule over the ordered input field. Equivalently the formulas define regions over the reals by ordered roots, without requiring a numerical representation of an arbitrary real input.

### Why the expression works

The reduction terminates by decreasing total degree. The defining relations have pairwise coprime leading monomials in a degree order. Explicitly, writing $p_i=\epsilon^{-1}\partial_i f$, the two reductions of $s_i^{14}s_j^{14}$ can both reach $p_i p_j$ by reducing the indicated remaining factor. Multiples have the same resolution, and choices involving the same variable agree. Induction on degree gives unique remainders; multiples of the relations reduce to zero by linearity. The displayed basis therefore gives the entire finite quotient, even at a degenerate critical set of the original polynomial.

For clarity, the trace formula counts **distinct** real common zeros of the perturbed derivatives, weighted by $\operatorname{sgn}g$. To see this, over the complex numbers simultaneously triangularize the commuting coordinate multiplications (take a common eigenvector and induct on the quotient). The diagonal tuples satisfy the relations. Every common zero occurs: evaluation there is a multiplicative linear functional, and if a zero were missing a polynomial interpolating 1 there and 0 on the diagonal tuples would act nilpotently, contradicting evaluation. Thus the trace form on two polynomials $v,w$ is
$$\sum_{p} m_p\,g(p)v(p)w(p),$$
where $m_p$ is a positive multiplicity. Evaluation onto the distinct points is surjective by polynomial interpolation; on real polynomials the values at conjugate points are conjugates, by averaging an interpolant with its conjugate. Each real point contributes $\operatorname{sgn}g(p)$ to the signature, and a conjugate pair contributes zero (its nonzero real form has one direction of each sign). This proves the formula including repeated roots. Dividing the sum in (4) by $2^{n+1}$ now counts the real zeros satisfying every $h_j>0$, since $(s+s^2)/2$ is the indicator of $s=1$ on $\{-1,0,1\}$.

Consequently
$$\mathcal P(f)\quad\Longleftrightarrow\quad f\text{ takes a strictly positive value on the closed cube}. \tag{5}$$
Indeed, a positive value persists under sufficiently small perturbation. A maximum of the perturbed polynomial lies in the relative interior of some face, where its free derivatives vanish, and there $f\ge f_\epsilon>0$. In the reverse direction a counted point already supplies the positive value. Signs stabilize as prescribed because the lists are finite Laurent polynomials. The argument uses ordinary sufficiently small positive parameters, in the indicated order.

At $K=k$, $H\le0$ everywhere, as proved below. The last test in Section 1 is exact because for a polynomial $H\le0$ on a compact cube,
$$\mathcal P(H+\delta[t(1-t)-\eta])\quad\Longleftrightarrow\quad H=0\text{ somewhere with }0<t<1. \tag{6}$$
A zero there works for small $\eta$ and every $\delta>0$. Conversely fix a sufficiently small $\eta>0$ and let $\delta\downarrow0$. Any limit point of positive witnesses has $H=0$ and $t(1-t)\ge\eta$. This prevents a limiting pure or balanced state from being counted as an unequal sharing tie. The same construction detects a zero in the relative interior of any face by using the product of its free-coordinate factors $s_i(1-s_i)$ after restriction.

### The full $I=1$ penalty axis, including the literal cutoff

Here is a way to list the balanced intervals **without first finding $k$**. At $I=1$ form the degree-seven polynomial
$$p(x,r)=2a_0'(x)(b_0(x)+r)-a_0(x)b_0'(x),\qquad k_x=2m-\frac{2a_0(x)^2}{b_0(x)+r}.$$
Its leading term comes from the degree-four terms of $a_0,b_0$, with nonzero coefficient. Use the following Boolean condition on its real roots:
$$0<x<1\quad\text{and}\quad \neg T(k_x,r). \tag{7}$$
A balanced minimizer is interior in $x$ (Section 4) and minimizes $k_x$, hence is such a root. Conversely $k_x$ is achievable for $0<x<1$ and (7) says nothing beats it. To detect a simultaneous unequal label at the same root use the last test in Section 1 with $k_x$ in place of $k$. If B is absent, Uneq holds precisely when $T(P,r)$ holds or the unequal test at $P$ succeeds **with $\neg T(P,r)$**. Thus all labels can also be obtained directly by input signs.

For specificity the following determinant prescription removes the root variable in (7). Collect the finitely many ordinary sign polynomials $g_j(x,r)$ in the desired Boolean condition, clearing denominators by even powers (on $0<x<1$ the denominator in $k_x$ is positive). In the univariate quotient by $p$ use the trace formula just proved, now with basis $1,x,\ldots,x^6$ and ordinary division by $p$. For each accepted sign pattern expand the product of its indicators, with $s_j=\operatorname{sgn}g_j$:
$$1-s_j^2\quad(0),\qquad (s_j^2+s_j)/2\quad(+),\qquad (s_j^2-s_j)/2\quad(-).$$
Replace each monomial $\prod s_j^{d_j}$ by $\sigma(\prod g_j^{d_j})$, including $\sigma(1)$ for the constant. The sum counts accepted distinct roots; test it for positivity. This introduces matrices of order seven and yields a sign list in $r$ for fixed $S$. Repeated roots cause no difficulty. The same construction works with the parameter $S$ left symbolic.

Sort the nonnegative roots up to $P$ of this list and the other desired label lists, adjoining $0,P$. Test every point and one interior point of every intervening interval. Each label is constant on each open interval by construction. Beyond $P$ the pure labels prevail. The largest included point for B is $\lambda_{=}$; if the list for B is empty use the convention in Section 1. The balanced set is closed: use the compact balanced chart $t=1$, $x=z\in[0,1]$ and continuity of $k$ from the compact formula below. This determines the last balanced penalty even when membership is disconnected. For $I\ne1$ the B set is empty, and the sharing cutoff and its tie test already specify the whole axis. In particular the prescription does not depend on a conjectured number or ordering of crossings.

## 4. Why the charts exhaust all minimizers

### Existence and the coordinate kernel

For $a>0$, direct integration with the break at $X=-z/a$ gives
$$\phi_a(z)=\mathbb E[(X-(aX+z)_+)^2]=
\begin{cases}
z^2-q(1-a)z+m(1-a)^2,&z\ge0,\\
m(1-a)^2-q(1-a)z+qz^2+q(1+a)z^3/(3a^2),&-a\le z\le0,\\
m,&z\le-a.
\end{cases}$$
Then $h(a,d,b)=\mathbb E_Y\phi_a(b+dY)$. The pieces glue with continuous first derivatives for $a>0$. In the middle $\phi'_a(z)=q(a+z)[a(a-1)+(a+1)z]/a^2$, where the prime denotes $z$ differentiation. Thus the unique minimum is at
$$z_*=\begin{cases}\mu(1-a),&0<a\le1,\\ -a(a-1)/(a+1),&a>1.\end{cases}$$
The function decreases strictly from $-a$ to $z_*$, increases strictly thereafter, and has minimum $(1-a)^2V$ for $a\le1$.

For $w_i=0$ the dropped coordinate has loss $V+((b_i)_+-\mu)^2$. The other can have zero loss precisely at $w_j^2=1,b_j=0$, by agreeing with $X$ on its continuous component. These give the pure lines of the table; dropping both costs $(1+I)V>P$. For existence, on $F\le P$ each coordinate loss is at most $V<m$. For $a>1$ the predictor at $z_*$ is active on an interval of length $2/(a+1)$, so $\inf_z\phi_a(z)\ge m-2q/(a+1)$. This bounds both weights. With those bounded, sufficiently negative biases give $m$, and large positive biases give unbounded loss. Continuity now makes this nonempty sublevel compact. The bounds are uniform in $\lambda\ge0$.

### Opposite signs

A mixed predictor which is affine everywhere on both coordinates has loss at least
$$V\big[(1-u)^2+uv+I(uv+(1-v)^2)\big],\qquad u=w_1^2,\ v=w_2^2,$$
by taking variances. For $I\le1$, subtracting $IV$ leaves the lower bound
$$V\big[(1-I)((1-u)^2+uv)+I(u+v-1)^2\big].$$
Use feature exchange for $I>1$. Thus a fully affine mixed predictor loses strictly to pure storage unless $I=1,\lambda=0$. Even there a strict improvement over $P$ exists: take $(w_1,w_2)=(1,-t)$, $(b_1,b_2)=(\mu t,\mu(1-t^2+t))$ for small $t>0$. The affine loss is $V(1+t^4)$; ReLU reduces this by at least $Sq(1-\mu)^3t^2/3$ from $X=0$, $Y>\mu$ in the first coordinate. Clipping never increases squared error against a nonnegative target.

It suffices now to compare the signs when a same-sign optimum would clip. Fix $a,c>0$, abbreviate $\phi=\phi_a$, and suppose $b$ minimizes
$$h(a,c,b)=S\phi(b)+(q/c)\int_b^{b+c}\phi(s)\,ds.$$
It obeys $S\phi'(b)+(q/c)(\phi(b+c)-\phi(b))=0$. At $b\ge z_*$ the derivative is positive. A dead interval costs $m$ and is excluded at a global minimum. If $b\le-a$ the stationarity equation then gives $\phi(b+c)=m$ on the increasing branch. Reversing the interval, i.e. taking $h(a,-c,b+c)$, preserves value but has bias derivative $S\phi'(b+c)>0$, allowing strict improvement.

Otherwise $-a<b<z_*$ and $\phi(b+c)>\phi(b)$. Choose $d\in(z_*,b+c)$ with $\phi(d)=\phi(b)$. We claim
$$\phi(d+s)\ge\phi(b-s)\quad(s\ge0),$$
strict for $s>0$ if $b<0$. In fact, $\phi''$ on $(-a,0)$ increases from $-2q/a$ to $2q$, then jumps to 2, and to the left of $-a$ it is zero. On the right of $z_*$ the curvature is positive and dominates every curvature to the left, wherever defined. On the left and right inverse branches $l(y),r(y)$ between the minimum value and $m$, the difference $\phi'(r(y))^2-\phi'(l(y))^2$ starts at zero and has piecewise derivative $2[\phi''(r(y))-\phi''(l(y))]\ge0$. Hence $\phi'(d)+\phi'(b)\ge0$. The claimed difference starts at zero with this initial derivative and has nonnegative piecewise second derivative; the latter is strictly positive for small positive $s$ if $b<0$. This proves the claim, including across the knots by continuity of first derivatives. In $h(a,-c,d)$ the atom matches, the overlap $[b,d]$ cancels and the remaining integrals compare by the claim on $[0,b+c-d]$. Flipping one weight and choosing these two biases therefore improves strictly if either same-sign coordinate clips. If neither clips, the affine argument applies. Thus all mixed global minimizers have negative product.

### Bias and magnitude restrictions

Write $g(a,c,b)=h(a,-c,b)$ for $c>0$. Then
$$g_b=S\phi_a'(b)+(q/c)[\phi_a(b)-\phi_a(b-c)].$$
This is strictly negative on $(-a,z_*]$. To the right it increases strictly because $\phi_a'$ is strictly increasing and positive there and $\phi_a'(b-c)<\phi_a'(b)$. More explicitly the piecewise derivative is $S\phi_a''(b)+(q/c)[\phi_a'(b)-\phi_a'(b-c)]>0$ and $g_b$ is continuous. Dead biases cost $m$, and $g_b$ is eventually positive. Thus there is exactly one minimizing bias $b_*>z_*$. It satisfies $b_*\ge c$ iff $(1+S)c\le q(1-a)$, by the sign of $g_b$ at $c$; then $b_*=\mu(1-a+c)$. At the optimum $\phi_a(b_*)<\phi_a(b_*-c)$; unimodality puts the whole interval below its left endpoint value except possibly at that endpoint or a plateau. Consequently
$$g_c=\frac q{c^2}\int_{b_*-c}^{b_*}[\phi_a(b_*-c)-\phi_a(s)]\,ds>0.$$

Both optimal biases are strictly positive. For $a\le1$ this follows from $b_*>z_*$. If $a>1$ and $b_*\le0$, set $s=(cY-b_*)/a\ge0$. Direct differentiation under the integral, or integration of the displayed kernel, gives at this bias
$$2ag_a+cg_c+(b_*-a)g_b=\frac{qa(a-1)}3\,\mathbb E[(1-s)_+^3]>0.$$
Indeed for $s<1$ integrate $2a(2X-s-1)((a-1)X-as)$ over $[s,1]$ with density $q$; the atom at $X=0$ contributes zero. The $Y=0$ term is strict because $b_*>-a$. But $g_b=0$, and differentiating $F$ in the log magnitude of this weight gives its positive importance times $2ag_a+cg_c$, plus the other importance times $cg_c$ of the other coordinate and $4\lambda c^2$. This cannot vanish. This also shows why the two biases cannot be discarded at the outset.

At equal magnitude $a=c$ both biases agree by uniqueness. A tilt multiplying the weights by $e^{s/2},e^{-s/2}$ leaves $c$ fixed and requires $(1-I)a g_a=0$. For $I\ne1$ this would force $g_a=0$, contradicting stationarity in scale since $g_c>0$. Thus B requires $I=1$.

Order the magnitudes and write $a_{\rm large}=u$, $a_{\rm small}=ut^2$, $c=ut$ with $0<t\le1$. If the larger feature has $b_*\ge c$, so does the smaller by the criterion above. That is the excluded affine case. Hence $0<b_{\rm large}<c$ and $b_{\rm large}-c>-u$. For the smaller feature either $b_{\rm small}\ge c$ (U) or $0<b_{\rm small}<c$, and $y=b_{\rm small}/c$ lies in $[1-t,1]$ (M) or $[0,1-t]$ (W). This proves exhaustion, including the boundary $y=1-t$.

## 5. The polynomial reduction and proof of the phase rule

For the first feature write the output as $uG$ with $G=(X+t(x-Y))_+$. Then $a=\mathbb E[XG]$, $b=\mathbb E[G^2]$. For the second feature, by exchange of the random variables use $G'=(t^2X+t(y-Y))_+$ and the corresponding two moments $a',b'$ in M and W.

Here are the integrations giving the rows. For $(dX+t(y-Y))_+$, with $d>0$, $0\le y\le1$ and $t(1-y)\le d$, start with the affine moments
$$dm+\mu t(y-\mu),\qquad d^2m+2d\mu t(y-\mu)+t^2(y^2-2\mu y+m).$$
At $Y>y$ put $h=t(Y-y)$. On the continuous part integrate over $0<X<h/d$: the correction to the first moment is $q h^3/(6d^2)$, and to the second is $-q h^3/(3d)$, plus $-S h^2$ from the atom. Integrating in $Y$ gives corrections $t^3J(y)/d^2$ and $-2t^3J(y)/d-Sqt^2(1-y)^3/3$. Use $d=1,y=x$ for the first feature and $d=t^2,y=1-t+tz$ for M. For W, condition on $X$, so $s=tX+y\in[0,1]$. The conditional first and second moments of $G'$ are $t(Ss+qs^2/2)$ and $t^2(Ss^2+qs^3/3)$. Multiplying the first by $X$ and integrating both, using $\mathbb E X^3=q/4$, gives W. The formulas extend at $t=0$ by continuity.

For U use the **affine** second predictor with its best intercept $\mu(1-ut^2+ut)$. Its risk is $V[(1-ut^2)^2+u^2t^2]$. We deliberately allow this expression on the whole square. If the predictor goes negative, applying ReLU decreases loss, strictly when $b_{\rm small}<ut$ and $t,u>0$ (use the atom $X=0$ and an interval of $Y$). Therefore the affine row never underestimates the achievable cost at those weights and bias. Every actual minimizing U case is represented exactly. Conversely if this row achieves the global value, clipping must leave its value unchanged. This removes the potential scale-dependent domain constraint in U.

Each row has objective
$$C-2uA+u^2D=C-A^2/D+D(u-A/D)^2.$$
Here $A,D>0$ even at $t=0$: the first moments $a,b$ are strictly positive from $Y=0$, $X>0$. Thus positive scale is solved exactly. At $t=0$ the reduced value is $\beta m$ in M and W, and $\beta V$ in U. These values are at least $P$, and one order in U gives $P$. Together with existence, exhaustion, and the affine comparison, this proves that the least reduced value on the six **closed** cubes equals the global minimum, and all positive-$t$ equalities give exactly (3). In particular $k$ is continuous in the parameters by compactness. At $t=1$ both biases agree and are strictly between $0$ and $u$, so the M calculation is precisely (1).

By (2) and (5), $T(K,r)$ says exactly that the global minimum at penalty $r$ is strictly less than $K$. Thus it switches once as a function of $K$, with the endpoint assigned to false. As a function of $r\ge0$, $T(P,r)$ is an initial segment, open relative to the half-line: each mixed point beating $P$ continues to do so for a small increase in penalty and for every decrease. At a penalty strictly above the endpoint there cannot be a mixed tie, since a smaller penalty above that endpoint would beat $P$. Section 6 proves the endpoint is strictly below $P$. A switch must be a root of a nonzero member of the specified sign list because the signs are constant between successive roots. This proves both ordered-root rules, the label tests by (6), and all equality cases. No assumption about isolated stationary points enters the argument.

## 6. The pure face, transition costs and analytic regions

### A strict bound and the limiting face

First a mixed point always loses strictly to pure at $r=P$. Indeed, for $0<a\le1$ the kernel bound gives $h(a,d,b)>(1-a)^2 V$ for $d\ne0$ since $b+dY$ is nonconstant. Put $u=w_1^2,v=w_2^2>0$. Divide the objective by $\min(1,I)$, and bound both coordinate coefficients below by 1. If $u,v\le1$, the result is strictly greater than
$$V[(1-u)^2+(1-v)^2+2uv]=V[1+(u+v-1)^2].$$
If $u>1\ge v$, the second loss and penalty suffice since $(1-v)^2+2uv\ge1+v^2$; interchange the features for the other order. If $u,v>1$ the penalty alone suffices.

Pointwise strictness needs a uniform argument near $t=0$. At $K=P$ the possible contacts there are exactly U with $\beta V=P$. In this row set $a_* =\alpha m$, $l=\alpha\mu(x-\mu)$, $n=\alpha N(x)$, $j=\alpha J(x)$, $v=\beta V$. Direct expansion gives
$$\frac{H(P,r)}{t^2}= l^2+a_*(v-n-2r)+t[4a_*j+2l(v+tj)]+t^2[(v+tj)^2-a_*v]. \tag{8}$$
The right side includes the continuous value at $t=0$, namely $a_*[P-\alpha Q(x)-2r]$, where
$$Q(x)=N(x)-\frac{\mu^2}{m}(x-\mu)^2=qV+\frac q4(x-\mu)^2+S(Sx^2+qx^3/3)>0.$$
At $r=P$ this is strictly negative. Hence after division in just those U rows, all the tests at $P$ use polynomials strictly negative on their entire compact cubes. They stay negative for penalties sufficiently near $P$, establishing
$$0\le\lambda_c(I,S)< P.$$

The minimum of $Q$ on $[0,1]$ has the explicit form
$$B_*=2-7q/2+2q^2,\qquad x_* =\frac{\sqrt{B_*^2+S q^3}-B_*}{2Sq},\qquad C_*=Q(x_*).$$
Indeed $Q'=Sqx^2+B_*x-q^2/4$, $B_*=2(q-7/8)^2+15/32>0$, and $Q'$ changes sign between $0$ and $\mu$. In particular
$$V-C_*> V-Q(\mu)=Sq(1+S)^3/24>0.$$
The exact threshold supplied by the limiting pure face is
$$r_0=\max\{0,(P-\max(1,I)C_*)/2\}\le\lambda_c. \tag{9}$$
For a smaller nonnegative penalty (8) is positive for small $t>0$ at $x=x_*$. In particular $\lambda_c(1,S)>0$ at every allowed sparsity. The multiplier $\max(1,I)$ matters when feature 2 is more important.

These formulas also partition the $(I,S)$ base of the sharing surface by signs:

* $\neg T(P,0)$: cutoff zero. At zero use the tie tests of Section 1.
* $T(P,0)$ and $\neg T(P,r_0)$: cutoff $r_0>0$ exactly. Use the same tie tests there.
* $T(P,r_0)$: cutoff strictly above $r_0$, given by the ordered root of Section 1. It has a positive-$t$ tie. In fact if there were none, (8) and strict negativity of all other rows would give a compact strict margin at this cutoff, contradicting the switch.

This handles the possibility of an interior contact at precisely the limiting threshold. The limit calculation alone would not decide that event.

### Task cost at the transition

For $\lambda_c>0$ let $R_*$ be the largest interference among the cutoff minimizers, including the pure ones. It is attained by compactness. For an ordered-root calculation of $R_*$ one can use the same sign formula: on each cube use
$$\mathcal P\big(H(P,\lambda_c)+\delta[2t^2 A^2-sD^2-\eta]\big)$$
with $D$ at $r=\lambda_c$. For this optional calculation use exponent $d=20$ in place of 14 and $d+1$ in place of 15, since $\deg D\le9$ and $\deg A\le7$. The argument of (6) gives the strict test $R_*>s$ for $s\ge0$ after taking the OR. Its first false endpoint is the desired number.

For any choice of minimizers at $\lambda<\lambda_c$, comparison with a cutoff minimizer of interference $R_*$ gives
$$0\le L_\lambda+\lambda_cR_\lambda-P\le(\lambda_c-\lambda)(R_\lambda-R_*).$$
Every cluster point as $\lambda\uparrow\lambda_c$ minimizes at the cutoff, so $R_\lambda\to R_*$ and $L_\lambda\to P-\lambda_cR_*$. On the pure side the costs are $0$ interference and $P$ task loss. The transition therefore has jumps $R_*$ and $\lambda_cR_*$ exactly when the mixed tie test succeeds. Otherwise the two costs approach the pure values continuously.

### An explicit pure region

Write $i=\min(I,1/I)$. For every $S$ one has pure storage at **all** nonnegative penalties, with no mixed ties, if
$$i< Sq^2/(64 V).$$
To see this, normalize to weights of importance $1,i$ by exchange and division. Consider a hypothetical mixed minimizer. Put $a=w_{\rm strong}^2$, $v=w_{\rm weak}^2$, $c=\sqrt{av}$. If $a\le1/2$, the strong loss exceeds $V/4$, which suffices since $Sq^2/64<V/4$ (use $V\ge q/12$). Otherwise condition on the strong input $X\ge1/2$. Its prediction at $Y=0$ differs from its prediction at $Y\ge1/2$ by at least $\min(c/2,1/4)$ since the bias is positive. Bounding conditional squared error by conditional variance from below and using two independent copies of $Y$ gives strong loss at least $(Sq^2/4)\min(c^2/4,1/16)$. For $c\ge1/2$ this exceeds $iV$. For $c<1/2$ it exceeds $Sq^2v/32$, whereas the weighted weak-feature improvement is at most $2iVv$ by the kernel bound for $v\le1$ and nonnegativity otherwise. Both contradict optimality.

## 7. Exact checks on the equal-importance plane

The following examples distinguish the two cutoffs and both kinds of pure transition. They also give small certificates independent of the general trace-matrix construction.

**A balanced winner, an unequal interval and a continuous exit.** Set $I=1,S=1/2$. Define
$$r_b=\frac{2692705}{1073086464},\qquad K_b=\frac{16115453}{200212480},\qquad r_a=\frac{117}{5000}.$$
At $r_b$ the unique optimum up to simultaneous sign is B with $u=2729/3055$, $x=1/8$ and $k=K_b$. Yet
$$\lambda_{=}\in[r_b,r_a),\qquad \lambda_c=\frac{5/48-Q((\sqrt{10}-3)/2)}2>r_a.$$
Throughout $[r_a,\lambda_c)$ every optimizer has unequal magnitudes, and at $\lambda_c$ the two pure configurations win without a mixed tie.

Here are details of the certificates. Write $f=-H$ and in U at $K=P$ write $g=f/(mt^2)$ using (8). The supplied `verify_o51.cpp` uses rational arithmetic. Its complete tests for these conclusions are:

| Polynomial and box | Strict leaves | Local leaves |
|:--|--:|--:|
| $f(P,r_a)$, M | 30 | 0 |
| $f(P,r_a)$, W | 3 | 0 |
| $g(t,x;r_a)$, U, $x\ge1/8$ | 1 | 0 |
| $[g(t,x;r_a)-g(0,x;r_a)]/t$, U, $x\le1/8$ | 1 | 0 |
| $f(K_b,r_b)$, M | 56 | 4 |
| $f(K_b,r_b)$, W | 6 | 0 |
| $f(K_b,r_b)$, U | 1 | 0 |

On each initial box rescale to the unit cube. In each variable replace monomial coefficients $c_i$ of degree at most $n$ by Bernstein coefficients $\sum_{i\le j} c_i\binom ji/\binom ni$ at $j=0,\ldots,n$. This is the binomial expansion of the same polynomial in the nonnegative basis $\binom nj x^j(1-x)^{n-j}$, whose sum is 1. All coefficients positive certifies strict positivity. Otherwise bisect cyclically in the coordinates at the midpoint via repeated adjacent averaging. The local leaves for M lie within max-norm radius $1/128$ of $(1,1/8,1/8)$. Translating to that center, the constant and linear coefficients vanish. With $c_e$ the translated coefficients, subtract $\sum_{|e|\ge3}|c_e|(1/128)^{|e|-2}$ times the squared Euclidean norm from the quadratic part. The three leading principal minors are positive, so this lower bound gives strict positivity except at the center. This procedure covers each initial box, including its entire boundary.

The last three rows of the certificate and $K_b<P$ give the asserted balanced winner. The first two exclude every M or W winner for $r\ge r_a$, since $f$ increases there with $r$ for $t>0$. Thus B is excluded, and closedness gives the strict bound on $\lambda_{=}$. In U, $g(0,x;r)=Q(x)-V+2r$ and the divided difference in the fourth test is independent of $r$. Since $2r_a<V-Q(1/12)$, (9) is strictly above $r_a$. At $r_0$ the third and fourth tests give $g>0$ for every $t>0$. Thus $r_0=\lambda_c$ with no mixed tie, proving all the statements.

**A jump with coexistence.** Take $I=1,S=3/4$. At $x=1/8$, $r=1/28$, one has
$$4a_0(x)^2-2(2m-V)(b_0(x)+r)=\frac{3176423239}{4329327034368}>0.$$
For instance $m=1/12$, $V=13/192$, $a_0=m+(7/8)^4/384$, $b_0=m+V-(7/8)^3/16-(7/8)^4/192$, which gives the strict inequality by substitution. Since $1/28>V/2\ge r_0$, this forces $\lambda_c>r_0$ and hence coexistence of both pure configurations and a mixed optimizer at the exact ordered-root cutoff. The jump in Section 6 is positive.

## Verification scope

`O51.lean` checks 32 named algebraic results, including the kernel junctions, conditional inequalities, bias identity, tilt obstruction, large-penalty comparison, scale elimination, row sign equivalence, and the factorization and boundary polynomial in (8). The analytic arguments, exhaustive sign construction and phase theorem are proved in this note. `verify_o51.cpp` supplies the rational box certificates for the $S=1/2$ example and checks the $S=3/4$ witness. Neither a floating-point optimizer nor a sampled phase plot enters the proof.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#65](https://github.com/Math-for-AI-Safety/MAIS/issues/65) (`@nuodeng33`, 2026-12-10): MAIS-O51: a pure-storage region strictly below the weighted variance bound (candidate-solution).
