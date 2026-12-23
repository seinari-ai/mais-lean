# MAIS-O49: Exact wiring costs by single-axis spectra and a pointwise recovery test

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Problem 5.9, MAIS-A4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O49.md) asks for an exact value and a pointwise comparison. The answer below is a finite real-root formula. The sizes of the polynomial lists depend on the integer dimensions. It works at transition parameters and in cases where recovery makes an infimum unattained.

* Equations (1)–(4) give the unconstrained wiring cost. They require spectra of **one hidden coordinate** and a finite allocation table. The number of features on an axis is an output, with every multiplicity allowed. The construction also tests if some optimal axis carries three or more features.
* Equations (5)–(7) give an exact sign-and-root test for both recovery frontiers. It integrates the code optimum before comparing dictionaries, even with deficient rank and ties. The root prescription in §4 specifies the elimination step without an optimization oracle.
* Section 5 evaluates a family in closed form. With two interpreter atoms, a small positive coherence budget strictly beats every single-wire design even though the zero-coherence and single-wire infima agree. The opposite strict ranking occurs at other parameters.

The conjectured two costs were already undercut in [issue 60](https://github.com/Math-for-AI-Safety/MAIS/issues/60); see also M. Xu, [*Clipped projections in bottleneck ReLU reconstruction*](https://doi.org/10.5281/zenodo.25295373), for the high-sparsity paired case. We do not assume a paired optimum. The finite-dimensional interpreter in [issue 62](https://github.com/Math-for-AI-Safety/MAIS/issues/62) is a related use of polynomial tests for a fixed source. Here the source itself varies and arbitrary dimensions are allowed.

## 1. A box formula

Write $q=1-S$, $\mu=q/2$, $v=q/3-\mu^2$. Each $X_i$ independently has law $(1-q)\delta_0+q\,\mathrm{Unif}[0,1]$. For a row $a$ let $N=\{j:a_j\ne0\}$. Define $U(a,b)=\mathbb E[(a\cdot X+b)_+^2]$. The following finite expression uses the convention of empty products and sums:

$$U(a,b)=\sum_{J\subseteq N}\frac{2q^{|J|}S^{|N|-|J|}}{(|J|+2)!\prod_{j\in J}a_j}\sum_{B\subseteq J}(-1)^{|J|-|B|}\Big(b+\sum_{j\in B}a_j\Big)_+^{|J|+2}.\tag{1}$$

Condition on the uniform coordinates $J$. Integrating a positive power of the positive part with respect to $x_j$ takes the difference between its two endpoint primitives, increasing the exponent by one and dividing by the new exponent and by $a_j$. This works for either sign. It proves (1).

For $G=W^\top W$, the contribution of row $i$ to the task loss is

$$q/3+U(G_{i\cdot},b_i)-\partial_{a_i}U(G_{i\cdot},b_i).\tag{2}$$

The derivative equals $2\mathbb E[X_i(a\cdot X+b)_+]$ by bounded differentiation locally in the parameters. If $G_{ii}>0$, differentiate (1) holding the other entries fixed, **before** substituting the Gram row. If $G_{ii}=0$ the row vanishes; use $v+((b_i)_+-\mu)^2$. Its minimum $v$ is the dropped-feature cost. These instructions give piecewise rational expressions, including at zero coefficients.

### Attainment for one-wire storage

A useful truncation works for every number of features. Conditional on the other inputs, a diagonal entry $d\ge1$ and any intercept cost at least

$$D(d)=\frac{q}{3}\left(\frac{d-1}{d+1}\right)^2.$$

Indeed the best clipping point $t$ for $[d(X_i-t)]_+$ lies in $[0,1]$: a negative $t$ overpredicts even more than $t=0$, and $t\ge1$ is constant zero. For $0\le t\le1$ the zero atom costs zero. Integrating on the uniform component, the excess over $D(d)$ is

$$\frac{q d(d+2-(d+1)t)((d+1)t-d+1)^2}{3(d+1)^2}.$$

Thus $t=(d-1)/(d+1)$ attains the bound. If $D(d)>v$, removing column $i$ and predicting $\mu$ strictly improves the loss: freeze $X_i$ at a value for which the other outputs' combined conditional risk is at most its mean and absorb the corresponding cross terms into their biases. The new column is zero. This preserves the wiring constraint. Iteration bounds every squared norm by $(1+\sqrt{1-3q/4})/(1-\sqrt{1-3q/4})=:D_*$. Biases may then be confined to $[-1-mD_*,1+mD_*]$ by clipping, since targets lie in $[0,1]$. The bounded parameter set is closed and the risk continuous, so a minimum exists. This deletion argument will not be needed under recovery.

## 2. The single-axis spectrum and the value of $Q$

Construct lists $C_r$ for $0\le r\le m$. Put $C_0=\{0\}$. For $r>0$, use variables $u\in\mathbb R^r$, $\beta\in\mathbb R^r$ with $u^\top u=1$ and all $u_i\ne0$. Define

$$ B=\sum_i U(u_i u,\beta_i),\qquad A=\frac12\sum_i\partial_{a_i}U(u_i u,\beta_i),\qquad H=A^2/B.$$

Use the guards $A>0$, $B>0$. The list $C_r$ consists of the real numbers $z$ from the following root system:

$$\begin{aligned}
 z&=H-r\mu^2,\\
 \partial_{\beta_i}H&=0\quad(1\le i\le r),\\
 u_i\partial_{u_j}H-u_j\partial_{u_i}H&=0\quad(i<j).
\end{aligned}\tag{3}$$

Generate the polynomial systems directly from (1), splitting positive parts by signs and clearing nonzero denominators. The expressions are $C^1$ on the specified domain, including the clipping walls: the differentiated nonconstant terms in (1) have powers at least two, and the empty-set term has zero $a_i$ derivative. Use §4 to retain the $z$ coordinates, with all other variables eliminated. This list is finite even for nonisolated stationary points. Indeed, decompose the guarded solutions into finitely many piecewise smoothly path-connected cells as in §4. Along any smooth arc the derivative of $H$ vanishes by (3) and $u^\top u=1$. So $z$ is constant on each cell. For example $C_1$ contains the maximal saving $v$ from storing one feature exactly.

Define $F_0(j)=0$ for $0\le j\le m$, and compute

$$F_{k+1}(j)=\max_{0\le r\le j,\ z\in C_r}\{z+F_k(j-r)\},\qquad \boxed{\ Q_{m,n,S}=mv-F_n(m)\ }.\tag{4}$$

**Proof.** Distinct occupied axes have disjoint feature sets and no cross terms. For one occupied axis of size $r$, write the row weights as $\sqrt t\,u$ and biases as $t\beta$, with $t>0$. Its loss is

$$rq/3-2tA+t^2 B=rv-(H-r\mu^2)+B(t-A/B)^2.$$

In a global minimum no occupied axis has $A=0$: this would cost at least $rq/3>rv$, and dropping its features would improve it. Thus $B>0$ too. Optimizing the scale gives $t=A/B$; varying the nonzero row and biases now forces exactly the stationarity conditions in (3). Conversely every listed saving is feasible by scaling back this way. Unspent columns cost $v$ each. The table considers every allocation with at most $j$ columns on $k$ axes, proving (4). Recording the maximizing predecessors, or carrying a bit indicating whether an $r\ge3$ was used, tests the multiplicity question including ties. No ranking of geometries is assumed.

In particular for each fixed $(m,n)$ this formula gives a finite piecewise algebraic function of $S$. It can be evaluated by sign tests and real-root ordering at the supplied $S$, or with $S$ as the first free coordinate of a cell decomposition. The formula specifies the roots rather than enumerating all connected parameter intervals.

## 3. A pointwise comparison with recovery

Fix dictionary size $d\ge1$, $\alpha>0$, $0<\varepsilon<1$, and put $\tau=\alpha/2$. For given $W,D$ let $y=Wx$ and constrain every dictionary column to have norm at most one. The exact interpreter cost is the expectation of the minimum over nonnegative $a$ of $\|y-Da\|^2+2\tau\sum a_j$.

**Code regions.** Enumerate subsets $I\subseteq[d]$ with $|I|\le n$ and $\det(D_I^\top D_I)>0$, including the empty set with determinant one. On each use

$$a_I=(D_I^\top D_I)^{-1}(D_I^\top y-\tau\mathbf1),\quad a_{I^c}=0,\quad a_I\ge0,\quad D^\top(y-Da)\le\tau\mathbf1.\tag{5}$$

These tests suffice: the change to another feasible code $b$ costs $\|D(b-a)\|^2+2\sum_j(b_j-a_j)(\tau-D_j^\top(y-Da))\ge0$. Conversely a minimizer exists by coercivity. Coordinate perturbations give the slack inequalities and equality on its positive support. If that support is dependent, any kernel vector there has coordinate sum zero by the equalities and $\tau>0$. Step along a nonzero such vector until a coefficient vanishes, preserving fit and cost. Repetition yields (5). Thus every input is covered. On ties use the first valid subset in a fixed order.

**Integration.** For each of the $2^m$ masks of uniform coordinates set the others to zero. On the cube of dimension $j$ left by the mask, (5) gives affine inequalities in the inputs and a quadratic cost on each branch. Compute the integral by these finite instructions:

1. For the last input variable, split by signs of its coefficients in the affine tests. Zero coefficients give tests on the other inputs. The nonzero ones give affine roots in that variable; include endpoints zero and one.
2. Split the other inputs by all pairwise comparisons of these roots and the tests independent of the last variable. On each resulting sign choice, integrate the selected polynomial between consecutive distinct roots inside $[0,1]$ by endpoint primitives. Boundaries in the integrated variable have measure zero. Identically zero tests retain their equality branch.
3. Repeat with the affine comparisons on the preceding variables. With zero variables evaluate the designated branch directly. Multiply each mask integral by $q^j S^{m-j}$ and add.

This produces a guarded rational expression $J(W,D)$ in the parameters. Each division uses a nonzero guard; weak, strict and equality branches are all available. The zero-dimensional mask is a point mass, not a discarded boundary. The same method applies to singular $W$: it integrates in input coordinates before any projection to activations.

**Matching and the global test.** Let $M(W,D)$ be the disjunction over all injections from the nonzero columns of $W$ into $[d]$, using on each assigned pair $w,e$ the tests $\|e\|^2>0$, $w^\top e>0$, $(w^\top e)^2\ge (1-\varepsilon)^2\|w\|^2\|e\|^2$. An empty source passes. Write $\mathcal D$ for the product of the closed unit balls. Form the polynomial predicate

$$\mathcal R(W)=\neg\exists D\in\mathcal D:\ \neg M(W,D)\ \land\ \neg\exists E\in\mathcal D:\ J(W,E)<J(W,D).\tag{6}$$

The optimum over $D$ exists: on the input cube the zero code bounds the sum of coefficients of an optimizer by $\sup_x\|Wx\|^2/(2\tau)$, so a common compact code set suffices for continuity. Consequently (6) is precisely the all-optimizers predicate, even when a bad optimizer ties a good one.

For a real variable $s$ make two tests, using (2) for $L$:

$$\begin{aligned}
 A_Q(s)&=\exists W,b:\ \mathcal R(W)\land L(W,b)<s\land \bigwedge_i\|W_i\|_0\le k_0,\\
 A_P(s)&=\exists W,b:\ \mathcal R(W)\land L(W,b)<s\land \bigwedge_{i<j}G_{ij}^2\le c^2G_{ii}G_{jj}.
\end{aligned}\tag{7}$$

Use $0\le c\le1$ and nonnegative integer $k_0$. The support tests are finite disjunctions over permitted row sets per column. Both tests are true above $mv$ by $W=0$ and false below zero. Evaluate them on the **same ordered root stack in $s$** by §4. Each answer is exactly the lower endpoint of its first true open interval, since the strict sublevel set is $(\inf L,\infty)$. The earlier endpoint is the lower frontier; equal endpoints mean equality. Equivalently $Q^{\rm rec}<P^{\rm rec}$ iff a cell has truth values $(1,0)$, and the reverse iff some cell has $(0,1)$. This gives the requested pointwise comparison for arbitrary parameters, including strict budget thresholds and unattained infima. Keeping $S,\alpha,\varepsilon,c$ free ahead of $s$ gives the full comparison partition for given integer dimensions.

## 4. Specification of the root operation

Here is an intentionally large projection rule so that the formulas require no genericity assumptions. Work with finite polynomial sign tests, splitting rational expressions by denominator signs. Retain free coordinates first, then quantified variables from outermost to innermost. To project out the last variable:

* Include the coefficients of every input polynomial in that variable. For every subset of the input family and every possible truncation of each chosen polynomial to a degree between zero and its degree, form the product $T$ of the truncations. Include all minors of the Sylvester matrix of $T$ and $T'$ at the corresponding product degree, for positive product degree. Here the prime means last-variable derivative.
* Recurse on the resulting finite family in one fewer variable. Lift over each connected base cell by taking the ordered distinct real roots of the product of the nonzero specialized polynomials. Include each section and each intervening open interval, including unbounded intervals. Evaluate the signs at a sample in each cell. Quantifiers are resolved from the last stack upward by disjunction or conjunction over its finitely many children.

To see why this works, the coefficient tests fix degrees, including which polynomials vanish identically on a fiber. The actual product is among the truncations tested. The rank of its Sylvester matrix is constant, hence so is $\deg\gcd(T,T')$: the kernel of $(A,B)\mapsto AT+BT'$ with $\deg A<\deg T'$, $\deg B<\deg T$ consists of multiples of $(T'/g,-T/g)$ of multiplier degree below $\deg g$ for $g=\gcd(T,T')$. Thus the number of distinct complex roots is constant. Near any base point, disjoint small disks about those roots each retain their total multiplicity by continuous dependence of polynomial roots. Each disk must still have exactly one distinct root. A real root stays real by conjugation; incidence with each factor and multiplicity are locally constant. Real roots therefore give continuous ordered sections, and all signs are constant on each section and open sector. A section of multiplicity $l$ follows a simple root of $T^{(l-1)}$, so over piecewise smooth base paths it is piecewise smooth by the implicit function theorem. Sectors can be traversed using midpoints or unit offsets at an infinite end. Starting in one variable this proves the path property used in (3), and verifies the projection rule including lower-dimensional cells. Univariate real roots can be ordered by ordinary real-root isolation. As usual exact real parameters mean ordered-field sign tests on the inputs; for real algebraic data this is an algorithm over algebraic numbers.

## 5. Two strict rankings and an unattained frontier

The following evaluations illustrate the comparison without large polynomial lists.

### Every positive coherence allowance beats one wire in a family

Take $n\ge2$, $m\ge2n$, $d=2$, $0<q<1$, $0<\eta\le\sqrt q/4$, $\tau=\sqrt{2+\eta}$, and $1-1/\sqrt2<\varepsilon<1$. Then

$$\boxed{\ Q^{\rm rec}(1)=P^{\rm rec}(0)=(m-2)v+\frac{2q}{3}\left(\frac{\eta}{4+\eta}\right)^2,\qquad P^{\rm rec}(c)<Q^{\rm rec}(1)\quad(0<c\le1).\ }\tag{8}$$

Both infima on the equality line are unattained. For $k_0\ge2$ one also has $Q^{\rm rec}(k_0)=P^{\rm rec}(1)$ here, since recovery allows at most two nonzero columns and their span can be rotated onto two axes. Such rotations preserve recovery by rotating the dictionary as well.

**Lower bound.** There are at most two stored features by injectivity. With fewer than two, the dropped features already cost at least $(m-1)v$. Write $B_*=2q(\eta/(4+\eta))^2/3$. We have $B_*<q\eta^2/24\le q^2/384$, and $v\ge q/12$. With two stored features, one-wire storage makes them collinear or orthogonal.

Collinear storage costs more than $B_*$ on the pair. If either squared norm is at most $1/2$, conditional on the other input, the residual as a function of the uniform target increases with slope at least $1/2$. Its variance is at least $1/48$ by the independent-copy formula, giving risk at least $q/48$. Otherwise the absolute cross slope exceeds $1/2$. On the event both inputs are uniform, fix the first target in $[1/2,1]$ and compare nuisance values $x$ and $x+1/2$ for $0\le x\le1/2$. If both errors were less than $1/8$ in absolute value, both outputs would be positive and differ by less than $1/4$, impossible. Integration gives at least $q^2/256$.

For orthogonal columns of squared norms $d_1,d_2$, recovery requires $d_1+d_2>\tau^2$. Otherwise the zero dictionary is optimal: all inputs have norm at most $\tau$, so the zero code passes (5) for all dictionaries. Put $e_i=(d_i-1)_+$. The pair risk is at least $q\sum_i (e_i/(2+e_i))^2/3$. Since $e_1+e_2>\eta$, monotonicity permits decreasing the $e_i$ to sum to $\eta$, strictly lowering this bound. Convexity of $f(e)=(e/(2+e))^2$ on $[0,\eta]$ then gives the strict lower bound $B_*$.

**Recovery near a corner.** Consider two independent column vectors $w_1,w_2$ with nonnegative inner product. Suppose their Gram matrix tends to $d_0 I$, where $d_0=1+\eta/2$, while $y_*=w_1+w_2$ satisfies $\|y_*\|>\tau$. Then every optimal two-atom dictionary recovers both columns sufficiently close to this limit. To prove it, each atom must be used in some optimal code. Otherwise the other atom suffices everywhere. There is an open set in the input square with $\|y\|>\tau$; choose an interior point there off the other atom's ray. Adding $y/\|y\|$ in the unused slot strictly improves the value at this point: among all reconstructions $z$, the lower bound $\|y-z\|^2+2\tau\|z\|$ has the unique minimizer $(1-\tau/\|y\|)y$. The added atom attains it and the old ray cannot. By continuity the improvement persists on a positive-probability open set.

For an atom used at some $y$, let $r=y-Da$ be the residual and $e$ the normalized atom. Then $e^\top r\ge\tau$, and $r^\top Da=\tau\sum a_j$. Thus $\|r\|\ge\tau$ and $\|y\|^2\ge\|r\|^2+\|y-r\|^2$. Nonnegative Gram entries give $\|y_*\|^2\ge\|y\|^2+\|y_*-y\|^2$. Also $\|\tau e-r\|^2\le\|r\|^2-\tau^2$. Consequently $\|\tau e-y_*\|\le3\sqrt{\|y_*\|^2-\tau^2}$. Each normalized atom has inner product tending uniformly to $1/\sqrt2$ with **both** normalized columns, giving the matching.

**Attaining the limit and beating it.** First take orthogonal columns with squared norms $d_0+h$, $h\downarrow0$, and the optimal scalar biases from §1. The corner argument applies and the pair risk tends to $B_*$. This proves the equality and nonattainment in (8). Now use the Gram matrix with both diagonal entries $d_0-h+h^2$ and cross entry $h>0$. It has $\|y_*\|^2=\tau^2+2h^2$ and coherence tending to zero. Keep the scalar bias $-d_0(d_0-1)/(d_0+1)$ on both rows. The derivative of pair risk at $h=0$ is $-2D'(d_0)<0$. Indeed the threshold lies strictly inside the uniform component, so differentiation under the integral is valid by a bounded difference quotient. The cross derivative is the bias derivative times the independent nuisance mean and vanishes by scalar optimality. The diagonal derivative is $D'(d_0)$ by the chain rule since the bias derivative vanishes. Every sufficiently small positive $h$ improves the risk and gives recovery by the corner argument. This proves (8).

### The opposite ranking

Take $m=2,n=1,d=2,\alpha=1,S=9/10,\varepsilon=2/5$. For $c<1$ at most one column survives; a unit column is recovered since its optimal positive atom is forced by samples above $1/2$, so $P^{\rm rec}(c)=v$. For one wire take $W=(1,-1)$. Samples above $1/2$ and below $-1/2$ force both unit signs in every optimal dictionary: together they attain the pointwise radial lower bound from the corner argument, and a missing sign gives strict excess on its interval. With zero task biases the two errors have magnitude $\min(X_1,X_2)$. Thus $Q^{\rm rec}(1)\le q^2/3<v$. The ordering genuinely depends on the parameters.

## Verification and provenance

`Wiring.lean` checks the scale identity, finite allocation recurrence, strict-sublevel comparison, code optimality certificate, scalar clipping bound, convex comparison and strict-gap arithmetic, and the derivative-to-improvement implication. The finite root construction, population integrations, attainment and geometric arguments are proved above. 
