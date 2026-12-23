# MAIS-O37: all atoms wake up together, but the phase can be a tie

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Can two global optima of the same population problem tell different stories about splitting? Take two equally likely disjoint features, two columns, no co-occurrence and $\lambda=\cos(\tau/2)$. The possible counts in the two enlarged caps and their exterior are **exactly** $(2,0,0),(1,1,0),(0,2,0)$. Raise either probability by any amount at the expense of the other and both columns go to the more likely cap.

Here is a set-valued phase diagram for [MAIS-O37](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O37.md). Section 1 gives the live count in closed form. Sections 2–3 give explicit regions and the sharp large-width excess exponent. Sections 4–6 give the general count and boundary formulas, including on ties. They apply at every $n\ge3$, $M\ge1$, $0<4\tau<\theta\le\pi$, $\lambda>0$ and every point of the probability simplex. We use the penalized objective of MAIS-A3, not its different exact-representation objective at zero.

The general formulas use limits. More precisely, for each input we give a sequence of finite calculations on numbers, with binary outputs **eventually equal** to the exact answers. There is no fitting, search over unknown population minimizers or generic-position assumption. The sequence can be very expensive. Its stabilization index is not supplied; this is a limit formula, not a finite-time decision algorithm.

## 1. How many live columns?

Write $v_1,v_2$ for the unit centers. The independent $g_i$ are surface-uniform within angle $\tau$ of $v_i$. The datum $y$ is $g_1,g_2,g_1+g_2$ with probabilities $a,b,c$. Put

```math
R_{12}=2\cos(\theta/2-\tau),\qquad
L=(a+b)(1-\lambda)_++c(R_{12}-\lambda)_+.
```

**Live-count rule.** Every optimum has zero live columns if $L=0$, and exactly $M$ live columns if $L>0$. In the latter case even deleting a single column and reoptimizing the codes strictly raises the cost. In particular the columns are distinct.

Indeed the largest supported pair norm is $R_{12}$ by the angular triangle inequality, with equality by moving each center toward the other on a common shortest arc. Every relative neighborhood of this configuration has positive measure. Thus $L>0$ means $\Pr(\|y\|>\lambda)>0$. If $\|y\|\le\lambda$, subtract the cost at zero from that at code $z\ge0$ for a dictionary $U=(u_i)$:

```math
\tfrac12\|Uz\|^2+\sum_i z_i(\lambda-u_i\cdot y).
```

Both terms are nonnegative. Equality requires $Uz=0$, whence the sum equals $\lambda\sum_i z_i$ and $z=0$.

Now fix any finite dictionary, even the empty one. Minimizing codes exist since zero costs at most $2$ and $\lambda\sum_i z_i\le 2$ at an optimum. This compact restriction also makes the minimized cost continuous in the datum and dictionary, so population optima exist. Almost surely $y$ avoids the finitely many column lines: for a pair, condition on $g_2$ and intersect translates of these lines with the sphere of $g_1$.

Pick a support point above threshold off those lines. For an optimal code let $r=y-Uz$. Differentiation in each positive coordinate gives $u_i\cdot r=\lambda$ for all active columns. If $\|r\|\le\lambda$, every active column must equal $r/\lambda$. This would put $y$ on a column line, or give $y=r$ below or at threshold if the code vanishes. Consequently $\|r\|>\lambda$. Appending $r/\|r\|$ with coefficient $\|r\|-\lambda$ saves $(\|r\|-\lambda)^2/2$. By continuity the same appended column gives a strict saving on a neighborhood of positive probability, and elsewhere it can always be ignored.

So the optimal cost strictly decreases at every finite width. Deleting a dead column would preserve the cost almost surely. Deleting one of two identical columns would preserve it everywhere. Both contradict strict decrease. This proves the rule for the question's existential definition of liveness, regardless of code ties.

## 2. Three regions one can read off by hand

Let $C_i$ denote the **closed** angle-$2\tau$ cap at $v_i$. They are disjoint. Write $(i,j,k)$ for the numbers of live columns in $C_1,C_2$ and outside both.

We will use a localization fact. If $\|y\|\le\sqrt2\lambda$, then every active column satisfies $u_i\cdot y>\lambda$. Indeed $\|r\|\le\|y\|$ by comparison with zero. For any two active columns $u,v$,

```math
0\le\|\lambda(u+v)-r\|^2
=\|r\|^2-2\lambda^2+2\lambda^2 u\cdot v,
```

so their inner product is nonnegative. Hence $u_i\cdot y=\lambda+\sum_j z_j u_i\cdot u_j\ge\lambda+z_i$. Dropping the nonnegative active cross terms in the cost also bounds the improvement over zero by

```math
\sum_i \tfrac12(u_i\cdot y-\lambda)_+^2. \tag{1}
```

**Splitting and the tie.** Suppose $c=0$ and $\lambda=\cos\alpha$ with $0<\alpha\le\tau/M$. The possible counts are

* $(M,0,0)$ for $a>b$;
* $(0,M,0)$ for $b>a$;
* all $(i,M-i,0)$, $0\le i\le M$, for $a=b$.

For a singleton, a term of (1) is supported on the open radius-$\alpha$ patch about its column. A patch meeting a data cap in positive measure has its center strictly within $2\tau$ of that cap center. It cannot meet both. Its contribution is at most the corresponding probability times $G$, the integral of the term over its full patch divided by the area of a data cap. Rotation invariance makes $G>0$ independent of the center.

The upper bound $M\max(a,b)G$ is attained: along a diameter of the heavier cap, place centers at signed angles $-\tau+\alpha,-\tau+3\alpha,\ldots,-\tau+(2M-1)\alpha$. The patches lie in the data cap and have disjoint interiors. The best single-column code attains (1) pointwise. At equal weights the construction works for any allocation. Every maximizer must attain each individual bound, which proves necessity. This proves the opening example.

**Recovery, also with co-occurrence.** At $M=2$, $a=b=1/2$, $c=0$, $\lambda=\cos\tau$, the unique optimal unordered dictionary is $\{v_1,v_2\}$. In fact (1) applies with $\alpha=\tau$; to attain the individual bound each patch must fill a whole cap up to null sets, forcing equality of centers. Two copies of one center are excluded by Section 1. The two centers achieve the bound. There is an open relative neighborhood with count $(1,1,0)$, including $c>0$: otherwise a sequence of optimizers outside the two required cap interiors has a subsequential limit violating uniqueness. Joint continuity in the parameters follows also from the chart in Section 4.

**Merging.** Suppose $c>0$ and

```math
\max\{R_{12}/\sqrt2,\ R_{12}\cos(\theta/2-2\tau)\}\le\lambda<R_{12},
\qquad a+b=0\ \text{or}\ \lambda\ge1.
```

Then the count is $(0,0,M)$. For $u\in C_1$ at angle $\beta$ from $v_1$, one has

```math
u\cdot(g_1+g_2)\le \cos((\beta-\tau)_+)+\cos(\theta-\beta-\tau)
\le \cos\tau+\cos(\theta-3\tau)=R_{12}\cos(\theta/2-2\tau).
```

The middle expression increases up to $2\tau$: on $[\tau,2\tau]$ it equals $R_{12}\cos(\theta/2-\beta)$. The same bound holds in $C_2$. Localization excludes either cap; the singletons have zero codes. All columns are live by Section 1.

## 3. What does increasing width buy?

For every fixed input with $L>0$, set $d=n-1$ and let $f_M$ be the minimum population cost. Then

```math
f_M-\mathbb E\big[\tfrac12\|y\|^2-\tfrac12(\|y\|-\lambda)_+^2\big]
=\Theta(M^{-2/d}). \tag{2}
```

This includes the pair distribution. Joint coding changes the local loss but cannot improve the exponent.

For $t=\|y\|>\lambda$, $w=y/t$, subtract the displayed ideal cost from the cost of any code. The difference is exactly

```math
\tfrac12\|(t-\lambda)w-Uz\|^2+\lambda\sum_i z_i(1-u_i\cdot w).
```

A nearest column with coefficient $t-\lambda$ gives excess $t(t-\lambda)\min_i\|w-u_i\|^2/2$. An $M$-point net of covering radius $O(M^{-1/d})$ exists: a maximal separated set covers, and its disjoint half-radius balls have areas bounded below by a constant times radius to the power $d$. These area bounds and the corresponding upper bounds follow by integrating $\sin^{d-1}s$ in polar angle. This proves the upper bound; at or below threshold zero attains the ideal.

Fix $\eta>0$ such that $t\ge\lambda+\eta$ has probability $p>0$. On this event, either $\sum_i z_i<\eta/2$ and the first term is at least $\eta^2/8$, or the second is at least $\lambda\eta\min_i\|w-u_i\|^2/4$. The probability of this event with $w$ in any radius-$h$ ball is $O(h^d)$ uniformly in the center. For pairs, condition on $g_2$ and use $g_1=2(w\cdot g_2)w-g_2$, a $4$-Lipschitz map of the sphere; a singleton has the cap area bound directly. Thus for $h=\gamma M^{-1/d}$ with $\gamma>0$ small enough, at least $p/2$ of the law lies on the event outside every column ball. This proves the lower bound.

## 4. The count formula at arbitrary parameters

The rest of the diagram has many possible ties. We give the input-to-bit formulas first, then a finite arithmetic evaluation of each stage. An extra slack variable will distinguish an atom on a closed cap rim from an exterior atom arbitrarily close to the rim.

Use coordinates $p=(x,q,\lambda,a,b)$ where $x=\cos\theta$, $q=\cos\tau$, $c=1-a-b$, and set $v_1=e_1$, $v_2=xe_1+\sqrt{1-x^2}e_2$, $D=2q^2-1$. Rotations preserve the law. Use a compact semialgebraic parameter patch $P$ containing the input in its relative neighborhood in the allowed domain. For example impose

```math
-1\le x\le 8q^4-8q^2+1-\epsilon,\quad
1/\sqrt2+\epsilon\le q\le1-\epsilon,\quad
\epsilon\le\lambda\le1/\epsilon,\quad a,b\ge0,\quad a+b\le1
```

with any sufficiently small positive dyadic $\epsilon$ giving strict slack in all the artificial bounds. This retains the faces $x=-1$ and $abc=0$. All closures below are relative to $P$ and give the correct local answer at the input.

**A common integration cube.** Write $B=\{h\in\mathbb R^d:\|h\|\le1\}$ and $s=\sqrt{1-q^2}$. Parameterize cap $i$ by

```math
G_i(h)=\sqrt{1-s^2\|h\|^2}\,v_i+sT_i h,\qquad W(h)=(1-s^2\|h\|^2)^{-1/2},
```

where $T_i$ is a tangent orthonormal frame: take $e_2,\ldots,e_n$ for the first, and $-\sqrt{1-x^2}e_1+xe_2,e_3,\ldots,e_n$ for the second. The area Jacobian is $s^d W$, by differentiating the graph of the first coordinate. Put $A=\int_B W$. For $l(y,U)=\min_{z\in[0,2/\epsilon]^M}(\|y-Uz\|^2/2+\lambda\sum_i z_i)$ define

```math
F(p,U)=A^{-2}\int_{B^2} W(h)W(k)\big[a\,l(G_1(h),U)+b\,l(G_2(k),U)
+c\,l(G_1(h)+G_2(k),U)\big]\,dh\,dk. \tag{3}
```

This is the specified population objective by independence and the bound on optimal code mass. It is continuous on the compact parameter and dictionary domain by uniform continuity of the integrands.

**Scalar tests.** Index all triples $r=(i,j,k)$ of nonnegative integers summing to $M$, and add $r=\mathbf0$. Use $f(p)=\min_U F(p,U)$ with unit columns. For $0<t\le1$, assign the first $i$ column labels to $C_1$, the next $j$ to $C_2$, and the last $k$ to the exterior. Form $B_r(p,U,t)$ by summing these penalties, one per column:

* label $h=1,2$: $(D-u\cdot v_h)_+$;
* exterior: $(u\cdot v_1-D+t)_++(u\cdot v_2-D+t)_+$.

Compute

```math
H_{\mathbf0}(p,t)=L(p),\qquad
H_r(p,t)=(t-L(p))_++\min_U\{F(p,U)+B_r(p,U,t)\}-f(p)\quad (r\ne\mathbf0). \tag{4}
```

All $H_r$ are continuous, nonnegative and nondecreasing in $t$. The required set of triples is

```math
\boxed{\quad \{r:\ H_r(p,1/m)=0\ \text{for all sufficiently large integers }m\}.\quad} \tag{5}
```

Indeed a zero at any positive slack requires the minimum to attain both the unconstrained value and zero penalty. Conversely permute the columns of a realizing dictionary, then take slack below $L$ and every strictly positive exterior margin. This is where compactness, the liveness rule and the closed-rim convention enter. Testing (4) at $t=0$ instead would allow spurious exterior columns on a rim.

The following two sections remove the minimizations and the exact-zero tests from the evaluation. They also locate the boundaries even when a count disappears at its limiting parameters.

## 5. A distance formula for every phase boundary

A phase is any Boolean condition on the counts in (5). For example recovery is possible if some returned triple has $i=j=1$; require $k=0$ too for pure recovery. Splitting is possible if some triple has $\max(i,j)\ge2$, and merging if some triple has $k\ge1$. Negating the possibility of a violating triple tests necessity. Thus a mixed pattern or a tie need not be forced into a single label.

Use clipped distances $d_C(p)=\min(1,\operatorname{dist}(p,C))$, with $d_\emptyset=1$. The zero set of a clipped distance is the closure. For any nonnegative continuous $h$ on $P$, the basic operation is

```math
Z(h)(p)=\lim_{m\to\infty}\min\left(1,\min_{z\in P}\{\|p-z\|+m h(z)\}\right). \tag{6}
```

It gives the clipped distance to $\{h=0\}$. The upper bound follows by testing a zero; if the limit is less than one, a convergent subsequence of minimizers has $h(z)\to0$, proving the reverse bound. The convergence is uniform in $p$ by the common Lipschitz bound or compact monotone convergence.

Put the phase in disjunctive normal form. For a clause let $I$ be the required triples and $J$ the forbidden ones. It specifies

```math
S=\left(\bigcup_{m\ge1} A_m\right)\setminus N,\qquad N=\bigcup_{m\ge1} K_m,
\quad A_m=\bigcap_{r\in I}\{H_r(\cdot,1/m)=0\},\quad
K_m=\bigcup_{r\in J}\{H_r(\cdot,1/m)=0\}.
```

Both compact families increase. Use (6) with the sum for $A_m$ and the minimum for $K_m$, taking the empty intersection to be $P$ and the empty union to be empty. Define an operation on compact sets by distances:

```math
\begin{aligned}
D_N(C)&=\bigcap_{m\ge1}\overline{C\setminus K_m},\\
d_{D_N(C)}&=\lim_{m\to\infty}\lim_{h\to\infty}
Z\big(d_C+(1/h-d_{K_m})_+\big).
\end{aligned} \tag{7}
```

The inner sets increase to $C\setminus K_m$; the resulting closures decrease with $m$. The distance formula follows by compactness, including when the intersection is empty. Limits of distances here and below are uniform on $P$ by the common Lipschitz bound.

**Boundary rule.** The distance to the closure of the clause is

```math
\boxed{\qquad d_{\overline S}=\lim_{m\to\infty}d_{D_N^{\,6}(A_m)}.\qquad} \tag{8}
```

Take the minimum over clauses to get $d_{\overline{\mathcal P}}$ for a phase $\mathcal P$. Its boundary is given by

```math
d_{\overline{\mathcal P}}(p)+d_{\overline{P\setminus\mathcal P}}(p)=0. \tag{9}
```

For the interface of two specified behaviors use their two closure distances. In particular the formulas locate changes in the entire set of attainable triples, including lower-dimensional ties, not just changes observed on open regions.

**Why six iterations suffice.** We use two standard results about tame real functions. By Cluckers–Miller's integration theorem, integrals of globally subanalytic integrands over globally subanalytic domains, when finite, are constructible (sums of products of globally subanalytic functions and logarithms of positive such functions). Use the theorem on (3) before dividing by $A^2$, extending by zero outside the balls. Each integrand is semialgebraic: the code minimum has a semialgebraic graph by real quantifier elimination. Thus (3), (4) and their zero sets are definable in the o-minimal structure $\mathbb R_{\mathrm{an},\exp}$. So are all families in (6)–(8): the indices can range over all reals $\ge1$, since monotonicity gives the same sets and limits. Definability is preserved by closure, distance, extrema and real limits. We use the standard dimension consequence of cell decomposition: a definable subset nowhere dense in a definable set has strictly smaller dimension than that set when the latter is nonempty.

For any compact definable $C\subset P$ we have

```math
D_N^{\,6}(C)=\overline{C\setminus N}.
```

Every iteration keeps $C\setminus N$ and is closed. On the open complement $V=P\setminus\overline{C\setminus N}$, the current set $E$ intersected with $V$ is covered by the countably many relatively closed $K_m\cap E\cap V$. The union of their relative interiors is dense in $E\cap V$: apply the Baire theorem to any nonempty relatively open piece of this locally compact space. Each such interior disappears at the next iteration, since $V$ is open. The next set is relatively closed there, hence nowhere dense. Its dimension drops at every nonempty step, starting at most at five. Six steps leave nothing there. Taking the increasing union over $A_m$ gives (8).

A single deletion in (7) could leave points covered by $N$ whose covering slacks shrink to zero nearby. The dimension argument is what lets the rule handle forbidden triples and hence true boundaries. It also shows the diagram is tame: for fixed $n,M$ there is a finite definable cell partition with constant answer on each cell. The same global definability follows on the whole parameter domain by taking $2/\lambda$ as code bound in (3). In particular every straight parameter segment in these coordinates has finitely many changes, with a uniform bound for fixed $n,M$ by cell decomposition.

## 6. Finite calculations giving the exact bits in the limit

Here is a single-index rule. It uses real arithmetic and order on the input coordinates; the cosines can equivalently be supplied as coordinates. At each index there are finitely many evaluations and comparisons. We spell out how to handle the strict margins, all inner limits and integration errors, since simply taking a fine grid of fitted dictionaries need not detect a tie.

Let $T(k)$ be the height-$k$ tower of twos for integer $k\ge1$, starting at $T(1)=2$. At stage $j$ use the list

```math
j,\ T(j),\ T(T(j)),\ldots
```

as needed, in order of nesting, with an outer limit getting the smaller index. Siblings can reuse an index. The following rules apply.

1. **Count bits.** For each $r$ use the first index $m=j$ for the slack in (5), and the second index $h=T(j)$ for the comparison $H_r(p,1/m)<1/h$. Approximate the left side to absolute error $1/(4h)$ as described below.
2. **Boundary bits.** Compare the left side of (9) with $1/j$. Replace each limit in (6)–(8), from outside inward, by the next index from the list. Keep the finite minima and arithmetic inside the formulas. Approximate the resulting expression to absolute error $1/(4j)$. The same procedure applies to an interface.
3. **Evaluate the finite expressions.** The remaining functions use compact minima, the integrals in (3), and continuous arithmetic. To any specified positive error these can be replaced by finite evaluations as follows. For the cube $[-1,1]^d$ integrate on mesh boxes wholly in $B$ and bound boundary boxes by their volumes times a uniform bound on the integrand. Use the product rule for the two balls. Mesh refinement drives the total boundary volume to zero, since spheres have zero volume. Bound variation on the interior boxes by uniform continuity of the semialgebraic integrands on their compact domains, including all parameter and column inputs. These bounds can be obtained by testing dyadic candidates using real closed field elimination. The normalization $A$ is bounded below by the volume of any fixed cube of positive volume inside $B$. Dividing therefore preserves arbitrarily small uniform errors.

   After this substitution the finite expressions are semialgebraic. A minimum over a compact semialgebraic set can be evaluated by elimination or approximated by a finite net with a modulus obtained the same way: bisect the ambient box, retain boxes meeting the set, and take a sample point in each intersection. Minima, maxima, clipping and positive parts propagate uniform errors with factor one in the maximum norm. For sums add the errors; for a multiplier $m$ multiply the error by $m$. Thus choose quadrature accuracy by propagating the requested error backwards down the finite tree. These instructions also cover the inner code minimum. They use known semialgebraic domains, not a population optimization subroutine.

**Why the bits stabilize.** We include the scale argument. A theorem of van den Dries–Miller says every unary function definable in $\mathbb R_{\mathrm{an},\exp}$ is eventually bounded in magnitude by a fixed iterate of the exponential (real parameters are allowed). In particular it is eventually smaller than $T(j)$ at integer $j$. We need its following multivariable consequence.

*Scale lemma.* For a definable predicate of $l$ real variables, if it holds for all sufficiently large $s_1$, then all sufficiently large $s_2$ depending on $s_1$, and so on in nested order, it eventually holds along $s_1=j$, $s_{i+1}=T(s_i)$.

To prove it, first show by induction that the absolute value of any everywhere defined definable function of $l$ variables at these arguments is eventually less than $T(s_l)$. The unary case was just stated. In a cylindrical cell decomposition for continuity choose the top interval on the first axis, then the top strip above it on every successive axis. The earlier tuple lies eventually in the resulting open base cell $U$ by the induction bound applied to the lower endpoint functions, extended by zero elsewhere. The final strip can be restricted to $y>g(z)$ over $z\in U$ with $g$ finite continuous and definable. For large $y$ take the maximum of the absolute value of the function at $(z,y)$ over

```math
z\in U,\quad \|z\|\le y,\quad \operatorname{dist}(z,U^c)\ge1/y,\quad g(z)\le y-1,
```

omitting the distance condition when $U^c$ is empty and using maximum zero on the empty set. This is a compact part of the strip at each $y$, so the maximum is a finite definable unary function. It eventually bounds our value there: apply the induction hypothesis to the norm, reciprocal boundary distance and $g+1$ on the earlier tuple. The unary result finishes the induction. Finally each successive eventual threshold for a definable predicate can itself be chosen definably (take one plus the infimum of valid nonnegative thresholds where they exist). The bound just proved dominates these thresholds at the next index. This proves the lemma.

For the count test, a present triple has $H=0$ for all sufficiently large $m$, and an absent one has $H>0$ at every $m$. In the second case $H>2/h$ for all sufficiently large $h$ depending on $m$. The scale lemma gives the asserted answer even after the error in rule 1.

For the boundary test the formulas with real indices before numerical approximation are definable. Each successive distance limit converges uniformly on $P$ for fixed preceding indices. Thus the whole nested expression converges in the indicated iterated order, including through compact minima: the error of a minimum is at most the uniform error of its argument. More explicitly, for any fixed positive target accuracy replace the outer limits first within half the allowance and then the next layer within half the remaining allowance after accounting for the now fixed multipliers; continue down the finite tree. Each layer works for all sufficiently large values of its index given the preceding ones. If the exact distance sum is zero, the resulting expression is eventually below $1/(2j)$ in this nested sense. If positive, it is eventually above $2/j$. The scale lemma transfers both statements to the displayed list, so the finite evaluations with their $1/(4j)$ error give exactly the boundary bit for all sufficiently large $j$. There are finitely many triples and clauses at fixed width, so all requested bits stabilize together.

### References

* R. Cluckers and D. J. Miller, [Stability under integration of sums of products of real globally subanalytic functions and their logarithms](https://arxiv.org/abs/0911.4373), Theorem 1.3.
* L. van den Dries and C. Miller, [On the real exponential field with restricted analytic functions](https://doi.org/10.1007/BF02758635), with [erratum](https://doi.org/10.1007/BF02762093).
* L. van den Dries, *Tame Topology and O-minimal Structures*, Cambridge University Press, 1998, chapters 3–4 (cells and dimension).
