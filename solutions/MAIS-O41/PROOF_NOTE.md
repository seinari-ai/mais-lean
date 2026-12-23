# MAIS-O41 · The sharp two-feature phase diagram

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Problem 5.1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O41.md) asks for all population optima of the two-atom nonnegative lasso, and their transitions as solo firing increases. We give an exact algebraic root prescription, including coexistence and zero-probability faces. There are two different boundaries: a change in **code support** and a change in **recovery**. For a live optimal pair the sharp recovery error is itself the sharp strength of a merge. A two-active code can still correspond to two merged atoms.

**Prior work.** Joan Gonzalvez's [candidate solution in issue 15](https://github.com/Math-for-AI-Safety/MAIS/issues/15) gives the four support families, their objectives, a local activation test and numerical continuation on one slice. We use those families. Below we prove localization including the long way around the circle, eliminate continuous minimizations, prove the global order of the phases, compute both boundaries, and certify discontinuity on that slice. The support activation test alone can put the global boundary in the wrong place.

## 1. Result

Write $t=\theta/2\in(0,\pi/2)$, $R=2\cos t$, and $e_s=(\cos s,\sin s)$ in the feature plane. The three observations are $v_1=e_{-t}, v_2=e_t$ and $v_1+v_2=Re_0$ with probabilities $a,b,c$ summing to one. For unit atoms $u_1,u_2$ in any dimension $n\ge2$, the cost on $w$ is

$$
\ell(w)=\min_{z_i\ge0}\ \tfrac12\|w-z_1u_1-z_2u_2\|^2+\lambda(z_1+z_2),\qquad \lambda>0.
$$

We minimize its expectation. A live atom gets positive weight in some optimal code of a positive-probability observation. A dictionary $\varepsilon$-recovers if its atoms can be matched to the features with both inner products at least $1-\varepsilon$. A live $u$ is an $(\varepsilon,\delta)$-merge if both inner products with the features are at most $1-\delta$ and $\|u-\alpha v_1-\beta v_2\|\le\varepsilon$ for some $\alpha,\beta\ge\delta$.

**Faces.** Mark the positive-probability rays whose observation norm is strictly greater than $\lambda$. If at most two rays are marked, the entire answer is *include each marked unit ray, fill the free slots arbitrarily*. An atom is live exactly when it is on a marked ray. This includes duplicate atoms. If the bisector is marked, the sharp merge strength is $1-\cos t$; otherwise there is no merge. For the recovery error of any such pair use

$$
1-\max_{\pi\in S_2}\min_{i=1,2} \langle v_i,u_{\pi(i)}\rangle. \tag{1}
$$

With no marked ray the range of that error is $[0,2]$, attained from the true pair to $(-v_1,-v_1)$. With one marked ray $u$, the range is $[1-\max_i\langle u,v_i\rangle,\ 1-\min\{\min_i\langle u,v_i\rangle,-\cos t\}]$. We justify these endpoints below. Compare errors with the requested $0\le\varepsilon<1$.

**Three marked rays.** Now $abc>0$ and $\lambda<\min(1,R)$. Every optimum, up to permutation, has the form

$$
(e_{-x},e_y),\quad 0\le x,y\le t,\quad x+y>0.
$$

Put $p=t-x$, $q=t-y$. The single number

$$
 d=1-\cos(\max(p,q)) \tag{2}
$$

is the least recovery error and the greatest possible merge strength, taking zero for absence. In particular recovery holds exactly for $\varepsilon\ge d$ and a merge exists exactly for $0<\delta\le d$, even at distance tolerance zero. For $d>0$ a disjoint witness is $\varepsilon=d/2,\ \delta=d$. Merging and approximate recovery can overlap at other tolerances. Sections 3 and 5 specify the whole minimizing set and the minimum and maximum of $d$ by real polynomial roots. Thus all, some and none are distinguished, including at ties.

**Order theorem.** Hold $c,t,\lambda$ fixed; $A=1-c$, $a=A-b$. Use $0\le b\le A/2$ and reflect the diagram for $A/2\le b\le A$. At the midpoint include both reflections. In the three-ray regime, extended to $b=0$ by the face rule, the order is:

1. **One active for the sum** (right absorption, $p=0$), on an initial closed interval $[0,\beta]$ with $\beta>0$.
2. **Both active for the sum** ($p,q>0$), between the first interval and exact recovery.
3. **Exact recovery** ($p=q=0$), on a terminal closed interval $[\gamma,A/2]$ if present. It is absent for $\lambda<R\cos t$.

These intervals indicate existence. Below $\beta$ all optima are of the first type; strictly above $\gamma$ all are of the last type. At endpoints keep all tied solutions. The middle can be empty and either outside phase can extend to the midpoint. In particular the one-active phase never returns. Section 5 gives root formulas for $\beta,\gamma$ and the full partition at arbitrary tolerances. No monotonicity of individual stationary branches is needed.

## 2. Geometry of all minimizers

For $r=\|w\|$, $s=z_1+z_2$, the pointwise cost is at least $\frac12(r-s)_+^2+\lambda s$. For $r\le\lambda$ the zero code uniquely minimizes; for $r>\lambda$ equality at the radial minimum requires $s=r-\lambda$ and every used atom on the observation ray. This proves the faces rule. In the one-ray case, with correlations $d_i=\langle u,v_i\rangle$, the best possible bottleneck is $\max d_i$, by filling the free slot with the other feature. For the worst bottleneck write the free correlations as $f_i$. The bottleneck is at least $\min\{\min d_i,\max f_i\}\ge\min\{\min d_i,-\cos t\}$ by averaging $f_i$. The free atom $-e_0$ realizes $-\cos t$ when $\min d_i\ge-\cos t$; otherwise take $-v_j$ for the feature $j$ of smaller $d_j$. Continuity and connectedness give the ranges.

With three marked rays both atoms must be needed. If every sample can be coded with one fixed atom, moving the other to an unrepresented solo ray strictly improves. In particular equal atoms are impossible. Project each atom onto the plane, normalize its projection, and multiply its coefficients by the projection length, using a zero coefficient for zero projection. This decreases squared residuals weakly and decreases the penalty strictly for a used out-of-plane atom. Thus both atoms lie in the plane.

For a residual $r_w=w-\sum z_j u_j$ the code conditions are $u_j\cdot r_w\le\lambda$, with equality on positive coefficients. These are necessary by varying one coefficient and sufficient by expanding the square. Holding the optimal codes fixed at an optimum, every angular derivative of the average cost is zero. If every observation uses at most one atom, each needed atom points along a positive weighted sum of observations: the tangent component of $\sum_w \Pr(w) z_j(w)w$ vanishes and the radial component is positive. This puts both in $[-t,t]$ and handles antipodal atoms, which cannot be used together since $\lambda>0$.

Otherwise choose lifts $\alpha<\beta'<\alpha+\pi$ of the atom angles around a doubly coded observation of angle $\phi\in[-t,t]$. This is possible because a double code has residual $\lambda(u_1+u_2)/(1+u_1\cdot u_2)$, so the observation lies strictly between the two rays on their short arc. In particular $\alpha\in(-\pi-t,t)$ and $\beta'\in(-t,t+\pi)$. The derivative with respect to $\alpha$ of a double-coded cost at fixed code is $-\lambda z_1\tan((\beta'-\alpha)/2)<0$. For a sole positive left coefficient it is $-z_1\|w\|\sin(\arg w-\alpha)$, with $\cos(\arg w-\alpha)>0$.

Suppose $\alpha<-t$. For stationarity some sole-left observation must have positive derivative, hence $\arg w-\alpha>3\pi/2$. It must be $v_2$, since $-\alpha<\pi+t<3\pi/2$. Consequently $\alpha<t-3\pi/2<-\pi$ and $-t<\beta'<0$. The sum uses the right atom or neither: it is outside the short arc and the left correlation is negative. Replace the pair by $(e_{-t},e_{-\beta'})$. This attains the radial bound for $v_1$, preserves the available right-only cost for the sum, and strictly improves $v_2$: its new angular error $t+\beta'$ is smaller than the old $2\pi+\alpha-t>\pi+\beta'-t>t+\beta'$. This contradiction handles the wrap-around case. Reflection excludes $\beta'>t$.

Inside the wedge the left solo can use the left atom or neither: it cannot be strictly between the atoms, and its larger correlation is on the left. The right solo obeys the reflected rule. If both atoms lie strictly to the left of zero, the right one must be used by the sum or the right solo; each of these uses it alone when active, and rotating it right strictly improves. Reflection proves the stated localization.

For a left atom at displacement $p$ the two coefficients on the true rays are $\sin(2t-p)/\sin(2t)$ and $\sin p/\sin(2t)$. Both are at least $1-\cos p$ because $\sin(2t-p)\ge\sin p$ and $0\le p\le\pi/2$. Its closest feature has correlation $\cos p$. This gives its sharp merge strength regardless of the distance tolerance. The reflected statement and the ordered matching give (2).

## 3. Explicit candidate equations

Define

$$
 h(s)=\tfrac12[(1-\lambda)^2-(\cos s-\lambda)_+^2],\quad
 g_x=R\cos x-\lambda,\quad \rho=\cos(x+y),\quad H=(x+y)/2.
$$

Subtract the solo radial costs and the zero-code cost for the sum. The resulting objective is

$$
 J=a h(p)+b h(q)-cG(p,q),\qquad
 G=\max_{z_1,z_2\ge0}\left(g_x z_1+g_y z_2-\tfrac12(z_1^2+2\rho z_1z_2+z_2^2)\right). \tag{3}
$$

The following list specifies $G$ without a maximization, and the extra equations select the candidates. Use original angles, not constraints on a clipped wedge, for stationarity: rotating an atom either way is allowed.

* **Zero:** $g_x,g_y\le0$, $G=0$. Keep $x=y=t$ alone since both solos have positive weight.
* **Right:** $g_y>0$, $g_x\le\rho g_y$, $G=g_y^2/2$. Keep $x=t$ and
  $$ b h'(q)=cR\sin y\,g_y. \tag{4} $$
  Moving the unused left atom to $v_1$ cannot hurt the other observations; the left solo must attain its radial bound. Here $h'(q)=(\cos q-\lambda)_+\sin q$, so (4) includes the case $y=0$. Reflect for **left**.
* **Both:** put $z_1=(g_x-\rho g_y)/(1-\rho^2)$, $z_2=(g_y-\rho g_x)/(1-\rho^2)$. Require $z_i>0$. Equivalently $R\sin y,R\sin x>\lambda\tan H$. Then
  $$G=\tfrac12(g_x z_1+g_y z_2)=R^2/2-\lambda R\frac{\cos((x-y)/2)}{\cos H}+\frac{\lambda^2}{2\cos^2 H}.$$
  Keep
  $$ a h'(p)=c\lambda z_1\tan H,\qquad b h'(q)=c\lambda z_2\tan H. \tag{5} $$
  These imply $p,q>0$, $\cos p,\cos q>\lambda$. Also $x,y>0$ by the code guards.

All formulas follow from the code conditions and the angular derivatives in Section 2. Scores from the list are costs of actual dictionaries, and the list contains all global optima. Existence follows from compactness: codes can be restricted to $z_1+z_2\le \|w\|^2/(2\lambda)$. In particular, comparing the listed values suffices. In the both-active family one may eliminate $b$ entirely before building a diagram: the two right sides of (5) divided by their respective $h'$ sum to $A$ and the second quotient is $b$. This gives a plane curve, independent of $b$. Its defining rational identity is nontrivial: as $x\to t$, take generic $y$ with $R\sin y\ne\lambda\tan((t+y)/2)$ and $h'(q)$ on its nonzero analytic branch. The first quotient has a pole.

## 4. The global order of the phases

We prove the initial-interval assertion, including obtuse feature angles and thresholds where a solo ceases firing. Here $0<c<1$. For $b<A/2$ one must have $p\le q$: reflecting the pair with $p>q$ would strictly improve unless $h(p)=h(q)$ on a plateau. The list excludes two plateau costs. At the midpoint take a reflected representative. A right-only code requires $p=0$, and a left-only code at $b<A/2$ is impossible. At $b=0$ the pair is uniquely $(v_1,e_0)$, with the left code inequality for the sum strict. Compactness and continuity preserve right-only support for small $b$.

### 4.1. A late right-only stationary point is never optimal

Write $y=t-q$, $x=t$ and

$$
 D(t,y)=\sin y-\cos y\sin(t+y),\qquad
 \lambda_s=R\sin y\cot((t+y)/2).
$$

For $0<y<t$ a right-only optimum requires $R\cos y>\lambda\ge\lambda_s$ and $\cos q>\lambda$ by (4). We claim $D(t,y)<0$. Indeed, even the restricted policy with the two solos coded singly and the sum coded on the right must have a local minimum there, since it is feasible at nearby angles and exact there. Its derivative is $h'(q)(c K(y)-b)$, where

$$K(y)=\frac{R\sin y(R\cos y-\lambda)}{\sin q(\cos q-\lambda)}.$$

Thus $K'\ge0$. But

$$
 (\log K)'=\cot y+\cot q-\frac{R\sin y}{R\cos y-\lambda}-\frac{\sin q}{\cos q-\lambda}
$$

is largest at $\lambda_s$ on this range. Using $R\cos y-\lambda_s=R\sin(q/2)/\sin((t+y)/2)$, at $\lambda_s$ its negative times $\sin y\sin q(\cos q-\lambda_s)$ equals

$$
\begin{aligned}
 E&=(\sin^3 y-\sin t\cos^2 y)(\cos q-\lambda_s)+\sin y\sin^2 q\\
 &=D(t,y)[1-\lambda_s-\cos y(\cos y-\cos t)]
       -(1-\cos q)\sin y\cos(t+y). \tag{6}
\end{aligned}
$$

Both identities are expansions by the addition formulas. If $D(t,y)\ge0$, then $t+y>\pi/2$: otherwise $2y<t+y\le\pi/2$ gives $\sin(t+y)>\sin(2y)>\tan y$. The bracket in (6) is nonnegative. For $y\ge\pi/4$ use $\lambda_s\le2\cos t\cos y$ and $\sin^2 y\ge\cos t\cos y$. For $y\le\pi/4$, use $\cot((t+y)/2)=\sin(t+y)/(1-\cos(t+y))\le\tan y$. Then $\lambda_s\le2\cos t\sin^2 y/\cos y\le\sin^2 y+\cos t\cos y$. Hence $E>0$, contradicting $K'\ge0$. This proves the claim. It also holds at $y=0$ by inspection.

### 4.2. A decreasing-differences rectangle

Let $y_0$ be any globally optimal right-only angle with $b>0$, and $q_0=t-y_0$. Then $y_0<t$ by (4), $y_0<\pi/4$ by $D(t,y_0)<0$. For $0<y\le y_0$ one has $\sin(t+y)>\tan y$: on $t+y\le\pi/2$ use the preceding double-angle argument; above $\pi/2$ use $\sin(t+y)\ge\sin(t+y_0)>\tan y_0$. Thus $\sin y\cot((t+y)/2)$ is strictly increasing there by differentiation. In particular the right-only guard at $x=t$ persists throughout $0\le y\le y_0$.

For every $0\le p<t$ and $q\ge q_0$ we have

$$
 G(p,q)-G(0,q)\ \le\ G(p,q_0)-G(0,q_0). \tag{7}
$$

Indeed the mixed derivative is zero in one- or zero-active interiors. Where both are active, direct differentiation gives

$$
 G_{pq}=-\frac{\lambda}{4\cos^4 H}
 [R(\cos x+\cos y)-\lambda(2-\cos(x+y))]. \tag{8}
$$

If $x+y\le\pi/2$, the bracket is positive: $R(\cos x+\cos y)>2\lambda$ follows by adding the two active code equations. Otherwise $\sin(x+y)\ge\sin(t+y)>\tan y$. Substitute the strict upper bound $\lambda<R\sin y\cot H$ into the bracket; after multiplying by $\tan H/R$ the resulting lower bound is $\sin x-(1-\cos(x+y))\sin y=\cos y\sin(x+y)-\sin y>0$. The expression for $G$ is continuously differentiable away from $x+y=0$ because the maximizing code is unique and continuous there. Along coordinate segments the finitely many rational pieces in half-angle coordinates therefore give (7) by monotonicity of $G_p$ and integration. If a segment lies on a guard, take continuity from adjacent segments.

### 4.3. No return

Suppose $(0,q_0)$ is optimal at $b_0>0$ in our half interval. At $b<b_0$ let $(p,q)$ be any optimum. The coefficient of $b$ in (3) is $h(q)-h(p)$, hence comparison of the two affine costs at the two parameters gives

$$ h(q)-h(p)\ge h(q_0). $$

If $p>0$, then $q>q_0$ even in the presence of a plateau. Equations (7) and optimality at $b_0$ now imply

$$ c[G(p,q)-G(0,q)]\le c[G(p,q_0)-G(0,q_0)]\le(A-b_0)h(p)<(A-b)h(p), $$

contradicting optimality at $b$. Thus $p=0$. If $q<q_0$ with equal $h$, both are on the plateau; changing $q$ to $t$ would attain the radial bound for the sum at unchanged solo cost, strictly improving. Therefore $q\ge q_0$, and the right-only guard persists. This proves no return.

The right-only interval is closed. At a positive limiting $b$, a sequence of such optima cannot tend to $y=t$: if $t>\pi/4$, then $D(t,t)>0$, and if $t\le\pi/4$ the guard fails at $t$ since $\lambda<1\le R\cos t$. At $y<t$ loss of the positive joint coefficient would allow strict improvement by the true pair. This proves existence of the final $\beta$.

The exact pair is a candidate precisely when $\lambda\ge R\cos t$, by Section 3. In this case it has $J=0$. Every sorted competitor has slope $h(q)-h(p)\ge0$; a tie with slope zero at $b<A/2$ forces the exact pair, since in the both-active case $p=q>0$ would imply $a=b$ by (5). Consequently the exact phase is terminal and closed, and above its first point all optima are exact. This includes the midpoint: a different zero-slope optimum there would tie throughout the preceding exact interval. The order theorem follows.

**Monotone tolerance cuts.** If $t\le\pi/4$ or $\lambda(2-\cos(2t))\le 2R\cos t$, (8) is nonpositive throughout the square wherever both coefficients are active. Then every sorted optimum at a later $b$ has weakly smaller $q$ than every sorted optimum at an earlier $b$. Indeed a solo on the plateau must have displacement $t$, since moving its atom to the bisector gives the sum its radial bound while keeping the available solo costs. Thus $q_2>q_1$ at $b_2>b_1$ would imply $h(q_2)>h(q_1)$, and the slope comparison would force $p_2>p_1$. At fixed $p_2$ the gain from increasing $q_1$ to $q_2$ is at most that at $p_1$, by integration of (8) as in (7). Its price $b_2[h(q_2)-h(q_1)]$ is strictly larger than at $b_1$. This contradicts the two optimality inequalities. Hence in this range every recovery tolerance has a terminal cut and every merge strength an initial cut on the half interval.

## 5. Locating the boundaries exactly

Here is one uniform real-root specification. Its variables and comparisons are the same in every dimension. It works over the ordered field generated by the given parameters and $T=\tan(t/2)$; for numerical algebraic inputs use real root isolation. Arbitrary real inputs are described by the same sign conditions and ordered roots. The formulas avoid assumptions about simple roots or isolated minimizers.

Use $X=\tan(x/2),Y=\tan(y/2)$ with $0\le X,Y\le T<1$ and $X+Y>0$. Define

$$ C(X)=\frac{1-X^2}{1+X^2},\qquad S(X)=\frac{2X}{1+X^2}.$$

Replace $\cos p,\sin p$ by $C(T)C(X)+S(T)S(X),\ S(T)C(X)-C(T)S(X)$, and likewise for $q$; replace $\rho$ by $C(X)C(Y)-S(X)S(Y)$ and $\tan H$ by $(X+Y)/(1-XY)$. Use the first both-active expression for $G$. Split positive parts at zero. All denominators on their guards are positive.

1. For each of the four rows of Section 3 form the polynomial guards and equations there, adjoining two equations $v=J$ and $d=1-\cos q$ after clearing denominators. On the half interval impose $X\ge Y$, equivalently $p\le q$; at its midpoint also return the reflections. The face $b=0$ is handled directly. Use the right, left, both and zero row labels even when scores tie. For instance, the right equation is the single polynomial obtained from (4) by multiplying by $(1+T^2)^2(1+Y^2)^2$, on the positive solo piece. On the zero solo piece the right equation forces $Y=0$.
2. Use a sign-invariant cylindrical algebraic decomposition in variable order $b,v,d,X,Y$ from base to fiber, adding $0,A/2$ as cuts on the base and $d-\varepsilon,d-\delta$ for any requested tolerances. Specifically, retain all subresultant projection data (full Collins projection suffices), isolate the ordered real roots on the base, then lift by ordered real roots and intervening intervals, including the roots themselves. At the top mark every cell satisfying one of the guarded rows, by signs. Propagate existence of a marked child down to the $v$ level. In each $b$ stack select the **first marked $v$ cell from below**; keep its marked descendants. This is a root formula, not a request to minimize a remaining function. To compute at a single $b$ substitute it at the start and use four variables. To partition all parameters jointly, prepend $T,\lambda,c$ to the order.
3. In each selected stack return every marked pair $(X,Y)$ by its sections and sectors. Read $d_-,d_+$ off the lowest and highest marked $d$ cells. Then

   - recovery holds for some optimum iff $\varepsilon\ge d_-$, and for every optimum iff $\varepsilon\ge d_+$;
   - a merge occurs for some optimum iff $0<\delta\le d_+$, and for every optimum iff $0<\delta\le d_-$.

   For simultaneous requirements on the same pair, retain exactly the marked $d$ cells meeting both. The rightmost base point with a retained right row is $\beta$. The leftmost base point with a retained zero row is $\gamma$; if absent set $\gamma=+\infty$. At any tolerance the boundary points are precisely the cuts at which the requested truth value differs among the point and its adjacent intervals, using one-sided adjacency at an endpoint. Include the faces and reflect as in Section 1.

For correctness, use the standard real algebraic cylindrical decomposition theorem: a finite polynomial list admits an effective finite sign-invariant cylindrical decomposition, built by polynomial operations and real roots. Thus each marked cell projects onto its entire base cell; testing one sample gives the answer on that cell. The lowest marked value exists by Section 3, so it is a section. In fact for fixed parameters the number of candidate cost values is finite: a semialgebraic candidate locus has finitely many connected components joined internally by piecewise differentiable paths. The cost derivative on every such path vanishes by the two angular stationarity conditions, including when a code coefficient vanishes. The extrema in step 3 are attained by compactness of the actual global optimum set. These arguments cover exceptional inputs at which a projection polynomial vanishes identically on a cell. One may use any complete sign-invariant implementation rather than a projection requiring generic position.

A particularly short alternative for **exact** recovery when $\lambda\ge R\cos t$ is this ratio cut. In the sorted triangle $0\le p\le q\le t$ include the duplicate endpoint by continuity of the value in (3). Put $P=h(p), Q=h(q)$. If any $P=Q$ has $cG>AP$, exact recovery is absent. Otherwise take

$$
 r_* = \sup_{Q>P}\frac{cG-AP}{Q-P}. \tag{9}
$$

Then $\gamma=\max(0,r_*)$ if this is at most $A/2$, and $+\infty$ otherwise. Indeed, every competitor must have $AP+b(Q-P)\ge cG$. To evaluate (9) by roots, use the three code guards of (3) and their reflection **without** stationary restrictions, adjoin $s(Q-P)=cG-AP$, and take the upper endpoint of the marked $s$ cells in the order $s,X,Y$. At $X=Y=0$ the gain is $(R-\lambda)^2/2$. Unlike a support spinodal, the ratio cut compares with every possible competitor.

## 6. Two discontinuous boundaries

### Exact recovery by a jump

If $\lambda\ge\max(1,R)\cos(t/2)$ in the three-ray regime, the both-active row is impossible: active solos require $x,y>t/2$, while joint positivity would give $\lambda<R\min(\sin x,\sin y)\cot H\le R\cos H$. In the right row, $R\cos y>\lambda$ implies $y<t/2$, whence $\cos(t-y)<\lambda$ and (4) forces $y=0$. The true pair has joint code zero. Comparing the two gives a direct transition at

$$ b=c\left(\frac{R-\lambda}{1-\lambda}\right)^2 $$

if the cut is in the half interval. At the cut both are optimal. For example, $t=\pi/3,\lambda=9/10,c=1/4$ gives a jump from $d=1/2$ to $d=0$ at $b=1/4$.

### A support jump before local activation

Take the slice from issue 15: $t=\pi/6$, $c=3/10$, $\lambda=1/2$. We prove

$$ 0<\beta/A<97/200< b_{\rm act}/A, $$

where $b_{\rm act}$ is the right stationary point's support-equality parameter. Exact recovery is impossible. To see the strict gap, put $b_0=A(97/200)=679/2000$ and use the feasible right-only cost

$$ F(y)=b_0 h(t-y)-c(R\cos y-\lambda)^2/2. $$

It is strictly convex on $[0,t]$: $h''(s)=\cos(2s)-\lambda\cos s\ge0$ there and $R\cos(2y)-\lambda\cos y>0$. Here are loose rational enclosures, with angles given by their half-angle tangents:

$$
\begin{array}{ll}
 Y_0=457/10000:& -0.210855<F(y_0)<-0.210853,\\
 & 0<F'(y_0)<0.000020,\quad R\sin y_0-\lambda\tan((t+y_0)/2)<-0.0007;\\[2pt]
 X_1=209/1000,\quad Y_1=119/1000:& R\sin y_1-\lambda\tan((x_1+y_1)/2)>0.23,\\
 & J(x_1,y_1)<-0.210920.
\end{array}
$$

Here $J(x_1,y_1)$ means (3) evaluated at $p=t-x_1,q=t-y_1$. To check by rational arithmetic, use $R=\sqrt3$, $C(T)=R/2$, $S(T)=1/2$, $T=2-R$, and the substitutions of Section 5. Bound $1.7320508075<R<1.7320508076$ by squaring. For the last row use $G=R^2/2-\lambda R(1+X_1Y_1)/(1-X_1Y_1)+\lambda^2(1+X_1^2)(1+Y_1^2)/(2(1-X_1Y_1)^2)$. Its other positivity guard follows from $X_1>Y_1$.

The tangent line at $y_0$ bounds every $F(y)$ below by $-0.210875$ since $t<1$. Thus the right row loses at $b_0$, proving $\beta<b_0$ by the closed initial interval. The support equality $R\sin y_s=\lambda\tan((t+y_s)/2)$ has a unique root in $(0,t)$: the difference is strictly concave, negative at zero and positive at $t$. So $y_s>y_0$ and $F'(y_s)>0$. Equation (4) would require $b_{\rm act}>b_0$ there. At $\beta$ the right row therefore has **strict** inactive inequality. A sequence of both-active optima from above cannot converge to it. Compactness gives coexistence with a distinct both-active optimum at $\beta$. We can also certify a strict jump in (2).

Let $y_R$ denote the unique right minimum at $\beta$, and $q_R=t-y_R$. It satisfies $0<y_R<y_s$ by strict convexity and (4). A both-active optimum with $q>q_R$ would force $(0,q)$ also to minimize by (7) and optimality at $(0,q_R)$, contradicting uniqueness in the right row. If $(p,q_R)$ and $(0,q_R)$ both minimize, both have zero $q$ derivative. For the fixed $q_R=t-y_R$ we have $G_{pq}<0$ throughout any both-active interval by (8), and zero in the singly active region. The endpoint $(p,q_R)$ is strictly both-active, so $G_q(p,q_R)<G_q(0,q_R)$, contradicting the two $q$ equations. Thus all both-active coexisting optima have $y>y_R$, and the sharp recovery error drops strictly. The polynomial prescription in Section 5 gives the exact cut and every tied dictionary, without following a locally stable branch.
