# MAIS-O55: Purity and the four probabilities for $S_3$

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Results and quantifiers

Fix $m\ge100$, $\lambda,\tau>0$ and, for ReLU, **any measurable assignment of complete Clarke trajectories**. Write $s,t$ as representation labels for sign and standard in the list $\mathcal D=(\varnothing,\{s\},\{t\},\{s,t\})$. Time will also be denoted by $t$ in the flow equations.

* **(a) False.** An open set of seeds keeps the first neuron strictly active and impure for all time (§2).
* **(b) Existence.** The two scores converge on every path. For each assignment discard the at most countable set of positive atoms of either limiting score. At every other fixed threshold the four probabilities converge (§§3–5).
* **Determination.** Equations (14)–(16) give the four masses by nested limits of finite tests. In the quadratic case the inputs are just $m,\lambda,\tau,\varepsilon$. For ReLU we give the entire polytope of laws at a threshold regular for the assignment, including sharp extrema and a construction realizing each vector. Equation (17) gives the masses for a specified measurable assignment. The polytope construction uses the parameters alone; it does not assume uniqueness or statistical independence of trajectory choices.
* **Marginals.** For both activations all four masses are positive at regular $0<\varepsilon<1/\sqrt{468}$. Thus the standard inclusion probability is **strictly below one**, and so is the sign inclusion probability. For ReLU the stated positivity range extends to $1/\sqrt{180}$.

Theorem 12 gives two admissible paths with different outcomes at one seed. Whether the law polytope has positive dimension for some tuple is a further question. The formula for it and the marginal decisions hold in either case.

## 1. The loss and its strata

With counting inner products, let $F$ denote the row-centered logits, $P$ the row-centering projection, and
$$
 f_{abc}=\sum_i\sigma(u_i(a)+v_i(b))w_i(c),\quad F=Pf,\quad
 C(F)=\frac1{36}\sum_{a,b}\left[\log\sum_c e^{F_{abc}}-F_{ab,ab}\right],\quad
 L=C(F)+\lambda\|\theta\|^2 .
$$
Here the final index $ab$ means the group product. Put $Q(F)=-DC(0)[F]=\sum_{a,b}F_{ab,ab}/36$. For $j=s,t$, put $\psi_j(a,b,c)=\chi_j(abc^{-1})$, with $\chi_s$ parity and $\chi_t$ equal to $2,0,-1$ on the identity, transpositions and three-cycles. The $\psi_j$ are orthogonal with squared norms $216$. Write $b_j=|\langle F,\psi_j\rangle|/(\sqrt{216}\|F\|)$, set to zero at $F=0$. Membership means $b_j\ge\varepsilon$.

For ReLU split parameter space by the signs, including zeros, of **all** preactivations. A nonempty face $F_i^{\rm face}$ is relatively open in its linear span $L_i$. Use one face, the whole space, for the quadratic activation. On each span extend the logits by their polynomial formula on the face and denote their centered version by $F_i$. At a ReLU point the negative Clarke subdifferential $G$ is the convex hull of the negative gradients of the smooth extensions from incident full-dimensional chambers. Indeed one can omit the finite union of hyperplanes in taking limiting gradients, and every incident chamber has the point in its closure. This requires **joint** realizability. Projecting onto $L_i$, all incident gradients agree because the formulas agree throughout the relatively open face.

A locally absolutely continuous solution has velocity tangent to its current face almost everywhere: each preactivation has derivative zero almost everywhere on its zero set. The same derivative fact applied to the difference with a face extension gives the chain rule. Thus, almost everywhere,
$$
 \dot\theta=-\nabla_{L_i}L_i^{\rm loss}(\theta),\qquad \dot L=-\|\dot\theta\|^2. \tag{1}
$$
Projection is a necessary equation. When constructing paths we check inclusion itself. The field $G$ has nonempty compact convex values, closed graph and local bounds. Local existence follows from the differential inclusion existence theorem (or the polygon argument of §7 with a bounded time interval inside a ball). By (1) and $L\ge\lambda\|\theta\|^2$, paths extend globally. On bounded seed sets the paths have a common bound and speed bound. Uniform limits on compact intervals solve the inclusion: near a fixed time, upper semicontinuity puts the velocities in the convex set $G(\theta(t))+\overline B_\eta$ for any prescribed $\eta>0$ on a small interval and all large indices. Pass to interval averages, then differentiate and let $\eta\downarrow0$. In particular the family over a compact seed set is compact in the compact-open topology.

**Length principle used twice below.** For finitely many smooth definable functions $g_i$ on bounded smooth definable manifolds, and a finite level $l$, there is a function $p>0$ integrable on $(0,\delta)$ with
$$
 p(g_i-l)\|\nabla g_i\|\ge1\quad(0<g_i-l<\delta). \tag{2}
$$
Gradients use the induced metric. Here definability is in the real field with restricted analytic functions; exponential and log occur on compact argument ranges, with log away from zero. The manifolds need not be closed and the functions may contain quotients. To see (2), take the infimum of the gradient norm on the union of the levels $l+u$, ignoring empty levels. This is definable. If it vanishes arbitrarily close to $0^+$, it vanishes on an interval $(0,\delta')$. Definable choice gives a bounded curve of level points with gradient norm below $u$; by o-minimal cell decomposition and monotonicity it lies in one piece, is $C^1$ near zero and has finite length there. Differentiating the level gives speed at least $1/u$, a contradiction. With positive infimum, choose within a factor two of it; the same argument bounds its reciprocal by twice the speed of a finite-length curve. Take this reciprocal for $p$ (use $1$ on empty levels) and shrink to continuity. For these background results see L. van den Dries, *Tame Topology and O-minimal Structures* (1998), on definable choice, cell decomposition and one-variable monotonicity.

Apply (2) on the faces cut by an open ball containing the trajectory, at $l=\lim L$. For $P_0(v)=\int_0^v p$, (1) gives $-\frac d{dt}P_0(L-l)\ge\|\dot\theta\|$ on a tail, or the path is already constant. Hence $\theta$ converges. Along a sequence of ordinary times tending to infinity the velocity tends to zero by (1); closed graph gives criticality. The centered logits are positively homogeneous of degree $d=2$ for ReLU and $3$ for the quadratic. Pairing any critical gradient with the radius gives
$$
 0=2\lambda\|\theta\|^2+d\,DC(F)[F].
$$
A nonzero limit therefore has nonzero centered logits, so its scores converge by continuity. The rest of the convergence proof treats collapse to the origin.

## 2. Part (a): a persistent impure neuron

In the all-positive chamber, the logits are additive in the two inputs. Each product row and column runs over the group, so $Q(F)$ vanishes identically there. Taylor expansion gives $\dot\theta=-2\lambda\theta+O(\|\theta\|^3)$ since $F$ is quadratic there. Choose a unit direction strictly inside this chamber with the first neuron's centered energy divided equally between sign and standard: for instance use positive constant inputs, and for its output vector take $\chi_s+\chi_t$, then normalize the network. The two characters are centered, orthogonal, of equal norm and in their respective isotypic spaces. Fix any $0<\delta<1/2$. A small closed ball about this direction keeps all gates positive and both energy fractions below $1-\delta$.

For $\theta(0)=r y$ with $y$ in the concentric ball of half the radius, let $Y=e^{2\lambda t}\theta/r$. Until first exit from the larger ball, $\|\dot Y\|\le C r^2 e^{-4\lambda t}$. Choose $r>0$ so the integral is smaller than the distance to the boundary. Exit is impossible by continuity. These seeds form an open set of positive Gaussian mass. The neuron shrinks, but every preactivation stays positive at every finite time, and neither class meets purity for this $\delta$.

## 3. The quadratic activation at the origin

Write $a=2\lambda$. The field is analytic with $\dot y=-ay+N(y)$, $N=O(\|y\|^2)$. In a small ball, including its complexification, the real-time flow satisfies $\|y(t)\|\le e^{-3at/4}\|y(0)\|$ by the norm derivative estimate. Thus
$$
 \Phi(y)=y+\int_0^\infty e^{at}N(y(t))\,dt=\lim_{t\to\infty}e^{at}y(t)
$$
converges locally uniformly, is analytic, and has derivative $I$ at zero. On shrinking the ball it is a chart onto its image and $\Phi(y(t))=e^{-at}\Phi(y)$. Every collapsing path eventually enters this chart. The logits along its tail are an analytic function of $e^{-at}$ near zero by inversion, so are either identically zero there or have a first nonzero vector coefficient. In the latter case their direction converges and their norm is bounded below by a positive exponential on a tail. This proof needs neither a globally onto chart nor uniform score convergence near silence.

In particular for any small chart coordinate $v$ with $F(v)\ne0$, homogeneity gives limiting scores $b_j(v)$ because the inverse chart is $v+O(\|v\|^2)$. The following single-neuron witnesses, with all other neurons zero, can be scaled into the chart. Here $e$ is the identity and $d_e$ its indicator. Entries in the last two columns are **squared** scores.

| $u,v$ | $w$ | $b_s^2$ | $b_t^2$ |
|---|---|---:|---:|
| $\mathbf1,0$ | $\chi_s$ | 0 | 0 |
| $d_e,d_e$ | $\chi_s$ | $1/234$ | 0 |
| $d_e,d_e$ | $\chi_t$ | 0 | $1/234$ |
| $d_e,d_e$ | $\chi_s+\chi_t$ | $1/468$ | $1/468$ |

Indeed the squared activation norm for the last three rows is $16+10=26$ and the two additive terms in $(d_e(a)+d_e(b))^2$ have zero character inner products. The interaction gives inner product $12$ for each included character. All four logits are nonsilent. Open neighborhoods in the chart realize the respective outcomes for $0<\varepsilon<1/\sqrt{468}$, proving positivity.

## 4. Theorem 10: ReLU at the origin

**Claim.** On every collapsing path either the centered logits eventually vanish identically, or they have a limiting direction and their norm is bounded below on a tail by $c_0 e^{-C_0t}$ for some $c_0,C_0>0$.

The origin is fixed; $\|\dot\theta\|\le C\|\theta\|$ near zero prevents finite-time arrival from elsewhere. For a nontrivial collapsing path let $s=\|\theta\|^2$ (here a scalar radius variable), $x=\theta/\sqrt{s}$, $q(x)=Q(F(x))$. Define on the face spheres
$$
 J_i(x,s)=\frac{C(sF_i(x))-\log6}{s}
 =-q_i(x)+s B_i(x)+O(s^2),\qquad B_i=\|F_i(x)\|^2/432.
$$
Here $q_i=Q\circ F_i$; all remainders extend analytically at $s=0$ on their respective spans, uniformly with first derivatives by compactness and finiteness. The Hessian of $C$ at zero is $I/216$ on centered logits. Write $J,J_s$ for the current value and partial radius derivative. By convexity $J_s\ge0$. With $\delta=(L-\log6)/s=\lambda+J$ and spherical gradients in the current span, (1) gives
$$
 \dot x=-\nabla_S J_i,\quad \dot s=-4s(\delta+sJ_s),\quad
 \dot\delta=-\|\dot x\|^2-4sJ_s(\delta+sJ_s). \tag{3}
$$
Indeed the radial derivative of $L$ is $2\sqrt{s}(\delta+sJ_s)$ and the spherical metric factor is $s$. On collapse $L\downarrow\log6$, hence $\delta\ge0$ and $\delta$ decreases to a finite limit. Therefore $q(x)\to c=\lambda-\lim\delta\le\lambda$; negative values are allowed.

### 4.1 A finite-spectrum estimate

If $D$ is one of finitely many self-adjoint operators on Euclidean subspaces, $X$ a unit vector in its space and $d=\langle X,DX\rangle$ near a fixed $\nu$, then
$$
 |d-\nu|\le C\|(D-dI)X\|^2. \tag{4}
$$
Indeed, for the spectral weights $p_\alpha$ of $X$, the left side is at most $\sum_{\alpha\ne\nu}p_\alpha|\alpha-\nu|$. Once $|d-\nu|$ is below half the least nonzero distance to the finite spectrum, each term is bounded by $C p_\alpha|\alpha-d|^2$. The empty sum is harmless. This applies also to each quadratic $q_i$ with spherical gradient twice the residual.

### 4.2 The resonant case $c=\lambda$

Since $q\to\lambda>0$, $\|F(x)\|$ is bounded away from zero. On a tail $0<b\le J_s\le B$. Take $d\xi=s\,dt$, $R=\delta/s\ge0$, $D=\|x_\xi\|$. From (4) and (3),
$$
 |q-\lambda|\le C(\|\dot x\|+s)^2,\qquad
 |R-J_s|\le C s(1+D^2). \tag{5}
$$
The second bound follows by expanding $J-sJ_s=-q+O(s^2)$. Direct differentiation gives
$$
 s_\xi=-4s(R+J_s),\qquad R_\xi=-D^2+4(R+J_s)(R-J_s).
$$
For $A>C$ set $H=R+As$. Then
$$
 H_\xi\le-[1-4Cs(R+J_s)]D^2-4(A-C)s(R+J_s)\le-a_0(D^2+s) \tag{6}
$$
for some $a_0>0$ since $sR=\delta\to0$. Thus $R$ is bounded. As $\frac d{dt}(1/s)=4(R+J_s)$ is bounded above and below by positive constants, $s\asymp1/t$ and $\xi\to\infty$.

Apply (2) at $l=\lim H$ to the face functions
$$
 H_i(x,z)=(\lambda+J_i(x,z^2))/z^2+A z^2,\qquad 0<z<z_0,
$$
with $z=\sqrt{s}$. Their gradient along the path has spherical component of norm $D$ and radial component $2(J_s-R)/z+2Az$ of magnitude at most $C' z(1+D^2)$ by (5). Boundedness of $R,J_s$ also bounds the radial component by $C''/z$. Combining these bounds gives gradient norm $O(D+z)$ since $\min(zD^2,1/z)\le D$. Consequently (2) and (6) give $-\frac d{d\xi}P_0(H-l)\ge a_1(D+z)$ for $a_1>0$. This proves finite angular length, so $x$ converges. The logits $sF(x)$ have limiting direction and norm comparable to $s$, proving the claim in this case.

### 4.3 The nonresonant case $c<\lambda$: removing invisible terms

Now (3) gives $s\le C e^{-bt}$ for some $b>0$. Let $M_i$ be the self-adjoint linear gradient of the quadratic $Q(F_i(\theta))-\lambda\|\theta\|^2$ on $L_i$. Since $DC(F)-DC(0)=O(\|F\|)$ and $\|DF_i(\theta)\|=O(\sqrt{s})$, (1) gives $\dot\theta=M_i\theta+O(\sqrt{s}\|F(\theta)\|)$. Put
$$
 Y=\theta\otimes\theta,\quad V_i=L_i\otimes L_i,\quad
 D_i=M_i\otimes I+I\otimes M_i,\quad U=F(\theta)=T_iY,
$$
where $T_i$ is the linear readout obtained by polarization of $F_i$. Thus on the current face
$$
 Y\in V_i,\qquad \dot Y=D_iY+E,\qquad
 \|E\|\le C e^{-bt}\|U\|. \tag{7}
$$
The dependence on the actual readout $U$ rather than the tensor size is important after subtraction.

Here are the overlap details. For each face use the closed support $C_i$ of Lebesgue measure restricted to its visit times. They cover time, and almost every time belongs to the support of its actual face. At a point of $C_i$ the parameter lies in the closed face. On $C_i\cap C_j$, $Y$ lies in $V_{ij}=K_{ij}\otimes K_{ij}$, where $K_{ij}$ spans the intersection of the two closed faces. The polynomials $F_i,F_j$ coincide on the intersection, hence on its span by relative interior. Polarization gives equality of $T_i,T_j$ on $V_{ij}$ and of the bilinear forms of $M_i,M_j$ on $K_{ij}$, so also of the bilinear forms of $D_i,D_j$ on $V_{ij}$. These are compression identities, not equality of ambient image vectors. Discard bounded supports and bounded pairwise intersections by passing to a tail. Every surviving support and every nonempty overlap is then unbounded.

We prove a step that applies also to each residual tensor below. Assume (7), the same support and overlap memberships, and continuity of $U=T_iY$ on those supports. If $Y$ vanishes at a late time, $\|\dot Y\|\le C\|Y\|$ gives eventual silence. Otherwise put $X=Y/\|Y\|$, $d=\langle X,D_iX\rangle$ on $C_i$. This is well defined by the compression identity. Scalar functions pasted this way from finitely many locally Lipschitz formulas on closed time sets are locally Lipschitz: extend the formulas to the ambient space by projection; near each time every piece encountered contains that time in its closed set or is absent on a neighborhood. This bounds the upper absolute difference quotient at every point by a common local Lipschitz bound, which implies the interval bound by the Dini derivative inequality. Their derivative equals that of the active formula almost everywhere by the zero-set derivative rule.

Write $r=(D_i-dI)X$. Then $\dot X=r+O(e^{-bt})$, $\dot d=2\langle r,\dot X\rangle$. For sufficiently large $A$,
$$
 h=-d/2+A e^{-2bt},\qquad -\dot h\ge a_2(\|r\|^2+e^{-2bt}). \tag{8}
$$
Hence $d\to\nu$ and $\nu$ is an eigenvalue of some face operator by a sequence with $r\to0$. Equation (4) gives $0\le h-h_\infty\le C(\|r\|^2+e^{-2bt})$. By (8), $h-h_\infty$ decays exponentially. Dividing (8) by $2\sqrt{h-h_\infty}$ now bounds $-\frac d{dt}\sqrt{h-h_\infty}$ below by a positive multiple of $\|r\|+e^{-bt}$. Thus $X$ has exponentially small tail length. Also $|d-\nu|\le 2(h-h_\infty)+2Ae^{-2bt}$, so $\frac d{dt}\log\|Y\|=d+O(e^{-bt})$ integrates to $\nu t$ plus a finite constant with exponentially small error. Together these give
$$
 Z=e^{-\nu t}Y=W+O(e^{-\gamma t}),\qquad W\ne0,\quad \gamma>0. \tag{9}
$$

By unboundedness $W\in V_i$ on every surviving piece and $W\in V_{ij}$ on every surviving overlap. Thus $T_iW$ is common across the pieces: the overlap graph is connected since finitely many closed sets cover an interval. We also need $D_iW=\nu W$ on each piece, even when visits are arbitrarily brief. Put $b_i=(D_i-\nu I)W$ and paste $p_0=\langle b_i,Z-W\rangle$ on $C_i$. The overlap memberships and compression identities prove agreement again. Since $\dot Z=b_i+O(\|Z-W\|+e^{-bt})$, we have $\dot p_0\ge\|b_i\|^2/2$ almost everywhere on a tail by finiteness. Thus $p_0$ increases weakly to zero. Wherever it is negative the active $b_i$ is nonzero, so the derivative has a fixed positive lower bound almost everywhere there. It must reach zero in finite time and then stay zero. Every surviving support has positive visit measure arbitrarily late, forcing every such $b_i=0$.

If $T_iW\ne0$, (9) gives a nonzero leading term of $U$. Otherwise replace $Y$ by $Y-e^{\nu t}W$. This preserves membership in every piece and overlap on the tail, preserves $U$, and leaves (7) valid with the very same error. The new tensor is $O(e^{(\nu-\gamma)t})$. Unless it vanishes, its next exponent from (9) is strictly smaller. The finite union of spectra prevents infinite descent. We obtain eventual silence or $U=e^{\nu' t}(U_0+o(1))$ with $U_0\ne0$, finishing Theorem 10.

## 5. The law exists; Theorem 11: all four outcomes have positive mass

For a measurable assignment $\mathcal S$, including the unique quadratic flow, let $B_j$ be the score limits. They are measurable by integer-time convergence. Call $\varepsilon$ **regular for $\mathcal S$** if $\Pr(B_j=\varepsilon)=0$ for both $j$. Each assignment has at most countably many exceptions. At a regular threshold the key set is eventually constant almost surely, hence its distribution converges by bounded convergence. The same holds with convergence in total variation since there are four outcomes. This proves existence at the stated quantifiers. Section 3 gave quadratic positivity.

For ReLU, the event that every input coordinate of every neuron is strictly negative has probability $2^{-12m}$. All neurons follow pure weight decay and the key set is empty. For each of the other outcomes impose this restriction on neurons $2,\ldots,m$ and work with neuron 1. These inactive coordinates stay strictly inactive at finite times, so the first neuron solves the one-neuron inclusion independently of them.

For a subgroup $H$ of index $k=2,3,6$ (respectively $A_3$, a transposition subgroup, and the identity subgroup) use the unit vector $x_H$ given by
$$
 u=v=\frac{2\mathbf1_H-1}{2\sqrt6},\qquad
 w=\frac{k\mathbf1_H-1}{\sqrt{12(k-1)}}.
$$
The activation equals $1/\sqrt6$ on $H\times H$ and vanishes elsewhere. Hence
$$
 q_H=\frac{\sqrt{k-1}}{6\sqrt2\,k^2},\qquad
 (b_s^2,b_t^2)=
 \begin{cases}(1/4,0)&k=2,\\(0,1/18)&k=3,\\(1/180,1/45)&k=6.\end{cases} \tag{10}
$$
Indeed each character sum over $c\in H$ with $ab\in H$ equals $\sum_{c\in H}\chi_j(c)$, and its sum over all $c$ is zero. These formulas give $b_j^2=(|H|^{-1}\sum_H\chi_j)^2/[k^2(k-1)]$.

**A strict angular maximum.** Fix $r\ge0$ and freeze the probabilities at $r x_H$. Put
$$
 C_r(y)=-DC(r^2F(x_H))[F(y)],\quad
 M=\frac{k r^2}{\sqrt{72(k-1)}},\quad \eta=\frac{k}{e^M+k-1}.
$$
On active rows the probabilities inside and outside $H$ are $(k-(k-1)\eta)/6$ and $\eta/6$, respectively. On tied rows (one input in $H$) they are uniform. Replace tied ReLUs by $p z$, $p=\eta(k-1)/k$, and use the fixed strict signs elsewhere to form a quadratic $A$. The common slope is realized by mixing the two chambers obtained by shifting all first inputs up and down. The ambient gradient is $\nabla A(x_H)=2\eta q_H x_H$: writing $h=6/k$, $d=1/\sqrt{12(k-1)}$, the input derivatives on and off $H$ are $[h\eta(k-1)-(6-h)p]d/36$ and $-hpd/36$; the output gradient is $h^2\eta(\mathbf1_H/h-\mathbf1/6)/(36\sqrt6)$. Also $A(x_H)=\eta q_H$.

Let $T$ impose the mixed-row ties. On it $u$ has values $a,-b$ on and off $H$ and $v$ has values $b,-a$. There
$$
 A(y)=\frac{h^2\eta}{36}(a+b)\langle\mathbf1_H/h-\mathbf1/6,w\rangle,
 \qquad \|y\|^2=6(a^2+b^2)+\|w\|^2.
$$
Cauchy–Schwarz and $2uv\le u^2+v^2$ give $A(y)\le\eta q_H\|y\|^2$ with equality precisely on the line through $x_H$ (equal inputs, aligned output and equal input/output norms). Consequently the quadratic $A-\eta q_H\|\cdot\|^2$ has zero gradient at $x_H$ and a strictly negative bound $-c\|v\|^2$ on $v\in T\cap x_H^\perp$. Decompose $y=\alpha x_H+v+n$ with $n\perp T$. The cross term is bounded by $C\|v\|\|n\|$, hence the quadratic is at most $-c\|v\|^2/2+C'\|n\|^2$. Each tied coefficient at $x_H$ is $-d/36$, strictly negative also nearby. Since $0<p<1$, replacing $p z$ by $[z]_+$ loses at least a positive multiple of the sum of absolute tie preactivations, which dominates $\|n\|$ by injectivity on $T^\perp$. This proves the strict local maximum of $C_r$ on the sphere.

**Trapping.** For $\lambda\ge q_H$, choose a small closed spherical cap about $x_H$ with the scores strictly on the desired sides, $q=C_0\le q_H$, and $q\le q_H-\alpha$ on its boundary, $\alpha>0$. For the one neuron, convexity gives $\delta\ge\lambda-q\ge0$ in the cap, so (3) makes $\delta$ nonincreasing there, without assuming collapse. Small positive radii at the center have $\delta<\lambda-q_H+\alpha$, an open condition preventing exit. For $0<\lambda<q_H$ choose $r>0$ with $\eta q_H=\lambda$. By convexity,
$$
 L(y)-L(r x_H)\ge\lambda\|y\|^2-C_r(y).
$$
This is strictly positive nearby off the ray by the angular maximum. On the ray away from $r x_H$ the supporting-plane inequality is strict by strict convexity on centered logits. Thus $r x_H$ is a strict local minimum. In a small closed ball with the desired score inequalities, take the open interior sublevel below the boundary minimum. By (1) it is invariant. This directly supplies an open set of seeds in the ball.

For each outcome there is therefore an open set realizing it throughout time for every assignment when $0<\varepsilon<1/\sqrt{180}$. This proves the ReLU positivity and the two marginal conclusions at regular thresholds.

## 6. Theorem 12: a joint Clarke construction and its scope

**At a tied seed there are two complete trajectories with different limiting key sets.** Take one neuron with $u=v=0$, $w=b_0\chi_s$, $b_0>0$, and put the other neurons strictly inactive. One trajectory keeps the inputs zero and lets $w$ decay. The all-off chamber supplies that gradient at every time.

For the other trajectory put $u=v=a\chi_s$, $w=b\chi_s$, initially $(a,b)=(0,b_0)$. With $T=\tanh(2ab)$ solve
$$
 \dot a=-2\lambda a+b(1-T)/24,\qquad
 \dot b=-2\lambda b+a(1-T)/12. \tag{11}
$$
The quadrant is invariant; the integrating factor $e^{2\lambda t}$ shows $b>0$ and then $a>0$ at positive times. The field has linear growth there. For $t>0$ the even-even rows are active, the odd-odd rows off and the mixed rows tied. In the active rows the probability of each $c$ is $(1+T\chi_s(c))/6$. In the mixed rows it is $1/6$. Mix the **two whole gradients** from shifts of every $u$ coordinate up and down, assigning the up chamber probability $p=(1-T)/2$. All ties then have common slope $p$. Before decay the even and odd input forces are $[3b(1-T)-3bp]/36$ and $-3bp/36$, respectively. The even and odd output forces are $2a[3-9(1+T)/6]/36$ and $-2a\cdot9(1-T)/(6\cdot36)$, since each even product occurs three times among the nine active rows. These are exactly (11) with the respective signs. The differential inclusion is required almost everywhere; the initial instant needs no extra derivative condition. Equation (10) for $k=2$ gives scores $(1/2,0)$ throughout positive time by proportionality of logits. The two outcomes are empty and sign for $0<\varepsilon<1/2$. Replacing a default assignment at this singleton gives measurable assignments. The seed has Gaussian mass zero.

**Why joint chambers matter.** In block order $00,02,10,12$, additive gates satisfy $z_{00}+z_{12}=z_{02}+z_{10}$. Strict gates and every mixture satisfy
$$
 s_{02}+s_{10}-s_{00}-s_{12}\le1. \tag{12}
$$
The unique binary pattern exceeding one is $(0,1,1,0)$, excluded by the identity. The supplemental vector `xBif` in `MAIS_O55_Closure.lean` illustrates the obstruction: its formal coordinate balance uses precisely that pattern. For its block weights proportional to $(-1,-1,-1,1)$, preserving the block's weighted normal sum changes the slopes by $(-t,t,t,t)$ because the normals have the sole relation $(1,-1,-1,1)$. Nonnegativity requires $t\ge0$, increasing the left side to $2+2t$. The six other ties have disjoint coordinates from this block. This algebraic balance supplies no trajectory. Equation (11) instead uses jointly realizable shifts at every positive time.

## 7. Theorem 13: fixed-tuple formulas for the four masses

Here is a determination by finite sums and ordered limits. In particular the ReLU answer can be given **without specifying a tie rule** as a set of vectors in the four-dimensional probability simplex. For every fixed threshold we calculate exactly the laws of the assignments regular there. For each fixed assignment this covers every threshold except its own at most countable exceptional set. The construction gives a singleton for the quadratic flow at regular thresholds.

### 7.1 Four closed tests with margins

For $k\ge1$ put $d_k=\min(\varepsilon,1-\varepsilon)/(k+1)$, $A_j(F)=\langle F,\psi_j\rangle^2$ and $V(F)=216\|F\|^2$. For each label $S\in\mathcal D$ and each integer $n\ge k$ impose
$$
 \begin{array}{ll}
 A_j(F)\ge(\varepsilon+d_k)^2 V(F)& j\in S,\\
 A_j(F)\le(\varepsilon-d_k)^2 V(F)& j\notin S,\\
 \|F\|^2\ge 2^{-2kn}& S\ne\varnothing .
 \end{array} \tag{13}
$$
All are closed conditions on parameters at time $n$. The last row keeps silence from qualifying as presence. By §§1, 3 and 4, on every trajectory the limits are strictly on the indicated sides **if and only if** some $k$ works for every $n\ge k$: in the forward direction use the eventual exponential lower bound when a score is positive. In the other direction take score limits, using the silent convention for absent labels.

For a nonempty collection $I\subseteq\mathcal D$ and $N\ge k$, let $E_{I,k,N}$ consist of seeds in $[-k,k]^{18m}$ permitting **one path per $S\in I$ from that same seed** meeting (13) for its $S$ at each integer $k\le n\le N$. These paths may differ. This is a compact projection by §1. Intersect over $N$; compactness of the finite product of path families ensures simultaneous infinite witnesses. The resulting sets increase with $k$. Write $E_S=\bigcup_k\bigcap_{N\ge k}E_{\{S\},k,N}$. Thus $E_S$ means that the label is attainable with strict limiting margins. With $\gamma_\tau$ the initial Gaussian measure define
$$
 c_\varnothing=1,\qquad c_I=\lim_{k\to\infty}\lim_{N\to\infty}\lim_{l\to\infty} W(I,k,N,l)
 =\gamma_\tau\left(\bigcap_{S\in I}E_S\right)\quad (I\ne\varnothing). \tag{14}
$$
Here the subscript $\varnothing$ on $c$ means an empty *collection* of labels. The last equality uses a common large $k$ for finitely many witnesses. Next we define $W$ using no unknown trajectories.

### 7.2 Finite sums in (14)

Use rational enclosures of the real inputs to arbitrary accuracy. For fixed $k,N$, enclose all exact paths in a box $[-R+1,R-1]^{18m}$ by (1): for example bound each initial logit by $m k(2k)^{d-1}$ and use $L(\theta(0))\le\log 6+2m k(2k)^{d-1}+18m\lambda k^2$. Choose integer $R$ strictly larger than one plus the square root of this bound divided inside the root by $\lambda$.

Let $h=2^{-2l}$ with $l\ge1$. Partition the seed cube into boxes of side $h^2$, using closed boxes and counting interiors for mass. For each box test the following finite possibilities:

1. Use its center as common initial node. For each $S\in I$ take nodes in $[-R,R]^{18m}$ spaced on the spatial lattice of mesh $h^2/2$, at times $0,h,\ldots,N$. At the integer nodes require (13) with each scalar inequality relaxed by $\sqrt h$ in its displayed polynomial residual.
2. Enumerate full-dimensional activation chambers once by strict linear feasibility, retaining joint patterns. For each step starting at $y$, use any convex combination, coefficients nonnegative multiples of $h$ summing to one, of the negative chamber-extension gradients at $y$. For every chamber used require each defining signed linear form to be at least $-\sqrt h$ at $y$. For quadratic there is one unrestricted field. Require $(y_{\rm next}-y)/h$ to agree componentwise with the combination within $\sqrt h$.
3. Make comparisons rational by evaluating each scalar residual with error at most $h$ and using its rational approximation against the stated tolerance. Use arbitrary-precision interval arithmetic: softmax denominators are positive, and exponentials on bounded intervals have a Taylor enclosure with tail at argument $x$ bounded by $3^{\lceil |x|\rceil}|x|^{p+1}/(p+1)!$ at order $p$. A box is marked if the tests succeed for all its paths together. Let $W$ be the sum of marked box masses, computed to total error $\le h$. For example integrate the Gaussian density by refining interval boxes until the total enclosure width is below $h$; it is continuous on the fixed cube. All tests are finite, with no exact real equality decisions.

**Convergence for fixed $k,N$.** Every box meeting $E_{I,k,N}$ is marked for all sufficiently large $l$, uniformly over the exact witnesses. Sample them at the mesh times, rounding to the lattice and using the prescribed common center. Positions change by $O(h^2)$ and secants by $O(h)$. On each step the exact path moves by $O(h)$; every chamber encountered has all defining forms at least $-O(h)$ at the rounded start. Its smooth extension has bounded derivative on the box. Thus the averaged velocity is within $O(h)$ of the convex hull of these gradients evaluated at the rounded start, by convexity of the hull plus a ball. Rounding convex coefficients to the denominator $1/h$ costs $O(h)$ since the family is fixed and finite (round down, then distribute the missing units among the used coefficients). The integer tests change by $O(h^2)$ on this fixed box. All errors including evaluation fit the tolerances eventually.

Conversely any sequence of marked boxes with $l\to\infty$ has a subsequence whose centers converge and whose interpolated witnesses converge uniformly, by the uniform step-speed bound. At any limit time, chambers whose closures miss the limiting point are excluded throughout a sufficiently small time neighborhood for all large indices, by the violated strict margin in a defining form. The surviving extension gradients are arbitrarily close to their values there. Convexity and interval averaging as in §1 give the exact inclusion in the limit. Integer constraints pass by continuity. Hence all cluster seeds lie in $E_{I,k,N}$. The marked unions eventually lie in every neighborhood of this compact set; together with coverage this proves convergence of the masses even for a boundary of positive measure. This establishes (14), with the indicated order of limits. The formula gives exact reals; it supplies no uniform rate in $k,N$.

### 7.3 Allocation of the masses

For every collection $J\subseteq\mathcal D$ compute
$$
 a_J=\sum_{I:\,J\subseteq I\subseteq\mathcal D}(-1)^{|I|-|J|}c_I. \tag{15}
$$
These are the probabilities that the set of attainable strict labels is exactly $J$, by inclusion–exclusion. If $a_\varnothing>0$ no assignment is regular at this threshold. Otherwise the answer, in the order $\mathcal D$, is the polytope
$$
 \boxed{\quad \mu(S)=\sum_{J\ni S}x_{J,S},\qquad x_{J,S}\ge0,\qquad
 \sum_{S\in J}x_{J,S}=a_J\quad(J\ne\varnothing).\quad} \tag{16}
$$
For example the sharp range of $\mu(S)$ is $[a_{\{S\}},c_{\{S\}}]$. The law is unique among regular assignments precisely when $\sum_{|J|\ge2}a_J=0$. For **quadratic**, uniqueness of the flow gives the four numbers directly: $\mu(S)=c_{\{S\}}$, one nested sum (14) for each $S$. For ReLU and a fixed priority order on outcomes, always taking the first attainable strict one gives $\mu(S)=\sum_{J:\min J=S}a_J$ in that order.

To prove (16), every regular assignment distributes the mass of each cell $J$ as indicated. Conversely the cells are Borel, and the Gaussian measure has no atoms. Cut each cell into pieces of the required masses by first-coordinate quantiles (each hyperplane has mass zero). On a piece assigned to $S$ take the least $k$ furnishing an infinite witness. For fixed $S,k$ the set of seed/path pairs meeting all the constraints is compact, with compact projection. It has a Borel selector: the seeds whose fibers hit an open set are a countable union of compact projections by exhausting that open set inside the compact path family, so the Kuratowski–Ryll-Nardzewski theorem applies. Paste the selectors by piece and $k$. On the null exceptional cell use any default selector, obtained the same way over increasing compact seed cubes without score tests. This constructs a measurable assignment of actual complete paths, regular at this threshold. In particular the endpoints and all joint allocations are attained, without external randomization.

### 7.4 Data for an arbitrary specified assignment

A measurable assignment can be supplied by approximations in Gaussian measure on finite path intervals. This gives a formula independent of any advance knowledge of its allocation. For integer $n\ge2$ request a rational step map of seeds to rational polygonal paths on $[0,n]$, with uniform path error at most $2^{-n^2}$ off a set of measure at most $2^{-n}$. Such maps exist by separability of continuous path space, finite truncation of a countable ball cover and approximation of measurable seed sets by finite unions of rational boxes in Gaussian measure. Use disjoint box partitions including an exterior default. This input convention imposes no computability hypothesis on the assignment.

At the endpoint of each polygon evaluate the centered logits $F'$ exactly. Assign the empty set if $\|F'\|^2\le 2^{-n^2}$; otherwise compare $A_j(F')$ with $\varepsilon_n^2V(F')$ for a rational approximation $|\varepsilon_n-\varepsilon|\le1/n$. Denote the resulting label on a seed cell $D$ by $S_n(D)$. For a specified assignment the four masses are
$$
 \mu^{\mathcal S}(S)=\lim_{n\to\infty}\sum_{D:\,S_n(D)=S}\gamma_\tau(D). \tag{17}
$$
Weights may be rounded to total error $2^{-n}$, treating the exterior by subtraction. Indeed by Borel–Cantelli the path estimates hold eventually almost surely. On each such seed the exact path is bounded, so the logit errors are $O_{\theta(0)}(2^{-n^2})$. Eventual silence is caught by the cutoff, and every nonsilent tail dominates the cutoff in norm by the exponential lower bounds. Consequently the computed scores converge to the same limits off silence, giving eventual correct labels at regular thresholds. Bounded convergence proves (17). In contrast to (17), (14)–(16) need no path data at all.

### 7.5 Quadratic flow: a single sequence of rational sums

For this smooth case one can also target the time-$n$ probabilities with error $2^{-n}$, then take a single limit. At any finite time the flow has invertible derivative by the linear variational equation. The silent set and the two equality sets $A_j=\varepsilon^2 V$ have Lebesgue measure zero in endpoint space: they are zero sets of nonzero polynomials by the nonsilent zero-score example of §3. Their pullbacks are null by local invertibility and a countable cover. Thus an adaptive box integration terminates at every fixed $n$:

1. Truncate to a rational cube with Gaussian tail below $2^{-n}/4$, for instance by Markov's inequality on the squared norm. Enclose all trajectories as in §7.2. On the larger box obtain rational bounds $M,L_1\ge1$ on field norm and derivative norm by interval arithmetic on the smooth field.
2. Refine seed boxes and an Euler mesh of step $h$ dividing $n$ together. Starting with the seed box radius $e_0$ about its center, use rational field evaluations accurate to $h$ in norm. A ball around the computed node with radius
$$e_{i+1}=(1+hL_1)e_i+(1+L_1 M/2)h^2$$
contains each next endpoint by the integral formula for the exact step. Restart finer if a computed node exits the larger box: the bound $e_i\le e^{nL_1}(e_0+n(1+L_1M/2)h)$ guarantees success under refinement by the unit buffer. At the endpoint use interval bounds on $\|F\|^2$ and both polynomial differences, refining the real inputs as well. Count a box when the logits are certified nonsilent and both signs are strict.
3. The undecided mass tends to zero by the null-set result and shrinking enclosures. Stop when its upper bound is below $2^{-n}/4$ and all numerical integration errors together are below $2^{-n}/4$, using the Gaussian integration procedure of §7.2. Assign the leftover mass arbitrarily. This gives the stated finite-time error, not an error bound on the limiting probabilities. Convergence to them follows from §5.

## 8. Verification scope

The accompanying Lean sources verify finite identities and inequalities. In particular `quad_four_subset_witnesses` checks the four quadratic examples, `chamber_cut` and `formal_balance_outside_cut` check the block obstruction, and `sign_branch_forces` checks the scalar forces in (11). The analytic and measure-theoretic arguments are given above. `verify_o55.py` independently checks the subgroup gradient identities and scores, enumerates the four-gate patterns, and includes supplementary examples and numerical diagnostics described in the guide.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#66](https://github.com/Math-for-AI-Safety/MAIS/issues/66) (`@nuodeng33`, 2026-12-10): MAIS-O55: an active mixed shrinking basin and the support of the quadratic law (progress).
