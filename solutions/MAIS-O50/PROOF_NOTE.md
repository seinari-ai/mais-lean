# Selection by gradient flow: finite tests, a moving atom and the choice of trajectory

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[MAIS-O50](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O50.md) · [A4, Question 5.10](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/agendas/A4/MAIS-A4.tex#L483)

The probabilities in (1) and the distribution in (3) have one common formula, an ordered limit of finite sums. It includes the cemetery mass. The finite problems use polynomial inequalities, rational boxes and the scalar normal CDF. A sequence of bits resolving choices of feasible continuations specifies the training law. Constant zero bits give a fully specified example; the same formula with arbitrary admissible bits gives **all** the laws in the question. In (3) even one CDF value can range over a nontrivial interval at fixed numerical parameters. Part (2) has answer **no**, already at $(m,n)=(3,2)$, independently of the choice rule.

## 1. Formula for both distributions

Write $q=1-S$, $0<q\le 1$. Use the loss as a sum, with importance $(1,I)$ and $2\lambda w_1^2w_2^2$ in (1), the unweighted loss plus $\lambda R$ in (2), and $L'$ in (3). We take $I,\lambda\ge0$. Let $F$ denote the corresponding objective. Set both biases to zero where there are two layers. The random input $a$ consists of the weight entries, in any fixed order, with law $\gamma_\sigma=N(0,\sigma^2\mathbf 1_d)$, where $\mathbf 1_d$ is the identity matrix; $d=2$ or $2mk$ for (1) or (3). The parameter vector at time zero is $y_0(a)$. All maxima of vector norms below use the Euclidean norm.

Here is an exact evaluation by ordered limits. There is no requested precision convention in A4. In particular the limits below need not have computable moduli; arbitrary Borel choices can encode arbitrary real numbers, as shown in §4. Each summand at finite indices is obtained **without** a flow oracle, equilibrium enumeration, basin volumes, or predicates on infinite paths.

### 1.1 The answers

Set $r_N(x)=\max(0,\min(1,Nx))$ and $b_N(s)=\max(0,\min(1,N+1-s))$. Define $A(f)$, for continuous scores $0\le f_N\le1$, by

$$ A(f)=\lim_{N\to\infty}\lim_{T\to\infty}\lim_{j\to\infty} B(N,T,j;f). \tag{1} $$

The finite sum $B$ is given in §§1.2–1.3. The three indices are integers. Write $C=A(1)$ for each model's convergence probability. In (1), at a trial endpoint with weights $x,y$, put

$$ D_N=r_N(x^2)(1-r_N(y^2)),\quad A_N'=r_N(y^2)(1-r_N(x^2)),\quad H_N=r_N(-xy). $$

The requested vector, in the order of the question, is

$$ \boxed{\big(A(D),\ A(A'),\ A(H),\ 1-A(D)-A(A')-A(H)\big)}. \tag{2} $$

The fourth entry includes $1-C$ for nonconvergence. In (3), for $1/m\le t<1$ use $r_i=\sum_l W_{il}^2$, $d_i=\max_l W_{il}^2-t r_i$ at the trial endpoint and

$$ G_{t,N}=1-\prod_{i=1}^k\left(1-r_N(r_i)(1-r_N(d_i))\right). $$

The law is

$$ \boxed{\nu([1/m,t])=A(G_t)\quad(t<1),\qquad \nu([1/m,1])=C,\qquad \nu(\{\dagger\})=1-C.} \tag{3} $$

This also gives the atom at every threshold by left differences, including at $1$. A zero row is skipped. If all rows vanish the assigned score is $1$ in the sense of A4's alignment convention: it contributes to the CDF at $1$ and at no smaller argument. Equations (1)–(3) apply at $S=0$ and include $m=1$ in (3).

### 1.2 Input for the choice rule and finite feasibility tests

Fix an enumeration of tests $(s_i,l_i,u_i)$, $i=1,2,\ldots$, with $s_i$ a nonnegative dyadic time, $l_i$ a coordinate of the **whole** state, and $u_i$ a dyadic number of either sign. Include every triple. Order them so that $s_i\in 2^{-i}\mathbb Z\cap[0,i]$; for example enumerate in increasing boxes of magnitudes and denominator exponents. The two possible cuts are

$$ y_{l_i}(s_i)\le u_i \quad\text{or}\quad y_{l_i}(s_i)\ge u_i. $$

At a cut, use the preferred side if feasible, the other side otherwise. Ties are allowed. A code specifies just the preferences: finite unions $E_{i,j}$ of dyadic boxes, with the bit $1_{a\in E_{i,j}}$ preferring the second side. For each $i$ require the bits eventually constant almost everywhere for $\gamma_1$ and at zero. Endpoints of boxes can be included or excluded. On exceptional inputs define the infinite preference by limsup. Every code works, including $E_{i,j}=\emptyset$. Preferences matter when **both** sides are feasible. Section 1.4 proves that this representation covers exactly the Borel choices up to null sets for every $\sigma$, including the point mass at $\sigma=0$. The code can depend on the fixed parameters if the training law does.

Put $V(y)=-\partial^C F(y)$. Use its graph as follows. For each support face of the data cube, multiply by its probability $q^{|J|}S^{m-|J|}$, $J$ the continuous coordinates. Divide that cube into activation cells by the signs of the affine inputs to the first layer, and within each cell by the output signs. Use a consistent tie convention, splitting a cell just once when a test vanishes identically. All cells are polytopes; integrate the squared affine residual on them. This is finite real algebra: enumerate intersections of independent active constraints, reject infeasible vertices, triangulate by recursively coning boundary faces to barycentres, and integrate each simplex by affine substitution and the standard moments of degree at most two. Lower-dimensional pieces inside a positive-dimensional face have measure zero; evaluate dimension zero by substitution. This constructs a semialgebraic graph of $F$ including every degenerate case. The penalty is polynomial. On compact parameter balls the network, and hence the squared residual, is uniformly Lipschitz in the parameters for $x$ in the data cube. The Clarke graph can now be formed by the ordinary first-order differentiability test, taking limits of gradients at differentiability points and convexifying each fiber. Gradients are locally bounded. In state dimension $p$, convexification uses at most $p+1$ points by Carathéodory. These operations are all real quantifier elimination problems.

At index $j\ge T$, use a mesh of width $h=2^{-j}$ on $[0,j]$. Set $E=F(y_0(a))$. Solve for mesh states $Y_i$ with $Y_0=y_0(a)$ subject to

$$ \|Y_i-Y_0\|^2\le ihE,\qquad
 (Y_{i+1}-Y_i)/h\in\operatorname{conv}\!\bigcup_{\|z-Y_i\|^2\le hE} V(z). \tag{4} $$

Impose the first condition at every node and the second on every step. At most $p+1$ graph witnesses suffice per step. Starting with (4), greedily append the first $j$ cuts in order, testing feasibility after each proposed addition, using $E_{i,j}$. From the final nonempty compact set of nodal arrays choose the lexicographic minimum, successively minimizing each coordinate. This is a finite semialgebraic prescription. Extra variables witnessing the inclusions are projected out. Denote the interpolant by $Y$. Use the score

$$ U(a)=b_N\!\left(\max_{0\le l\le T,\ l\in\mathbb Z}\|Y(l)\|\right) f_N(Y(T)). \tag{5} $$

### 1.3 The finite sum

Set $U=0$ outside $[-j,j]^d$. On that box take half-open dyadic subboxes $Q$ of a common mesh (assign the outer faces consistently). Compute $L_Q=\inf_Q U$ and $H_Q=\sup_Q U$ by quantifier elimination. Refine until $\sum_Q(H_Q-L_Q)\gamma_\sigma(Q)<2^{-j}$. This terminates: at each fixed triple of indices $U$ is bounded and semialgebraic, hence continuous off a finite union of sets of smaller dimension. The Gaussian weights are products of differences of scalar normal CDF values. Use strict upper enclosures of the sum, refined to error $<2^{-j-2}$ at each mesh, so equality at an intermediate mesh need not be resolved. Set

$$ B(N,T,j;f)=\sum_Q L_Q\gamma_\sigma(Q). \tag{6} $$

For $\sigma=0$ use $U(0)$ directly. Values at $j<T$ are immaterial. Gaussian arithmetic in (6) may also be rounded to $2^{-j}$. With algebraic data all finite real-algebra tests are effective, and for arbitrary real data the formula uses exact comparisons in the ordered field of the parameters. The same construction evaluates all coordinates jointly by a common refinement.

### 1.4 Why the tests converge

For a locally Lipschitz semialgebraic objective the Clarke map is locally bounded and upper semicontinuous with nonempty compact convex values. The chain rule along absolutely continuous paths holds for **every** subgradient at almost every time by Whitney stratification ([Davis, Drusvyatskiy, Kakade and Lee, Theorem 5.8](https://arxiv.org/abs/1804.07795)). Thus each solution of $\dot y\in V(y)$ satisfies

$$ F(y(t))+\int_0^t\|\dot y(s)\|^2\,ds=E,\qquad \|y(t)-y(s)\|^2\le E|t-s|. \tag{7} $$

Local existence follows by Euler polygons on a ball with bounded velocities and compactness, using the closed-limit argument below. Equation (7) gives continuation for all finite times, including from kinks. In particular all solutions on a finite horizon extend. Their samples satisfy (4), by (7) and averaging the inclusion over each step; the convex hull in (4) is compact. The same compactness and closed graph make the finite nodal constraints closed on their bounded domain.

Conversely, take any sequence of feasible arrays with $j\to\infty$. On each fixed interval the node radius in (4) bounds all nearby graph arguments. Local boundedness then gives a common Lipschitz constant there. Arzelà–Ascoli and a diagonal subsequence yield local uniform convergence to a path $y$. At any differentiability time $t$ of the limit and for any $\epsilon>0$, upper semicontinuity puts all the velocities on a sufficiently small interval around $t$ inside $V(y(t))+\epsilon\overline B$ for all sufficiently late polygons: the graph arguments differ from their left endpoints by at most $\sqrt{hE}$, and the endpoints approach $y(t)$ on that interval. The same closed convex set contains the limit's difference quotients based at $t$, then its derivative. Let $\epsilon\downarrow0$. This proves the inclusion; fixed closed cuts survive the limit. The proof also gives compactness of the complete solution set in the topology of local uniform convergence.

For a **fixed finite** list of cuts, feasibility at level $j$ therefore stabilizes to exact feasibility. Indeed every true solution is sampled at every sufficiently fine level; infinitely many feasible levels produce a true solution by the preceding argument. Induction on the prefix length shows that wherever the preferences stabilize, so does every finite prefix of chosen sides. The nested compact solution sets cut out by those prefixes have exactly one common member: two different paths differ at a dyadic time and a dyadic threshold strictly between their values distinguishes them. Every subsequential limit of the selected arrays is this member. Thus the whole sequence converges locally uniformly. The same finite-prefix argument makes exact feasibility Borel in $a$ as a pointwise limit of semialgebraic tests. With limsup preferences the exact selected path is Borel: its dyadic evaluations are determined by the cuts, and those evaluations generate the Borel sets in path space.

Conversely, given any Borel selector, prefer the side containing its path at each test, taking the first on equality. These are Borel sets of inputs. Approximate the $i$th set at level $j$ by a finite dyadic union to within $2^{-j}$ in $(\gamma_1+\delta_0)/2$ measure. This is possible by the generating algebra and finite-measure approximation. Summability and countability give simultaneous stabilization almost everywhere, also for every positive $\sigma$ by absolute continuity, and at zero. The nested tests recover the given choice there. This describes the data in (1) without imposing a particular continuation at a kink.

For fixed $N,T$, equations (4)–(6) and bounded convergence now yield the expectation of (5) on the selected path. For the next limit, if the integer samples are bounded, (7) bounds the entire path. Apply the nonsmooth Kurdyka–Łojasiewicz inequality on a containing ball to $F-\lim_{t\to\infty} F(y(t))$ ([Bolte, Daniilidis, Lewis and Shiota, Theorem 11](https://arxiv.org/abs/math/0601530)). Unless the energy has reached its limit and the path is constant, the desingularizing function $\psi$ satisfies $\psi'(F-F_\infty)\|\dot y\|\ge1$ on the tail. By (7) the derivative of $\psi(F-F_\infty)$ is at most $-\|\dot y\|$. The tail has finite length. Hence the path converges. If the samples are unbounded, the running maximum eventually exceeds $N+1$ for every fixed $N$, killing the score **even on recurrent paths**. Thus the second limit evaluates to zero on divergence and to $b_N(\sup_l\|y(l)\|) f_N(y_\infty)$ otherwise. In the last limit this collar tends to one on every convergent path. The tests in (2) and (3) stabilize pointwise to the required indicators, including at equalities. Bounded convergence proves all three formulas. No assertion about transversality of the initial plane or a global invariant box enters the computation.

`PathLaw.lean` checks the prefix, compact intersection, score, running maximum and ordered integral arguments. Its `selection_law` uses pointwise resolution of bounded paths and almost-everywhere convergence of each finite probe, established above for these two objectives.

## 2. A criterion for reversing the proposed monotonicity

Suppose on a nontrivial interval of penalties an event of initial probability $\Delta>0$ leads to coherence $c(\lambda)$, strictly increasing in $\lambda$. No information on the rest of the population is required. Choose $l>1/\Delta$ and $l+1$ increasing penalties $t_0,\ldots,t_l$ in this interval. Put $c_i=c(t_i)$ and let $P(t,c)$ be the probability of coherence at most $c$, counting divergence as $+\infty$. Then

$$ P(t_{i+1},c_{i+1})-P(t_{i+1},c_i)\ge\Delta. $$

If $P(t_{i+1},c_i)\ge P(t_i,c_i)$ for every $i$, summing gives $1\ge l\Delta$. This contradiction is `part2_staircase_obstruction`. It even gives a decrease of at least $\Delta-1/l$ at some step, by summing with the decrements included.

## 3. The rising atom from zero biases

**Theorem.** For the unweighted $(m,n)=(3,2)$ system and every $S$ sufficiently close to $1$ from below, for each $\sigma>0$ there are $0<\lambda_1<\lambda_2$ and $0<c<1/\sqrt2$ with $P(\lambda_1,c)>P(\lambda_2,c)$. The two penalties and threshold can be chosen to work for any one fixed selection law; the common initial ball below works for every law.

We construct a strict local minimum modulo rotation, prove its motion, and place a ball of the **zero-bias** initial plane in its basin. It suffices to do the basin calculation at one interior penalty with positive derivative of coherence: a whole interval and a common ball then follow by openness. We work at $\lambda=\alpha q$ in time $\tau=qt$, the gradient time for $F/q$.

### 3.1 Exact dilute potential and branch

Work in coordinates modulo rotation

$$ W_1=r_1(\cos\phi,-\sin\phi),\quad W_3=r_3(-\sin\phi,\cos\phi),\quad
 W_2=\varepsilon (\cos(\pi/4+\omega),\sin(\pi/4+\omega)). $$

For $i=1,3$ put $u_i=r_i^2-1$, $z_i=-b_i$, $h_i=W_i\cdot W_2=r_i\varepsilon\cos(\pi/4+\phi\pm\omega)$ with the plus sign for $i=1$, and $g=W_1\cdot W_3=-r_1r_3\sin 2\phi$. Take $h_i>0$, $z_i\ge0$, $b_2\ge0$. The middle output is linear in the preactivation on the data cube; its optimal bias is

$$ b_2=q B,\qquad B=(1-\varepsilon^2-h_1-h_3)/2. $$

We use this where $B>0$. Completing the square leaves exactly $(b_2-qB)^2/q$ in $F/q$ in addition to its minimum in $b_2$.

For fixed remaining variables with $0\le z_i<1+u_i$, the limit of that minimized potential as $q\downarrow0$ is

$$
 \Psi_\alpha=\frac{(1-\varepsilon^2)^2}{3}+
 \sum_{i=1,3}\left[J(u_i,z_i)+K(h_i,z_i)+K(g,z_i)+(1/3+2\alpha)h_i^2\right]+2\alpha g^2, \tag{8}
$$

where

$$ J(u,z)=u^2/3-uz+z^2-\frac{(2+u)z^3}{3(1+u)^2},\qquad
 K(h,z)=\begin{cases}(h-z)_+^3/(3h)&h>0,\\0&h\le0.\end{cases} $$

Indeed the zero-input face contributes zero to the outer outputs. A face with one continuous input has weight $q(1-q)^2$. On the target input integrate $x^2$ up to $z/(1+u)$ and $(ux-z)^2$ thereafter (`Dynamics.self_integral`); on each other input integrate $(hx-z)_+^2$. The multi-input faces after division by $q$ have order $O(q)$, also in first derivatives locally where both outer norms stay positive. To see the latter statement directly, condition on all but the target coordinate. When that coordinate is continuous, the integral of its switched derivative is locally Lipschitz because the coefficient $1+u$ stays bounded below and the switching interval has length at most a constant times the perturbation. When it is zero, the squared positive part has Lipschitz derivative. This reasoning also gives local Lipschitz gradients at $z_i=0$ for each fixed $q>0$. On $z_i\ge0$ the zero-input term and its derivative vanish, including on the boundary.

Set $\alpha_c=11/96$ and $\eta=\alpha_c-\alpha>0$. Scale

$$ \varepsilon=\eta s,\quad \phi=\eta p,\quad u_i=\eta U_i,\quad z_i=\eta Z_i,\quad
 H_i=s\cos(\pi/4\pm\omega). $$

Near positive $s$, $\omega=p=0$ and the ray below, $(\Psi_\alpha-1/3)/\eta^2$ is analytic through $\eta=0$ from the positive side. Here $0<z_i<h_i$ and $g<z_i$ strictly; $K(g,z_i)=0$. Its leading term is

$$ E=8\alpha_c p^2+\sum_{i=1,3}\left( U_i^2/3-U_i Z_i+Z_i^2+
       (H_i-Z_i)_+^3/(3H_i)-5H_i^2/48\right). \tag{9} $$

For $Z_i/H_i=\gamma\le1$, $U_i/H_i=\delta$, the summand divided by $H_i^2$ is

$$ (\delta-3\gamma/2)^2/3 + (2\gamma-1)^2(11-4\gamma)/48. $$

For $\gamma\ge1$ replace the last term by $\gamma^2/4-5/48$. Hence at $p=0$, $U_i=3H_i/4$, $Z_i=H_i/2$ the normal Hessian in $(p,U_1,U_3,Z_1,Z_3)$ is positive definite. In applying (9) off this neighborhood, one must add the two nonnegative leading terms from $K(g,z_i)$ whenever the cross-input is active. At $p=0$, $Z_i\ge0$ those terms and their first derivatives are zero.

By the implicit function theorem minimize the five normal variables locally at fixed $(s,\omega)$; they change by $O(\eta)$. The minimized expression is $\eta V(s,\omega)+O(\eta^2)$, analytically with derivatives, where

$$ V=-2s^2+\frac5{12}s^3\big(\cos^3(\pi/4+\omega)+\sin^3(\pi/4+\omega)\big). \tag{10} $$

For clarity, evaluate the cubic on the zero set of (9). Writing $K_0=5/48+1/3+2\alpha_c=2/3$, the substitution $h_i^2=\eta^2 H_i^2(1+\eta U_i)$ at $p=0$ contributes $K_0(3/4)H_i^3$ at cubic order, since the derivatives in $U_i,Z_i$ of the minimized quadratic vanish. The cubic in $J$ subtracts $(2/3)(1/2)^3H_i^3$. Decreasing $\alpha$ subtracts $2s^2$. These give (10).

At $s_*=16\sqrt2/5$, $\omega=0$, (10) has a strict minimum with positive Hessian: the radial curvature is $4$, the angular factor has second derivative $3/\sqrt2$, and the mixed derivative vanishes. Another implicit function theorem, now after division by $\eta$, gives an analytic critical branch with positive full transverse Hessian for small $\eta>0$, by the Schur complement. Reflection interchanging the two outer columns fixes $\omega=0$ on the branch by local uniqueness. For its angle, $\partial_p E=16\alpha_c p$; the first correction at the zero set is $-2K_0 s^2\cos(2\omega)$ since

$$ \cos^2(\pi/4+\phi+\omega)+\cos^2(\pi/4+\phi-\omega)=1-\sin(2\phi)\cos(2\omega). $$

Thus $\varepsilon=s_*\eta+O(\eta^2)$ and $\phi=(8/11)s_*^2\eta^2+O(\eta^3)>0$. The two middle-to-outer normalized inner products dominate $|\sin(2\phi)|$, so

$$ \mu_*(\alpha;0)=\cos(\pi/4+\phi)=1/\sqrt2-(2048\sqrt2/275)\eta^2+O(\eta^3). \tag{11} $$

Analyticity permits differentiation, giving $\partial_\alpha\mu_*>0$. The coefficients and face tests are checked in `O50.lean` and `Dynamics.lean`.

### 3.2 Entry, including the initial transient

We next fix the desired initial radius in the scaled coordinates. Along the subspace invariant under exchanging axes and outer features, put $\omega=0$, $U_1=U_3=U$, $Z_1=Z_3=Z$, and $h=s/\sqrt2$. The actual Euclidean flow stays in this subspace, with its bisector fixed. In $(h,U,Z,p)$ the induced metric divided by $\eta^2$ is diagonal, with entries

$$ 2,\quad 1/(2(1+\eta U)),\quad 2,\quad 2(1+\eta U). $$

Indeed each outer radius contributes $du^2/(4(1+u))$, and the two angular speeds have equal magnitude. At $\eta=0$, $p=0$ is invariant. On this plane the negative metric gradient of the leading energy is exactly

$$
 \dot h=h\left[5/24-(1-Z/h)_+^2(2+Z/h)/3\right],\quad
 \dot U=4Z-8U/3,\quad
 \dot Z=U-2Z+(h-Z)_+^2/h. \tag{12}
$$

In particular this argument uses the metric in physical time, rather than assigning unit speed to the tangent of the critical ray.

Start at $(h_0,0,0)$ with $h_0>0$. Then $h>0$ at every finite time, $Z$ becomes positive immediately, and $U$ becomes positive by its linear equation. The nonnegative octant is invariant by the signs at its faces. The following trap also proves global existence and rules out decay to zero. For every $0<a<b$, the box

$$ [a,b]\times[3a/4,3b/4]\times[a/2,b/2] $$

is forward invariant. The sign of $\dot h$ is the sign of $Z-h/2$, by the factorization $(r-1/2)(11-2r-4r^2)/12$ for the bracket when $r=Z/h\le1$, and the positive constant above $1$. On $Z=a/2$, $(h-Z)_+^2/h\ge a/4$; on $Z=b/2$ it is at most $b/4$. The two $U$ faces are immediate (`Dynamics.ray_box`). These inward weak inequalities suffice by local Lipschitz continuity, or by differentiating the squared distance to the box and applying Grönwall. At any small positive time the point is in such a box. A limit point must be critical: energy decreases by the squared metric speed and any neighborhood of a noncritical point costs a positive amount on each return to a smaller neighborhood, by bounded speed. The critical points in the box are exactly $(h,3h/4,h/2)$ by (12). For each limit point the arbitrarily small boxes around it trap the rest of the orbit after a visit. This proves convergence to a **positive** point on the ray.

Equation (12) is homogeneous of degree one. If the limiting $h$ starting at $1$ is $d>0$, start instead at $h_0=s_*/(\sqrt2 d)$. The limiting point then has $s=s_*$ exactly. The corresponding initialization is

$$ W_1=e_1,\quad W_3=e_2,\quad W_2=\eta h_0(e_1+e_2),\qquad b=0. \tag{13} $$

We give details passing from this leading trajectory to a trapping sublevel, since mere attraction in the normal variables would not suffice. Use first the field of (8) on $z_i\ge0$. On any fixed finite portion of (12) the scaled field is locally Lipschitz and differs from the leading one by $O(\eta)$. For $h>0$ bounded away from zero this follows by substituting in (8), using the Lipschitz derivative of $x_+^2$ in the integral defining the cross terms, including at $p=Z=0$. For comparisons at the boundary one may extend the formula for $J$ analytically to small negative $Z$ and use $\int_0^1(Hx-Z)_+^2 dx$ for the cross terms there. The true trajectory stays on $Z\ge0$: initially $\dot Z=h_0>0$ in (12), uniformly positive on a short initial neighborhood, and thereafter the limiting $Z$ has positive minimum on each fixed compact time interval away from zero. Continuous dependence gives the same facts for small positive $\eta$. The extended field thus serves just to justify a one-sided comparison.

Choose a small closed disk $D$ in $(s,\omega)$ centered at $(s_*,0)$ on which $V$ is strictly convex. Choose a closed small tube over $D$ in the five normal coordinates about the zero set of (9), in the analytic region of §3.1. For sufficiently small $\eta$ there is a unique critical point there: the normal Hessian is uniformly positive and the normal minimum is interior; after normal minimization and division by $\eta$ the Hessian on $D$ stays positive. On the boundary of the tube the scaled potential is at least

$$ \eta(V(s_*,0)+3\delta) \tag{14} $$

for some fixed $\delta>0$. On the normal walls this follows from a fixed positive lower bound on $E$; over $\partial D$ use the uniform expansion of the normal minimum and choose $4\delta<\min_{\partial D}V-V(s_*,0)$.

Inside this tube write the scaled potential as $E+\eta E_1+O(\eta^2)$. In the invariant subspace there are uniform bounds $c\sqrt E\le\|\nabla E\|\le C\sqrt E$, by Taylor's formula in the normal directions and uniform positive normal Hessian. The metric and its inverse are uniformly bounded and positive. Along the perturbed field this gives, up to exit,

$$ \dot E\le -c_1 E+C_1\eta^2,\qquad \|\dot Y\|\le C_2(\sqrt E+\eta) \tag{15} $$

for the scaled coordinates $Y$, absorbing the mixed product by completing a square. Choose a smaller open neighborhood of the central ray point with closure in the tube where $E_1<V(s_*,0)+\delta$. At a sufficiently late **fixed** time $T_0$, the solution of (12) is as close to the central point as desired. So is the perturbed solution for all sufficiently small $\eta$. On an additional interval of length $L=2\log(1/\eta)/c_1$, (15) bounds displacement by $C_3(\sqrt{E(T_0)}+\eta L)$, by integrating the exponential estimate. Choose $T_0$ first so the first term is smaller than a quarter of the interior margin, then $\eta$ so the second is also smaller than a quarter. The first-exit argument now keeps the solution inside that smaller neighborhood. At $T_0+L$, $E=O(\eta^2)$, hence the scaled potential is below $\eta(V(s_*,0)+2\delta)$. This proves entry with a strict energy margin. It avoids any inference from a formal reduced velocity over a diverging time interval.

### 3.3 Persistence at positive density and on an initial ball

Fix one sufficiently small positive $\eta$ from §3.2. The time $T_0+L$ is now finite. On a neighborhood of the whole comparison orbit we have $h_i>0$, $B>0$, and $1+u_i$ bounded away from zero. The middle bias obeys $db_2/d\tau=2B-2b_2/q$, starts at zero and stays in $[0,q\sup B]$ as long as that neighborhood is respected. In the other variables the field differs from that of (8) by $O_\eta(q)$ uniformly for $z_i\ge0$, by the face estimates and the bound on $b_2$. There is no derivative of size $1/q$ in those components. The initial strict inward derivative of $Z$ and then its positive margin persist for small $q$ by Grönwall on the fixed interval, stopping at first exit as above. Thus (13) enters the interior of the tube. At entry the additional scaled bias energy $(b_2-qB)^2/(q\eta^2)=O_\eta(q)$ preserves the strict gap in (14).

On the tube the finite-$q$ potential minimized in the middle bias is analytic in the spatial variables and $q$ through zero: each outer preactivation is strictly negative at vertices with just the other outer feature present or at the origin, and strictly positive at all other vertices. Shrink the tube at the outset to ensure these signs. Integrals on a cube or any face with these strict signs depend analytically on the coefficients: edge intersections depend rationally on opposite-sign endpoint values, the incidence of the cut faces is constant, and barycentric subdivisions integrate the polynomial pieces. For the middle output use its linear formula. Thus all the Hessian, critical point and wall conclusions persist for small $q>0$. The extra bias coordinate has positive curvature $2/q$ before scaling, and the wall $b_2=0$ points strictly inward since $B>0$. The orbit stays trapped by decreasing energy; $b_2$ is bounded by its equation. In the original space the orbit of rotations is compact. The convergence argument of §1.4 gives a limit, necessarily critical by the closed graph and energy identity. Its coherence is the persisting branch value.

By the implicit function theorem this branch and its derivative in $\alpha$ depend continuously on $q$ near the fixed $\eta$. Exchange of outer features still fixes $\omega=0$, and (11) gives strict increase in $\alpha$ on an interval at each small positive $q$. Finally the field at fixed $q$ is locally Lipschitz along the entire finite entry trajectory (all three self coefficients are positive). Continuous dependence and the strict entry margin give a common nonempty open ball in the weight plane with biases fixed at zero, and a common nontrivial closed subinterval of penalties leading to the branch. The ball has positive Gaussian probability for every $\sigma>0$. Apply §2, proving the theorem.

## 4. How much does the Borel choice matter in (3)?

**Theorem.** For every $k\ge m\ge2$, $0\le S<1$ and $\sigma>0$, there is a threshold $t<1$ at which the set of possible values in (3) contains a nondegenerate interval. The selectors can agree off an open box of initial weights. Thus the numerical parameters alone leave (3) undetermined.

### 4.1 A full-dimensional stationary test

Use a single hidden unit and a single target $x_1=x$ with

$$ h=(w\cdot X+\beta)_+,\qquad g=(c-u h)_+,\qquad J=\mathbb E(g-x)^2. $$

Write $\mu=q/2$ in this section and $v=\operatorname{Var}(x)$. If $J<v$, $u>0$, and the state is Clarke critical, then $-u w=e_1$.

Indeed $c>0$ and the open band $0<c-u h<c$ meets the interior of the cube: otherwise continuity and connectedness force a constant output on the cube. Test the gradient against the direction

$$ \delta w=-e_1/u-w,\qquad \delta\beta=c/u-\beta,\qquad \delta u=\delta c=0. $$

In the band the derivative of the residual square is $-2(g-x)^2$, outside the closed band it is zero. On a switching face the contribution to the Clarke inner product lies between that same nonpositive value and zero when the hidden input is zero or the output preactivation is zero. For a direct justification, use nearby generic parameters where switches have zero data mass, differentiate on the strict cells and take limits. Such parameters have full Lebesgue measure: condition on all other parameters and vary the corresponding bias, using Fubini. The Clarke hull may be taken off that null set. Evaluate the direction at those nearby parameters; the error from moving the direction tends to zero by local Lipschitz bounds. Each strict-cell integral is nonpositive and the negative contribution from any compact subregion of the open band persists. Consequently criticality forces $g=x$ throughout the interior band, since the full-dimensional input part has density $q^m>0$. Comparing affine coefficients gives the assertion (`Dynamics.band_direction`).

### 4.2 An escape strictly below the best constant

For a small $e>0$ take

$$ -2<w_1<-1,\quad e<w_i<2e\ (2\le i\le m),\quad e<u<2e,\qquad \beta=c=0. \tag{16} $$

We construct a trajectory from every such point with $J<v$ at a finite time. All estimates are uniform over this box, with constants allowed to depend on $m,q$.

On strict gates, with $D=1_{c-uh>0}$, $A=1_{w\cdot X+\beta>0}$, $r=g-x$, the velocity components are

$$ c'=-2\mathbb E[rD],\quad u'=2\mathbb E[rhD],\quad (w',\beta')=2u\mathbb E[rDA(X,1)]. \tag{17} $$

Inequalities obtained from these formulas on strict cells extend by limits and convex hulls, with weak gate inequalities at a tie, by the same generic-parameter argument. First start at $0<c(0)\le e^2$ and take a limit as $c(0)\downarrow0$. On $0\le t\le1$, while $u,c>0$, we have

$$ u+|\beta|+\sum_{i\ge2}|w_i|+|w_1(t)-w_1(0)|=O(e),\qquad
 c(t)=\mu(1-e^{-2t})+c(0)e^{-2t}+O(et). \tag{18} $$

In the exponentials here and below $e^x$ denotes the exponential. For the first bound use $|r|\le1+c$, $c'\le2$, and $h\le|\beta|+\sum_{i\ge2}|w_i|$ while $w_1<0$, then Grönwall in (17); this also keeps $w_1<0$. Wherever the hidden gate can be active we now have $x=O(e)$. Thus $u'\ge-Ce^2$, $w_i',\beta'\ge-Ce^2$ since $r\ge-x$. In particular $u\ge e/2$, $w_i\ge e/2$ for $i\ge2$, and $\beta\ge-Ce^2$. On the inactive output set, $c\le uh=O(e^2)$ and $x=O(e)$ since $c>0$. On the active set $g=c+O(e^2)$. This gives $c'=2(\mu-c)+O(e)$, proving the second bound and keeping $c(t)\ge\mu t/2$ for $0\le t\le1$. The estimates close by first exit. Compactness as in §1.4 gives a solution satisfying that lower bound from $c(0)=0$. Conversely the estimates apply to any such selected solution.

At $t=1$, $c\ge\mu/2$. Continue until $z=\beta(t)-\beta(1)$ reaches a fixed small $\delta>0$. We claim throughout this interval

$$ 0\le w_i'\le z',\quad u'\ge0,\quad u\le C(e+z),\quad
 \mu/2\le c\le2\mu,\quad uh\le\mu/8,\quad x\le\mu/8\ \text{where the hidden gate can be active}. \tag{19} $$

To verify the continuation, the last inequalities yield $g-x\ge\mu/4$ on that gate, with the output strictly active everywhere. Thus (17) gives the velocity signs and $c'=2(\mu-c)+2u\mathbb E h$ traps $c$. Since each $w_i$ increases by at most $z$, $w_1<-1/2$, $h\le C(e+z)$ and $x\le C(e+z)$ on the hidden gate. Also $(u^2)'\le2(\sup h) z'$ by (17), giving $u\le C(e+z)$. These bounds improve the two smallness conditions for small fixed $\delta$ and then small $e$. This proves (19).

Throughout, on $x_2\ge1/2$, $x_1\le c_0(e+z)$ with a sufficiently small fixed $c_0>0$, we have $h\ge c_0(e+z)$ by (18), $w_1\ge-3$ and the nonnegative changes of the weights. This rectangle has probability at least $c_1(e+z)$ even at $S=0$, by the continuous component. Therefore

$$ c_2u(e+z)\le z'\le C u,\qquad u'\ge c_2(e+z)^2. $$

The hitting time $t_\delta$ is finite since $u\ge e/2$; it tends to infinity as $e\downarrow0$ since $z'\le C(e+z)$. Moreover $(u^2)'\ge c_3(e+z)^2 z'$, so $u(t_\delta)\ge c_4\delta^{3/2}$.

Subtracting the squared errors of $g$ and of the constant $c$ gives on this interval

$$ J\le v+(c-\mu)^2-(\mu/2)u\mathbb E h\le v+(c-\mu)^2-c_5 u(e+z)^2 $$

by (19) and `Dynamics.escape_gain`. If $c$ hits $\mu$ this gives the strict improvement there. For sufficiently small $e$, (18) gives $c(1)<\mu$. If it stays below $\mu$, the equation for $c$ gives $\mu-c(t_\delta)\le\mu\exp(-2(t_\delta-1))$. The last negative term at $t_\delta$ stays bounded away from zero for fixed $\delta$. Again $J<v$.

### 4.3 Lifting and choosing the two laws

Take every decoder entry strictly negative, $V_{11}=-u$. Take the first encoder row as in (16) and every other row strictly negative. Fix a threshold $t$ strictly between $4/(4+(m-1)e^2)$ and $1$ and choose those other rows in bounded open boxes of alignment above $t$. Choose bounded negative intervals for the unused decoder entries. This gives a positive Gaussian mass box $B$. On $B$ the first row's alignment is at most $t$.

One complete trajectory freezes at its initial value: approach with every output bias strictly negative, where the network is zero. For a second one let just the four blocks in (17) evolve. All other rows and entries stay fixed. This lifts the reduced inclusion to the full one: approach the unused hidden biases and output biases from below, so that all unused units and outputs are strictly dead on the entire cube. Generic limiting gradients of the reduced loss then extend with zero entries elsewhere, and so do their convex combinations. The reduced path can be chosen Borel by §1.2, imposing also $c(t)\ge\mu t/2$ at every dyadic mesh point of $[0,1]$ in (4). These closed constraints have a solution by (18) and pass to the limit. They enforce the lower bound at all times in that interval.

After reaching $J<v$ we have $u>0$ permanently, since $u=0$ gives a constant and energy cannot increase. If the trajectory has a finite limit, that limit is critical: otherwise closed graph and local boundedness give a strictly positive lower bound on speed near it, contradicting (7). It has $J<v$ and $u>0$ by continuity. Section 4.1 gives alignment one in the first row; the other rows have alignment above $t$. Divergence gives $\dagger$, also outside $[1/m,t]$. Consequently the frozen choice on $B$ adds exactly $\gamma_\sigma(B)$ to the CDF at $t$ over the escaping choice, with the same Borel policy elsewhere. Switching on arbitrary Borel subsets of $B$ realizes every intermediate value by atomlessness. This proves the theorem. The box is independent of $\sigma>0$.

## 5. A closed part of the distribution as a check

For $m=2$, consider the event $\mathcal F=\{V<0,\ \exists y\ge0: W^\top y>0\}$ with entrywise signs. Every selector freezes there. At the initial point each output preactivation is bounded above by $-\kappa\sum x_i$ on the nonnegative cube for some $\kappa>0$, by the indicated positive combination of rows and negativity of $V$. In a ball of radius $r$ about it, an active output requires $\sum x_i=O(r)$, and its residual is $O(r)$. All Clarke velocities there are $O(r)$, so Grönwall gives stationarity.

Condition on every initial row having alignment at least $t\in[1/2,1)$, which has probability $(4\arccos\sqrt t/\pi)^k$. The independent row angles still choose quadrants uniformly. In quadrants II and IV the angles measured from the start of the quadrant have the same continuous conditional law. Failure of the positive-combination condition requires no row in quadrant I; by the planar slope test it then requires all IV offsets to be below all II offsets, up to null ties. Indeed a pair with offsets $u$ in II and $v$ in IV spans a positive vector just when $\tan v>\tan u$, and if all slopes are ordered in the opposite way a nonnegative normal separates all the rows from the positive quadrant. With $a,b$ rows in II,IV the ordering has probability $1/\binom{a+b}{a}$. Including the quadrant III rows gives failure probability

$$ 4^{-k}\sum_{s=0}^k\binom{k}{s}(s+1)=\frac{k+2}{2^{k+1}}, $$

independent of $t$. The tail submeasure supported on $\mathcal F$ is thus exactly

$$ \nu_{\mathcal F}([t,1])=2^{-2k}\left(1-\frac{k+2}{2^{k+1}}\right)\left(\frac4\pi\arccos\sqrt t\right)^k. $$

At $t=1$ use continuity from above. This check works throughout $0\le S<1$ for $\sigma>0$. Equation (3) computes the full CDF without needing to subtract or identify this event first.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#61](https://github.com/Math-for-AI-Safety/MAIS/issues/61) (`@nuodeng33`, 2026-12-10): MAIS-O50: an explicit component of the limiting alignment law (progress).
