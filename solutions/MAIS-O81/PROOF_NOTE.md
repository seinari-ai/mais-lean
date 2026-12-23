# MAIS-O81: A moving optimum can rule out every window schedule

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Answer to [Problem 6.1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O81.md).** The compact-domain assumptions admit a counterexample. On a fixed full-dimensional compact semialgebraic domain with a constant positive prior, the optimal rung has local learning coefficient $2$ for every target. Its centered free energy is at least $(15/4-o_p(1))\log n$ for **every** radius on the moving interval. This excludes all proposed pairs $(\Lambda,\delta)$, even if one may choose the saddle values freely. Section 2 gives the schedule-dependent correction, including the transition between the tube scale and the thermal scale.

The answer changes for domains containing a neighborhood of the origin. Sections 3–4 prove the uniform expansion there with $\delta_{q,n}=1/(\sqrt n\log(n+2))$. Its coefficients decrease along the chain. This positive result explains why a fixed-target dimension calculation alone misses the compact-domain obstruction.

Write $AB$ for the prediction matrix, naming the output factor first. This exchanges the two variable names in the agenda and preserves Euclidean distances. The well-separated family, $C_k(q)$, the interval $J_q=[\sqrt{n_1(q)},2n_r(q)]\cap\mathbb N$ and the nested i.i.d. samples are as in MAIS-A7, Problems 3.11(a) and 6.1. Write $U_k(\delta)$ for the specified tube in $W$ about $C_k(q)\cap W$. For any such $U$ its centered free energy is
$$F_{q,n}(U)-n\inf_U L_{q,n}=-\log Z(U),\qquad Z(U)=\int_U e^{-n(L_{q,n}-\inf_U L_{q,n})}\varphi\,dw.$$

## 1. One uniform sample estimate

Let $D=AB-\Phi(q)$, let $\xi_i$ be the independent standard normal label noise, and put $S_n=n^{-1}\sum_i x_ix_i^T$, $T_n=n^{-1}\sum_i\xi_i x_i^T$. Up to an additive term independent of $w$, the empirical loss is exactly
$$\ell_n(D)=\tfrac12\operatorname{tr}(DS_nD^T)-\langle D,T_n\rangle_F.$$
In particular **equal products give identical losses for every sample**. The centered entries of $S_n-I$ and $T_n$ are averages of fixed-dimensional i.i.d. variables with finite variance. The scalar law of the iterated logarithm applied to those finitely many entries implies, uniformly in $n\in J_q$,
$$\|S_n-I\|+\|T_n\|_F\le C\sqrt{\log\log n/n}.$$
Here and below bounds with random $C=O_p(1)$ hold with probability tending to one. Indeed one may couple all rows by the same inputs and noises, since each row's joint law is unchanged and $\min J_q\to\infty$. Thus eventually $I/2\le S_n\le2I$, and completing the square gives
$$c n\|D\|_F^2-C'\log\log n\le n\ell_n(D)\le 2n\|D\|_F^2+C'\log\log n,\qquad C'=O_p(1).\tag{1}$$
Bounds below on $Z$ use the lower bound on $\inf n\ell_n$ in (1). For any tube meeting the optimum we also have $\inf n\ell_n\le0$ by evaluation at $D=0$.

## 2. An admissible cusp and its exact logarithmic correction

Take $H=2,r=1$, $\Phi=\operatorname{diag}(s,0)$ with $s=s(q)\downarrow0$, for instance $s=1/(q+4)$. Here $\Delta\lambda_1=1/2$, hence $s^2=\log n_1/n_1$ on the large branch. The ordering condition is automatic for one crossover. Put
$$A=\begin{pmatrix}t&x\\u&v\end{pmatrix},\qquad B=\begin{pmatrix}t+d&z\\y&b\end{pmatrix},\qquad
 W=\{0\le t\le 1,\ \max(|d|,|x|,|u|,|v|,|z|,|y|,|b|)\le t^2/4\}.$$
This is the closure of a connected open set, defined by finitely many polynomial inequalities. The displayed coordinates have constant Jacobian of absolute value one. Take normalized Lebesgue measure on $W$. The origin is the rank-zero representative of $C_0$; the pair $A=B=\operatorname{diag}(\sqrt s,0)$ is an **interior** rank-$(1,1)$ representative of $C_1$. Thus $W$ meets both critical sets at their most degenerate ranks. The optimal coefficient on $C_1\cap W$ is exactly $2$: the ambient Aoyagi–Watanabe value is $2$, and at this interior point three regular squares and one square of a product give $3/2+1/2=2$. For the local reduction one can use the first three residual entries to solve for $d,z,u$ by the implicit function theorem. With the three residuals set to zero the last is $vb\,s/(t(t+d))$, a unit times $vb$ near the point. Adding a bounded linear combination of the regular coordinates to this last entry preserves two-sided norm comparison. Restricting to $W$ cannot decrease the integrability threshold, and this interior chart attains it, so either the ambient or the prior-restricted convention forces $\Lambda(C_1\cap W)=2$.

### Uniform upper bound for the mass at every radius

We have $(AB)_{00}=t(t+d)+xy\ge t^2/2$ (`cusp_axis_bound`). If $t\ge2\sqrt{s}$ then $\|D\|_F\ge t^2/4$. Each transverse section has volume $(t^2/2)^7$. Since the tube contains a true fit, (1) gives, for every $\delta>0$,
$$Z(U_1(\delta))\le (\log n)^{O_p(1)}\left[\int_0^{2\sqrt{s}}t^{14}\,dt+\int_0^\infty t^{14}e^{-c'nt^4}\,dt\right]
\le (\log n)^{O_p(1)}(s^{15/2}+n^{-15/4}).$$
Throughout $J_q$ we have $ns^2\le2\log n_1\le4\log n$. Thus $-\log Z\ge(15/4)\log n-O_p(\log\log n)$ uniformly. The difference from the forced coefficient is at least $7/4-o_p(1)$ after division by $\log n$ (`cusp_exponent_gap`). Even one choice $n=\lfloor n_1\rfloor$ contradicts the proposed convergence.

### Correction as a function of the window

Set $a=\sqrt{s}$ and let $V_s(d_0)$ denote the prior mass of $U_1(d_0)$. Uniformly for small $s,d_0>0$,
$$V_s(d_0)\asymp v_s(d_0):=\begin{cases}
 s^4d_0^4,&d_0\le s,\\
 s^7d_0,&s\le d_0\le a,\\
 d_0^{15},&a\le d_0.
\end{cases}\tag{2}$$
Indeed on the fiber $t^2/2\le s\le2t^2$ and $|t^2-s|\le Ct^3$, so $|t-a|\le Cs$ and all other coordinates are $O(s)$. Solving exactly gives
$$t+d=(s-xy)/t,\qquad z=-xb/t,\qquad u=-vy/(t+d),\qquad vb=0.$$
The last equation uses $s/(t(t+d))>0$. The fiber lies in two uniformly Lipschitz graphs with parameters $(t,x,y,v)$ or $(t,x,y,b)$ in boxes of side $Cs$. The derivatives are bounded on those boxes: $t,t+d\asymp a$, $s/t^2=O(1)$ and $x,y,v,b=O(s)$. A box of side $c s$ centered at $(a,0,0,0)$ on either graph lies inside $W$ with clearance at least $c' s$, by the displayed constraints. Covering the two graphs by $O((s/d_0)^4)$ balls and integrating transverse balls of radius $c''d_0$ over this inner parameter box proves the first line. For $s\le d_0\le a$, $|t-a|\le C d_0$ and each width is at most $Cs$. Taking $|t-a|\le c d_0$ and all other absolute coordinates $\le c s$ gives the matching lower bound. For $d_0\ge a$, $t\le C d_0$ gives the upper bound by integration. Take $a+c d_0\le t\le a+2c d_0$ and all other absolute coordinates $\le c' d_0^2$ for the lower bound, choosing $c,c'$ small in this order. These boxes are within $d_0$ of the balanced point in the original metric.

In particular for $b_n=n^{-1/4}$ the uniform correction is
$$F_{q,n}(U_1(\delta))-n\inf_{U_1(\delta)}L_{q,n}=-\log v_s(\min(\delta,b_n))+O_p(\log\log n).\tag{3}$$
For $\delta\le b_n$, $Z\le V_s(\delta)$; for $\delta>b_n$ use the preceding integral bound and $v_s(b_n)\ge b_n^{15}$ (eventually $s\le b_n$). Conversely take $d_0=\min(\delta,b_n)/\log n$. Every point of this smaller tube has $\|D\|_F\le C d_0(a+d_0)$ by expanding the product about a nearest fit. Since $a/b_n\le(4\log n)^{1/4}$, (1) makes the centered exponent there at most $O_p(\log\log n)$. The continuous piecewise power law (2) loses at most $(\log n)^{15}$ from reducing the radius by $\log n$. This proves (3), simultaneously for all shrinking schedules. In particular a moving prefactor such as $s^4$ in a fine tube contributes $4\log(1/s)$ to the energy. The coordinate restrictions of `boundary_domain_rank1_cone` for a different domain, the nonnegative cube, are independent of this estimate.

## 3. Exact critical-set geometry and reversed staircase in depth 2

For $L_q(A, B) = \frac{1}{2}\|A B - \Phi(q)\|_F^2$ with $\Phi(q) = \sum_{j=1}^r s_j(q) u_j v_j^\top$ ($s_1 > \dots > s_r > 0$), the stationarity equations $\nabla_A L_q = (A B - \Phi) B^\top = 0$ and $\nabla_B L_q = A^\top(A B - \Phi) = 0$ on the rank-$k$ locus $A B = \Phi_k(q)$ (residual $E_k = -\sum_{j=k+1}^r s_j u_j v_j^\top$) are equivalent to
$$A B = \Phi_k(q), \qquad A^\top u_j = 0 \quad (k < j \le r), \qquad B v_j = 0 \quad (k < j \le r).$$
Writing $d_k := H - r + k$, $A$ maps $\mathbb{R}^H$ into the $d_k$-dimensional subspace $\{u_{k+1}, \dots, u_r\}^\perp$ and $B$ factors through the $d_k$-dimensional subspace $\{v_{k+1}, \dots, v_r\}^\perp$. For each rank $a \in \{k, \dots, d_k\}$ of $A$ with $\operatorname{im}(A) \supseteq \operatorname{im}(\Phi_k)$:
- selecting the $a$-plane $\operatorname{im}(A) \subseteq \mathbb{R}^{d_k}$ containing the $k$-plane $\operatorname{im}(\Phi_k)$ has Grassmannian dimension $(a - k)(d_k - a)$;
- selecting the surjection $A \colon \mathbb{R}^H \to \operatorname{im}(A)$ has dimension $a H$;
- selecting $B \colon \mathbb{R}^{d_k} \to \mathbb{R}^H$ with $A B = \Phi_k$ has dimension $d_k(H - a)$.

Summing gives the stratum dimension
$$\dim(\text{rank } a) \;=\; d_k H + (a - k)(d_k - a) + a(r - k), \qquad \dim(C_k(q)) \;=\; \max_{k \le a \le d_k} \bigl[d_k H + (a - k)(d_k - a) + a(r - k)\bigr].$$

- **Optimal set ($k = r$, $d_r = H$):** Maximizing $H^2 + (a - r)(H - a)$ over $a \in [r, H]$ at $a_0 = r + \lfloor (H - r)/2 \rfloor$ yields $\dim(C_r) = H^2 + \lfloor (H - r)^2 / 4 \rfloor$ (`critDim_optimal`), so the codimension $c_r := 2H^2 - \dim(C_r) = H^2 - \lfloor (H - r)^2 / 4 \rfloor$ satisfies the exact Aoyagi–Watanabe identity $\lambda_r^{\mathrm{AW}}(H, H, H, r) = \frac{1}{2} c_r$ (`aw_lambda_eq_half_codim_optimal`).
- **Strict monotonicity and reversal ($0 \le k < r$):** Let $a \in [k, d_k]$ maximize the dimension of $C_k$. Then $a + 1 \in [k + 1, d_{k+1}]$ satisfies (`critical_set_dim_strict_mono`)
  $$\dim(C_{k+1}) - \dim(C_k) \;\ge\; H + (r - k - 1) - a \;\ge\; (H - d_k) + (r - k - 1) \;=\; 2(r - k) - 1 \;\ge\; 1.$$
  Hence $c_{k+1} < c_k$ strictly for every $0 \le k < r$, giving $\frac{c_0}{2} > \frac{c_1}{2} > \dots > \frac{c_r}{2} = \lambda_r^{\mathrm{AW}}$, strictly opposite to $\lambda_0^{\mathrm{AW}} \le \dots \le \lambda_r^{\mathrm{AW}}$ (`codim_staircase_strict_reversed`). For $(H, r) = (3, 2)$, this gives $(\frac{c_0}{2}, \frac{c_1}{2}, \frac{c_2}{2}) = (\frac{13}{2}, 5, \frac{9}{2})$ versus $(\lambda_0^{\mathrm{AW}}, \lambda_1^{\mathrm{AW}}, \lambda_2^{\mathrm{AW}}) = (\frac{7}{2}, 4, \frac{9}{2})$ (`concrete_H3_r2_values`).

## 4. A uniform positive result when the origin is interior

For this section assume $0\in\operatorname{int}W$. Write $D_*=2H^2$, $m_k=\dim C_k(q)$ as in §3, $c_k=D_*-m_k$. There are constants independent of the singular values, singular vectors, $q$ and small $d>0$ such that for all sufficiently large $q$,
$$c\,d^{c_k}\le \operatorname{vol}_\varphi(U_k(d))\le C\,d^{c_k}.\tag{4}$$
The fixed smooth positive density is bounded above and away from zero. We prove both geometric bounds.

**Upper bound.** Enclose $W$ in a fixed box. The full critical equations inside the box define a semialgebraic family of bounded complexity with parameters the target, truncation and discarded subspaces. A bounded semialgebraic family of dimension at most $m$ in $D$ variables meets $O(d^{-m})$ cubes of a mesh of side $d$ uniformly in its parameters. Here is the grid argument. Semialgebraic cell decomposition with parameters first gives a uniform bound on the number of connected components of the fibers, also after slicing by any coordinate hyperplane. For a given fiber and coordinate, at most a bounded number of slice values have dimension $m$: the exceptional values form a semialgebraic set of dimension zero by the fiber dimension theorem and have uniformly bounded cardinality by the same decomposition. All other nonempty slices have dimension at most $m-1$. Induct on $D$, starting with points. Cubes meeting the set away from all their faces and missing it on their faces contain entire components, hence contribute $O(1)$. Cubes meeting a face are counted by the grids induced on $O(d^{-1})$ slicing planes per coordinate, with at most a fixed multiplicity per face. Ordinary planes contribute $O(d^{-1}d^{-(m-1)})$ and exceptional ones $O(d^{-m})$ by induction; for $m=0$ count components directly. Thickening each cube by $d$ gives the required volume bound. This argument uses the ambient critical family even if $W$ itself is irregular.

**Lower bound.** Choose orthonormal coordinates adapted to the singular vectors; these preserve a fixed ball in $W$ and the tube metric. Put $d'=d_k$ and choose a maximizing rank $a$ in §3. In the allowed $d'$ coordinates the target is the top $k$ diagonal block followed by zeros. Write $T$ for its first $a$ rows. Use the graph
$$A=\binom{I_a}{Z}[P\ Q],\qquad B=\binom{P^{-1}(T-QV)}{V},\qquad Z_{:,1:k}=0,$$
with forbidden rows or columns set to zero. Here $P$ is $a\times a$, $Q$ is $a\times(H-a)$, $V$ is $(H-a)\times d'$ and $Z$ is $(d'-a)\times a$. These formulas give exactly the required product. Vary $P$ about $\gamma I_a$ for a small fixed $\gamma>0$, and $Q,V$ and the free entries of $Z$ about zero in fixed boxes. Since $s_1(q)\to0$, the image lies in half the fixed ball for sufficiently large $q$ after choosing the boxes small. The number of free parameters is $m_k$. They can be recovered with uniformly bounded Lipschitz constant from the first $a$ rows of $A$, last $H-a$ rows of $B$ and the lower left block of $A$ multiplied by $P^{-1}$. Empty blocks are omitted; when $a=0$ take $A=0$ and vary $B$ freely. A parameter grid of spacing $C d$ thus gives $\gtrsim d^{-m_k}$ disjoint balls of radius $d/2$ inside the tube. This proves (4).

**Likelihood and functional.** On any compact set of minima take the least local coefficient as in the agenda. On other compact critical sets take half the ambient codimension computed from the upper box dimension when this is a positive rational, and take $1$ otherwise. This defines a positive rational functional on the agenda's class of losses with defined local coefficients. In (4) the upper covering and lower packing bounds give box dimension $m_k$ for $C_k(q)\cap W$. For $k<r$ this set contains a balanced factorization with an unused hidden direction in the interior ball: activating the next mode in that direction decreases the loss, so this is the non-minimum case. For $k=r$ the balanced rank-$(r,r)$ fit lies in the same ball; the optimal coefficient there is the Aoyagi–Watanabe value $c_r/2$ (equivalently use the local fiber formula of MAIS-O77). Thus all the assigned values are $c_k/2$.

Now take $d=\delta_{q,n}=1/(\sqrt n\log(n+2))$, whose supremum tends to zero. At any nearest critical point the product is $\Phi_k$, hence its empirical loss is the same for all such points. The population gradient vanishes there and the population Hessians are uniformly bounded on a fixed enclosing ball. The sample-minus-population gradient on that ball is $O_p(\sqrt{\log\log n/n})$ by §1 and boundedness of the product map and its derivative. Comparing each point to its nearest critical point bounds $n$ times the total oscillation by
$$O(nd^2)+O_p(\sqrt{n\log\log n}\,d)=o_p(1)$$
uniformly on $J_q$. Therefore by (4)
$$-\log Z(U_k(d))=c_k\log(1/d)+O(1)+o_p(1)=\tfrac12 c_k\log n+O(\log\log n)+o_p(1).$$
Dividing the error by $\log n$ gives the desired convergence on this restricted class, with the reversed order from §3. The same radius applied to a quartic minimum $L(w)=w^4/2$ gives coefficient $1/2$ by volume instead of its local coefficient $1/4$; the positive result uses the depth-two identity.

## 5. The rim term in the Morse model

On the 2D Morse saddle $L(x, y) = \frac{1}{2}(x^2 - y^2)$ over $[-\delta, \delta]^2$, $\inf_{[-\delta, \delta]^2} L = -\frac{1}{2}\delta^2$ is attained on the rim $y = \pm \delta, x = 0$, and the centered partition function factors as
$$Z_{\text{cent}}(n, \delta) \;=\; \int_{-\delta}^{\delta} e^{-n x^2 / 2}\,dx \;\cdot\; 2 \int_0^\delta e^{-n(\delta^2 - y^2)/2}\,dy.$$
Using $\delta(\delta - y) \le \delta^2 - y^2 = (\delta - y)(\delta + y) \le 2\delta(\delta - y)$ on $[0, \delta]$, direct integration yields the exact two-sided Laplace rim bounds (`morse_rim_integral_bounds`)
$$\frac{1 - e^{-n \delta^2}}{n \delta} \;\le\; \int_0^\delta e^{-n(\delta^2 - y^2)/2}\,dy \;\le\; \frac{2\bigl(1 - e^{-n \delta^2 / 2}\bigr)}{n \delta}.$$
For $\delta = n^{-\rho}$ ($\rho > 0$):
- When $0 < \rho < \frac{1}{2}$ ($n \delta^2 = n^{1 - 2\rho} \to \infty$): the transverse Gaussian factor is $\Theta(n^{-1/2})$ and the rim factor is $\Theta((n\delta)^{-1}) = \Theta(n^{\rho - 1})$, so $-\log Z_{\text{cent}}(n, n^{-\rho}) = \bigl(\frac{3}{2} - \rho\bigr)\log n + O(1)$.
- When $\rho = \frac{1}{2}$ ($n \delta^2 = 1$): both factors are $\Theta(n^{-1/2})$, giving $1 \cdot \log n + O(1)$.
- When $\rho > \frac{1}{2}$ ($n \delta^2 = n^{1 - 2\rho} \to 0$): both factors are $\Theta(\delta) = \Theta(n^{-\rho})$, giving $2\rho \log n + O(1)$.

Thus $\Lambda_{\mathrm{Morse}}(\rho) = \frac{3}{2} - \rho$ on $(0, \frac{1}{2}]$ and $2\rho$ on $[\frac{1}{2}, \infty)$ is strictly schedule-dependent with unique minimum $1$ at $\rho = \frac{1}{2}$ (`morse_exponent_schedule_dependent`).

For the Euclidean disk the same powers follow by bounding from above by the square integral. For $n\delta^2\ge 1$, take $|x|\le 1/(4\sqrt n)$ and $1/(4n\delta)\le\delta-y\le1/(2n\delta)$ inside the disk: there $x^2\le\delta^2-y^2$ and the centered exponent stays bounded. For $n\delta^2\le1$ the whole disk has bounded centered exponent. The square and disk thus agree at logarithmic precision.

## Verification boundary

`SaddleFreeEnergyO81.lean` checks the critical-dimension arithmetic, the two cusp inequalities, the auxiliary coordinate restrictions, scalar subthermal limits, the quartic exponent comparison and the one-dimensional Morse integral estimates. The manuscript proves the likelihood comparison, the moving-volume laws (2) and (4), the uniform correction (3), and both statistical conclusions. The semialgebraic facts used in (4) are the standard cell decomposition and dimension theorems, for example in M. Coste, *An Introduction to O-minimal Geometry*, §§2–3.
