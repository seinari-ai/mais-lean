# MAIS-O47: Uniqueness of ReLU Toy-Model Minimizers up to the $O(n) \times \Sigma_m$ Action

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of Main Results

Both answers are affirmative. At sufficiently high sparsity the five-feature optimum is a single pentagon orbit. In two features a penalty can turn a tie into a unique orbit. The proof below uses `verify_o47.py` for interval inequalities in Theorems 1 and 2C. `MAIS_O47.lean` proves Theorems 2A and 2B, the slice lemma for Theorem 1 and the active-chamber integral for Theorem 2C.

### Model and Objective

For integers $m > n \ge 1$ and sparsity $S \in [0, 1)$, let $X = (X_1, \dots, X_m) \in \mathbb{R}^m$ have independent coordinates distributed as $S\delta_0 + (1 - S)\mathrm{Unif}[0, 1]$, with per-coordinate variance
$$v(S) = \mathrm{Var}(X_i) = \frac{(1 - S)(1 + 3S)}{12} > 0.$$
For weights $W \in \mathbb{R}^{n \times m}$ with columns $W_1, \dots, W_m \in \mathbb{R}^n$, Gram matrix $G_{ij} = \langle W_i, W_j \rangle$, and bias $b \in \mathbb{R}^m$, the ReLU toy-model reconstruction loss and ordered-pair interference penalty are
$$L(W, b) = \mathbb{E}\bigl\|X - \mathrm{ReLU}(W^\top W X + b)\bigr\|_2^2, \qquad R(W) = \sum_{i \ne j} \langle W_i, W_j \rangle^2.$$
The group $G = O(n) \times \Sigma_m$ acts by $(Q, \sigma) \cdot (W, b) = (Q W P_\sigma^{-1}, P_\sigma b)$. The Gram matrix is invariant under $Q$ and relabeled by $P_\sigma$; exchangeability of inputs thus makes the objective invariant. The objective $L + \lambda R$ is **identifiable at $(m, n, S, \lambda)$** if its set of global minimizers is nonempty and consists of a single $G$-orbit.

### Main Theorems

- **Theorem 1 (Part (1), explicit quantitative $S_0 = 1 - 10^{-10}$):**
  At $(m, n) = (5, 2)$ and $\lambda = 0$, $L$ is identifiable for **every** $S \in (S_0, 1)$ with explicit threshold
  $$S_0 = 1 - 10^{-10}.$$
  For every $S \in (1 - 10^{-10}, 1)$, the unique $G$-orbit of global minimizers is a regular pentagon in $\mathbb{R}^2$ with equal radii $r_S \to r_* \approx 1.17045964$ and equal negative biases $b_S \to b_* \approx -0.28229728$, with limiting single-feature sum $F_* \in [0.07912813536, 0.07912813539]$ below $1/12$.
- **Theorem 2A (Universal strong regularization, Lean 4 verified):**
  For **every** $m \ge n \ge 0$, every $S \in [0, 1)$, and every $\lambda > v(S)$,
  $$L(W, b) + \lambda R(W) \ge (m - n)\,v(S) + (\lambda - v(S))\,R(W),$$
  and $L + \lambda R$ is identifiable (its unique $G$-orbit consists of $n$ orthonormal columns with bias $0$ and $m - n$ zero columns with bias $(1 - S)/2$).
- **Theorem 2B (Closed-form $S = 0$ witness, Lean 4 verified):**
  At $(m, n, S, \lambda) = (2, 1, 0, 1/6)$, $L + \frac{1}{6} R$ is identifiable while $L$ is not identifiable.
- **Theorem 2C (Strict interior $S_* \in (0, 1)$ and strict superposition witness):**
  There exists a **strictly interior** sparsity
  $$S_* \in (0.29359630,\, 0.29359631) \subset (0, 1)$$
  such that at $(m, n, S_*, \lambda) = (2, 1, S_*, 1/1000)$:
  1. The unregularized loss $L$ is **not identifiable**: two distinct $G$-orbits of global minimizers coexist at a first-order phase transition $S_*$—an unequal-norm antipodal orbit $B_{\mathrm{un}}$ with $R \in [0.4466, 0.447]$ and an equal-norm antipodal orbit $B_{\mathrm{eq}}$ with $R \in [0.649, 0.651]$.
  2. The regularized objective $L + \frac{1}{1000} R$ is **identifiable**: the unique minimizing orbit $B_{\mathrm{un}}'$ has unequal norms and lower interference than either unregularized orbit.
  3. Every regularized minimizer exhibits **strict superposition**:
     $$(L + \tfrac{1}{1000} R)(B_{\mathrm{un}}') \le 0.108666 < 0.1107163 \le v(S_*),$$
     beating the full-orthogonality floor $v(S_*)$ by more than $2.05 \times 10^{-3}$.

---

## Proof of Theorem 1: Part (1) at $(m, n) = (5, 2)$, $\lambda = 0$

Write $p = 1 - S \in (0, 1)$ and expand $L(W, b)$ by the number $k = |\{i : X_i > 0\}|$ of active input features:
$$L(W, b) = (1 - p)^5 L_0(b) + p(1 - p)^4 \cdot 5 L_1(W, b) + \sum_{k=2}^{5} p^k (1 - p)^{5 - k} \binom{5}{k} L_k(W, b),$$
where $L_k$ is the conditional mean loss for $k$ active coordinates, $L_0(b) = \sum_{i=1}^5 \max(b_i, 0)^2 \ge 0$, and the single-active-feature loss is
$$5 L_1(W, b) = \sum_{i=1}^5 \Bigl( D(a_i, b_i) + \sum_{j \ne i} C(g_{ij}, b_i) \Bigr),$$
with $a_i = \|W_i\|^2$, $g_{ij} = \langle W_i, W_j \rangle$, diagonal term $D(a, b) = \int_0^1 (x - \mathrm{ReLU}(ax + b))^2\,dx$, and off-diagonal interference term $C(g, b) = \int_0^1 \mathrm{ReLU}(gx + b)^2\,dx$. Factoring out $p(1 - p)^4$ gives the normalized objective
$$\widetilde{L}_p(W, b) := \frac{L(W, b)}{p(1 - p)^4} = \frac{1 - p}{p} L_0(b) + 5 L_1(W, b) + q\,\mathcal{R}(W, b; p), \qquad q = \frac{p}{1 - p},$$
where $\mathcal{R}(W, b; p) = \sum_{k=2}^5 q^{k-2} \binom{5}{k} L_k(W, b) \ge 0$.

### 1.1. A scalar bound valid for every bias

Set $F=5L_1$. If a column vanishes, its diagonal error is at least $\inf_y\int_0^1(x-y)^2dx=1/12$. Otherwise write $r_i=\|W_i\|>0$, $a_i=r_i^2$, label the directions in circular order, and denote the five successive gaps by $\delta_i\ge0$, with sum $2\pi$. Indices are cyclic. Put
$$d=2\pi/5,\quad c_i=(\cos\delta_i)_+,\quad s_i=\log(r_{i+1}/r_i),\quad u_i^+=c_i e^{s_i},\quad u_{i+1}^-=c_i e^{-s_i}.$$
For each ordered neighboring pair $(i,j)$ allocate one half of $D(a_i,b_i)$ and all of $C(g_{ij},b_i)$. The ten allocations sum to at most $F$. If the edge has $c_i=0$, use the lower bound zero on both allocations; in particular this step works even for positive biases. On a positive edge twice the allocation at its source is
$$A(a,b;u)=D(a,b)+2C(au,b),$$
where $u$ is the corresponding directed value. Write $f(u)=\inf_{a\ge0,\ b\in\mathbb R} A(a,b;u)$ and $\varphi=f/2$. Then $f(0)=0$, and $f$ is nondecreasing since each $A$ is. We need the optimizer for $0<u\le.8$.

* On $b\ge0$ the objective is a convex quadratic. At $b=0$, $a=1/(1+2u^2)$ minimizes it in $a$, and the derivative in $b$ there is $2u(1-u)/(1+2u^2)>0$. Hence this boundary point minimizes it over that half-plane with $a\ge0$.
* On $b\le0$, $a=0$ or $b\le-a$ costs at least $1/3$. Otherwise put $t=-b/a\in[0,1)$. Integrating and completing the square gives
  $$N=(1-t)^2(2+t),\quad M=(1-t)^3+2(u-t)_+^3/u,\quad A=E(t,u)+\tfrac M3(a-a_0(t,u))^2,$$
  $$a_0=N/(2M),\qquad E=1/3-N^2/(12M).$$
  On $[u,1)$, $E=t^2(t+3)/12$ increases. On $[0,u]$ put $\alpha=t/u$. Then $12M^2 E_t=N(NM_t-2N_tM)=3uN(t-1)Q(u,\alpha)$, with $Q$ specified by
  $$\begin{aligned}
  (1+y)^4 Q(u,y/(1+y))={}&4(1-u)+(7-6u-4u^2)y\\
       &+(1-u)(1+2u)y^2-3(1-u)^2 y^3-(1-u)^3 y^4.
  \end{aligned}$$
  For $u\le.75$ the list of coefficients has one sign change. For $.75<u\le.8$, put $v=1-u$, $x=vy$ and multiply the quartic by $v$, giving
  $$4v^2+(7-6u-4u^2)x+(3-2v)x^2-3x^3-x^4.$$
  For $0\le x\le1/2$ this is at least $.16-.36x+.75x^2>0$. In powers of $x-1/2$ the constant is positive and coefficients of degrees $2,3,4$ are negative. Thus again there is one sign change, irrespective of the linear coefficient. Descartes' rule and the opposite endpoint signs give a unique simple root in $0<\alpha<1$. This argument also works at $u=0$ for the limiting polynomial. Consequently $E$ decreases and then increases, and its minimum $f(u)=E(T(u),u)$ occurs at $T(u)=u\alpha(u)$. It beats $E(0,u)<1/3$ and hence all the other cases above.

### 1.2. Angular and scale bounds

Write $u_*=(\sqrt5-1)/4=\cos d$, $t_*=T(u_*)$, $a_*=a_0(t_*,u_*)$, $r_*=\sqrt{a_*}$ and $b_*=-a_*t_*$. The regular pentagon $z_*$ with this radius and bias attains $F_*=5f(u_*)$: all ten directed terms are optimal and all non-neighbor terms vanish. Write $g(\delta)=f((\cos\delta)_+)$, $h(y)=f(e^y)$. Here and below decimals in inequalities are rationals. The accompanying interval checks give
$$\begin{aligned}
 .07912813536&<F_*<.07912813539, & \varphi(.8)&>.08075,\\
 .2060&<t_*<.2061, &1.369&<a_*<1.37,\\
 1.17045963&<r_*<1.17045965, &-.28229729&<b_*<-.28229727.
\end{aligned}$$
They give the following derivative and support bounds:

1. `[P1.1]` gives $h''(\log u)/u^2>.40$ for $0<u\le.8$. Indeed this expression is $E_u/u+E_{uu}-E_{ut}^2/E_{tt}$ at $t=T(u)$, with $E_{tt}>0$. Hence $h(y)-.10e^{2y}$ is convex there. If both directed arguments are at most $.8$, midpoint convexity yields
   $$\tfrac12\big[f(u_i^+)+f(u_{i+1}^-)\big]\ge g(\delta_i)+.10c_i^2(\cosh(2s_i)-1)\ge g(\delta_i)+.20c_i^2s_i^2.$$
   This holds directly when $c_i=0$.
2. `[P1.2]` gives, for $\arccos(.8)\le\delta\le2\pi$,
   $$g(\delta)\ge g(d)+g'(d)(\delta-d)+.021(\delta-d)^2.$$
   The code checks the stronger coefficient $.10$ by direct comparison on a cover from $.6435$ to $.72$, using the bound where $\cos\delta\le.8$. On $[.72,\pi/2)$ it checks $g''=-u E_u+\sin^2\delta\,(E_{uu}-E_{ut}^2/E_{tt})>.18$ at $u=\cos\delta$, so Taylor's theorem gives coefficient $.09$ about $d$. Beyond $\pi/2$, $g\ge0$ and the displayed quadratic is nonpositive at both endpoints $\pi/2,2\pi$, hence throughout by convexity.

**Certificate details.** `bracket_al_iv` encloses the root uniformly over an interval of $u$ by verifying opposite signs at two proposed $\alpha$ endpoints using the mean-value form in $u$. The root count above makes this sufficient. `eval_phi_derivs` differentiates $E$ at fixed $t$ or fixed $u$ before substituting $t=u\alpha$; it uses $M_u/u=2(1-\alpha)^2(2+\alpha)$ and $N_tM-NM_t=3(1-t)^4+6(1-t)u(1-\alpha)^2[(1-t)(2+t)-(1+t)u(1-\alpha)]$ to avoid cancellation. These formulas extend to the limiting endpoint. Meshes share endpoints and include both outer bounds. Each accepted interval passes its inequality over the whole box using 35-digit `mpmath.iv`; failed comparisons cause bisection. The logarithmic test used 342 intervals, the angular tests 40 and 825.

If $F<.08075$, every column is nonzero and every directed $u$ is below $.8$, by monotonicity and the allocation bound. Thus $\delta_i>\arccos(.8)$. Sum the two inequalities above; the linear term cancels. Define $Z$ as the sum of the ten allocations minus their corresponding $f(u)/2$ terms. We have proved
$$\epsilon:=F-F_*\ \ge\ X+Y+Z,\qquad X=.021\sum_i(\delta_i-d)^2,\quad Y=.20\sum_i c_i^2s_i^2,\quad Z\ge0.$$
This also proves $F\ge F_*$ globally, since points above the cutoff are more expensive.

### 1.3. Confinement on a low sublevel

**Lemma.** If $F\le F_*+6\cdot10^{-10}$ then, in Euclidean weight and bias coordinates,
$$\operatorname{dist}(z,Gz_*)^2\le800\epsilon.$$
The sublevel hypothesis is essential: with fixed weights and all biases tending to $-\infty$, $F$ eventually equals $5/3$.

**Proof.** The preceding decomposition applies. Each gap differs from $d$ by less than $.0002$, so $c_i>.308$. Thus $|s_i|<.001$, and $|e^{\pm s_i}-1|\le1.002|s_i|$. In particular both directed arguments are in $[.28,.34]$. Use just the forward argument at each vertex, writing $u_i=u_i^+$, and use $\|\cdot\|$ for the Euclidean norm of five entries with scalars broadcast. Then
$$\|u-u_*\|\le\sqrt{X/.021}+1.002\sqrt{Y/.20}\le\sqrt{53(X+Y)}.$$

`[P1.3]` checks $E_{tt}>.10$ on $.28\le u\le.34$, $0\le t\le u$ using $20\times80$ boxes in $(u,t/u)$. It checks $|T'|=|E_{ut}/E_{tt}|<.80$ on the minimizing curve using 80 intervals. Hence $.18<T(u)<.232$. For $b_i\ge0$ the forward allocation is at least $E(0,u_i)/2$, and for $t_i=-b_i/a_i\ge u_i$ it is at least $E(u_i,u_i)/2$, including $t_i\ge1$. In either case its excess is at least $.025\min(T(u_i),u_i-T(u_i))^2>6\cdot10^{-10}$, a contradiction. Thus $0<t_i<u_i$ and square completion gives
$$Z\ge\sum_i\left[.025(t_i-T(u_i))^2+\tfrac{M(t_i,u_i)}6(a_i-a_0(t_i,u_i))^2\right].$$
In particular $\|t-T(u)\|\le\sqrt{40Z}$, placing each $t_i$ in $[.15,.27]$. There $M\ge.73^3>6/16$. On the rectangle $[.15,.27]\times[.28,.34]$, `[P1.3]` checks $|\partial_t a_0|<3.38$ and $|\partial_u a_0|<1.03$ on $24\times12$ boxes. Consequently
$$\begin{aligned}
 \|t-t_*\|&\le\sqrt{40Z}+.80\sqrt{53(X+Y)}\le9\sqrt\epsilon,\\
 \|a-a_*\|&\le(4+3.38\sqrt{40})\sqrt Z+(3.38\cdot.80+1.03)\sqrt{53(X+Y)}\le38\sqrt\epsilon.
\end{aligned}$$
Both last inequalities use Cauchy–Schwarz across $Z$ and $X+Y$. Thus $1.16<r_i<1.18$, $t_i<.207$, and
$$\|r-r_*\|\le\|a-a_*\|/2.32\le17\sqrt\epsilon,\qquad
\|b-b_*\|\le.207\|a-a_*\|+1.37\|t-t_*\|\le21\sqrt\epsilon.$$

Lift the ordered angles to the line and subtract the regular angles and a common rotation so their errors $\eta_i$ have mean zero. Their cyclic differences are $\delta_i-d$. The five-cycle difference operator has squared singular values $4\sin^2(\pi k/5)$ by the discrete Fourier basis; all four nonconstant values exceed one. Hence $\sum_i\eta_i^2\le X/.021$. Since $2(1-\cos\eta)\le\eta^2$, summing the squared column distances plus bias errors gives at most
$$(17^2+21^2+1.18^2/.021)\epsilon<800\epsilon$$
when $\epsilon>0$, and zero at equality. This proves the lemma. $\square$

### 1.4. Strict convexity on a fixed slice

Take $W^*_i=r_*(\cos(id),\sin(id))$, $J(x,y)=(-y,x)$, $\xi=(JW^*,0)$, $\mathcal S=z_*+\xi^\perp$ and $\rho=.0007$. On the closed ball of radius $\rho$ about $z_*$, `[P1.4]` checks $b_i<0<a_i+b_i$, $g_{ij}+b_i>0$ for neighbors and $g_{ij}<0$ for other distinct columns. Here
$$D(a,b)=(1-a)^2/3-(1-a)b+b^2+(a+1)b^3/(3a^2),\qquad C(g,b)=(g+b)^3/(3g)$$
for the diagonal and retained positive edges respectively. Differentiating these expressions and composing with the Gram entries gives the Hessian $H$ of $F$. The interval test proves $H|_{\xi^\perp}>.10 I$ on the entire ball.

For precision, the test covers the larger coordinate box of half-width $\rho$ about the interval-enclosed center. With coordinates ordered by first component, second component, then bias, the entry $\xi_5=r_*$ in zero-based indexing is positive. The 14 rows $e_i-(\xi_i/\xi_5)e_5$ for $i\ne5$ give an exact basis $Q$ of the slice directions. `certify_pd` takes a point matrix $B$ from the upper-triangle midpoints by reflection and bounds $|H-B|$ entrywise by a nonnegative matrix $R$ with $R^T=R$. For any $w>0$, $e=\max_i(Rw)_i/w_i$ bounds $\|H-B\|_2$ by diagonal scaling and the row sum bound on eigenvalues. A numerical eigensolver proposes $w$; positivity and the bound are checked by intervals. Positive interval pivots in successive Schur complements of $Q(B-(.10+e)I)Q^T$ certify the assertion. This test also applies with $Q=I$ below.

### 1.5. The multi-feature contribution and existence

For $0<p\le10^{-10}$, $q\le1/(10^{10}-1)$. At $z_*$, `[P1.5]` gives $2.4511904352<10L_2<2.4511904366$. To reproduce it, there are five adjacent and five nonadjacent pairs. For each output with preactivation $ax+cy+b$ on the two uniform inputs, set $T_j(v)=(v_+)^j$. Then
$$P=\int_{[0,1]^2}(ax+cy+b)_+^2=\frac{T_4(b+a+c)-T_4(b+a)-T_4(b+c)+T_4(b)}{12ac}.$$
This is the inactive output error. For an active output choose $x$ as its own input and add $1/3-\partial_a P$; differentiating gives $\partial_aP=([(T_3(b+a+c)-T_3(b+a))/(3c)]-P)/a$. All these coefficients $a,c$ are nonzero at the pentagon. For the higher supports each output error is at most $8^2$ since $\|W_i\|<1.2$, $|b_i|<.3$. Consequently
$$\mathcal R(z_*;p)\le10L_2+320(10q+5q^2+q^3)<5.$$

For strict convexity it suffices that the restriction of $\mathcal R$ to any unit-speed line in the ball have second derivative at least $-42000$ in the distributional sense. Here is a uniform proof including the activation boundaries. Along a unit direction $(V,\beta)$, write $y=W_i^T W x+b_i$. Then $|y|<8$, $|y'|\le6+1.2\sqrt5+1<10$, $|y''|\le2\sqrt5<5$; moreover $a_i>1.3$. Smooth the scalar function $(x_i-y_+)^2$ by convolution in $y$ with a nonnegative smooth probability kernel $K$ supported in $[-.1,.1]$. Its first derivative has magnitude at most 18 and its second derivative is bounded below by $-2x_i K(y)$, since the unsmoothed derivative jumps by $-2x_i$ at zero and is nondecreasing elsewhere. For $i$ inactive this negative term vanishes. For $i$ active, conditional integration in its uniform $x_i$ yields $\int_0^1 K(a_i x_i+\text{constant})\,dx_i\le1/a_i$. The chain rule thus gives a lower bound $-18\cdot5-2\cdot10^2/1.3>-300$ per output and support. There are $5(10+10+5+1)=130$ such terms with weights at most one. The bound passes to the limit as the kernel support shrinks: after adding $42000$ times half the squared line parameter the functions are convex, and so is their pointwise limit.

Consider the entire comparison sublevel $K_p=\{z:\widetilde L_p(z)\le\widetilde L_p(z_*)\}$. Since $L_0(z_*)=0$ and all contributions are nonnegative,
$$0\le F(z)-F_*\le q\mathcal R(z_*;p)<5q\le\frac5{10^{10}-1}<6\cdot10^{-10}.$$
The confinement lemma applies, with
$$\operatorname{dist}(z,Gz_*)^2<\frac{4000}{10^{10}-1}<4.01\cdot10^{-7}<\rho^2=4.9\cdot10^{-7}.$$
This sublevel contains $z_*$, is closed by continuity, and is bounded by the last estimate and compactness of the orbit. A global minimum therefore exists. Every minimizer can be moved to a closest representative to $z_*$ by the group action. Rotation of that representative has a distance minimum at angle zero, so `part1_slice_orthogonality` puts it in $\mathcal S$; the bias distance is constant along this rotation. On the convex slice ball $L_0=0$ and the strict convexity modulus is at least $.10-42000q>0$. Hence the representative is unique.

The simultaneous rotations and relabelings fixing $z_*$ preserve the ball and slice, as do the corresponding reflections, which reverse the sign of $\xi$. Thus this unique representative is fixed by them. Reflection through the first column's axis fixes its direction up to sign, with positivity forced by the ball; rotation through $d$ and the cyclic permutation then force a regular pentagon with equal radii and equal negative biases. The distance estimate also gives the stated limit as $p\downarrow0$. $\blacksquare$

---

## Part (2): Regularization and identifiability

### Theorem 2A: Universal Strong Regularization (Lean 4 Verified)

Formalized completely in `MAIS_O47.lean` (`strong_reg_identifiable`):
1. **1D Lipschitz–variance lower bound (`exp1_relu_ge_sq_vS`, `coordLoss_ge_vS_mul_sq`):** For $a \in [0, 1]$ and any shift $z$, $g(x) = x - \mathrm{ReLU}(ax + z)$ satisfies $|g(x) - g(y)| \ge (1 - a)|x - y|$, whence $\mathbb{E}[g(X)^2] \ge \mathrm{Var}(g(X)) \ge (1 - a)^2 v(S)$. Conditioning on the remaining independent coordinates yields $L_i(W, b) \ge (1 - \|W_i\|^2)_+^2 v(S)$ for all $i$.
2. **Column-shortening Gram bound (`gram_shortening_bound`):** Rescaling each column with $\|W_i\| > 1$ to unit norm produces a PSD Gram matrix $H$ of rank $\le n$ with diagonal entries $H_{ii} = \min(\|W_i\|^2, 1)$ and off-diagonals $|H_{ij}| \le |G_{ij}|$. Writing $\lambda_1, \dots, \lambda_n \ge 0$ for the nonzero eigenvalues of $H$ padded with zeros to length $n$, expanding the squared deviations gives
   $$\sum_{i=1}^m (1 - H_{ii})^2 + \sum_{i \ne j} H_{ij}^2 = m - 2\operatorname{tr}(H) + \operatorname{tr}(H^2) = (m - n) + \sum_{k=1}^n (\lambda_k - 1)^2 \ge m - n,$$
   hence $\sum_i (1 - \|W_i\|^2)_+^2 + R(W) \ge m - n$.
3. **Identifiability for $\lambda > v(S)$ (`strong_reg_identifiable`):** Combining (1) and (2) gives $L + \lambda R \ge (m - n) v(S) + (\lambda - v(S)) R$. The canonical orthogonal configuration achieves $(m - n) v(S)$. Any global minimizer must satisfy $R(W) = 0$, have exactly $n$ nonzero columns of norm $1$ with $b_i = 0$ (exact reconstruction on the uniform component), and $m - n$ zero columns with $b_i = (1 - S)/2$; explicit construction of $(Q, \sigma) \in O(n) \times \Sigma_m$ proves all minimizers form one $G$-orbit. $\blacksquare$

### Theorem 2B: Closed-Form $S = 0$ Witness (Lean 4 Verified)

Formalized completely in `MAIS_O47.lean` (`part2_witness_zero`):
- At $(m, n, S, \lambda) = (2, 1, 0, 1/6)$, $\lambda = 1/6 > 1/12 = v(0)$, so `strong_reg_identifiable` gives `Identifiable 2 1 0 (1/6)`.
- At $\lambda = 0$, the involution $\Sigma(u, w, b_1, b_2) = (u, -w, b_1 + uw, b_2 + uw)$ preserves `toyLoss 0` exactly (`flipInvolution_preserves_loss`, via $y \mapsto 1 - y$ in row 1 and $x \mapsto 1 - x$ in row 2) while negating the $O(1) \times \Sigma_2$-invariant $uw = G_{01}$ (`gram01_gAct_eq`, `flipInvolution_gram01`).
- Every configuration with $uw = 0$ has $L \ge 1/12$ (`loss_ge_one_twelfth_of_gram01_zero`), whereas the explicit rational witness $W = (3/5, 4/5)$, $b = (2/25, -3/50)$ attains $L = \frac{1}{12} - \frac{369}{40960000} < \frac{1}{12}$ (`witness_2_1_S0_strict`). Hence every global minimizer of $L$ has $uw \ne 0$, so its $\Sigma$-image is a second global minimizer in a distinct $G$-orbit, proving `¬ Identifiable 2 1 0 0`. $\blacksquare$


The unregularized minimum here is attained. In fact, for a uniform target, slope $a>1$ and any fixed shift $z$,
$$D(a,z)\ge\frac{(a-1)^2}{3(a+1)^2}.$$
For $z=-at$, $0\le t\le1$, the derivative in $t$ is $a(1-t)((a+1)t-(a-1))$, giving the displayed minimum at $(a-1)/(a+1)$. For $z\ge0$ the loss increases with $z$; for $z\le-a$ it is $1/3$. Conditioning on the other input proves the bound for each row. Since it tends to $1/3$ as $a\to\infty$, the witness sublevel has bounded weights. With these weights, sufficiently negative bias gives a dead row of cost $1/3$, and sufficiently positive bias gives arbitrarily large loss, uniformly. Thus this sublevel is compact. The sign flip therefore exhibits a genuine tie. This attainment argument supplements the Lean implication, which derives a contradiction from identifiability.

### Theorem 2C: An interior tie with strict superposition

For the stronger witness take $m=2,n=1$ and
$$I_S=[.29359630,.29359631],\qquad \lambda\in\{0,1/1000\}.$$
Write $W=(u,w)$, $c=uw$, $a_1=u^2$, $a_2=w^2$, $R=2c^2$. By global sign and permutation take $u\ge0$, $|w|\ge u$. We always minimize in the full space: a minimizer on a boundary of this choice of representatives must still be stationary wherever the full objective is differentiable.

#### Local branches and their crossing

On $a>0$, $c<0$, $b>0$, $a+b+c>0$, set $m_0=\min(b+c,0)$. The row loss is $S^2 I_0+S(1-S) I_1+(1-S)^2 I_2$, with
$$\begin{aligned}
 I_0&=b^2,\\
 I_1&=(1-a)^2/3-(1-a)b+2b^2+c^2/3+cb-m_0^3/(3c),\\
 I_2&=(1-a)^2/3+c^2/3+b^2-(1-a)c/2-(1-a)b+cb+(a+1)m_0^4/(12a^2 c).
\end{aligned}$$
Here $I_1$ sums the two one-input cases. Integrating the rectified affine square gives its cubic correction. For $b+c<0$, `active_chamber_row_integral` proves the dead-triangle formula for $I_2$ in Lean. For $b+c\ge0$ the affine output is nonnegative everywhere. The two formulas fit with two continuous derivatives across $b+c=0$.

For the sum $J$ of both rows and $2\lambda c^2$, `jet` evaluates the value, gradient, Hessian, and the $S$ derivatives of value and gradient. `[P2.1]` uses the following boxes in $(u,w,b_1,b_2)$, with centers shown approximately. `solve` constructs their actual endpoints from Newton proposals with interval enlargement by the stated coordinate radius.

* $B_1$, $\lambda=0$: $(.516108,-.915777,.425230,.197805)$, radius $4\cdot10^{-5}$.
* $B_2$, $\lambda=0$: $(.755038,-.755038,.333736,.333736)$, radius $2\cdot10^{-5}$.
* $B_3$, $\lambda=1/1000$: $(.476238,-.932831,.429944,.177344)$, radius $4\cdot10^{-5}$.

All satisfy the strict chamber inequalities with $b_i+c<0$. For each box $B$ the certificate proves $\nabla^2 J>.001 I$ and, for center $z$ and a point preconditioner $Y$, the interval inclusion
$$z-Y\nabla J(z)+(I-Y[\nabla^2 J](B))(B-z)\subset\operatorname{int}B,$$
uniformly over $I_S$. This encloses the image of $x\mapsto x-Y\nabla J(x)$ by the mean-value theorem. The strict inclusion forces $Y$ invertible: a nonzero left null vector would give a linear functional preserved even at a maximizing boundary point. Brouwer's theorem now gives a stationary point, unique by strict convexity. The box $B_2$ is invariant under $(u,w,b_1,b_2)\mapsto(-w,-u,b_2,b_1)$ by construction. Uniqueness thus forces equal norms and biases. The other boxes have $u<-w$.

Write $J_i(S)$ for these stationary values, smooth by the implicit function theorem. The center upper bounds give $J_i<.108666$ for all three, and $v(S)>.1107163$. Also $R(B_1)\subset(.4466,.447)$ and $R(B_2)\subset(.649,.651)$, with $\sup R(B_3)<\inf R(B_1)$ by the checked endpoint bounds. `[P2.2]` repeats the inclusion at each endpoint in boxes of radius $10^{-12}$ contained in the corresponding original boxes. It bounds the value below on the whole small box and above at its center, giving
$$J_2(.29359630)-J_1(.29359630)>1.32\cdot10^{-10},\qquad
J_2(.29359631)-J_1(.29359631)<-4.51\cdot10^{-11}.$$
At a stationary point the value derivative equals the partial derivative in $S$. Interval evaluation on the two large boxes gives $(J_2-J_1)'<-.018$ throughout $I_S$. Thus there is a unique crossing $S_*$ in this interval, with distinct slopes.

#### Global exclusion

We detail the finite certificate because uniqueness in a local box by itself gives no global conclusion. All bounds apply simultaneously for $S\in I_S$.

**Compact comparison set.** For each slope $a$, conditioning on the other input gives the row lower bound
$$\psi_S(a)=\begin{cases}v(S)(1-a)^2,&0\le a\le1,\\
(1-S)(a-1)^2/[3(a+1)^2],&a>1.
\end{cases}$$
The first case is Theorem 2A's variance argument, the second the uniform-component estimate after Theorem 2B. For $\max(|u|,|w|)\ge37/16$ this exceeds $.108666$. A bias $b\ge5/4$ costs at least $S^2(5/4)^2$ from the atom at the origin. For $b\le-(a+c_+)$ the row is dead and costs $(1-S)/3$. Both costs exceed $.108666$. Thus each objective attains its global minimum on a compact comparison sublevel, and every minimizer satisfies these coordinate bounds.

**Row bound on any rectangular cell.** For independent mixture inputs $x,y$, put $P(a,c,b)=\mathbb E[(ax+cy+b)_+^2]$ and $Q=\partial_aP=2\mathbb E[x(ax+cy+b)_+]$. Both functions are convex, since $x\ge0$. The row cost is $(1-S)/3+P-Q$. Replace $P$ by its tangent plane at a point near the box midpoint; the resulting concave lower bound has a minimum at a corner. `row` takes the least of its eight interval lower endpoints. `dc_terms` uses the divided difference in §1.5 for the two-uniform part of $P$ and $(T_3(b+a)-T_3(b))/(3a)$ for one uniform input of slope $a$, with the corresponding expression for $c$. Differentiation gives the tangent and $Q$. At zero slopes it evaluates the integral directly; for example when $a=0$ the two-uniform contribution to $P_a$ is $\int_0^1(cy+b)_+\,dy$. This covers all signs and activation seams.

**Weight boxes.** `[P2.3]` starts with a $16\times32$ cover of $[0,37/16]\times[-37/16,37/16]$. It passes boxes contained in
$$V=[27/64,13/16]\times[-63/64,-45/64]$$
to the next stage, which covers all of $V$. For each other box, enclose $a_1,a_2,c$ by intervals. First use $\psi_S$; then tighten each row independently by `optimize_bias`. This divides the full allowed bias range into 16 contiguous cells. Two refinements each retain the span of cells whose lower bounds are at most a chosen cut. The lower bound for a refined span is capped by the least earlier cut, since every discarded cell cost at least its cut. The maximum over valid bounds is valid. The two row bounds plus the penalty lower bound are tested against the corresponding center upper bounds (the larger of the two for $\lambda=0$). A box is removed by cost when both objectives exceed their targets. Other boxes are bisected on a longest side. Cells with $\max |w|<\min u$ are outside the chosen representatives. The run excluded 13,293 weight boxes by cost.

**Four-coordinate boxes.** In $V$, $c<0$ and $a_i<1$, so $[-1,5/4]^2$ covers the required biases. `[P2.4]` bisects longest sides for each penalty, retaining boxes contained in the certified stationary neighborhoods. Elsewhere it uses the row bound above and two tests on cells satisfying the smooth-region hypotheses of `row_c2`. For cell center $z$ and interval displacement $h$, write $s$ for the midpoint of $I_S$ and $k=I_S-s$. Enclosures with bracketed derivatives taken on the full cell are
$$\begin{aligned}
 \nabla J(z+h,s+k)&\in\nabla J(z,s)+[\nabla^2J]h+[\partial_S\nabla J]k,\\
 J(z+h,s+k)&\in J(z,s)+\nabla J(z,s)^Th+\tfrac12h^T[\nabla^2J]h+[\partial_S J]k.
\end{aligned}$$
Expand first in the spatial variables at fixed $s$, then in $S$ at the displaced point. Exclude a cell if any gradient component omits zero or the value lower bound exceeds the target. For $\lambda=1/1000$ these two tests excluded 8,513 cells, the row test 1,110, and 26 ended inside $B_3$. For $\lambda=0$ the respective counts were 59,016, 1,126, and 85 inside $B_1\cup B_2$. Both searches ended with empty queues.

The exclusion code assumes IEEE binary64 arithmetic with gradual underflow. `IV` rounds basic operations outward using `nextafter`, checks denominators, and encloses non-dyadic rational constants by interval operations. In `coords` a product endpoint within $2^{-500}$ of zero comes from an exact zero: every nonzero factor has magnitude greater than $2^{-200}$ by the checked input bound. Conversions from high precision enlarge parameter ranges and shrink retained boxes, with containment checked. Rounded subdivision points are shared by both children. Newton proposals and cut choices need no accuracy assumption.

It follows that every global minimizer has a representative in one of the specified neighborhoods, where it must be the unique stationary point. At $S_*$ the unregularized values coincide, so both occur globally and their disjoint interference intervals distinguish the two orbits. The regularized minimum has a single orbit and value below $.108666<v(S_*)-.00205$. $\blacksquare$

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#37](https://github.com/Math-for-AI-Safety/MAIS/issues/37) (`@ChengXinbu`, 2026-09-19): MAIS-O47, part (2): an elementary candidate solution via strong regularization (candidate-solution). Theorems 2A and 2B here overlap #37's strong-regularization theorem and S = 0, λ = 1/6 witness (same bound, column-shortening step, involution, witness W = (3/5, 4/5), b = (2/25, -3/50), and gain 369/40960000); see also @MaxwellCalkin's 2026-12-01 Lean check on #37 ([`O47TwoOrbits.lean`](https://github.com/MaxwellCalkin/ai-safety-formalization-atlas/blob/20bf7c2faabfb50c83db23efe1268ab0ac3c4643/AISafetyAtlas/Examples/Conjectures/MAIS/O47TwoOrbits.lean)), which also proves attainment of the unregularized minimum in Lean.
- [Math-for-AI-Safety/MAIS#52](https://github.com/Math-for-AI-Safety/MAIS/issues/52) (`@MaxwellCalkin`, 2026-12-07): MAIS-O47, part (2): scope question on whether S ∈ (0, 1) and task loss below (m - n) v(S) are intended (discussion). Theorem 2C here addresses part (2) under every reading raised in #52, at an interior S_* ∈ (0.29359630, 0.29359631) and λ = 1/1000 with strict superposition below v(S_*) and a nonempty unregularized argmin.
- [Math-for-AI-Safety/MAIS#33](https://github.com/Math-for-AI-Safety/MAIS/issues/33) (`@26david26`, 2026-09-08): MAIS-O40: earlier candidate regular-pentagon theorem for sufficiently small activation probability (candidate-solution; relevant to part (1)).
