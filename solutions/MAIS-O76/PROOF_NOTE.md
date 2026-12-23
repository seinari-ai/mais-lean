# MAIS-O76 — Rank is preserved at every finite time

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O76.md) · [A7, §3.4, Problem 3.8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A7/MAIS-A7.tex#L318) · [Counterexample for (c)](#analytic-crossing) · [Lean](Disclosure.lean) · [Numerics](probe.cpp)

**(a)** Under isotropic label noise, for every top component and every start, both times in the question are infinite. The requested probability is **zero**. There is no conditional hitting law. As time tends to infinity the path converges to a single weighted-balanced factorization of rank pair $(r,r)$.

**(b)** Start anywhere on the fibre, including its singular locus. The limit preserves both ranks, the row space of $A$ and the column space of $B$. Thus each stratum traps its own starts, usually with motion inside the stratum. There is neither finite-time transmission nor reflection. Below we specify a unique martingale problem and prove convergence from the discrete iteration. The key is to project along the gradient of **three** of the four residual blocks. Their derivative is onto even at the singular start. A corrected energy controls the omitted block.

**(c)** The general continuation is impossible under the proposed hypotheses. In [a polynomial regression with two outputs and bounded independent label noise](#analytic-crossing), two paths reach the same point at the same deterministic time, then take different outgoing rays. A fresh start there stays put. A trit recording the incoming sign suffices and is necessary for these three futures. The proof controls the time spent near the crossing, which sign preservation alone would leave undecided.

## 1. Model and statement

Let $A\in\mathbb R^{H\times M}$, $B\in\mathbb R^{N\times H}$, $r=\operatorname{rank}\Phi<H\le\min(M,N)$. Write $R=BA-\Phi$, $J=D R$, $L=\|R\|_F^2/2$, and $x=(A,B)$. The fibre $F_\Phi$ is $R^{-1}(0)$; its top part $\Gamma$ has rank sum $H+r$, and $\Sigma=F_\Phi\setminus\Gamma$. All matrix norms below are Frobenius unless specified. Use simultaneous updates

```math
x_{k+1}=x_k-\eta_k J(x_k)^*(R(x_k)-\xi_{k+1}),\qquad
J^*U=(B^\top U, U A^\top).
```

The fresh labels have conditional mean zero, identity covariance after vectorization and locally uniformly bounded conditional third absolute moment. Bounded and Gaussian labels both qualify. With covariance $cI$, $c>0$, multiply the limiting time by $c$. More generally the proof works for unbiased stochastic gradients with the same mean $\nabla L$, locally uniformly bounded third moment, and smooth covariance equal to $J^*J$ on the fibre, e.g. normalized entry sampling with label noise. The covariance is essential; see §6. For example, sample one entry $(i,j)$ uniformly from $D_0=NM$ entries and use the unbiased gradient $D_0(R_{ij}-\xi/\sqrt{D_0})\nabla R_{ij}$ with a unit-variance scalar label. Its covariance on the fibre is $J^*J$.

Take $x_0\in F_\Phi$ fixed. For constant step $\eta$ the paths at $\lfloor t/\eta^2\rfloor$ converge in probability uniformly on every bounded time interval. More generally, for deterministic nonnegative step-size arrays with $h=\max_k\eta_k\to0$ and $nh^2$ bounded over the $n$ updates, put $t_j=\sum_{k<j}\eta_k^2$. We prove

```math
\max_{j\le n}\|x_j-Z(t_j)\|\xrightarrow{\mathbb P}0.
```

Here $Z$ solves $\dot Z=b(Z)$, $Z(0)=x_0$. At every point in the fibre set $D=(-NA/2,-MB/2)$, $k_0=(M+N)/2$ and

```math
\boxed{\quad b=D+(B^\top Q,Q A^\top),\qquad
BB^\top Q+Q A^\top A=k_0\Phi.\quad} \tag{1}
```

Use the minimum-norm solution for $Q$; any solution gives the same $b$. The result concerns the rescaled limit. At a finite step size random iterates can leave the fibre and change their ranks.

## 2. The global field and the two stopping times

**Lemma 1 (projection and persistence).** Formula (1) gives the orthogonal projection of $D$ onto $\ker J$. It is continuous on the whole fibre. For a dimension-dependent $C$, every $v,u$ satisfy

```math
\|b_A v\|\le C\|A v\|,\qquad \|b_B^\top u\|\le C\|B^\top u\|. \tag{2}
```

*Proof.* $JD=-k_0\Phi$, and the left side of the equation for $Q$ is $JJ^*Q$. Thus the equation is consistent and differences of solutions lie in $\ker J^*$. Use thin singular decompositions $A=P\operatorname{diag}(\alpha) V^\top$ and $B=U\operatorname{diag}(\beta) W^\top$ with positive singular values. In the $U,V$ bases the minimum-norm $Q$ has entries

```math
q_{ij}=k_0\frac{\beta_i\alpha_j}{\beta_i^2+\alpha_j^2}(W^\top P)_{ij},
```

and vanishes on the other blocks. Its norm is at most $k_0\sqrt H/2$. Along any convergent sequence of points, limit points of the multipliers therefore solve the equation at the limit, proving continuity of $b$. For $B^\top Q v$, the coefficient matrix multiplying $\operatorname{diag}(\alpha)V^\top v$ in the $W$ basis has entries $k_0\beta_i^2 (W^\top P)_{ij}/(\beta_i^2+\alpha_j^2)$, of Frobenius norm at most $k_0\sqrt H$. Interchange the two factors for the other bound. This proves (2), including zero ranks. ∎

**Lemma 2 (existence, uniqueness and no finite rank change).** Equation (1) has a unique global solution in $F_\Phi$ and is tangent to each fixed-rank stratum.

*Proof.* For any absolutely continuous solution, (2) sandwiches $\|A(t)v\|$ between $e^{\pm Ct}\|A(0)v\|$ by the two scalar Grönwall inequalities, and likewise for $B^\top$. This fixes both kernels, hence both active external spaces and the ranks. For existence choose fixed orthonormal coordinates adapted to the initial row and column spaces. Write $A=[X,0]$, $B=[Y;0]$, with $X$ of full column rank $a$ and $Y$ of full row rank $b_0$ (here $b_0$ denotes a rank). The constraint is $YX=\Phi_{11}$, a submersion since $Y$ is onto. Formula (1) has zero inactive blocks, is tangent to the constraint by $Jb=0$, and is smooth here: the active Sylvester equation has positive definite coefficients. This proves local existence and uniqueness on the fixed-space manifold, and (2) forces every solution into it. On finite intervals (2) bounds norms and keeps the positive singular values away from zero. Thus the solution extends for all times. ∎

On a smooth top component $\ker J$ equals its tangent space. Label noise is normal because its increments lie in $\operatorname{im}J^*$. [Li–Wang–Arora, Corollary 5.2](https://arxiv.org/abs/2110.06914) gives zero tangential diffusion and the tangent projection of $-\nabla\operatorname{tr}(\nabla^2 L)/4$. Here the trace is

```math
T=N\|A\|^2+M\|B\|^2
```

even off the fibre, because the residuals are bilinear. Thus the projected vector is precisely (1). On a lower stratum the tangent is contained in $\ker J$ and contains $b$ by Lemma 2; the projection onto that tangent again gives (1). The lower stratum lacks the normal nondegeneracy needed to invoke the smooth theorem. Section 4 supplies the discrete justification there.

A continuous path on a finite closed time interval inside the top stratum has positive distance from the closed set $\Sigma$. Lemma 2 gives $\tau_\Sigma=\tau_\infty=\infty$. This answers (a).

**Martingale problem.** On $C([0,\infty),F_\Phi)$ use restrictions of ambient smooth compactly supported functions and generator $\mathcal A f=Df\,b$. Tangency makes the operator independent of the extension. The deterministic path solves it. Conversely, localize coordinates and their squares in balls. Their martingale identities give zero quadratic variation of each continuous local martingale part since $\mathcal A(f^2)=2f\mathcal A f$. Every solution therefore solves (1) pathwise. Lemma 2 gives uniqueness from every start.

## 3. What is selected at infinite time?

**Lemma 3 (sharp trace rate).** Write $m=\min(M,N)$ and $G=T-2\sqrt{MN}\|\Phi\|_*$, where $\|\cdot\|_*$ is the nuclear norm. Then

```math
4\|b\|^2\ge m G,\qquad G(t)\le G(0)e^{-mt},\qquad
\int_t^\infty\|b(Z(s))\|\,ds\le\sqrt{G(t)/m}.
```

*Proof.* Put $P=NAA^\top$, $U=MB^\top B$. There is an orthonormal hidden basis in which the diagonal entries $p_i,u_i$ satisfy

```math
\sum_i\sqrt{p_i u_i}=\operatorname{tr}\!\left[(P^{1/2} U P^{1/2})^{1/2}\right]=\sqrt{MN}\|\Phi\|_*.
```

Indeed, for positive definite matrices diagonalize $K=P^{-1/2}(P^{1/2} U P^{1/2})^{1/2}P^{-1/2}$. Then $KPK=U$, so the sum is $\operatorname{tr}(KP)$. Add $\epsilon I$ to both matrices and pass to a convergent subsequence of bases for the general case. The last equality follows from the nonzero singular values of $BA$. Thus $G=\sum_i(\sqrt{p_i}-\sqrt{u_i})^2\ge0$.

Take $S$ diagonal in this basis with entries $(p_i-u_i)/(p_i+u_i)$, using zero for $0/0$. Write $V=(SA,-BS)\in\ker J$ and $q=\sum_i(p_i-u_i)^2/(p_i+u_i)$ with the same convention. Then $q\ge G$, $\langle b,V\rangle=\langle D,V\rangle=-q/2$ and $\|V\|^2\le q/m$. Cauchy–Schwarz gives the first inequality. Since $\dot G=-4\|b\|^2$, integration gives the second. Where $G>0$, $-(\sqrt G)'=2\|b\|^2/\sqrt G\ge\sqrt m\,\|b\|$, giving the third. At $G=0$ the flow is stationary by nonnegativity and the dissipation identity. ∎

The path has finite length and converges to a point with $G=0$. At such a point $b=0$; testing against $(SA,-BS)$ for every self-adjoint $S$ forces $NAA^\top=MB^\top B$. The common hidden range then has dimension $\operatorname{rank}(BA)=r$, proving the rank claim. The rate is attained at zero target with the slower-decaying factor active and the other zero.

## 4. Convergence from a singular start

We prove the theorem directly, including smooth starts. All constants below can depend on the fixed starting point, dimensions and bounded time horizon. The estimates are local to a compact tube around the deterministic path from Lemma 2.

### The submersion that survives rank loss

Use the fixed external bases from Lemma 2, now writing arbitrary nearby iterates as $A=[X,E]$, $B=[Y;F]$. Thus $X$ is $H\times a$ and $Y$ is $b_0\times H$. The target vanishes outside its upper-left block. Set

```math
S=(YX-\Phi_{11},YE,FX),\qquad C=FE,\qquad
u=\|S\|^2,\quad v=\|E\|^2+\|F\|^2,\quad w=\|C\|^2.
```

Write $L_0=u/2$, $L_c=w/2$, $f_i=\nabla L_i$, $f=f_0+f_c$. At $E=F=0$, the three differentials $Y\,dX+dY\,X$, $Y\,dE$, $dF\,X$ are jointly onto since $Y$ has full row rank and $X$ full column rank. Empty blocks are allowed. This remains true nearby. In particular $\|f_0\|\asymp\sqrt u$ and $\|f_c\|\le 2\sqrt{v w}$.

Let $\pi$ be the local limiting map along $-f_0$ to $\{S=0\}$. We use

```math
\|\pi(x)-x\|\le C_1\sqrt u,\qquad D\pi\, f_0=0,\qquad
D\pi|_{S=0}=\operatorname{proj}_{\ker DS}. \tag{3}
```

For clarity, this smooth projection uses the auxiliary loss, never a presumed projection onto the singular fibre. In submersion coordinates $(y,s)$ with $s=S$, its flow is $\dot s=-G(y,s)s$, $\dot y=K(y,s)s$, with $G=DS\,DS^*\ge c I$ and smooth bounded coefficients on a smaller chart. Exponential decay of $s$ gives the displacement estimate and convergence. For derivatives, the linearized $s$ equation has the same contracting part and an extra term bounded by $C|s|(|\delta y|+|\delta s|)$; the $y$ equation adds a bounded multiple of $|\delta s|$. Variation of constants and integration bound $\sup|\delta y|+\int |\delta s|$ uniformly by absorbing a factor $C|s(0)|$ on a small chart. Substitution gives exponential decay of $\delta s$ and $\dot{\delta y}$, with a smaller exponent. At each higher derivative the same linear equations have extra products with at least one decaying factor ($s$ or a lower derivative of $s$); induction gives uniform integrable bounds and convergence of the derivatives, in particular through order three. The map is constant along the flow, fixes the zero set and kills its normal directions by linearization there. This proves (3); the local definitions agree by uniqueness of the flow. If $S$ is empty use $\pi=\mathrm{id}$.

**Projection identity.** On $S=0$ let $H_0=\nabla^2 L_0$. Then

```math
\tfrac12 D^2\pi:H_0=-\tfrac14 D\pi\,\nabla\operatorname{tr}H_0. \tag{4}
```

Differentiate $D\pi\, f_0=0$ twice in an eigenvector $e_i$ of $H_0$ at that point. The result is $2\lambda_i D^2\pi[e_i,e_i]+D\pi\,D^2 f_0[e_i,e_i]=0$. Sum in an orthonormal eigenbasis. On the base $\mathcal B=\{S=0,E=F=0\}$, $L_c$ vanishes to fourth order, so $H_0=J^*J$ and $\nabla\operatorname{tr}H_0=\nabla T$. Equations (1), (3), (4) yield $D^2\pi:(J^*J)/2=b$ there.

### A Lyapunov estimate for the discarded block

Let $\tau(x)=(E,F)$, $r_0=\tau\pi$, $g=\|r_0\|^2/2$ and $l=g+u$. By (3), $l\asymp u+v$. Distance to $\mathcal B$ is $O(\sqrt l)$: set $E,F$ to zero and correct $X$ by a bounded right inverse of $Y$ applied to $\Phi_{11}-YX$.

**Lemma 4.** In a sufficiently small tube, for large fixed $K$ and $V=g+K l^2$,

```math
DV f\ge c(w+u l),\qquad |D^2 V:\mathcal C|\le C_2 l, \tag{5}
```

where $\mathcal C$ is the gradient-noise covariance.

*Proof.* On $S=0$, the vector in the $E,F$ directions equal to $(E,F)$ is tangent to $S=0$. Thus $\nabla g=\nabla(v/2)$ there by (3), and the difference is $O(\sqrt u)$ off that set. Since $Dg f_0=0$ and $D(v/2) f_c=2w$, Young's inequality gives

```math
Dg f\ge w-C u v,\qquad Du f=2\langle f_0,f_0+f_c\rangle\ge c u-C v w.
```

Shrink the tube so $Dl f\ge c'(u+w)$. Choosing $K$ large absorbs $Cuv$ in $2Kl\,Dl f$.

For the noise term, $D^2 g:\mathcal C=\operatorname{tr}(Dr_0\,\mathcal C\,Dr_0^*)+\langle r_0,D^2r_0:\mathcal C\rangle$. The first summand is smooth, nonnegative, and zero on $\mathcal B$ by (3), hence $O(l)$ by Taylor expansion at the base. In the second, $D^2r_0:\mathcal C=2\tau b=0$ there by (4) and Lemma 2, hence is $O(\sqrt l)$ nearby. Finally $Dl=O(\sqrt l)$ and $D^2l$ is bounded, which handles $l^2$. ∎

### From one-step bounds to uniform convergence

Stop at first exit from a smaller tube. In estimates after stopping freeze the iterate and sum increments up to the stop. Smooth functions used in Taylor expansions can be extended by cutoffs equal to one on a larger tube, keeping scalar energies nonnegative. The probability of a jump crossing the buffer in one step is $O(\sum\eta_k^3)=O(h)$ by the moment condition. These conventions also cover unbounded labels.

**Lemma 5.** With expectations and sums understood as stopped, one has

```math
\sup_{j\le n}\mathbb E V_j+\mathbb E\sum_k\eta_k w_k=O(h),\qquad
\mathbb E\sum_k\eta_k (u_k+v_k)=O(1),\qquad
\max_j (u_j+v_j)=o_{\mathbb P}(1). \tag{6}
```

*Proof.* In one step write $e=\eta_k$ and take the conditional expectation given the past. Taylor expansion with bounded third derivatives, (5), $\|f\|^2\le C(u+v w)$ and $Du f\ge c u-C v w$ give

```math
\begin{aligned}
\mathbb E_k\Delta V&\le -c e(w+u l)+C e^2(g+u)+C e^3,\\
\mathbb E_k\Delta u&\le -c e u+C e v w+C e^2.
\end{aligned}
```

Use $P=V+K' h u$ with a sufficiently large constant $K'$. Since $e\le h$, the second inequality absorbs the $e^2u$ term and the added $h e v w$ is absorbed by $e w$ for small $h$. Thus

```math
\mathbb E_k\Delta P\le -c' e(w+h u)+C'e^2 P+C' h e^2.
```

$P_0=0$ and $\sum e^2$ is bounded. Discrete Grönwall and summation give $\sup_j\mathbb E P_j+\mathbb E\sum e(w+h u)=O(h)$. Also $\mathbb E\sum e g\le n h\,O(h)=O(1)$ and $v\le C(g+u)$. For the maximum, stop additionally at first $l\ge\delta$ and apply the same bound using $P\ge K l^2$. The probability is $O(h/\delta^2)$ plus the buffer-jump probability. This proves (6). ∎

Now Taylor-expand $\pi$ itself. The first-order contribution of $f_0$ vanishes identically. The total expected norm of the omitted deterministic drift is bounded by

```math
C\mathbb E\sum e\sqrt{v w}\le C\big(\mathbb E\sum e v\;\mathbb E\sum e w\big)^{1/2}=O(\sqrt h).
```

The second-order $f\otimes f$ term costs $O(\mathbb E\sum e^2(u+v w))=O(h)$; the Taylor remainders cost $O(\sum e^3)=O(h)$. For the centered martingale increments, the conditional second moment is at most $C(e^2 l+e^3)$. Indeed $\operatorname{tr}(D\pi\,\mathcal C\,D\pi^*)=O(l)$ by the same nonnegative-function argument as in Lemma 4. The squared first-order Taylor error is bounded by $C\min(\|\Delta x\|^4,\|\Delta x\|^2)\le C\|\Delta x\|^3$. By (6) and the $L^2$ maximal inequality, the martingale tends uniformly to zero in probability.

Consequently, up to the stop and uniformly in $j$,

```math
\pi(x_j)=x_0+\sum_{k<j}\eta_k^2\,B_0(x_k)+o_{\mathbb P}(1),\qquad B_0=\tfrac12D^2\pi:\mathcal C.
```

$B_0$ is locally Lipschitz and equals $b$ on $\mathcal B$ by (4). Equation (3) and (6) give $\max_j\|x_j-\pi(x_j)\|=o_{\mathbb P}(1)$. Compare the last sum to the ODE on the squared-step grid by Grönwall; its mesh is at most $h^2$. The stopped errors up to and including the exit step vanish in probability. Since the deterministic path stays inside the tube with a positive margin, exit probability tends to zero. This proves (b) for all starts, with the stated schedule extension.

<a id="optimizer-clocks"></a>

## 5. Optimizer clocks

The centered conditional second moment of one update is $\eta_k^2\mathcal C$. Its projection through the second derivative of the retraction supplies the limiting drift. Thus two calendars with equal sums of rates can have different limits.

For example, at $\Phi=0$, $B=0$, $A\ne0$, (1) gives $A(t)=e^{-Nt/2}A(0)$. Replace every pair $(e,e)$ by $(2e,0)$. Both calendars spend $2e$ per pair; the second doubles elapsed manifold time. At the same total price the limiting norm ratios are $e^{-Nt/2}$ and $e^{-Nt}$.

Uniform convergence implies the same weighted average of limiting parameters at any fixed list of checkpoint times. Two adjacent checkpoints coalesce in this limit, whereas blending widely spaced zero-loss states can produce **positive loss**. Embed $A=u e_1 e_1^\top$, $B=u^{-1} e_1 e_1^\top$ in a square problem with $H\ge2$. Two different positive factors $u,v$ on the same unbalanced trajectory and weight $0<\theta<1$ yield product coefficient $1+\theta(1-\theta)(u-v)^2/(uv)$. Averaging the predictions instead preserves the target. These are two different readouts of one path.

## 6. Noise specification in (a)

If the words “Li–Wang–Arora coefficients” are interpreted without a noise model, the probability is underdetermined. Take $H=M=N=1$, $\Phi=0$ and start at $(x,0)$, $x>0$. With isotropic **parameter** noise, gradient flow preserves $A^2-B^2$ and retracts locally to $(\sqrt{A^2-B^2},0)$. Applying the projected-generator formula to this map gives $dX=dW-dt/(2X)$ up to zero. Then $Y=X^2$ satisfies $dY=2\sqrt Y\,dW$; extend it by zero. There is no explosion by the stopped nonnegative-martingale bound $\Pr(\sup_{s\le t}Y_s\ge R)\le x^2/R$. The bounded backward test $\exp[-y\lambda/(1+2\lambda(t-s))]$ gives the Laplace transform at $t$. Sending $\lambda\to\infty$ gives $\Pr(\tau_\Sigma\le t)=e^{-x^2/(2t)}$, with point of arrival $(0,0)$ of ranks $(0,0)$. This differs from the zero hit probability under the label-noise model specified in (b).

## 7. Checks

[Disclosure.lean](Disclosure.lean) proves nine algebraic or finite statements: the difference update, its preserved sign, the compensated balance equation, two cone identities/inequalities, the trit lower and upper bounds, the blend gap and the two-clock identity. The convergence and geometric arguments are paper proofs. Check with Lean 4.33.0 and Mathlib on `LEAN_PATH`: `lean Disclosure.lean`.

Run `g++ -std=c++17 -O3 -ffp-contract=off probe.cpp -o probe && ./probe`. For $M=H=3,N=4,\Phi=e_1 e_1^\top$ the probe compares the two calendars above with 1,024-step RK4 references for (1). There are 32 label streams per row. Entries are RMS Frobenius errors for the parameter pair. The two terminal reference times are $1/4$ and $1/2$.

| Initial ranks | Flat, $e=1/128$ → $1/1024$ | Pulsed, same base prices | Observed terminal gap at $1/1024$ | Predicted limiting gap |
|---|---:|---:|---:|---:|
| (1,1) | .14849 → .05347 | .21837 → .07830 | .13943 | .12761 |
| (2,1) | .18481 → .06891 | .27777 → .09709 | .22081 | .21022 |
| (3,1) | .21198 → .08062 | .30894 → .11460 | .24788 | .23599 |

The first two rows start on $\Sigma$ with nonparallel active hidden vectors. The last starts on $\Gamma$. [Crossing checks and the Renia step](#the-receiver-at-the-seam) use the same executable.

<a id="analytic-crossing"></a>

## Part (c): A crossing that remembers its incoming ray

The [problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O76.md) asks for a continuation at a codimension-one singularity. Even polynomial least squares with bounded independent label noise can have a non-Markov limit in the parameter state. The obstruction appears at a deterministic time, starting at regular points. This is different from a choice between several abstract extensions of a stopped generator: we derive **incompatible outgoing laws from the discrete SGD itself**.

## The stopped problem

For a smooth component $M$ on which the Hessian rank equals the codimension, the local label-noise equation in unit covariance normalization is $\dot Z=-\operatorname{grad}_M T/4$, $T=\operatorname{tr}\nabla^2 L$, by [Li–Wang–Arora, Cor. 5.2](https://arxiv.org/abs/2110.06914). Solve the smooth ODE locally, and patch by uniqueness up to exit from compact subsets of the regular locus. Since $T\ge0$ at minima,

```math
4\int_0^t\|\dot Z\|^2=T(Z_0)-T(Z_t)\le T(Z_0).
```

Hence $\|Z(t)-Z(s)\|\le\sqrt{(t-s)T(Z_0)}/2$ for $0\le s\le t$. In Euclidean parameter space a finite lifetime forces a finite limit in the closed zero set, and local existence excludes a regular endpoint. Thus a finite lifetime is a singular hit, never escape. Constant rank below the codimension would not supply the smooth theorem; our counterexample satisfies the stronger equality everywhere on its regular locus.

## Theorem: the point-state continuation fails

Consider the polynomial residual and loss

```math
R(x,y,z)=(xy,\ (1+x+y)z),\qquad L=\tfrac12\|R\|^2.
```

The zero set consists of the two coordinate axes in $z=0$ and the two lines parallel to the $z$ axis through $(-1,0,0)$ and $(0,-1,0)$. The three intersections have codimension one in this set. The two rows of $DR$ are independent away from them on the zero set, so the Hessian has rank two there. We work near the origin.

Run simultaneous steps $X'=X-\eta DR^\top(R-(\alpha,\beta))$ with fresh independent fair signs $\alpha,\beta$. Use time $t=n\eta^2$. For $0<a\le 1/8$, set

```math
s_a(t)=(a+1/2)e^{-t}-1/2,\qquad t_a=\log(1+2a).
```

On $[0,1/2]$ for $a=1/8$, or on any shorter or longer fixed interval containing $t_a$ on which $|s_a|<1/5$, the following limits hold uniformly in probability:

| Initial parameters | Limiting parameters |
|---|---|
| $(a,0,0)$ | $(\max(s_a,0),\min(s_a,0),0)$ |
| $(0,a,0)$ | $(\min(s_a,0),\max(s_a,0),0)$ |
| $(0,0,0)$ | $(0,0,0)$ |

At regular points of either planar axis, with signed coordinate $s$, $T=s^2+(1+s)^2$. Thus the stopped flow is $\dot s=-s-1/2$, exactly as in the table. The content is that the positive $x$ ray continues to the **negative $y$ ray**, the positive $y$ ray to the **negative $x$ ray**, and the crossing consumes zero limiting time on both paths.

Start with a fair mixture of the first two rows. At $t_a$ the state is the origin almost surely. Conditional on the past the outgoing ray is known, whereas conditional on that point it has two equally likely values. This contradicts the Markov property even with a time-dependent transition kernel. Consequently there can be no unique, common point-state martingale problem of the kind proposed in (b) for all such analytic losses. Even convergence as a function of the limiting initial state fails: take $a_j\downarrow0$ and alternate the two incoming starts, choosing $\eta_j\downarrow0$ small enough for the table’s error probability at a common small positive time to be below $1/j$ at tolerance $1/j$. The two subsequential endpoints differ.

## Proof from the discrete process

Set $s=x+y$, $d=x-y$, $p=xy$, $w=x^2-y^2=ds$, $h=1+s$, $g=p-\alpha$, $u=hz-\beta$. A prime means one step and $\Delta$ denotes the increment. The exact recurrences are

```math
 d'=d(1+\eta g),\qquad s'=s(1-\eta g)-2\eta zu,\qquad z'=z-\eta h u. \tag{7}
```

Stop at the first exit from $|x|,|y|,|z|<1/5$ or at the fixed time horizon. Estimates up to the stop include its arriving step. The overshoot is $O(\eta)$, $h$ is bounded away from zero, and for sufficiently small $\eta$ the sign of $d$ is preserved. We first handle $d(0)=a>0$. The opposite sign follows by exchanging $x,y$.

### 1. Two fast variables

Write $\ell=\log(1/\eta)$. With probability tending to one, up to the stop,

```math
\max z^2\le C\eta\ell,\qquad \max |p|\le 2\eta^{1/4}. \tag{8}
```

For $z$, (7) is $z'=(1-\eta h^2)z+\eta h\beta$. Continue this scalar recursion with $h=1$ after stopping. For small fixed $\lambda>0$, using $\cosh t\le e^{t^2/2}$ gives

```math
\mathbb E_n e^{\lambda(z')^2/\eta}
\le e^{C\eta}\exp\{\lambda(1-c\eta) z^2/\eta\}.
```

Indeed the multiplier of $\lambda z^2/\eta$ in the exponent is $(1-\eta h^2)^2(1+2\lambda\eta h^2)$. Jensen's inequality bounds the expectations uniformly starting at $z=0$. A union bound over $O(\eta^{-2})$ steps proves the first estimate.

For $p$, the product update gives

```math
\Delta p=-\eta (x^2+y^2)g-\eta s z u+\eta^2(yg+zu)(xg+zu).
```

Stop additionally on violation of the $z$ estimate. On a positive excursion with $p\ge r=\eta^{1/4}$, the conditional drift is at most $-2\eta r^2+C\eta^2\ell\le-\eta r^2$, since $x^2+y^2\ge 2|p|$. The same holds for $-p$ on a negative excursion. Jumps are bounded by $C\eta$. A passage from $r$ to $2r$ therefore requires, on some interval of $j$ steps, a centered martingale increment of at least $r/2+j\eta r^2$. For each interval Azuma's inequality bounds its probability by

```math
\exp[-c(r/2+j\eta r^2)^2/(j\eta^2)]\le\exp[-c' r^3/\eta].
```

Union over the two signs and $O(\eta^{-4})$ intervals. This proves (8). When $d(0)=0$, (7) gives $d=0$ and $x^2=y^2=p$. Thus (8) already proves the third row, including that early exit has vanishing probability.

### 2. A monotone coordinate up to an error smaller than the crossing layer

Multiplying the $s,d$ equations and using $\Delta z^2=-2\eta hzu+\eta^2 h^2 u^2$ gives the exact identity

```math
\Delta w=-\eta^2g^2 w+d'\big(\Delta z^2/h-\eta^2 h u^2\big). \tag{9}
```

Here $\Delta z^2$ means $(z')^2-z^2$. Put $q=d/h$ and $U=w-q z^2$. Then

```math
\Delta U=-\eta^2g^2w-\eta^2d' h u^2+\eta qg\,\Delta z^2-\Delta q\,(z')^2.
```

Until the first violation of (8), uniformly in the current point,

```math
\mathbb E_n\Delta U=-\eta^2 d\,[s+h+o(1)],\qquad
|\Delta U|\le C\eta^2 d\ell. \tag{10}
```

To see the first estimate, $\mathbb E_n g^2=1+p^2$, and independence gives $\mathbb E_n(d' u^2)=d(1+\eta p)(1+h^2 z^2)$. The third term costs $O(\eta^2 d(|z|+\eta))$. For the fourth use

```math
\Delta q=\eta d\,[g/h+(s g+2zu)/h^2]+O(\eta^2d).
```

Replacing $(z')^2$ by $z^2$ costs $O(\eta^2d(|z|+\eta))$. Its remaining conditional expectation is bounded by $C\eta d z^2(|p|+z^2+\eta)=o(\eta^2d)$, by (8). The absolute bound follows from the same expansion before taking expectations.

Define $W_0=w_0$ and $\Delta W=\mathbb E_n\Delta U$ before stopping. Since $s+h=1+2s\ge1/5$ in the box, (10) gives

```math
 c\eta^2 d\le W-W'\le C\eta^2 d,\qquad
 \max |W-w|\le C\eta\ell^2=o(\eta^{2/3}) \tag{11}
```

with probability tending to one. For the second bound apply the martingale maximal inequality to $U-W$ with increments bounded by $C\eta^2\ell$ for $O(\eta^{-2})$ steps, then use $|q z^2|=O(\eta\ell)$. We take the extra stops for (8) in these estimates and discard their vanishing failure probabilities. Monotonicity alone would allow $d$ to be too small to move $W$ through zero.

### 3. No delay at zero

Factor out the multiplicative label noise: $P_0=1$, $P'=P(1-\eta\alpha)$, $D=d/P$. For any prescribed small probability of failure there is a fixed $K$ such that $K^{-1}\le P\le K$ throughout, uniformly for small $\eta$. Indeed $\log P_n=-\eta\sum_{j<n}\alpha_j+O(n\eta^2)$, and the martingale maximum is bounded in probability. Work on this event and (8), (11). Constants below may depend on $K$ and $a$.

The exact update and its two useful consequences are

```math
 D'=D\left(1+\frac{\eta p}{1-\eta\alpha}\right),\qquad
 d\ge c_K\sqrt\eta,\qquad
 (D')^2-D^2\ge c_K\eta w^2-C_K\eta D^4. \tag{12}
```

For the lower bound $p=(s^2-d^2)/4\ge-d^2/4$ gives $(D')^{-2}\le D^{-2}+C_K\eta$; sum over $O(\eta^{-2})$ steps. For the last inequality drop the nonnegative square in the increment and use $4d^2p=w^2-d^4$.

Write $\delta=\eta^{1/3}$. A constant $A$ independent of $\eta$ satisfies

```math
 |W|\le A(D^2+\delta^2) \tag{13}
```

at every step. Here is the induction. Initially it holds with $A\ge1$. Put $Q=D^2+\delta^2$. If $|W|<AQ/2$, then $Q'\ge(1-C\eta)Q$ and $|\Delta W|\le C_K\eta^2 D=o(Q)$, so the bound persists. Otherwise (11) gives $|w|\ge AQ/3$ for small $\eta$. By (12), taking $A$ large enough, $\Delta Q\ge c_K A^2\eta Q^2$. This implies $A\Delta Q\ge |\Delta W|$, because $Q^2\ge \eta D$ (scale by $D=\delta t$ and use $(1+t^2)^2\ge t$). This proves (13).

For $|W|\ge 2A\delta^2$, (13) forces $d\ge c_K\sqrt{|W|}$. By (11) the time in a band $b\le |W|\le2b$ above this cutoff is at most $C_K\sqrt b+2\eta^2$: there are at most two traversals and the speed is at least $c_K\sqrt b$. Summing dyadic bands up to $\epsilon$, and using the floor $c_K\sqrt\eta$ from (12) below the cutoff, gives

```math
\eta^2\#\{n\text{ before stop}: |W_n|\le\epsilon\}
 \le C_K\big(\sqrt\epsilon+\eta^{1/6}\big). \tag{14}
```

In particular the crossing cannot hold the limit at zero for any positive time.

### 4. Identify the limit

Linearly interpolate $W$ in time, freezing at the stop. It is uniformly Lipschitz by (11). Along any convergent subsequence of paths in these good events with stopping times also converging, denote its limit by $w_*$; (11) gives the same limit for $w$. Since $d>0$,

```math
 d^2=\sqrt{4p^2+w^2}-2p,\qquad s^2=\sqrt{4p^2+w^2}+2p,\qquad \operatorname{sgn}(s)=\operatorname{sgn}(w).
```

Thus by (8) the uniform limits are $d_*=\sqrt{|w_*|}$, $s_*=\operatorname{sgn}(w_*)\sqrt{|w_*|}$, and $z_*=0$. Passing to the Riemann sum in (10), before the limiting stop,

```math
\dot w_*=-2w_*-\sqrt{|w_*|},\qquad w_*(0)=a^2.
```

Since $w_*=s_*|s_*|$, away from zero this says $\dot s_*=-s_*-1/2$. The zero set of the nonincreasing $w_*$ is an interval or a singleton if nonempty, and (14) rules out an interval of positive length. Therefore $s_*=s_a$ without a pause. The resulting trajectory stays strictly inside the box, excluding an early exit by continuity and vanishing overshoot. This compactness argument gives uniform convergence on events of arbitrarily high probability: if an error persisted on them, a subsequence of such paths would contradict the identified limit. This proves the theorem. ∎

## The receiver at the seam

The stochastic estimates above are ordinary mathematics. The **state-selection step** uses the elementary descent criterion: a deterministic future readout factors through a present description precisely when that readout is constant on every fibre of the description. Take as input the three histories in the table at a common time $t_a$, and as readout the ray occupied after any fixed sufficiently short positive continuation. Every present parameter readout equals zero. The future readouts are respectively negative $y$, negative $x$ and the origin. Therefore the transition does not descend to the present point. Any sufficient carrier must distinguish the three histories. Conversely the discrete sign of $d$ is stable by (7); retained as a mark at zero it selects the three rows exactly. For nonzero marks evolve $s$ by $\dot s=-s-1/2$ and reconstruct $d=\mathrm{mark}\,|s|$; the fresh mark stays at zero. This defines a deterministic Markov lift locally with exactly three copies of the seam for this contract. Restrict to incoming regular histories and two copies suffice.

[Disclosure.lean](Disclosure.lean) checks the finite carrier bound and the exact update identities.

## Which criterion does SGD follow?

A strict disagreement with the local learning coefficient also has a polynomial example. Use residuals

```math
(x^2 y,\ xy^2,\ (1+s+s^2)z),\qquad s=x+y,
```

again with half squared loss. The zero set consists of the two planar axes. Off the origin its transverse Hessian rank is two, so the local threshold is $1$. At the origin the threshold is $5/6$: the $z$ sublevel width contributes $1/2$ and $x^2 y^2(x^2+y^2)$ contributes $1/3$. Indeed the planar polar sublevel area is comparable to the integral of $\min(r_0^2,C\epsilon^{1/3}|\sin 2\theta|^{-2/3})$ in angle, whose singularities are integrable; bound the sum sublevel between product sublevels at budgets $\epsilon/2$ and $\epsilon$.

The Hessian trace on either axis is $s^4+(1+s+s^2)^2$, strictly convex with derivative $2$ at zero and negative derivative at $-1/2$. Its minimizer $s_*$ is strictly between those values. From any point with $s_*<s<0$ the smooth label-noise limit moves **away** from the unique smallest-threshold point and converges to $s_*$ on that axis. In the iterated limit (step size to zero, then time to infinity) it selects a trace minimizer with strictly larger threshold.

## Numerical falsification check

[probe.cpp](probe.cpp) runs all three starts on the same 16 sign streams for $a=1/8$, $t_a=\log(1.25)$, $T=1/2$. The summary records the terminal planar RMS error against the table, the RMS radius of a fresh start, and the mean absolute error of the first sampled $s\le0$ time. Every incoming $x$ run finished predominantly on the negative $y$ ray, and all swapped runs gave the exchanged coordinates. The checks found zero violations of the difference sign or the exchange identity. Computing $1+x+y$ with left-to-right floating-point additions originally broke exact exchange; the probe uses $1+(x+y)$.

| $1/\eta$ | Exits | Endpoint RMS | Fresh RMS | Hit time MAE |
|---:|---:|---:|---:|---:|
| 512 | 16/16 | .06104 | .12012 | .09939 |
| 1024 | 16/16 | .05688 | .10903 | .09327 |
| 2048 | 16/16 | .04471 | .08165 | .08315 |
| 4096 | 16/16 | .04100 | .06653 | .07652 |
| 8192 | 16/16 | .03435 | .05055 | .06572 |

The deviations at finite step size motivate the no-delay estimate (14); they are too large to infer the limiting boundary law by extrapolation alone.
