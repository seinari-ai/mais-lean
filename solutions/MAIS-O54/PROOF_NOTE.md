# MAIS-O54: Sharp rates for integrated error and the all-time neuron census

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Question 5.4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O54.md) asks if neuron counts are proportional to real block dimensions. **No.** The proposed normalized, tolerance-independent census already fails by the mixed-neuron obstruction of Bérczi and collaborators [1]. We prove that the integrated wrong-label probability tends to zero, resolving the additional hypothesis in [2]. This gives the actual large-width counts uniformly over all physical times. Even conditioning the counts on purity at a fixed tolerance, the dimension rule fails for every finite nonabelian group.

## 1. Statement

Fix a finite group of order $n\ge2$, $N=n^2$, and $\tau>0$. For neuron $x=(u,v,w)\in\mathbb R^{3n}$ put $f_x(a,b,c)=(u(a)+v(b))^2 w(c)$. Sum the $m$ logits without rescaling, apply softmax over $c$ in each row $(a,b)$, and denote the probabilities by $p(c\mid a,b)$. All scalar parameters start independently with law $N(0,\tau^2)$. Use Euclidean gradient flow for

$$L=-N^{-1}\sum_{a,b}\log p(ab\mid a,b),\qquad P=N^{-1}\sum_{a,b}(1-p(ab\mid a,b)).$$

**Theorem.** With probability tending to one as $m\to\infty$,

$$ B_m=\int_0^\infty P(t)\,dt=\Theta\big((\log m)^{-1/2}\big). \tag{1}$$

For nonabelian $G$, let $D_j$ be the dimensions of the nontrivial real isotypic blocks of $\mathbb R^G$, one per conjugation class of complex irreducibles. Center each of $u,v,w$ by subtracting its own mean. The fraction of the combined squared centered norm in block $j$ is $F_j$; a zero centered triple qualifies for no block. Write $\nu_{j,\delta}$ for the fraction of **all** neurons with $F_j\ge1-\delta$. Then

$$\sup_{t\ge0,\ 0<\delta<1/2}\max_j |\nu_{j,\delta}(t)-q_j(\delta)|=\Theta\big((\log m)^{-1}\big),\qquad
q_j(\delta)=\Pr\left\{\mathrm{Beta}\left(\tfrac32D_j,\tfrac32(n-1-D_j)\right)\ge1-\delta\right\}. \tag{2}$$

The constants in these two-sided bounds may depend on the fixed group and scale. For every such $\delta$, $\sum q_j(\delta)<1$, and

$$D_i<D_j\quad\Longrightarrow\quad q_i(\delta)/D_i<q_j(\delta)/D_j. \tag{3}$$

There is always an unequal pair. Formula (2) gives the same width limit for the time limsup and liminf and hence for the inner limits if they exist. The question of almost sure existence of every fixed-width inner limit is outside this argument.

**Idea.** A long residual clock would bound the integrated squared velocity on a shorter interval. To get the right order, apply the homogeneity bound to the initially large neurons. A variance identity then forces a window starting at zero on which the residual weights are nearly constant, with control all the way down to the last instant. A cubic with nearly constant coefficients has escaping rays. Shooting from an open set of directions and allowing a small radial thickness forces more second moment than the bound permits. The second rate comes from cancellation of the first variation of Gaussian mass on each purity cone.

## 2. Clock identities and a short-time budget

Use the clock $s(t)=\int_0^t P$. The physical flow exists globally: $dL/dt=-\|\dot\theta\|^2$ bounds path length through time $t$ by $\sqrt{tL(0)}$, excluding finite-time escape for this smooth vector field. The clock has positive speed at finite parameters. Index wrong labels by $k=(a,b,c)$ with $c\ne ab$, and set

$$f_k(x)=(u(a)+v(b))^2(w(ab)-w(c)),\quad \mu_k=\sum_i f_k(x_i),\quad h_k=\frac{p(c\mid a,b)}{NP},\quad H_h=\sum_k h_k f_k.$$

Thus $h$ belongs to a fixed compact simplex $\Delta$, and a prime denoting $s$-derivative gives $x_i'=\nabla H_{h(s)}(x_i)$. Constants $C$ below may change but are independent of $m$. In particular $|x_i'|\le C|x_i|^2$. For $r_i=|x_i(0)|$ and $2Csr_i\le1$, comparison with $r'=Cr^2$ gives

$$|x_i(s)|\le2r_i,\qquad \int_0^s|x_i'|\le 2Csr_i^2. \tag{4}$$

Use the transformed loss from [1]. Put $R=\|\theta\|$, $\gamma=-\log(e^{NL}-1)$ and $A=\sum_k h_k\mu_k$. Expanding the product over rows, $e^{NL}-1$ is a sum of $e^{-Q}$, one for each nonempty choice of rows and one wrong label per chosen row; $Q$ is the sum of the chosen margins. In particular $\mu_k\ge\gamma$. Differentiating and using Euler's identity, in residual time we get

$$\gamma'=\frac{NP}{1-e^{-NL}}\|\theta'\|^2\ge\|\theta'\|^2,\qquad (R^2)'=6A,\qquad \gamma\le A\le\gamma_++C. \tag{5}$$

Indeed $1-e^{-NL}\le NP$ by the union bound. Also $A\le-\log(NP)+\mathrm{Ent}(h)\le\log(1+e^\gamma)+\log|\{k\}|$, using $\mathrm{Ent}(h)=-\sum_k h_k\log h_k$.

We use events of probability tending to one. All fixed initial norm moments through degree six averaged over neurons are bounded by deterministic constants; the initial mean of each $f_k$ has absolute value at most $m^{-1/4}$ by oddness and Chebyshev's inequality. The finite product expansion gives $|\gamma(0)|/m=O(m^{-1/4})$. Also $\max r_i\le C_3\sqrt{\log m}$ by the Gaussian tail and a union bound. Thus $B_m\ge c/\sqrt{\log m}$ for small fixed $c>0$: otherwise (4) bounds the entire finite-width trajectory, on whose compact closure $P$ has positive minimum, contradicting finite $B_m$.

Set $d=K/\sqrt{\log m}$, where $K$ is a large fixed constant chosen in Section 5. Suppose $B_m\ge10d$. Split the sample into the large neurons $J=\{i:r_i>1/(20Cd)\}$ and the rest, with $C$ the speed constant in (4). Put $A_J=\sum_{i\in J}H_h(x_i(s))$ and $Y=\sum_{i\in J}|x_i(s)|^2$. For $0\le s<10d$,

$$ |A-A_J|\le C_4 m d,\qquad Y(0)\le C_4 m d^4,\qquad Y'=6 A_J,\qquad Y\gamma'\ge9 A_J^2. \tag{6}$$

In fact the initial average absolute cubic contribution on the tail is $O(d^3)$ by the sixth moment; the initial signed total is $O(m^{-1/4})$ after division by width. Each other cubic changes by at most $C s r_i^4$ by (4), uniformly in the coefficient vector used at both endpoints. This proves the first bound. The second uses the same sixth moment, and the last two follow by homogeneity and Cauchy–Schwarz applied on $J$ with (5). These constants are independent of $K$ for all sufficiently large $m$.

**The large neurons control the clock.** Put $g_*=20 C_4 m d$, enlarging $C_4$ to at least one. If $\gamma$ first reaches $g_*$ at $s_*\le d$, then $Y(s_*)\le 7 d g_*$ by (5)–(6): until then $A_J\le g_*+C+g_*/20$. Afterwards $A_J\ge19\gamma/20$ by monotonicity, so

$$ (Y/\gamma)'\le 6A_J/\gamma-9(A_J/\gamma)^2\le -2.$$

The nonnegative ratio cannot last even to $5d$. Therefore $\gamma<g_*$ throughout $[0,d]$. Write $\|z\|_m^2=m^{-1}\sum_i |z_i|^2$ and $v=x'$. Equations (5) and (6) give

$$\sup_{s\le d}\|x(s)\|_m^2\le C_0,\qquad E(d)\le C_0d,\qquad E(s)=\int_0^s\|v(t)\|_m^2dt\le(\gamma(s)-\gamma(0))/m. \tag{7}$$

The dummy variable $t$ in a residual-time integral denotes clock time. All constants in (7) are independent of $K$.

## 3. A nearly constant control with every suffix controlled

Set $z(s)=x(s)-x(0)$ and

$$V(s)=E(s)-\|z(s)\|_m^2/s=\int_0^s\|v(t)-z(s)/s\|_m^2dt.$$

For each fixed $0<\beta<1$, put $a=\beta d$. We claim that, for all sufficiently large $m$,

$$\int_a^d V(s)\,\frac{ds}{s^2}\le C_1, \tag{8}$$

with $C_1$ independent of $K,\beta$. To see this, at time $s$ use the diagonal operator $D$ on neuron blocks with multiplier 1 if $2Csr_i\le1$ and $1/3$ otherwise. We have

$$E(s)\le\langle v(s),Dz(s)\rangle_m+e_m(s),\qquad e_m(s)=O(m^{-1/4})+C s^2(1+\|v(s)\|_m) \tag{9}$$

where the first error is uniform. Indeed (5) and (7) bound $E$ by $m^{-1}\sum_i[H_h(x_i(s))-H_h(x_i(0))]+O(m^{-1/4})$; all the initial means tend to zero uniformly over $h$. In a multiplier-1 block Taylor expansion at the endpoint and (4) give error at most $C s^2r_i^5$, since the Hessian is linear. In the other blocks use $H_h(x_i)=\langle v_i,x_i\rangle/3$ exactly. The error is bounded by $C(r_i^3+r_i|v_i|)$. On this tail $r_i>1/(2Cs)$ the average of $r_i^3$ is $O(s^2)$, and the average of $r_i^2$ is $O(s^4)$ using the initial sixth moment. Cauchy–Schwarz proves (9).

Since $\|Dz\|_m\le\|z\|_m$, expanding $\|sv-Dz\|_m^2\ge0$ in (9) gives

$$\frac{V(s)}{s^2}\le\left(\frac{E(s)}s\right)' +\frac{2e_m(s)}{s^2}. \tag{10}$$

Integrate from $a$ to $d$. The endpoint term is at most $C_0$, and $\int_0^d\|v\|_m\le\sqrt{C_0}d$. The initial error contributes $O(m^{-1/4}/a)=o(1)$. This proves (8) without any assumption on the initial rate of change of $h$.

Write $\bar h_s=s^{-1}\int_0^s h$. For some $C_2$,

$$\frac1s\int_0^s|h(t)-\bar h_s|^2dt\le C_2\left(\frac{V(s)}s+s^2\right). \tag{11}$$

Here is the observability argument. Restrict the initial sample to $r_i\le1$. For a coefficient vector $q$ the map $q\mapsto(\nabla H_q(x_i(0)))_{r_i\le1}$ has squared norm, with factor $1/m$, bounded below by $c|q|^2$ eventually. Its Gram matrix converges in fixed dimension by the law of large numbers. A null vector of the limit gives a polynomial gradient zero on an open ball, hence identically zero. In $H_q$ the coefficient of $u(a)v(b)w(c)$ for $c\ne ab$ is $-2q_{abc}$, so $q=0$. On these blocks $v_i(t)$ differs from $\nabla H_{h(t)}(x_i(0))$ by $O(s)$ for $t\le s$ by (4). Subtract time means, square, integrate, and apply the lower bound to obtain (11).

For any fixed $\xi>0$ choose $\beta$ so that $\log(1/\beta)>2C_2 C_1/\xi^2$. Eventually $C_2d^2<\xi^2/2$. By (8)–(11) there is $S\in[a,d]$ for which the left side of (11) is below $\xi^2$; otherwise integrating $V(s)/s^2$ gives a contradiction. In particular the mean of $|h-\bar h_S|$ is below $\xi$.

We will use the following consequence. Give each $h_*\in\Delta$ an arbitrary positive tolerance $\epsilon_*$, and take a finite subcover by balls of radii $\epsilon_*/4$. Choose $\xi<\min_*\epsilon_*/8$ over that subcover. Choose a center $h_*$ covering $\bar h_S$. For $F(t)=\int_0^t |h-h_*|$, $F(S)<\epsilon_* S/2$. Minimize $F(t)-\epsilon_* t$ on $[0,S]$ at $T$. Then $a/2\le T\le d$ and

$$\int_s^T|h(t)-h_*|dt\le\epsilon_*(T-s)\qquad(0\le s<T). \tag{12}$$

The centers, tolerances and $\beta$ are independent of $K$. Indeed the tolerances in Section 4 use $d\le1$, and we choose the finite cover first, then $\xi$, then $\beta$. Thus $T\ge\beta d/2$.

## 4. Escaping trajectories and their thickness

We now construct the tolerances used in (12). Fix a center and write $H=H_{h_*}$, $M=\max_{|e|=1}H(e)>0$. The coefficient argument above and oddness give positivity. Put $G_h(e)=(I-ee^\top)\nabla H_h(e)$, the spherical gradient, and $G=G_{h_*}$. On the sphere $H_h$, its gradients and Hessians differ from those for $h_*$ by at most $C|h-h_*|$.

At a maximizer $e$, $\nabla^2 H(e)e=2\nabla H(e)=6Me$ by homogeneity. In tangent directions the Hessian quadratic form is at most $3M$ times squared length by the second derivative test on the sphere. By compactness, on a sufficiently high superlevel set of $H$ its largest eigenvalue is at most $25M/4$. Choose

$$5M/6<\ell<j<M$$

so that this bound holds on $H\ge\ell$ and $|G|\ge g>0$ on $\ell\le H\le j$. Such a band exists by Sard's theorem applied to the smooth restriction to the sphere, then compactness around a regular value. Equivalently, the critical values are finite: the polynomial critical set on the sphere has finitely many piecewise smooth path components and $H$ is constant on each. The open set $U=\{e:H(e)>j\}$ has positive surface area.

For $q(t)=|h(t)-h_*|$, integration by parts in (12) gives, whenever $0\le a'\le b'<T$,

$$\int_{a'}^{b'}\frac{q(t)}{T-t}dt\le\epsilon_*\left(1+\log\frac{T-a'}{T-b'}\right). \tag{13}$$

Indeed apply the bound on $\int_t^Tq$ to the lower-end boundary and the integral term; the upper-end boundary is nonpositive.

**Shooting.** For each $e_0\in U$ there is a trajectory $X'=\nabla H_{h(t)}(X)$ on $[0,T)$ with initial direction $e_0$ such that, for $y=1/|X|$ and $e=X/|X|$,

$$A_0(T-t)\le y(t)\le A_1(T-t),\qquad H(e(t))\ge\ell,\qquad A_0=5M/2,\quad A_1=4M. \tag{14}$$

To prove this, prescribe any continuous $y$ between those barriers and solve $e'=G_{h(t)}(e)/y$, $e(0)=e_0$, on $[0,T)$. The velocity is tangent; the equation is regular on every compact subinterval. While in the band $[\ell,j]$,

$$\frac{d}{dt}H(e)\ge\frac{g^2/A_1-Cq(t)/A_0}{T-t}.$$

A descent from $j$ to $\ell$ entirely within the band is impossible: by (13) its gain would be at least $(g^2/A_1)L-(C\epsilon_*/A_0)(1+L)>\ell-j$ for $L=\log((T-a')/(T-b'))\ge0$, choosing $\epsilon_*$ small enough. Thus $H(e)\ge\ell$. The map

$$y\longmapsto \left[t\mapsto\int_t^T 3H_{h(r)}(e(r))\,dr\right]$$

preserves the two barriers by (12), since $3\ell>A_0$ and $3M<A_1$. Its image has a uniform Lipschitz bound. Restrict the domain to functions between the barriers with this Lipschitz bound enlarged to at least $A_1$. This is a nonempty compact convex set in the uniform norm by Arzelà–Ascoli. The map is continuous: uniform convergence of inputs implies uniform continuous dependence of $e$ on each $[0,T-\eta]$, and the omitted integral has size $O(\eta)$. Schauder's fixed point theorem gives $y'=-3H_{h(t)}(e)$ and $y(T)=0$. Then $X=e/y$ solves the claimed equation. The argument uses continuous $h$, as is the case at every finite width here.

**Thickness.** There are constants $c_*,b_*>0$ independent of $m,T,e_0$ such that, for $0<u<T$, all initial states within distance $c_*u^{k-1}$ of $X(0)$ have squared radius at least $b_*/u^2$ at $T-u$, where $k=13/5<3$. To verify this let $W$ be the difference of the nearby solution from $X$. While $|W|\le\eta/y$ with $0<\eta<1/2$, integrate the Hessian along the joining segment. Linearity of the Hessian, (14), and the largest-eigenvalue bound give

$$ (|W|)'\le\frac{25M/4+C\eta+Cq(t)}{A_0(T-t)}|W|.$$

The zero difference case follows by uniqueness. Choose $\eta$ and shrink $\epsilon_*$ so that $C\eta+C\epsilon_*\le M/8$; then $(25M/4+M/8)/A_0<k$. From (13) and integration,

$$ |W(t)|\le C'|W(0)|\left(\frac{T}{T-t}\right)^k.$$

As $T\le d$, $|W(0)|\le c_*u^{k-1}$ makes $y(t)|W(t)|\le A_1 C'c_*d^k<\eta$ up to $T-u$ for a sufficiently small $c_*$. This strict bound closes the continuation argument, and $b_*=(1-\eta)^2/A_1^2$ works. All tolerance choices here depend on the center and the model, before the finite cover in Section 3.

## 5. A second-moment contradiction

Let $D=3n$ be the ambient dimension, $\kappa=1/(10(D+2))$, $\alpha=\kappa/5$ and $u=m^{-\kappa}$. Eventually $0<u<a/2$. For each center the shooting radii in (14) belong to $[1/(A_1d),2/(A_0\beta d)]$. Choose the fixed $K$ so large that the Gaussian radial density on this interval enlarged by one at both ends is at least $m^{-\alpha}$ for all sufficiently large $m$, simultaneously for the finite cover. This is possible since the density is a constant times $r^{D-1}\exp(-r^2/(2\tau^2))$ and the upper endpoint is $O(\sqrt{\log m}/K)$.

Take the union of the balls of radius $c_*u^{k-1}/2$ around a shooting point on each direction $e_0\in U$. This open union has Gaussian mass at least $c_0 m^{-\alpha}u^{k-1}$: each ray in $U$ contains a radial interval of the indicated thickness, and the minimum surface area over the finite cover is positive. Neither uniqueness nor a measurable choice of the shooting point is needed.

Partition a deterministic box of side $O(\sqrt{\log m})$ containing all these balls into cells of diameter less than $\min_*c_*u^{k-1}/2$. This needs $J_m=m^{\kappa(k-1)D+o(1)}$ cells. The expected sum of absolute differences between sample and Gaussian cell masses is at most $\sqrt{J_m/m}$, by the binomial variances and Cauchy–Schwarz. Since $k=13/5$, this is $o(m^{-\alpha}u^{k-1})$ by the chosen exponents. With probability tending to one the discrepancy is below half our mass lower bound by Markov's inequality. This controls **every** union of cells, including ones chosen using the trajectory. Every cell meeting the open union lies in the union of the full-radius balls, so Section 4 gives

$$C_0\ge\|x(T-u)\|_m^2\ge(c_0/2)(\min_*b_*)m^{-\alpha}u^{k-3}.$$

The right side grows as $m^{\kappa(3-k)-\alpha}=m^{\kappa/5}$. This contradicts (7), completing (1).

## 6. From the clock to the census

In an orthonormal basis adapted to the blocks the initial centered squared block norms divided by $\tau^2$ are independent $\chi^2_{3D_j}$ variables. Normalizing gives a Dirichlet vector with parameters $3D_j/2$ and the Beta marginals of (2). The Dirichlet law charges the open region where every share is below $1-\delta$; the purity events are disjoint. Each tail also increases strictly with $\delta$. Sections 7–8 prove the two-sided rate in (2). For convergence alone, (4) and (1) already give uniform $o(1)$ motion for every fixed initial norm cutoff. Discarding large norms and tiny initial centered norms costs an arbitrarily small fraction. The shares then change by $o(1)$ uniformly, and continuity of the Beta distributions and a finite threshold grid prove convergence.

For (3), condition on $S=F_i+F_j$. The split $Z=F_i/S$ is independent of $S$ and has Beta density $f$ with parameters $a=3D_i/2<b=3D_j/2$, by factoring the two gamma densities. Write $p=\Pr(Z\ge1/2)$. Then

$$a/(a+b)-p=\int_0^{1/2} x[f(x)-f(1-x)]\,dx>0.$$

For $0<x<1/2$, $f(1-x)/f(x)=(x/(1-x))^{b-a}$ increases. Thus for every cutoff $z\ge1/2$, the upper tail at $z$ is at most $p/(1-p)$ times the lower tail at $1-z$: the ratio is a weighted average of that increasing function over $(0,1-z)$, or both tails vanish. Apply this at $z=(1-\delta)/S$ and average. Since $q_j>0$, $q_i/q_j\le p/(1-p)<a/b$.

Finally, the regular representation decomposes by character orthogonality into the trivial line and real blocks of dimensions $d^2$ or $2d^2$, according as the irreducible of degree $d$ is self-conjugate or has a distinct conjugate. If all nontrivial block dimensions coincided, the two types could not coexist since $\sqrt2$ is irrational. All nontrivial irreducibles would have the same degree $d$ and $d\mid n-1$. Also $d\mid n$: for character $\chi$, a conjugacy class sum acts by $|C|\chi(c)/d$ by Schur's lemma and trace. This scalar is an algebraic integer since the class sum acts by an integer matrix in the regular representation. So is $\overline{\chi(c)}$ since character values are sums of roots of unity. Summing their products over classes gives $n/d$ by orthogonality, a rational algebraic integer. Thus $d=1$, which would make the group abelian since all irreducibles together are faithful. This proves the unequal-pair assertion and also ensures at least two nontrivial blocks.

## 7. Uniform second-order expansion of the counts

The driving weights depend on the sample. We first justify a uniform approximation that permits using any such weights. Write $h_0$ for the uniform probability vector over all wrong labels, $V_h=\nabla H_h$, $\phi$ for the initial Gaussian density, and

$$ p_h(y)=3H_h(y)/\tau^2-\Delta H_h(y),\qquad L_b p_a=p_b p_a-V_b\cdot\nabla p_a,$$

where $a,b$ in $L_b p_a$ are simplex points. Let $A$ denote any purity cone $\{F_j\ge 1-\delta\}$ with dead triples omitted. For $0\le s<B_m$, simultaneously for all these cones, with probability tending to one,

$$\nu_A(s)=\Pr_\phi(A)+\int_{0<r<t<s}\int_A (L_{h(t)} p_{h(r)})(y)\phi(y)\,dy\,dr\,dt+o(d^2). \tag{15}$$

Here $s$ is residual time and we use $B_m\le10d$. The integrand is a polynomial in $y$ of degree at most six with uniformly bounded coefficients. This proves the upper bound in (2).

**Population expansion.** Freeze any continuous control $h$ on $[0,s]$, $s\le10d$. Take $R_*=C_5\sqrt{\log(1/d)}$ so large that the Gaussian tail beyond $R_*/2$, even weighted by $1+|y|^{12}$, is $o(d^4)$. Start with the Gaussian restricted to $|x|\le R_*$. By (4) the forward maps exist there. On $|y|\le R_*/2$ the inverse flow and all backward paths stay in $|x|\le R_*$ for large $m$, by the same quadratic bound, and the transported density $\rho$ is smooth in space and solves $\partial_t\rho=-\operatorname{div}(V_{h(t)}\rho)$. This follows by differentiating the Jacobian along characteristics. Acting on $\phi p$, the right side is $\phi(p_{h(t)}p-V_{h(t)}\cdot\nabla p)$. Thus the density through degree two in elapsed time is

$$\rho_2(t,y)=\phi(y)\left(1+\int_0^t p_{h(r)}(y)dr+\int_{0<r<q<t} (L_{h(q)}p_{h(r)})(y)\,dr\,dq\right).$$

Indeed substituting $\rho_2$ in the transport equation cancels the zeroth and first terms. The residual on $|y|\le R_*$ is bounded by $C t^2(1+R_*)^9$ since one more application raises polynomial degree by at most three. Along backward characteristics the scalar integrating factor is bounded by $\exp(Cd R_*)$ since the divergence is linear. Hence the integrated absolute error on the half-ball is $O(d^3(1+R_*)^{D+9})=o(d^2)$. The complement costs $o(d^2)$ for both the polynomial density and the transport: reaching it requires initial radius at least $R_*/3$ by (4), and $C_5$ may be chosen for this smaller tail as well. Integrating over $A$, the first-order term vanishes because each $p_h$ is odd and $A=-A$.

**Sample transfer.** On the starting ball the flow at $s$ differs uniformly from the cubic polynomial map

$$ T(x)=x+\int_0^s V_{h(t)}(x)dt+\int_{0<r<t<s} DV_{h(t)}(x)V_{h(r)}(x)\,dr\,dt $$

by $O(d^3(1+R_*)^4)$: use the integral equation twice, the quadratic Taylor identity and (4). Denote centering by $Z$ and the block projection by $P_j$. Define $Q(y)=|P_j Zy|^2-(1-\delta)|Zy|^2$. The error in $Q$ is at most $w=C d^3(1+R_*)^5=o(d^2)$. On this ball the event is therefore sandwiched between $Q(T(x))>w$ and $Q(T(x))\ge-w$. The Gaussian mass between these tests is $o(d^2)$ uniformly: its transported points satisfy $|Q(y)|\le2w$. On the half-ball the transported density is bounded by $C\phi(y)$ since the displacement is $O(d R_*^2)$ and the Jacobian factor is bounded as above. Outside costs $o(d^2)$. Under $\phi$, $Q=\delta X-(1-\delta)Y$ with independent squared Gaussian norms $X,Y$, and $Y$ has at least three coordinates. Its density is bounded, so conditioning on $X$ gives an $O(w)$ strip bound, including as $\delta\downarrow0$.

For completeness the sample approximation of the tests needs no regularity in $h$. The polynomials $Q\circ T$ have degree at most six in $D$ fixed variables, with bounded coefficients. Round each coefficient to a grid of mesh $d^5$, enlarging the two thresholds outwards by $O(d^5(1+R_*)^6)=o(w)$. The finite list of tests on the starting ball has cardinality polynomial in $1/d$. Their sample probabilities and the initial tail probability differ from their Gaussian probabilities by at most $d^3$ simultaneously with probability tending to one, by Chebyshev's inequality and a union bound since $m$ exceeds every fixed power of $1/d$. The enlarged strip still costs $o(d^2)$ by the same argument. This proves (15) for the actual adaptive controls.

## 8. The second-order term is nonzero

Take $s=c/\sqrt{\log m}$ with $c>0$ small enough that $s<B_m$ and $2Cs\max_i r_i\le1$ on our high probability events. We show that over this initial interval $h$ is close in mean square to $h_0$. Define the positive definite matrix

$$ G_{kl}=\mathbb E_\phi[\nabla f_k\cdot\nabla f_l]. $$

Positive definiteness follows by the coefficient argument of Section 3. Also $G h_0$ is a constant vector. In fact

$$ H_0:=H_{h_0}=\frac{2n}{N(n-1)}\sum_{a,b} u^\circ(a)v^\circ(b)w^\circ(ab), \tag{16}$$

where circles mean centering. Expand the square and sum over the wrong labels: terms involving one input alone vanish on summing the other input, and the two inputs can then be centered. Equivalently the coefficient tensor on $u(a)v(b)w(c)$ is a constant times $1_{c=ab}-1/n$. Distinct trilinear coordinate monomials are orthogonal for the Gaussian gradient inner product, each with squared norm $3\tau^4$; terms with a missing input are orthogonal to all of them by parity. Pairing (16) with $f_k$ therefore gives the same value for all $k$.

The initial sample Gram matrix converges to $G$. By (4) and the initial fifth moment, for $t\le s$ its change is $O(s)$ since each entry is a degree-four polynomial. Equation (5) and $\gamma\le\sum_k(h_0)_k\mu_k$ now give

$$ \int_0^s h^\top G h\,dt\le(\gamma(s)-\gamma(0))/m+o(s)\le\int_0^s h_0^\top G h\,dt+o(s).$$

For the second inequality differentiate the uniform average margin and use $m^{-1/4}=o(s)$ at initialization. As $(h-h_0)^\top G h_0=0$, positive definiteness gives $\int_0^s|h-h_0|^2=o(s)$. Bilinearity and bounded Gaussian moments in (15) therefore yield

$$ \nu_A(s)-\Pr_\phi(A)=\frac{s^2}{2}\int_A\left(9H_0^2/\tau^4-3|\nabla H_0|^2/\tau^2\right)\phi+o(s^2), \tag{17}$$

since $\Delta H_0=0$ by trilinearity.

The integral in (17) is positive for each block $j$ and all sufficiently small fixed $\delta>0$. To see this, work in the centered dimension $D_c=3(n-1)$, and let $r=3D_j<D_c$. The cubic (16) is a sum of cubics on the individual triple blocks, each nonzero. Indeed $\sum_{ab=g}u^\circ(a)v^\circ(b)$ is group convolution: under the group Fourier transform it is matrix multiplication within each irreducible, and different blocks are orthogonal. Nonvanishing also follows by convolving the real central idempotent of a block with itself and pairing with that idempotent. Thus at directions in block $j$, the full gradient lies in that block. The restriction $H_j$ is harmonic by trilinearity. For $e$ uniform on its unit sphere put $c_j=\mathbb E H_j(e)^2>0$. Then $\mathbb E|\nabla H_j(e)|^2=3(r+4)c_j$: integrate $\operatorname{div}(H_j\nabla H_j)$ over the unit ball and use radial homogeneity of degree four for the squared gradient and degree three for $H_j$.

Conditional on $A$, as $\delta\downarrow0$ the centered direction converges in law to this uniform block direction, by rotational invariance and the vanishing complementary share. The independent centered radius still has law $\tau\chi_{D_c}$. Its fourth and sixth moments are $\tau^4 D_c(D_c+2)$ and $\tau^6 D_c(D_c+2)(D_c+4)$. Hence the integral in (17) divided by $\Pr_\phi(A)$ tends to

$$9\tau^2 D_c(D_c+2)(D_c-r)c_j>0.$$

Choose any sufficiently small fixed cutoff before sending $m$ to infinity. This proves the matching lower bound in (2), even for a single prescribed block. The time in (17) is a residual time reached at finite physical time, as required by the supremum.

## Sources and verification

1. G. Bérczi, Astra Ultra and Claude Fable 5.1, [*A disproof of MAIS-O53: small neurons stay mixed*](https://github.com/user-attachments/files/33025036/mais_o53_solution.pdf), [discussion #43](https://github.com/Math-for-AI-Safety/MAIS/issues/43). The residual clock, bounded-clock theorem, transformed loss and mixed-neuron obstruction are prior work.
2. G. Bérczi, [discussion #44](https://github.com/Math-for-AI-Safety/MAIS/issues/44). This gives the conditional Beta census assuming (1) and the comparison for $S_3$. Sections 3–5 prove the vanishing-clock step. Section 6 gives the uniform threshold version and all unequal block comparisons.

The accompanying Lean file checks the scalar and Hilbert-space inequalities listed in the verification guide. The flow, Gaussian sampling and compactness arguments are given in this note.
