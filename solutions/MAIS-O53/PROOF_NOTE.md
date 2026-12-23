# MAIS-O53: The trained multiplicities follow the initial beta law

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Conjecture 5.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O53.md) is false. Fix a nonabelian finite group and any positive initialization scale. At large width the fraction of neurons pure for a given class approaches a **strictly tolerance-dependent** beta tail, uniformly over training time. At each fixed tolerance below one half the tails sum to strictly less than one. In particular, even granting all the conjectured inner limits cannot give the proposed law.

**Relation to prior work.** Gergely Bérczi and collaborators already disproved the conjecture by bounding the total residual time independently of width and finding persistent bands of small neurons [1]. Bérczi [2] gave the conditional beta census if residual time tends to zero. We use the residual time and loss transform of [1]. The main step here is a vanishing bound of order $1/\sqrt{\log m}$, proved in §§3–5. Section 6 derives the all-time census directly, with a matching upper and lower order for its maximum error. The argument below includes the estimates needed from the earlier approach.

**Proof idea.** In residual time every neuron sees the same quadratic vector field. If training used too much of this time, the field would have to stay nearly constant on average on a family of nested intervals. In that field a whole patch of initial directions admits trajectories escaping at the same time. The Gaussian sample would put enough neurons near those trajectories to violate a mean square bound from the loss. The resulting short clock lets us transport the initial law. Inversion of all weights leaves the purity test unchanged, so the first-order change cancels.

## 1. Statement and consequence for the order of limits

Let $n=|G|$, $N=n^2$, and $D=3n$. With $m$ neurons $\omega_i=(u_i,v_i,w_i)\in (\mathbb R^G)^3$ use

$$
f(a,b,c)=\sum_{i=1}^m (u_i(a)+v_i(b))^2w_i(c),\qquad
p_{ab}(c)=\frac{e^{f(a,b,c)}}{\sum_d e^{f(a,b,d)}}.
$$

The full-table loss is $L=-N^{-1}\sum_{a,b}\log p_{ab}(ab)$. Use Euclidean gradient flow $\dot\theta=-\nabla L$, with $\theta=(\omega_i)_i$ initially distributed as $\mathcal N(0,\tau^2 I)$, $\tau>0$ fixed. There is no decay, projection or width factor in the logits. Define

$$
P(t)=N^{-1}\sum_{a,b}(1-p_{ab}(ab)),\qquad B_m=\int_0^\infty P(t)\,dt.
$$

The smooth flow exists for every finite $t$: $L'=-\|\dot\theta\|^2$ and $L\ge0$ give $\|\theta(t)-\theta(0)\|\le\sqrt{t L(0)}$.

For each conjugation class $j=\{\rho,\bar\rho\}$ of nontrivial complex irreducibles let $E_j$ be its real coefficient space, of dimension $D_j=\sum_{\rho\in j}(\dim\rho)^2$. By Schur orthogonality these spaces form an orthogonal decomposition of the mean-zero functions on $G$. Let $Z$ center the three vectors of a neuron individually, and $\Pi_j$ project each onto $E_j$. Define

$$
F_j(x)=\frac{|\Pi_j Zx|^2}{|Zx|^2}\quad(Zx\ne0),\qquad
A_{j,\delta}=\{x:Zx\ne0,\ F_j(x)\ge1-\delta\},\qquad
\nu_{j,\delta}(t)=\frac1m\sum_i\mathbf 1_{A_{j,\delta}}(\omega_i(t)).
$$

We take $0<\delta<1/2$ throughout. Thus neurons with zero centered energy are counted in none of the classes. A nonabelian $G$ has at least two such classes. Otherwise all nontrivial irreducibles have a common degree $d$, since conjugation preserves degree. The irreducible degree divisibility theorem gives $d\mid n$, whereas the sum of squared degrees gives $d\mid n-1$. Then $d=1$ and $G$ is abelian.

**Theorem.** For every finite $G$ of order $n\ge2$ there is $C_*(G)<\infty$ such that for every $\varepsilon>0$,

$$
\Pr\left\{\frac{\sqrt3}{8}-\varepsilon\ \le\ \tau B_m\sqrt{\log m}\ \le\ C_*(G)\right\}\longrightarrow1. \tag{1}
$$

For nonabelian $G$ put $p=3(n-1)$, $p_j=3D_j$, and

$$
q_j(\delta)=\Pr\{\operatorname{Beta}(p_j/2,(p-p_j)/2)\ge1-\delta\}.
$$

There exist $0<c<C<\infty$ such that, with probability tending to one,

$$
\frac{c}{\log m}\ \le\ \sup_{t\ge0,\ 0<\delta<1/2}\max_j|\nu_{j,\delta}(t)-q_j(\delta)|\ \le\ \frac{C}{\log m}. \tag{2}
$$

The lower bound in (2) concerns the supremum, not the terminal error. The numerical constant on the left of (1) is a lower bound; we do not identify a limiting clock constant. All probabilities can be taken in the completion of the Gaussian law: for example, strict exceedance by a supremum here is the projection of a Borel set in initial data, time and tolerance, hence universally measurable.

For an initial neuron the centered block energies divided by $\tau^2$ are independent $\chi^2_{p_j}$ variables. Their normalized vector has the Dirichlet distribution with parameters $p_j/2$, giving precisely these beta tails. Their densities are positive on $(0,1)$, so each $q_j$ is positive and strictly increasing on $(0,1/2)$. The events $F_j\ge1-\delta$ are disjoint and omit a relative neighborhood of the simplex barycenter. That neighborhood has positive Dirichlet probability. Hence $\sum_j q_j(\delta)<1$.

For clarity one can couple all widths by taking the first $m$ neurons of one infinite independent Gaussian sequence; none of the estimates require independence across widths. For each fixed $j,\delta$, both the time liminf and the time limsup are within the same upper error in (2) of $q_j(\delta)$. Thus both converge in probability to this number. If the inner limits in the conjecture exist almost surely at every width, uniqueness of the limit in probability forces this same answer, contradicting both normalization and independence of tolerance. This resolves the conjecture without deciding the fixed-width existence question.

## 2. Scaled residual time

Use $s=\tau\int_0^t P(r)\,dr$ and $x_i=\omega_i/\tau$. Then $0\le s<B:=\tau B_m$, since $P>0$ at finite times. Write $X_i=x_i(0)$, $r_i=|X_i|$; the $X_i$ are independent standard Gaussians in $\mathbb R^D$. The symbol $'$ will now denote differentiation in $s$. For $k=(a,b,c)$ with $c\ne ab$ (index set $I$), put

$$
\mu_k(x)=(u(a)+v(b))^2(w(ab)-w(c)),\quad x=(u,v,w),\quad
M_k=\frac1m\sum_i\mu_k(x_i),\qquad h_k=\frac{p_{ab}(c)}{NP}.
$$

Thus the physical margin is $m\tau^3 M_k$, and $h$ belongs to the probability simplex $\Delta$ on $I$. Define $H_q=\sum_k q_k\mu_k$, $V_q=\nabla H_q$ for any vector $q$. Differentiating the loss and using quadratic homogeneity of the gradient gives a common time-dependent field

$$
x_i'=V_{h(s)}(x_i)=:\mathsf{v}_i(s). \tag{3}
$$

For a vector of neurons use the inner product $\langle x,y\rangle_m=m^{-1}\sum_i x_i\cdot y_i$ and norm $\|x\|_m$. Define

$$
R=\|x\|_m,\quad A=h\cdot M,\quad
\gamma=-\frac{\log(e^{NL}-1)}{m\tau^3},\quad b_m=\frac{\log(2|I|)}{m\tau^3}.
$$

The following estimates hold throughout residual time:

$$
\gamma\le\min_k M_k\le A\le \max(\gamma,0)+b_m,\qquad
(R^2)'=6A,\qquad \gamma'=\frac{NP}{1-e^{-NL}}\|\mathsf{v}\|_m^2\ge\|\mathsf{v}\|_m^2. \tag{4}
$$

Indeed $e^{NL}$ is the product over rows of $1+\sum_{c\ne ab} e^{-m\tau^3 M_{abc}}$, and $1-e^{-NL}=1-\prod_{a,b}p_{ab}(ab)\le NP$. Also $NP h_k\le e^{-m\tau^3 M_k}$. Averaging its logarithm with weights $h_k$ gives $m\tau^3 A\le-\log(NP)+\log |I|\le\log(1+e^{m\tau^3\gamma})+\log |I|$. Euler's identity $x\cdot V_h(x)=3H_h(x)$ gives the norm derivative. For the last formula use $\dot\omega_i=\tau^2 P\mathsf{v}_i$ and $ds/dt=\tau P$, giving $dL/ds=-m\tau^3P\|\mathsf{v}\|_m^2$.

For $z=u(a)+v(b)$, $y=w(ab)-w(c)$, one has $z^2+y^2\le 2|x|^2$ and

$$
|\nabla\mu_k(x)|^2=8z^2 y^2+2 z^4\le16z^2|x|^2-6z^4\le\tfrac{32}{3}|x|^4.
$$

Equality holds for $u(a)=v(b)=1/\sqrt3$, $w(ab)=-w(c)=1/\sqrt6$, all other entries zero. Set $C_0=\sqrt{32/3}$. By convexity $|\mathsf{v}_i|\le C_0|x_i|^2$. Zero initial neurons stay zero; by uniqueness all others stay nonzero and $1/|x_i|$ is $C_0$-Lipschitz. In particular for $C_0r_i s<1$,

$$
|x_i(s)|\le\frac{r_i}{1-C_0r_i s},\qquad
\int_0^s|\mathsf{v}_i(z)|\,dz\le\frac{C_0 r_i^2 s}{1-C_0r_i s}. \tag{5}
$$

If $B<\infty$ and $C_0B\max_i r_i<1$, all neurons stay bounded, forcing $P$ to have a positive lower bound, a contradiction. By the Gaussian radial tail and a union bound, for every fixed $\eta>0$, $\max_i r_i\le (\sqrt2+\eta)\sqrt{\log m}$ with probability tending to one. Since $(\sqrt2 C_0)^{-1}=\sqrt3/8$, this proves the lower bound in (1).

## 3. What a long residual interval would force

Set $d=K/\sqrt{\log m}$ with a constant $K>0$ to be chosen. Suppose $B\ge10d$. We first bound the mean square norm on $[0,d]$ and then find a time $T$ comparable to $d$ such that on **every** suffix ending at $T$, the average distance of $h$ from one fixed vector is small. Constants in §§3–5 can be chosen in terms of $G$ alone, except for how large $m$ must be for fixed $K,\tau$.

Work on the following initial-data events, jointly of probability tending to one:

* $m^{-1}\sum_i(1+r_i^6)\le C$ for a fixed $C$ larger than the expectation; $\max_k|M_k(0)|\le m^{-1/4}$.
* There is a fixed $\lambda>0$ such that for every $q\in\mathbb R^I$,

$$
\frac1m\sum_{r_i\le1}|V_q(X_i)|^2\ge \lambda |q|^2. \tag{6}
$$

The moment assertions use the law of large numbers and Chebyshev's inequality, since $\mu_k$ has mean zero and finite variance. For (6), the finite Gram matrix converges entry by entry. If the limiting quadratic form vanishes then $V_q$ vanishes on the unit ball and hence identically. The cubic $H_q$ is then zero, and its coefficient of $u(a)v(b)w(c)$ for $c\ne ab$ is $-2q_{abc}$. This proves positive definiteness. Also $|\gamma(0)|\le C m^{-1/4}$ for large $m$, by (4) and $NL(0)\le N(\log n+m\tau^3\max_k|M_k(0)|)$.

### 3.1. Bounding the contribution of large initial neurons

Let $J=\{i:r_i>1/(20 C_0 d)\}$, $Y=m^{-1}\sum_{i\in J}|x_i|^2$, $A_J=m^{-1}\sum_{i\in J} H_h(x_i)$. Euler and Cauchy–Schwarz give

$$
Y'=6A_J,\qquad Y\gamma'\ge9 A_J^2.
$$

For $s<10d$ the complementary neurons satisfy $|x_i|\le2r_i$, $|x_i-X_i|\le C d r_i^2$ by (5). Thus $|H_h(x_i)-H_h(X_i)|\le C d r_i^4$, uniformly in the current $h$. The sixth moment bounds $m^{-1}\sum_J r_i^k\le C d^{6-k}$ for $0\le k\le6$. Subtract the initial $J$ contribution from $h\cdot M(0)$ to obtain, with one fixed $C_1$,

$$
|A-A_J|\le C_1 d,\qquad Y(0)\le C_1 d^4.
$$

We have $\gamma(0)<g_*:=20 C_1 d$ for large $m$. If $\gamma$ first hits $g_*$ at $s_*\le d$, (4) gives

$$
Y(s_*)\le C_1d^4+6d(g_*+b_m+C_1d)\le 7d g_*
$$

for large $m$. Thereafter $a=A_J/\gamma\ge19/20$ by monotonicity, so $(Y/\gamma)'\le 6a-9a^2\le-2$. The ratio would be negative by $5d$, contradicting $B\ge10d$. Hence $\gamma<g_*$ on $[0,d]$. Integrating (4) gives fixed bounds

$$
\sup_{s\le d}R(s)^2\le C_2,\qquad E(d):=\int_0^d\|\mathsf{v}(s)\|_m^2\,ds\le C_2 d. \tag{7}
$$

### 3.2. Variation of the control

Use the same definition of $E(s)$ with endpoint $s$. Set $z=x(s)-X$ and $W(s)=E(s)-\|z\|_m^2/s=\int_0^s\|\mathsf{v}(r)-z/s\|_m^2\,dr$ for $0<s\le d$. We claim

$$
E(s)\le\langle\mathsf{v}(s),D_s z\rangle_m+e(s),\qquad
 e(s)=C\left[m^{-1/4}+s^2(1+\|\mathsf{v}(s)\|_m)\right], \tag{8}
$$

where $D_s$ is diagonal with multiplier $1$ if $2C_0s r_i\le1$ and $1/3$ otherwise. Indeed $E(s)\le A(s)-\gamma(0)$ by (4). In the first set, Taylor expansion about $x_i(s)$ with $h=h(s)$ fixed gives

$$
H_h(x_i(s))=H_h(X_i)+\mathsf{v}_i(s)\cdot z_i+O(r_i|z_i|^2)
=H_h(X_i)+\mathsf{v}_i(s)\cdot z_i+O(s^2r_i^5)
$$

by (5) and the linear Hessian bound. On the second set Euler gives $H_h(x_i(s))=\mathsf{v}_i(s)\cdot(z_i+X_i)/3$. There, the initial third and second moments with denominator $m$ are $O(s^3)$ and $O(s^4)$ by the sixth moment. Thus the omitted initial cubics cost $O(s^3)$ and the term involving $\mathsf{v}_i(s)\cdot X_i$ costs $O(s^2\|\mathsf{v}(s)\|_m)$. This proves (8).

Since $2\langle\mathsf{v},D_s z\rangle_m\le s\|\mathsf{v}\|_m^2+\|z\|_m^2/s$, we have

$$
\frac{W(s)}{s^2}\le (E(s)/s)' + 2e(s)/s^2.
$$

For every fixed $0<\beta<1$, integration from $\beta d$ to $d$ gives $\int_{\beta d}^d W(s)s^{-2}\,ds\le C_3$ with $C_3$ independent of $\beta$ for sufficiently large $m$: use (7), $\int_0^d\|\mathsf{v}\|_m\le\sqrt{d E(d)}$, and $m^{-1/4}/(\beta d)\to0$.

Write $\bar h_s=s^{-1}\int_0^s h(r)\,dr$. On indices $r_i\le1$ we have $\mathsf{v}_i(r)=V_{h(r)}(X_i)+O(s)$ for $0\le r\le s$, by (5). Subtracting the time average and applying (6) to $h(r)-\bar h_s$ gives

$$
\frac1s\int_0^s |h(r)-\bar h_s|^2\,dr\le C_4\left(W(s)/s+s^2\right). \tag{9}
$$

Consequently for any fixed $\xi>0$ there exists $\beta>0$ such that for some $S\in[\beta d,d]$ the left side of (9) is less than $\xi^2$: take $\eta=\xi^2/(2C_4)$ and $\eta\log(1/\beta)>C_3$ to force $W(S)/S<\eta$.

We will assign each $h_*\in\Delta$ a tolerance $\epsilon_*>0$ in §4. Cover $\Delta$ by finitely many balls $B(h_*,\epsilon_*/4)$ and take $\xi$ smaller than one fourth of the minimum tolerance in this cover. Choose a ball containing $\bar h_S$. For $F(t)=\int_0^t |h(r)-h_*|\,dr$ we have $F(S)<\epsilon_* S/2$ by Cauchy–Schwarz. Minimize $F(t)-\epsilon_*t$ on $[0,S]$. Its minimizer $T$ satisfies

$$
\beta d/2\le T\le d,\qquad
\int_s^T |h(r)-h_*|\,dr\le\epsilon_*(T-s)\quad(0\le s<T), \tag{10}
$$

since $F(T)\ge0$ and the minimum is less than $-\epsilon_* S/2$.

## 4. Escape for a prescribed time-dependent control

Here we prove the deterministic assertion used with (10). Hold the path $h$ fixed, even when varying an initial point. Write $H=H_{h_*}$, $M=\max_{|e|=1}H(e)>0$ by the coefficient argument and oddness. Let $G_q(e)=(I-ee^\top)V_q(e)$ be the spherical gradient. Put

$$
a=5M/2,\quad b=4M,\quad k=13/5.
$$

We will find an open set $U$ on the unit sphere, $c_*,b_*>0$ and a tolerance $\epsilon_*>0$, depending on the center, with the following property. For $0<T\le1$ and any continuous control satisfying (10), each $e_0\in U$ admits a radius $r\in[1/(bT),1/(aT)]$ such that, for **every** $0<u<T$, all initial points within $c_*u^{k-1}$ of $re_0$ have solutions of (3) through $T-u$ with squared norm at least $b_*/u^2$ there.

### 4.1. An angular band

At a maximizing unit $e$, $V_{h_*}(e)=3Me$ and $\nabla^2 H(e)e=6Me$. The second derivative test on the sphere bounds the Hessian on the tangent space above by $3M I$. Hence the largest eigenvalue is $6M$. By compactness we may choose a level $\ell_0>5M/6$ below $M$ with $\lambda_{\max}(\nabla^2 H(e))\le25M/4$ on $H(e)\ge\ell_0$. Choose a regular value in $(\ell_0,M)$ by Sard's theorem applied to the sphere. By compactness there is a closed band $[\ell,j]\subset(\ell_0,M)$ of positive width about it on which $|G_{h_*}|\ge g>0$. Put $U=\{H>j\}$ on the sphere. Write $f(t)=|h(t)-h_*|$. Use $L_1$ large enough that differences of the cubics, their spherical gradients and Hessians on the unit sphere are bounded by $L_1 f(t)$, increasing it to bound $|G_{h_*}|$ as well.

For $0\le r<t<T$, (10) implies

$$
\int_r^t\frac{f(z)}{T-z}\,dz\le\epsilon_*\left(1+\log\frac{T-r}{T-t}\right). \tag{11}
$$

Indeed integrate by parts with $F_1(z)=\int_z^T f\le\epsilon_*(T-z)$; the endpoint $-F_1(t)/(T-t)$ is nonpositive.

### 4.2. Shooting by a compact reciprocal-radius map

Writing a trajectory as $X(t)=e(t)/y(t)$ with $|e|=1$ requires

$$
e'=G_{h(t)}(e)/y,\qquad y'=-3H_{h(t)}(e).
$$

In this section $t$ is a residual-time variable. In $C([0,T])$ with its uniform norm let $\mathcal K$ consist of the functions satisfying

$$
a(T-t)\le y(t)\le b(T-t),\qquad \operatorname{Lip}(y)\le L_2,
$$

where $L_2\ge b+3\max_{q\in\Delta,\ |e|=1}|H_q(e)|$. This set is convex, nonempty by the lower linear function, and compact by Arzelà–Ascoli. Given $y\in\mathcal K$, solve the angular equation from $e(0)=e_0\in U$ on $[0,T)$. It has a unique solution on every compact subinterval by positivity of $y$ there and compactness of the sphere.

For every such $y$ we have $H(e(t))>\ell$ for all $t<T$. Otherwise, from a last hit of $j$ at $r$ to a first subsequent hit of $\ell$ at $t$, the solution stays in the band, and

$$
\frac{d}{dz}H(e(z))\ge\frac{g^2}{b(T-z)}-\frac{L_1^2 f(z)}{a(T-z)}.
$$

Using (11) makes the drop at most $L_1^2\epsilon_*/a$ if $L_1^2\epsilon_*/a<g^2/b$. Take this quantity also smaller than $j-\ell$. This rules out the crossing, uniformly even as $t\uparrow T$.

Now define

$$
(\mathcal F y)(t)=3\int_t^T H_{h(z)}(e_y(z))\,dz.
$$

The bounded integrand gives the Lipschitz constraint. The band bound and (10) put the output between $3(\ell-L_1\epsilon_*)(T-t)$ and $3(M+L_1\epsilon_*)(T-t)$. By further decreasing $\epsilon_*$ these lie within the required linear bounds, since $3\ell>a$ and $3M<b$. Uniform convergence of inputs implies uniform convergence of the angular solutions on each $[0,T-\eta]$ by continuous dependence. The contribution of the terminal interval to differences of the integrals is at most $2L_2\eta$, so $\mathcal F$ is continuous in the uniform norm. Schauder's fixed-point theorem supplies $y=\mathcal F y$. Thus $X=e_y/y$ solves (3), starts on the stated ray, and $1/(b(T-t))\le |X(t)|\le1/(a(T-t))$.

### 4.3. A uniform neighborhood of each shot

Let $W$ be a second solution of the same controlled equation and $w=W-X$. While $|w|\le\zeta |X|$, the mean value formula along the segment from $X$ to $W$, the linearity in space of the Hessian, and the eigenvalue bound in §4.1 give

$$
\tfrac12(|w|^2)'\le
\frac{25M/4+L_3\zeta+L_3 f(t)}{a(T-t)}|w|^2. \tag{12}
$$

Here $L_3$ can be the maximum of $L_1$ and the uniform operator norm of the Hessians on the unit sphere: the shift from $X$ costs at most $L_3 |w|$. Choose $0<\zeta<1/2$ and shrink $\epsilon_*$ once more so $L_3(\zeta+\epsilon_*)\le M/8$. Grönwall and (11) yield

$$
|w(t)|\le C' |w(0)|\left(\frac{T}{T-t}\right)^k,
\qquad C'=e^{L_3\epsilon_*/a},\qquad
\frac{25M/4+M/8}{a}<k<3.
$$

If $|w(0)|\le c_* u^{k-1}$ then $|w(t)|/|X(t)|\le b C' c_* T^k(u/(T-t))^{k-1}\le\zeta/2$ for $t\le T-u$, taking $c_*\le\zeta/(2b C')$. The initial ratio is already at most $\zeta/2$ by $u<T\le1$, so a first hit of $\zeta$ is excluded. Since $X$ is bounded through $T-u$, ordinary continuation precludes earlier termination of $W$. Thus $|W(T-u)|^2\ge(1-\zeta)^2/(b^2 u^2)$, as required. The constants are uniform in $T$, the starting direction in $U$, and the control satisfying (10).

## 5. Transferring escape to the random sample

Choose the finite cover and $\beta$ from §3.2 using the tolerances just proved. Use the minimum of the finitely many positive $c_*$ and $b_*$, denoted $c_0,b_0$; the angular probabilities of the sets $U$ also have a positive minimum. Define

$$
\kappa=\frac1{10(D+2)},\quad \alpha=\kappa/5,\quad u=m^{-\kappa},\quad
\rho_m=\tfrac14 c_0 u^{k-1}.
$$

Under the long-clock hypothesis, $T\in[\beta d/2,d]$, so $u<T\le1$ for large $m$. The shot radii lie between $c/d$ and $C/d$ for fixed positive constants from the cover and $\beta$. Choose $K$ sufficiently large that $C^2/(2K^2)<\alpha$. Then on the whole interval enlarged by $2\rho_m$ the Gaussian radial density $c_D r^{D-1}e^{-r^2/2}$ is at least $m^{-\alpha}$ for large $m$. The constants used to choose $K$ were independent of it.

Use a deterministic partition of $[-10\sqrt{\log m},10\sqrt{\log m}]^D$ into half-open boxes of diameter at most $\rho_m$ (assign the boundary to adjacent cells), together with one outside cell. This cube contains all the enlarged radii. For a regular grid the cell count is $J_m=m^{\kappa(k-1)D+o(1)}$. Let $\Phi$ be standard Gaussian measure, $\widehat\Phi_m=m^{-1}\sum_i\delta_{X_i}$, and

$$
\mathcal D_m=\sum_{Q}|\widehat\Phi_m(Q)-\Phi(Q)|.
$$

The binomial variance of each cell count and Cauchy–Schwarz give

$$
\mathbb E\mathcal D_m\le\sum_Q\sqrt{\Phi(Q)/m}\le\sqrt{J_m/m}.
$$

With probability at least $1-1/\log m$, Markov's inequality gives $\mathcal D_m\le(\log m)\sqrt{J_m/m}=o(m^{-\alpha}u^{k-1})$, since $(\kappa(k-1)D-1)/2<-\alpha-\kappa(k-1)$. Work on this event. The discrepancy controls **every union of cells simultaneously**, so choosing the control and the union from these same data is legitimate.

Take the union of the boxes meeting the open $2\rho_m$-neighborhood of any shot initial point from §4 for the chosen $h,T,U$. Every point of this union lies within $3\rho_m$ of some shot. On each ray with direction in $U$ the union contains a radial interval of length at least $2\rho_m$. No measurable choice of shot as a function of direction is needed: the union is a finite union of boxes, and the interval exists on each ray. Polar integration and the radial density bound give Gaussian mass at least $c m^{-\alpha}u^{k-1}$. Its sample mass is at least half as large for large $m$ by the discrepancy event. All sample neurons in the union have squared norm at least $b_0/u^2$ at $T-u$ by (12) and uniqueness for the realized control. Hence

$$
C_2\ge R(T-u)^2\ge c' m^{-\alpha}u^{k-3}=c'm^{\kappa/5},
$$

contradicting (7). This proves (1) with $C_*=10K$.

## 6. The all-time census

Set $b=C_*/\sqrt{\log m}$. We have $B\le b$ with probability tending to one. The same initial grid handles the entire census. We give details because the control is learned from the sample, and pointwise concentration for a fixed control would not suffice.

### 6.1. Uniform transport of Gaussian mass

Use $R_0=\sqrt{128\log(1/b)}$ for sufficiently large $m$. Take a smooth even cutoff $\chi$ equal to one on the unit ball and zero outside the ball of radius two, with $0\le\chi\le1$. Use the field $V^R_q(x)=\chi(x/R_0)V_q(x)$ for the transport calculation. For arbitrary continuous $h:[0,s]\to\Delta$, $s\le b$, this field generates a global diffeomorphism from time $r$ to $s$. Its Lipschitz constant is at most $\exp(CR_0 b)\le2$, since $\|D V_q^R\|_\infty\le C R_0$. For $|X|\le R_0/2$ the original and cutoff trajectories coincide through $s$ by (5), since $C_0 b R_0\to0$. The Gaussian probability of the complement is $o(b^3)$ by the radial tail. By Markov's inequality, with probability tending to one its sample fraction is at most $b^3$. This single exclusion works for every time and control.

Write $U(s,r)$ for pushforward of densities by the cutoff flow, $\phi$ for the standard Gaussian density, $D_q^R g=-\operatorname{div}(V_q^R g)$ and $D_q g=-\operatorname{div}(V_q g)$. We have the uniform $L^1$ expansion

$$
U(s,0)\phi=\phi+\int_0^s D_{h(r)}\phi\,dr
+\int_{0<r<t<s}D_{h(t)}D_{h(r)}\phi\,dr\,dt+O_{L^1}(b^3). \tag{13}
$$

Indeed, for a fixed smooth rapidly decreasing $g$, differentiation in the starting time gives $\partial_r U(s,r)g=-U(s,r)D^R_{h(r)}g$. This follows by composing flows over a short initial interval, where change of variables gives first derivative $-\operatorname{div}(V^R g)$ for forward transport. Thus $U(s,r)g=g+\int_r^s U(s,t)D^R_{h(t)}g\,dt$. Iterate this identity three times. The remainder is a time-ordered triple integral with $U$ on the left. Pushforward preserves $L^1$ norm, and any product of up to three $D^R_q$ applied to $\phi$ is bounded pointwise by a fixed polynomial in $|x|$ times $\phi$, by the product rule and $R_0\ge1$. This gives the stated remainder. In the first two terms with derivatives the cutoff can be removed: the differences vanish for $|x|<R_0$ and their polynomial Gaussian tails have $L^1$ norm $o(b^3)$. All bounds are uniform over controls, including those varying rapidly in time.

Each cone $A=A_{j,\delta}$ is invariant under $x\mapsto-x$. Since $D_q\phi=(3H_q-\Delta H_q)\phi$ is odd, its integral on $A$ vanishes. Thus (13) changes the Gaussian mass of every such cone by at most $C b^2$.

### 6.2. Uniform sample estimate

For the cutoff flow map $T_s$ from zero to $s$, apply the grid of §5 to $T_s^{-1}A$. Outside cells meeting both this set and its complement, one can sum whole-cell masses. More precisely, if $\mathcal B$ is the union of the mixed cells and the outside cell, the absolute error in this event probability between $\widehat\Phi_m$ and $\Phi$ is at most $\mathcal D_m+\Phi(\mathcal B)$. To see this, write each cell contribution as mass times conditional event fraction (choose the constant indicator on unmixed empty cells). Replacing the sample masses by Gaussian masses costs at most $\mathcal D_m$; replacing the fractions then costs at most $\Phi(\mathcal B)$.

The outside cell has Gaussian mass $O(m^{-40})$. The image of any other mixed cell has diameter at most $2\rho_m$. Every point $y$ of this image satisfies

$$
|Zy|\le\sqrt{\rho_m}\qquad\text{or}\qquad
|F_j(y)-(1-\delta)|\le C\sqrt{\rho_m}. \tag{14}
$$

Indeed if $|Zy|>\sqrt{\rho_m}$ then all other centered norms in the image are at least $\sqrt{\rho_m}/2$ for large $m$. Normalizing two centered vectors changes their distance by a factor at most twice the reciprocal of the smaller norm. The squared projected norm on the unit sphere is 2-Lipschitz. Comparing to a point on the other side of the test proves (14).

The union of the two sets in (14) has Gaussian probability $O(\sqrt{\rho_m})$ uniformly in $j,\delta$: $|Zy|$ has the $\chi_p$ law and every beta density is bounded since both parameters are at least $3/2$. By (13), its probability under $U(s,0)\phi$ is $O(\rho_m^{1/4}+b^3)$, using Cauchy–Schwarz for the polynomial multiples of $\phi$. This bounds the initial Gaussian mass of the mixed boxes. Both $\mathcal D_m$ on the event in §5 and $\rho_m^{1/4}$ are $o(b^3)$. Returning to the true trajectories costs at most the excluded sample fraction from §6.1. We have therefore proved, simultaneously for every $s<B$, $j$ and $\delta$ on events of probability tending to one,

$$
\nu_{j,\delta}(t(s))=q_j(\delta)+
\int_{0<r<t<s}\int_{A_{j,\delta}} D_{h(t)}D_{h(r)}\phi(x)\,dx\,dr\,dt+O(b^3). \tag{15}
$$

The variables inside the integral denote residual times. This proves the upper bound in (2) and already yields the refutation.

### 6.3. A time at which the quadratic term survives

Let $h_0$ be uniform on $I$. Take $s_0=c_1/\sqrt{\log m}$ with fixed $0<c_1<1/(4C_0)$. On the event $\max_i r_i\le 2\sqrt{\log m}$, which has probability tending to one, (5) and the clock lower bound $B\ge1/(C_0\max_i r_i)$ give $s_0<B$ and $|x_i(s)|\le2r_i$ through $s_0$. Let

$$
\mathcal G_{kl}(s)=\frac1m\sum_i\nabla\mu_k(x_i(s))\cdot\nabla\mu_l(x_i(s)),\qquad
\mathcal G_{kl}^*=\mathbb E_\Phi[\nabla\mu_k\cdot\nabla\mu_l].
$$

Uniformly for $s\le s_0$ the matrix differs from its initial value in operator norm by at most $C s_0 m^{-1}\sum_i r_i^5$: the entries average quartics and (5) bounds the displacements. Thus $\sup_{s\le s_0}\|\mathcal G(s)-\mathcal G^*\|=o(1)$ on events of probability tending to one, by finite-dimensional concentration at initialization (for instance, entry errors $\le m^{-1/4}$ by Chebyshev). The matrix $\mathcal G^*$ is positive definite by (6).

The uniform cubic is

$$
H_0:=H_{h_0}=c_G\sum_{a,b}u(a)v(b)w^\circ(ab)
=c_G\langle u^\circ*v^\circ,w^\circ\rangle,\qquad c_G=\frac{2}{n(n-1)}, \tag{16}
$$

where $w^\circ$ is centered and $*$ is group convolution with counting measure. Summation over wrong labels gives $n w^\circ(ab)$, and the single-input terms vanish on summing in the other input. The cubic is harmonic by trilinearity. Gaussian integration by parts and Euler's identity give

$$
(\mathcal G^* h_0)_k=3\mathbb E_\Phi[\mu_k H_0]=6c_G
$$

for every $k$: in (16) the input expectation retains the term $2u(a)v(b)$ from the square and the matching pair of indices, and $\mathbb E[(w(ab)-w(c))w^\circ(ab)]=1$.

By (3)–(4), $M'=\mathcal G(s) h$, $\gamma'\ge h^\top\mathcal G(s)h$ and $\gamma\le h_0\cdot M$. Consequently

$$
\int_0^{s_0}(h-h_0)^\top\mathcal G^*(h-h_0)\,ds
\le h_0\cdot M(0)-\gamma(0)+o(s_0)=o(s_0).
$$

Here the cross term $(h-h_0)^\top\mathcal G^* h_0$ is zero, and $m^{-1/4}=o(s_0)$. Positive definiteness gives $\int_0^{s_0}|h-h_0|\,ds=o(s_0)$. The double-integral coefficient in (15) is bilinear in its controls, with a uniform bound on the unit balls by the polynomial estimates in §6.1. Replacing each control by $h_0$ costs at most $C s_0\int_0^{s_0}|h-h_0|=o(s_0^2)$. As $b^3=o(s_0^2)$, at this time the difference from the initial profile is

$$
\frac{s_0^2}{2}\int_{A_{j,\delta}} (9 H_0^2-3|\nabla H_0|^2)\phi\,dx+o(s_0^2). \tag{17}
$$

Indeed $D_{h_0}\phi=3H_0\phi$ and applying $D_{h_0}$ again gives the displayed integrand.

It suffices to show that one fixed integral in (17) is positive. By the direct-sum decomposition of the real group algebra, the $E_j$ are mutually annihilating two-sided ideals for convolution: their projections are given by the orthogonal central idempotents obtained by grouping conjugate complex blocks. Thus (16) is a sum of harmonic cubics $H_j$ in disjoint centered blocks of dimensions $p_j$. Some $H_j$ is nonzero because $H_0$ is nonzero by its polynomial coefficients. Fix this $j$ and set $c_j=\mathbb E H_j(e)^2>0$ for a uniform unit vector $e$ in that block. In $p_j$ standard Gaussian coordinates, integration by parts gives $\mathbb E|\nabla H_j|^2=3\mathbb E H_j^2$. Dividing out the fourth and sixth radial moments gives

$$
\mathbb E|\nabla H_j(e)|^2=3(p_j+4)c_j.
$$

Under $\Phi$, the centered radius is independent of direction, with fourth and sixth moments $p(p+2)$ and $p(p+2)(p+4)$. Conditioning on $A_{j,\delta}$ leaves the radius and the uniform within-block direction unchanged. As $\delta\downarrow0$ the centered unit vector is within $2\sqrt\delta$ of its normalized projection onto block $j$. By continuity on the unit sphere, the integral in (17) divided by $q_j(\delta)$ therefore tends to

$$
9p(p+2)(p+4)c_j-9p(p+2)(p_j+4)c_j=9p(p+2)(p-p_j)c_j>0.
$$

Choose a sufficiently small **fixed** positive $\delta<1/2$. Equation (17) now gives the lower bound in (2). This completes the proof.

## 7. Consequences for individual neurons

These consequences clarify why the all-time law coexists with perfect classification at large width.

**Finite clock.** At each fixed width, $B<\infty$ is equivalent to $L\to0$ and to reaching $NL<\log 2$ at a finite time. If the limiting loss is positive, some row has loss at least that large at each time, giving a positive lower bound on $P$. Conversely, reaching $NL<\log2$ at residual time $s_1$ gives $\gamma(s_1)>0$. Then $R>0$ and $R^2\gamma'\ge9A^2$ by (4) and Cauchy–Schwarz. Hence

$$
(\gamma/R^3)'\ge9A(A-\gamma)/R^5\ge0,\qquad
R'=3A/R\ge 3c_2 R^2,\qquad c_2=\gamma(s_1)/R(s_1)^3>0.
$$

Integration gives $B-s_1\le1/(3c_2 R(s_1))$ and $R(s)\le1/(3c_2(B-s))$ thereafter. In this case $L\to0$, so every physical margin and $R$ tend to infinity. At width one instead $L\ge (n-1)\log(2)/n$: a maximizer of $w$ ties or beats the correct score on every row whose product differs from that maximizer. The loss on each such row is at least $\log2$.

**Bounded or diverging.** When $B<\infty$, $1/|x_i|$ has a finite limit for each nonzero neuron by (5) and the reciprocal Lipschitz bound. A positive limit gives bounded norm and finite path length by (3), hence convergence to a finite vector. A zero limit gives $|x_i(s)|\ge1/(C_0(B-s))\ge(3c_2/C_0)R(s)$ for $s\ge s_1$. There must be at least two diverging neurons: with just one, the others contribute bounded margins, and the width-one argument gives some nonpositive margin from that neuron at every time. The minimum margin could not tend to infinity.

Directly from the derivatives of each $\mu_k$ the following three quantities for each neuron are constant:

$$
\overline w,\qquad \overline u-\overline v,\qquad |u|^2+|v|^2-2|w|^2.
$$

Indeed the $w$ derivatives sum to zero, the $u$ and $v$ derivative sums agree, and the two degrees of homogeneity in $(u,v)$ and $w$ are 2 and 1. The same identities hold for their weighted sum in (3). In particular $|w^\circ|^2/|x_i|^2\to1/3$ on any diverging neuron.

Finally, on the event $B\le C_*/\sqrt{\log m}$, an unbounded neuron must have $r_i\ge c_3\sqrt{\log m}$ by (5), where $c_3=1/(C_0 C_*)$. The Gaussian tail at this cutoff is at most $C(\log m)^{D/2} m^{-c_3^2/2}$ by radial integration. Markov's inequality on the fraction above the cutoff gives, with probability tending to one, a fraction of unbounded neurons at most $m^{-c_3^2/3}$. This is compatible with (2): a vanishing fraction can carry the diverging margins.

## Sources

1. G. Bérczi and collaborators, [*A disproof of MAIS-O53: small neurons stay mixed*](https://github.com/user-attachments/files/33025036/mais_o53_solution.pdf), [MAIS issue 43](https://github.com/Math-for-AI-Safety/MAIS/issues/43).
2. G. Bérczi, [*MAIS-O54: Refutation of the unconditional conjecture*](https://github.com/Math-for-AI-Safety/MAIS/issues/44), in particular “A conditional census from vanishing residual time.”
3. [MAIS-A5](https://github.com/Math-for-AI-Safety/MAIS/tree/main/agendas/A5), definitions of the training ensemble, purity and multiplicity, and Conjecture 5.3.
