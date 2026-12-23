# Leap is not determined by the singularity data

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**MAIS-O80 · MAIS-A7, Problem 3.14.** For every fixed nonpolynomial real-analytic activation, two targets in the same dimension and at the same width can have identical lists and different leaps. The construction uses the one-set chain allowed by the question: $J=0$, $C_0=\{0\}$ and $T_\alpha(t)=t$. Its limit stays at positive loss. A requirement to reach a global minimum would change the question.

The key estimate is about the local volume at initialization. We integrate out **two** output coefficients. The area of a thin quadratic band depends on the inverse area spanned by the corresponding two features. Evaluating at linearly independent cube vertices turns the integrability of that inverse area into a product estimate.

## 1. The list for a class of targets

Write $c_j=\sigma^{(j)}(0)$ and let $r$ be the least positive index with $c_r\ne0$. Real analyticity and the identity theorem give infinitely many nonzero Taylor coefficients, so $r$ exists. Use the uniform probability measure on $\{-1,1\}^d$ for all inner products of functions on the cube. Set

$$
\phi(w)(x)=\sigma(w\cdot x),\qquad
L(a,W)=\tfrac12\Big\|\sum_{i=1}^N a_i\phi(w_i)-f\Big\|^2,
\qquad W=(w_1,\ldots,w_N).
$$

**Theorem.** Suppose $d\ge r+2$, $N\ge2$, and $f$ is nonzero, has mean zero and is exactly representable at width $N$. Put $g=\mathbb E[f(x)x]$, $b=|c_1|\,\|g\|_2$ and $h=Nc_0^2$. The chain and time change above are admissible, with the one-entry list

$$
\mathcal D=\bigl(\,((1,1),\mathcal E)\,\bigr),\qquad
\mathcal E=\begin{cases}
\varnothing,& b=0,\\[2pt]
\left\{\underbrace{-b,\ldots,-b}_{N-1},\ \dfrac{h-\sqrt{h^2+4b^2}}{2}\right\},& b>0.
\end{cases}
$$

Here and below $\mathcal E$ is a multiset. In particular, if $h=0$ and $b>0$, all $N$ negative eigenvalues coincide. The list depends on the target through the norm of its degree-one Fourier vector.

**Critical point and spectrum.** At the origin the linear term vanishes by the mean-zero condition. The quadratic term of $L-L(0)$ is

$$
\tfrac12 c_0^2\Big(\sum_i a_i\Big)^2-c_1\sum_i a_i\, w_i\cdot g.
$$

For $b=0$ this is nonnegative. Otherwise, project each hidden weight onto the unit vector $c_1 g/b$; the orthogonal coordinates give zero modes. In the output and projected hidden coordinates the Hessian has blocks $c_0^2\mathbf1\mathbf1^\top,-bI,-bI,0$ in row order. Splitting both copies of neuron space along $\mathbf1$ and its orthogonal complement gives one block $\left(\begin{smallmatrix}h&-b\\-b&0\end{smallmatrix}\right)$ and $N-1$ copies with $h$ replaced by zero. This gives $\mathcal E$.

**Flow and limit.** Write $z=(a,W)$. The locally Lipschitz vector field $-\nabla L$ generates a global forward flow: on any finite interval of existence,

$$
\int_0^T\|\dot z(t)\|^2\,dt=L(z(0))-L(z(T))\le L(z(0)).
$$

The displacement between times $s<t$ is at most $\sqrt{(t-s)L(z(0))}$, giving a finite limit and local continuation at any finite maximal endpoint. Couple the initializations by $z_\alpha(0)=\alpha\xi$ with a single vector of independent standard normal coordinates. On a fixed ball about zero let $M$ be a Lipschitz constant. Up to the first exit, Grönwall gives $\|z_\alpha(t)\|\le\alpha\|\xi\|e^{Mt}$. For each finite $T$ the right side at $T$ is eventually less than the radius almost surely, excluding an exit by $T$. Taking integer horizons proves almost sure local uniform convergence to zero, hence convergence in law in local Skorokhod $J_1$. The singleton is compact and critical, and the stopping times are $0,\infty$. It suffices to compute the two-sided pair there.

## 2. The two-column inverse area

For $u=\phi(w_1)$, $v=\phi(w_2)$ write

$$
A=\langle u,u\rangle,\quad B=\langle u,v\rangle,\quad C=\langle v,v\rangle,\qquad D=AC-B^2.
$$

**Lemma.** If $d\ge r+2$, then $D^{-1/2}$, valued $+\infty$ at $D=0$, is integrable in a neighborhood of $(w_1,w_2)=(0,0)$.

**Proof.** Choose $d$ independent vertices $x^1,\dots,x^d$ of the cube. They exist because the difference of two vertices differing at coordinate $i$ gives $2e_i$ up to sign. For each hidden weight the coordinates $t_j=w\cdot x^j$ form an invertible linear change of variables, with constant Jacobian. A small product of weight balls maps inside a product of boxes $I^d\times I^d$, where $I=[-\rho,\rho]$. We can bound the integral on these boxes with their normalized product measure. Thus the $2d$ scalar arguments at the selected vertices are independent uniform variables on $I$ for this estimate.

For $T$ uniform on $I$, there is a finite constant $K$ such that, uniformly in $z\in\mathbb R$ and $s>0$,

$$
\Pr\{|\sigma(T)-z|<s\}\le K s^{1/r}. \tag{1}
$$

Indeed, $\sigma'(t)=c_r t^{r-1}/(r-1)!+O(|t|^r)$. Choose $\rho$ small enough that the derivative has constant sign on each open half-interval and $|\sigma'(t)|\ge c|t|^{r-1}$ there for some $c>0$. On either half, two arguments with absolute values $a\le b$ have image difference at least $c(b^r-a^r)/r\ge c(b-a)^r/r$ in absolute value. The preimage of an interval of length $2s$ therefore has diameter at most $(2rs/c)^{1/r}$ on each half. Summing their lengths proves (1), including for activations with a nonzero constant term.

Here is the product estimate we will use twice. For $m>r$, independent copies $T_j$ and arbitrary fixed centers $z_j$, put $H=1/\max_{j\le m}|\sigma(T_j)-z_j|$. With $a=2^r$,

$$
\Pr\{H>a^n\}\le K^m 2^{-mn},\qquad
\mathbb E H\le 1+\sum_{n\ge0} a^{n+1}\Pr\{H>a^n\}
\le 1+2aK^m=:K_m. \tag{2}
$$

The first bound follows by multiplying (1) at $s=a^{-n}$. For the second, on $a^n<H\le a^{n+1}$ use $H\le a^{n+1}$ and sum the geometric majorant with ratio $2^{r-m}\le1/2$. In particular the maximum vanishes with probability zero. The bound is uniform in the centers.

Write $u_j=u(x^j)$, $v_j=v(x^j)$ and choose $p$ attaining $M=\max_j|u_j|$, breaking ties by index. By (2) with $m=d$ and zero centers, $\mathbb E M^{-1}\le K_d$. Where $M>0$, put

$$
R_*=\max_{j\ne p}\left|v_j-\frac{u_j}{u_p}v_p\right|.
$$

Condition on the first column and the second column's argument at $x^p$. The other $d-1$ arguments of the second column are still independent uniforms, and all centers $(u_j/u_p)v_p$ are fixed. Since $d-1>r$, (2) gives conditional expectation of $R_*^{-1}$ at most $K_{d-1}$.

For $q=2^d$, expansion over the **whole** cube gives

$$
2q^2 D=\sum_{x,y}\big(u(x)v(y)-u(y)v(x)\big)^2\ \ge\ M^2 R_*^2.
$$

One summand, from the pivot and a maximizing residual coordinate, gives the inequality. Hence $\mathbb E D^{-1/2}\le\sqrt{2}\,q K_d K_{d-1}<\infty$ by iterated integration. Returning to the original variables proves the lemma. $\square$

## 3. Two-sided local volume

Let $F=L-L(0)$ and $V_\delta(\varepsilon)=\operatorname{vol}\{z\in B_\delta(0): |F(z)|<\varepsilon\}$. Fix any sufficiently small $\delta>0$. Freeze $W$ and $a_3,\dots,a_N$, and write $x=a_1$, $y=a_2$. With $e=\sum_{i\ge3}a_i\phi(w_i)-f$ we have

$$
F=\tfrac12(Ax^2+2Bxy+Cy^2)+Px+Qy+R,
\quad (P,Q,R)=(\langle u,e\rangle,\langle v,e\rangle,\tfrac12\|e\|^2-L(0)).
$$

The lemma gives $D>0$ almost everywhere, so $A>0$. Set $s=\sqrt D$ and make the triangular affine change

$$
U=Ax+By+P,\qquad V=sy+(AQ-BP)/s.
$$

It has Jacobian $As$, and

$$
2AF=U^2+V^2+2AR-P^2-((AQ-BP)/s)^2.
$$

Thus $|F|<\varepsilon$ confines the squared radius to an interval of length at most $4A\varepsilon$. In the entire plane a squared-radius interval of length $\ell$ has area at most $\pi\ell$, by polar coordinates. After dividing by the Jacobian, the allowed slice has area at most $4\pi\varepsilon/\sqrt D$, uniformly in the frozen coefficients. Integrating over the bounded projection of the ball, using the lemma for $(w_1,w_2)$, proves $V_\delta(\varepsilon)\le C_\delta\varepsilon$. This calculation works at arbitrarily large width. In particular, the full $N$-column Gram matrix is singular whenever $N>2^d$.

For the lower bound, an exact representation gives some $w_*$ with $\langle f,\phi(w_*)\rangle\ne0$: otherwise taking the inner product of the representation with $f$ would give $\|f\|^2=0$. The real-analytic function $t\mapsto\langle f,\phi(tw_*)\rangle$ is nonzero at $1$, so it is nonzero at points arbitrarily close to $0$. Choose such a point with $\|tw_*\|<\delta$. At $a=0$, $w_1=tw_*$ and all other hidden weights zero, $F=0$ and $\partial_{a_1}F=-\langle f,\phi(tw_*)\rangle\ne0$. Replacing $a_1$ by $F$ gives local coordinates inside the ball. Take a closed product box around the coordinate image of this point within the chart. The inverse Jacobian is bounded below in absolute value there, so the slab $|F|<\varepsilon$ contributes at least $c_\delta\varepsilon$ for small $\varepsilon$.

Together the bounds give $V_\delta(\varepsilon)\asymp\varepsilon$, exactly the pair $(1,1)$. For the agenda's equivalent pole definition, shrink $\delta$ so $|F|<1$. The zero set has measure zero by the upper bound. Layer integration gives, for $0<t<1$,

$$
\int_{B_\delta}|F|^{-t}=\operatorname{vol}(B_\delta)+t\int_0^1 u^{-t-1}V_\delta(u)\,du\asymp(1-t)^{-1}\quad(t\uparrow1).
$$

The integral of $|F|^z$ is holomorphic for $\operatorname{Re}z>-1$ by domination on compact subsets. Thus the meromorphic continuation in the agenda's definition has its largest real pole at $-1$, of order one. This proves the theorem.

## 4. Two different leaps

Choose $k>2r$ with $c_k\ne0$ and take $d=k$, $N=2^r+2^k$. Write $[m]=\{1,\ldots,m\}$ and $\chi_S(x)=\prod_{j\in S}x_j$. Consider

$$
f_1=\chi_{[r]},\qquad f_2=\chi_{[r]}+\chi_{[k]}.
$$

For $m=r,k$, a sign change $\eta_j=\epsilon_j x_j$ yields

$$
\sum_{\epsilon\in\{-1,1\}^m}\Big(\prod_j\epsilon_j\Big)
 \sigma\Big(\tau\sum_{j=1}^m\epsilon_j x_j\Big)
 =C_m(\tau)\chi_{[m]}(x),\quad
 C_m(\tau)=\sum_{\eta\in\{-1,1\}^m}\Big(\prod_j\eta_j\Big)
 \sigma\Big(\tau\sum_{j=1}^m\eta_j\Big).
$$

In the $m$th derivative at zero, a monomial in $(\sum_j\eta_j)^m$ survives the signed sum precisely when each coordinate occurs an odd number of times. Each must then occur once, giving $C_m^{(m)}(0)=2^m m!c_m\ne0$. Choose $\tau$ with $C_m(\tau)\ne0$ and divide by it. The identity represents the parity using $2^m$ neurons with zero weights outside $[m]$. Concatenation for $f_2$ and zero output coefficients for the extra neurons of $f_1$ give the required common width.

Both targets are nonzero and centered. Since $k\ge3$, their degree-one vectors agree: $g=e_1$ for $r=1$ and $g=0$ for $r>1$. Also $d\ge r+2$. The theorem gives the same list for both, with $b=|c_1|$ if $r=1$ and $b=0$ otherwise. Walsh orthogonality gives exactly the displayed supports. The single set costs $r$. For the nested pair, smaller first costs $\max(r,k-r)=k-r$, and larger first costs $k$. Thus

$$
\operatorname{Leap}(f_1)=r<k-r=\operatorname{Leap}(f_2).
$$

For example, $\sigma(t)=e^t$, $d=4$ and $N=18$ give leaps $1$ and $3$ for $x_1$ and $x_1+x_1x_2x_3x_4$. Each list has pair $(1,1)$ and negative spectrum consisting of seventeen copies of $-1$ and one copy of $9-\sqrt{82}$. The choice of $k$ can be arbitrarily large for each fixed activation.
