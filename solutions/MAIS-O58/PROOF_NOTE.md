# MAIS-O58: Quadratic training distinguishes two pairs of frequencies

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Answer: no.** For each prime $p\ge 11$, take width $m=1$, activation $x^2$ and weight decay $\lambda=2p$ in [Question 5.8 of MAIS-A5](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O58.md). For Lebesgue-almost every fixed initialization scale $\tau>0$, the limiting key-set law exists and fails full permutation invariance for almost every sufficiently small threshold $\varepsilon>0$. It retains the multiplicative invariance from Proposition 4.4. At $p=11$ this distinguishes the two pair orbits identified in [issue 38](https://github.com/Math-for-AI-Safety/MAIS/issues/38). At $p=7$ the multiplicative action already forces full permutation invariance of a subset law in the quadratic model, as that issue explains.

The two events compared here are **both frequencies missing** for $\{1,3\}$ and for $\{1,2\}$; other frequencies are unrestricted. Their probabilities must agree under full permutation invariance. The proof uses three facts: a common random denominator in the spectral weights, a difference of additive tuple counts in that denominator, and analyticity in the Gaussian scale. It concerns the law at late finite times followed by the limit in time. The weights themselves tend to zero.

## 1. A smooth endpoint after rescaling

Use the averaged full-table cross-entropy $C$ in MAIS-A5. Put $\theta=(u,v,w)\in\mathbb R^{3p}$, $f_{abc}=(u_a+v_b)^2w_c$ and $r=\|\theta\|$. For each input let $q$ be the softmax probability vector, $y$ the unit vector at $a+b$, and $\mathcal H$ Shannon entropy in nats. Cubic homogeneity gives

$$\langle\theta,\nabla C\rangle=3\mathbb E_{a,b}[(q-y)\cdot f_{ab}]=3(C-\mathbb E_{a,b}\mathcal H(q))\ge -3\log p.$$

For $r\le1$ use $\|f_{ab}\|_\infty\le2r^3$ and $\|q-y\|_1\le2$ to get the bound $-12r^3$ instead. Thus $\langle\theta,\nabla(C+2p r^2)\rangle\ge p r^2$ everywhere. The smooth flow is global and $r(t)\le r(0)e^{-pt}$.

Write $a_0=2\lambda$, $z=e^{a_0t}\theta$, $s=(1-e^{-a_0t})/a_0$. If $c$ denotes the cross-entropy as a function of the array of logits, then

$$\frac{dz}{ds}=-Df(z)^\top\nabla c\big((1-a_0s)^3 f(z)\big).$$

This is a smooth equation up to and across $s_*=1/a_0$. Every trajectory reaches $s_*$: $\|\nabla C(\theta)\|\le B_p r^2$ by the uniform bound on the softmax residuals, so $\|dz/dt\|\le B_p r(t)\|z\|$ and Grönwall bounds $z$. The finite-time map $F:\theta(0)\mapsto z(s_*)$ is a local diffeomorphism by smooth ODE dependence and local backward uniqueness. Also $F(0)=0$, $DF(0)=I$, since the right side vanishes to second order at zero.

The spectral weights are invariant under positive common scaling. At every positive threshold, ties and zero denominators have probability zero at $F(\theta(0))$: the law has a density, and the exceptional sets are proper polynomial zero sets by the formula below. For instance one can make a specified numerator vanish while keeping the denominator positive. Consequently $K_\varepsilon(\theta(t))$ eventually equals $K_\varepsilon(F(\theta(0)))$ almost surely. This proves existence of the law in the theorem for every $\tau>0$ and $\varepsilon>0$.

## 2. The two missing-pair events for untrained Gaussians

Take $u,v,w$ with independent standard normal coordinates. Use unitary Fourier coefficients $U_j=p^{-1/2}\sum_a u_a e^{-2\pi ija/p}$ and likewise $V_j,W_j$. For $1\le j\le(p-1)/2$ put $X_j=|U_j|^2,Y_j=|V_j|^2,Z_j=|W_j|^2$. These variables are independent unit-mean exponentials; the phases are independent uniform angles, independent also of the three real constant modes. This follows by using the orthonormal real sine and cosine basis.

Define

$$H=\sum_{a,b}(u_a+v_b)^4,\qquad R=\sum_c(w_c-\bar w)^2,\qquad B=HR/8.$$

The centered logit norm squared is $HR$. For a nonzero $j$, the unnormalized correlation numerator with $e^{2\pi ij(a+b-c)/p}$ is $2p^{3/2}U_j V_j\overline{W_j}$, since the $u_a^2$ and $v_b^2$ terms sum to zero. The character norm squared is $p^3$, and the conjugate pair contributes twice. Hence the class weight satisfies

$$b_j^2=X_jY_jZ_j/B.$$

For $T=\{1,h\}$, $h=2,3$, let $P_T(\varepsilon)$ be the probability both classes are missing. Write $H_T,R_T,B_T$ for the corresponding denominator quantities after setting the six selected complex coefficients to zero, including their conjugates. With $t=\varepsilon^2$ and $L=\log(1/t)$, we claim

$$\lim_{t\downarrow0}\frac{P_T(\sqrt t)}{t^2 L^4}=\frac{\mathbb E B_T^2}{4}=\frac{(p-5)(p-3)}{256}\,\mathbb E H_T^2.\tag{1}$$

**Proof of (1).** Regard the six selected squared radii as two triples $x$; condition on all other variables, including phases. Each triple must have product below $t B(x)$. For fixed $M>0$, the volume of $\{x\in[0,M]^3:x_1x_2x_3<y\}$, for $0<y\le M^3$, is

$$V_M(y)=y\left[1+\log(M^3/y)+\tfrac12\log^2(M^3/y)\right].$$

Indeed the substitution $x_i=M e^{-s_i}$ reduces the integral to an exponential tail with density $s^2e^{-s}/2$. For constant bound $B=b\ge0$, the six-dimensional volume divided by $t^2 L^4$ tends to $b^2/4$, independent of $M$. In particular removing any smaller cube about the origin leaves a contribution tending to zero in this normalization. For continuous $B$ on the cube, bound it by its maximum outside a small cube and squeeze it inside between $\max(0,B(0)-\eta)$ and $B(0)+\eta$. The density $e^{-\sum x_i}$ is continuous with value 1 at zero. Shrinking the cube and sending $\eta\downarrow0$ gives $B(0)^2/4$.

For clarity, this cutoff can be removed uniformly. Use all squared radii and the three real constant modes as coordinates. Let $A$ be the sum of the squared radii plus half the sum of the squares of the real modes, so the joint density is a constant times $e^{-A}$ with uniform phases. On $n\le A<n+1$ the bound $B\le C_p(n+1)^3$ follows by homogeneity. Each selected squared radius is at most $n+1$. The volume bound $V_{n+1}(t C_p(n+1)^3)^2$ is at most $C'_p(n+1)^6t^2(1+L)^4$ for all sufficiently small $t$. The other coordinates have at most polynomial volume in $n+1$. The normalized tails are thus bounded by a summable polynomial times $e^{-n}$. On each bounded box the previous calculation passes through the conditioning integral by the same constant-volume bound. Finally $R_T$ is independent of $H_T$ and is chi-squared with $p-5$ degrees of freedom: the mean and four real Fourier directions were removed. This proves (1).

## 3. An arithmetic gap of 1,536

Let $D_h=\{\pm1,\pm h\}$ and $A_h=\mathbb F_p\setminus D_h$, of size $r=p-4$. Set $K(d)=\sum_{j\in A_h}e^{2\pi ijd/p}$, which is real. For the projected $u$ the covariance at lag $d$ is $K(d)/p$. The projected $v$ is independent and has the same covariance. Put $M_k=p^{-1}\sum_d K(d)^k$. By character orthogonality this counts ordered zero-sum $k$-tuples from $A_h$. In particular $M_1=1$ and $M_2=r$.

For centered jointly normal $X,Y$ of common variance $v$ and covariance $c$, pairing the eight factors gives $\mathbb E X^4Y^4=9v^4+72v^2c^2+24c^4$ (zero, two, or four cross pairs). Here $v=2r/p$ and $c=(K(d)+K(e))/p$ at independent lags $d,e$. Summing over the $p^4$ ordered pairs of sites gives

$$\mathbb E H_T^2=9(2r)^4+72(2r)^2(2r+2)+24(2M_4+8M_3+6r^2).\tag{2}$$

Let $t_h,q_h$ count ordered zero-sum triples and quadruples in $D_h$. Inclusion-exclusion gives

$$M_3=p^2-12p+48-t_h,\qquad M_4=p^3-16p^2+96p-256+q_h.$$

Indeed, fixing any $i<k$ entries in $D_h$ gives $4^i p^{k-i-1}$ completions. The finite counts are

$$ (t_2,q_2)=(6,36),\qquad (t_3,q_3)=(0,44).$$

The six triples are permutations of $(1,1,-2)$ and its negative. Two cancelling pairs give 36 quadruples in either case; $h=3$ adds the eight permutations of $(1,1,1,-3)$ and its negative. These lists work modulo every prime $p\ge11$: the largest possible absolute sum is 12, and for $h=3$ a sum of four odd numbers cannot be $\pm11$.

Subtract (2) for $h=2$ from (2) for $h=3$. The difference is $24(2\cdot8+8\cdot6)=1536$. In particular at $p=11$ the two moments are $595632$ and $597168$ in increasing order. Equation (1) now yields

$$\lim_{\varepsilon\downarrow0}\frac{P_{\{1,3\}}(\varepsilon)-P_{\{1,2\}}(\varepsilon)}{\varepsilon^4\log^4(1/\varepsilon^2)}=6(p-5)(p-3)>0.\tag{3}$$

## 4. Passing to trained laws at a fixed scale

Let $d(\varepsilon,\tau)$ be the same probability difference for $F(\tau G)$ with $G$ standard normal in $\mathbb R^{3p}$. Fix $\varepsilon>0$. Since $F(\tau G)/\tau\to G$ as $\tau\downarrow0$, scale invariance and the null tie sets imply

$$\lim_{\tau\downarrow0}d(\varepsilon,\tau)=P_{\{1,3\}}(\varepsilon)-P_{\{1,2\}}(\varepsilon).$$

For every fixed $\varepsilon$, the function of $\tau$ on the left is real analytic on $(0,\infty)$. Indeed, if $J_\varepsilon(x)$ is the bounded difference of the two event indicators evaluated at $F(x)$, then with $s=1/(2\tau^2)$ the difference is

$$(s/\pi)^{3p/2}\int_{\mathbb R^{3p}} J_\varepsilon(x)e^{-s\|x\|^2}\,dx.$$

The integral is holomorphic for $\Re s>0$ by local Gaussian domination. By (3) there exists $e>0$ such that for each $0<\varepsilon<e$ this analytic function of $\tau$ is nonzero somewhere, hence has a null zero set. The difference is jointly measurable. Fubini now gives, for almost every fixed $\tau>0$, a nonzero difference for almost every $\varepsilon\in(0,e)$. This step fixes the initialization scale before taking small thresholds. It avoids any uniform-in-threshold approximation of the training map by the identity.

The permutation exchanging classes 2 and 3 exchanges the two events. Thus full permutation invariance fails. Multiplication by a unit permutes the Gaussian coordinates and conjugates the smooth flow to itself, preserving the trained law. This proves the theorem.

## Verification and provenance

`PairGap.lean` checks the ordered tuple counts with modular wraparound, the moment and coefficient differences, and the analytic zero-set and Fubini transfer given the two limits and analyticity. Sections 1–3 and the Gaussian integral in Section 4 supply the analytical inputs by ordinary proof. The result addresses the quadratic activation and the limit-point question; it makes no assumption about selection of rectifier trajectories.
