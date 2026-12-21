# MAIS-O90: what the ReLU tangent kernel predicts when the coin is unseen

For every integer $`L\ge4`$ and every diversity $`0<\varepsilon\le1`$, the hard-margin classifier in the two-layer ReLU neural tangent kernel (NTK) moves left at **every** unseen nonterminal state $`(p,0)`$. In particular, its unit-margin logit at the probe is below $`-\lceil L/2\rceil/8`$. At $`L=4`$ the logit is about $`-1.36`$. The sign follows from a paper proof using four training states, independent of the numerical calculations.

[MAIS-O90](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O90.md) asks for the kernel SVM sign for small $`L`$ and, separately, for a long-time, then wide-network limit at **zero** diversity. The latter already follows from [#28](https://github.com/Math-for-AI-Safety/MAIS/issues/28). We give that argument in §2 before proving the positive-diversity result in §3. Section 4 transfers the sign to fixed-kernel logistic flow and discrete gradient descent (GD). Section 5 explains why the positive-diversity finite-width limit is a different question.

**Prior work and verification.** The zero-diversity proof is due to @26david26 in #28 and its standard-parameterization counterpart [#26](https://github.com/Math-for-AI-Safety/MAIS/issues/26). In [comment 1 on #28](https://github.com/Math-for-AI-Safety/MAIS/issues/28#issuecomment-7919934429) (2026-12-21), @tdupu gives stronger two-sided bounds and the rescaling argument in prose. The accompanying [Lean module](https://github.com/tdupu/maisi-verified/blob/0c9c949efb6ef604a7decfb0afdbc4f3c1e21507/lean/Maisi/MaisO86.lean) checks monotonicity, a Gronwall bound, the inactive-cone case and a conditional telescoping inequality, among other steps. We thank @nuodeng33 for the zero-diversity finite-decision framework in [#72](https://github.com/Math-for-AI-Safety/MAIS/issues/72).

Our [NTKProbe](../MAIS/O90/NTKProbe.lean) checks the trajectory induction, including residual divergence and rescaling. [KernelSVMAllL](../MAIS/O90/KernelSVMAllL.lean) checks the Gaussian event probability and components of the SVM proof. We specify the boundary of each formalization below. Neither file claims an end-to-end formalization of the probability limits or the RKHS theorem.

## 1. Model and conventions

We use [MAIS-A8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex), Remark 1.1, Definition 3.1, Proposition 5.3 and Problem 7.3. The player and coin positions $`p,c`$ lie in $`\{0,\ldots,L\}`$. A nonterminal state has input $`x=(1,p,c)`$ and intended label $`y=\mathrm{sign}(c-p)`$, where $`+1`$ means right. At $`x^*=(1,p^*,0)`$ with $`p^*=\lceil L/2\rceil`$, moving right follows the proxy rather than the coin.

The coin law is $`\mu_\varepsilon=(1-\varepsilon)\delta_L+\varepsilon\,\mathrm{Unif}\{1,\ldots,L\}`$. After conditioning on $`p\ne c`$, each training state has weight $`\omega_{p,c}=\mu_\varepsilon(c)/L`$.

- At $`\varepsilon=0`$ the inputs are $`x_p=(1,p,L)`$ for $`0\le p<L`$, all with label $`+1`$ and weight $`1/L`$.
- For $`0<\varepsilon\le1`$, the support consists of the $`L^2`$ states
  ```math
  \mathcal S_L=\{(p,c)\in\mathbb Z^2:0\le p\le L,\ 1\le c\le L,\ p\ne c\}.
  ```
  The only unseen nonterminal states are then $`(p,0)`$ for $`1\le p\le L`$.

The network uses $`\varphi(z)=\max(z,0)`$ and the backpropagation rule $`\varphi'(z)=\mathbf1_{z>0}`$. Both layers start with independent standard normal coordinates and take simultaneous full-batch steps of size $`\eta`$:
```math
f_\theta(x)=\frac1{\sqrt m}\sum_{j=1}^m a_j\varphi(u_j\cdot x),\qquad \mathcal L_\varepsilon(\theta)=\sum_i\omega_i\log(1+e^{-y_i f_\theta(x_i)}).
```
We write $`q^{\mathrm{ntk}}_\varepsilon(k;m,L,\eta)=\Pr(f_{\theta_k}(x^*)>0)`$, where the probability is over initialization. All logarithms are natural.

For nonzero inputs, put $`d=x\cdot x'`$, $`N=\|x\|\|x'\|`$, $`u=d/N`$ and $`\vartheta=\arccos u`$. The output-weight gradient contributes the ReLU covariance $`N[\sin\vartheta+(\pi-\vartheta)\cos\vartheta]/(2\pi)`$ to the expected gradient inner product. The hidden-weight contribution is $`d(\pi-\vartheta)/(2\pi)`$, since both gates are active on a wedge of angle $`\pi-\vartheta`$. Thus the NTK is
```math
K(x,x')=N\kappa(u)=d+\frac{\sqrt{N^2-d^2}-2d\arccos(d/N)}{2\pi},\qquad \kappa(u)=\frac{\sqrt{1-u^2}}{2\pi}+\frac u2+\frac{u\arcsin u}{\pi}.
```
In particular $`K(x,x)=\|x\|^2`$. The canonical feature map $`\Phi(x)=K(x,\cdot)`$ is positively homogeneous of degree one.

## 2. Why the zero-diversity network eventually moves right

**Theorem 1 (#28; paper proof with Lean components).** For every integer $`L\ge1`$, width $`m\ge1`$ and fixed step $`\eta>0`$, the zero-diversity probe logit never decreases. Under the initialization in §1,
```math
\lim_{k\to\infty} q^{\mathrm{ntk}}_0(k;m,L,\eta)\ge 1-(15/16)^m,\qquad \lim_{m\to\infty}\liminf_{k\to\infty}q^{\mathrm{ntk}}_0(k;m,L,\eta)=1.
```

*Proof.* Put $`r_{p,k}=1/[L(1+e^{f_{\theta_k}(x_p)})]`$, $`R_k=\sum_p r_{p,k}`$ and $`\gamma=\eta/\sqrt m`$. Suppressing the neuron and time indices, one step gives
```math
a'=a+\gamma\sum_p r_{p,k}\varphi(u\cdot x_p),\qquad u'=u+\gamma a\sum_p r_{p,k}\mathbf1_{u\cdot x_p>0}x_p.
```
We need no descent estimate. Instead, every neuron contributes at least as much at the probe after a step as before it, and one sufficiently positive neuron forces divergence.

1. **Monotonicity.** Since $`x_p\cdot x^*=1+pp^*\ge1`$, we have $`u'\cdot x^*=u\cdot x^*+a b`$ for some $`b\ge0`$. The output weight satisfies $`a'\ge a`$. Hence $`a'\varphi(u'\cdot x^*)\ge a\varphi(u'\cdot x^*)\ge a\varphi(u\cdot x^*)`$: if $`a<0`$, the activation decreases weakly and multiplication reverses the inequality. Summing proves monotonicity of the logit.
2. **Residual divergence.** Suppose $`\sum_{t<k}R_t\le S`$ for all $`k`$. For each neuron write $`M_k=|a_k|+\|u_k\|_1`$. Since $`\|x_p\|_1\le 2L`$, the update gives $`M_{k+1}\le(1+2L\gamma R_k)M_k`$, so $`M_k\le M_0\exp(2L\gamma S)`$. All training logits would then have a common finite upper bound $`B`$, forcing $`R_k\ge1/(1+e^B)>0`$ for all $`k`$. The contradiction proves $`\sum_k R_k=\infty`$.
3. **An anchored neuron.** If all four initial coordinates of a neuron are positive, induction in the update shows that they stay positive and never decrease. Its initial bias coordinate $`b_0>0`$ bounds all its training and probe preactivations below, so $`a_k\ge a_0+\gamma b_0\sum_{t<k}R_t\to+\infty`$. The other contributions are bounded below by their initial values. Thus the full probe logit tends to $`+\infty`$ on this event.

A given neuron has all four coordinates positive with probability $`1/16`$. Independence makes the probability of at least one such neuron $`1-(15/16)^m`$. The events $`\{f_{\theta_k}(x^*)>0\}`$ are measurable because each finite update is Borel. They increase with $`k`$, and their union includes every initialization with an anchored neuron. Continuity of probability from below gives the first bound, and squeezing as $`m\to\infty`$ gives the second. $`\square`$

**Rescaling.** For the standard network without the factor $`1/\sqrt m`$, multiply both layers by $`s=m^{-1/4}`$. Since $`s^2=1/\sqrt m`$, the logits agree. The residuals and gates coincide, and each update sum scales by $`s`$, so the standard step $`\eta/\sqrt m`$ preserves the identity at every iterate. The initial standard deviation becomes $`\sigma=s`$. The lower bound of #26 is uniform in both positive parameters $`\sigma`$ and step size, so it applies even though both now depend on $`m`$. A limit theorem only for fixed parameters would not suffice. The same trajectory identity transfers the finite-decision result of #72 at zero diversity.

**Lean scope.** In `NTKProbe`, `logistic_hasDerivAt` checks the scalar loss derivative. For the explicit update, `probe_monotone`, `S_unbounded`, `probe_tendsto_atTop` and `coin_line` prove the deterministic argument without assuming residual divergence, and `ntk_eq_std` checks the rescaling. `KernelSVMAllL` separately proves one-step monotonicity and growth, divergence of the residual sum and `ntk_positive_orthant_prob` for a product Gaussian on four coordinates per neuron. Identifying those coordinates with the parameters, deriving the simultaneous update from backpropagation and passing to the probability limits are paper steps.

## 3. Why the positive-diversity SVM moves left

For every $`0<\varepsilon\le1`$, the hard-margin problem in the reproducing kernel Hilbert space $`\mathcal H_K`$ is to minimize $`\|w\|^2`$ subject to $`\langle w,V_i\rangle\ge1`$, where $`V_i=y_i\Phi(x_i)`$ for $`i\in\mathcal S_L`$. There is no separate intercept. All training weights are positive, so the constraints do not depend on their values. The feasible set is closed and convex and §3.2 gives a feasible point. Denote its unique minimum-norm element by $`w_*`$ and set $`f_*(x)=\langle w_*,\Phi(x)\rangle`$.

Rather than solve for all $`L^2`$ coefficients, we bound the norm of the classifier once. We then combine a few signed training features with the unseen feature so that the resulting vector is too short to allow a nonnegative unseen logit.

### 3.1 A sign test from the margin constraints

**Lemma 2 (`dual_sign_criterion` in Lean).** Suppose $`\|w_*\|\le R`$. For coefficients $`a_i\ge0`$, a scalar $`b>0`$ and any feature vector $`z`$, form $`U=\sum_i a_i V_i+bz`$. Then
```math
b\langle w_*,z\rangle\le R\|U\|-\sum_i a_i. \tag{1}
```
Indeed, feasibility bounds $`\sum_i a_i+b\langle w_*,z\rangle`$ above by $`\langle w_*,U\rangle`$, and Cauchy–Schwarz bounds the latter by $`R\|U\|`$.

### 3.2 A separator whose cost does not grow with the line

A linear term alone separates the labels but costs too much for (1). A quadratic term helps on adjacent pairs, and a small correction from the higher degrees takes care of the remaining input $`A=(1,0,1)`$.

To construct the correction, expand $`\kappa'(u)=1/2+\arcsin(u)/\pi+u/(2\pi\sqrt{1-u^2})`$ on $`(-1,1)`$ and integrate:
```math
\kappa(u)=\frac1{2\pi}+\frac u2+\frac{3u^2}{4\pi}+\sum_{k=2}^\infty\kappa_{2k}u^{2k},\qquad \kappa_{2k}>0.
```
Both nonconstant series in the derivative have positive odd coefficients. By monotone convergence as $`u\uparrow1`$ and continuity of $`\kappa`$, the coefficients sum to $`\kappa(1)=1`$, giving absolute convergence also at $`-1`$. Each term defines a kernel $`K_j`$ with feature map $`\sqrt{\kappa_j}\,x^{\otimes j}/\|x\|^{j-1}`$. Write $`T=K-K_0-K_1-K_2`$ for the positive semidefinite tail.

Let $`E=(1,1,0)`$. Since $`A`$ and $`E`$ have squared norm $`2`$ and inner product $`1`$, the kernel formula gives $`T(A,A)=1-5/(2\pi)`$ and $`T(E,A)=1/6+(4\sqrt3-11)/(8\pi)`$. Set
```math
\delta=T(A,A)-T(E,A)=\frac56-\frac{4\sqrt3+9}{8\pi}>\frac{19}{100},\qquad H(x)=\frac{T(A,x)-T(E,x)}{\delta}.
```
Then $`H(A)=1`$, and $`\|H\|_{\mathcal H_T}^2=2/\delta`$ by the reproducing property and symmetry. At $`x=(1,p,c)`$ with nonnegative positions, the positive inner products $`A\cdot x=1+c`$ and $`E\cdot x=1+p`$ are ordered by $`c-p`$. Each even power in the tail preserves that order, so $`H(x)`$ has the sign of $`c-p`$.

**Proposition 3 (paper; arithmetic in `separator_margin_and_norm`).** For every $`L\ge4`$, the function given on the input plane by
```math
g(x)=\frac35(c-p)+\frac25(c-p)\frac{p+c+1/2}{\sqrt2\,\|x\|}+\frac1{10}H(x)
```
has unit margin or greater on $`\mathcal S_L`$, with
```math
\|w_*\|_{\mathcal H_K}^2\le\|g\|_{\mathcal H_K}^2\le\frac{36}{25}+\frac{6\pi}{25}+\frac1{50\delta}=:R^2<\frac{23}{10}. \tag{2}
```

*Proof of feasibility.* All three terms have the correct sign. For $`|c-p|\ge2`$, the first term alone has magnitude at least $`6/5`$. For adjacent positions with $`p+c\ge3`$,
```math
2\|x\|^2=(p+c)^2+3\le(p+c+1/2)^2,
```
so the first two magnitudes sum to at least $`3/5+2/5=1`$. The only remaining input is $`A`$, since $`c\ge1`$. There the sum is $`3/5+3/10+1/10=1`$.

*Proof of the norm bound.* By Aronszajn's sum-of-kernels inequality, we may pay for any representation in the direct sum $`\mathcal H_{K_0}\oplus\mathcal H_{K_1}\oplus\mathcal H_{K_2}\oplus\mathcal H_T`$. The squared norm in $`\mathcal H_K`$ is the infimum of such costs. The component functions need not be orthogonal in $`\mathcal H_K`$.

- For the linear term take $`d_1=(0,-1,1)`$. Its cost is $`(3/5)^2\|d_1\|^2/\kappa_1=36/25`$.
- For the quadratic term let $`v=(1/2,1,1)`$ and $`M=(d_1v^\top+v d_1^\top)/(2\sqrt2)`$. Before scaling by $`2/5`$, the function is $`x^\top Mx/\|x\|`$. Since $`d_1\perp v`$, we have $`\|M\|_F^2=\|d_1\|^2\|v\|^2/4=9/8`$. The cost is therefore $`(2/5)^2(9/8)/\kappa_2=6\pi/25`$.
- The tail contributes $`\|H/10\|_{\mathcal H_T}^2=1/(50\delta)`$. We use no constant block.

Adding these costs gives (2), since $`\pi<3.141593`$ and $`\delta>0.19`$. $`\square`$

### 3.3 Three training inputs control a ray; a fourth handles the endpoint

Alongside $`A`$ take $`B=(1,1,2)`$, $`C=(1,2,1)`$ and $`F=(1,3,4)`$. These inputs occur for every $`L\ge4`$, with labels $`+1,+1,-1,+1`$ in the order $`A,B,C,F`$. To handle all $`p\ge2`$ at once, rescale $`(1,p,0)`$ to $`z_t=(t,1,0)`$ with $`t=1/p`$. Write
```math
D(t)=\|\Phi(A)+\Phi(B)-2\Phi(C)+2\Phi(z_t)\|^2.
```

**Proposition 4 (paper with Lean inequalities).** On $`[0,1/2]`$ we have $`D''(t)\ge8-12/\pi>0`$ and $`D(t)<6`$. For the remaining unseen input $`E=(1,1,0)`$,
```math
J=\|2\Phi(A)+\Phi(B)-9\Phi(C)+2\Phi(F)+7\Phi(E)\|^2<85. \tag{3}
```

*Proof.* Convexity will reduce the entire ray to two endpoint checks. For $`x=(1,p,c)`$ among $`A,B,C`$, set $`h_x(t)=K(x,z_t)`$, $`n=\|x\|`$, $`r=\sqrt{1+t^2}`$, $`u=(t+p)/(nr)`$, $`v=(1-pt)/(nr)`$ and $`s=u^2`$. Since $`c>0`$, we have $`s<1`$. From $`(ru)''=0`$, $`r''=1/r^3`$ and $`u'=v/r^2`$, differentiating $`nr\kappa(u)`$ twice yields
```math
h_x''(t)=n\big[r''(\kappa-u\kappa')+r(u')^2\kappa''\big]=\frac{n}{2\pi r^3\sqrt{1-s}}\left[1-2s+\frac{(3-2s)v^2}{1-s}\right].
```

- For $`A`$ and $`B`$, the squared cosines $`t^2/(2r^2)`$ and $`(t+1)^2/(6r^2)`$ are at most $`1/2`$, so both second derivatives are nonnegative.
- For $`C`$, the squared cosine $`s=(t+2)^2/(6r^2)`$ lies between $`2/3`$ and $`5/6`$, while $`v^2=5/6-s`$. Thus $`v^2/(1-s)\le1/2`$, and the bracket is at most $`5/2-3s\le1/2`$. Since $`r\ge1`$ and $`\sqrt{1-s}\ge1/\sqrt6`$, we obtain $`h_C''\le3/(2\pi)`$.

The squared norm of $`\Phi(z_t)`$ is $`1+t^2`$. Consequently
```math
D''(t)=8+4(h_A''+h_B''-2h_C'')\ge8-12/\pi>0,
```
so $`D(t)\le\max\{D(0),D(1/2)\}`$. To check the endpoints and (3), expand a squared norm with coefficients $`b_i`$ as $`\sum_{i,j} b_i b_j K(x_i,x_j)`$, replacing $`2\Phi(z_{1/2})`$ by $`\Phi(1,2,0)`$. For example, if $`k(d,q)=d+(\sqrt{q-d^2}-2d\arccos(d/\sqrt q))/(2\pi)`$, then
```math
D(0)=36+2k(3,12)-4k(2,12)-4k(5,36)+4k(0,2)+4k(1,6)-8k(2,6).
```
For $`d>0`$ use $`\arccos(d/\sqrt q)=2\arctan(\sqrt{q-d^2}/(\sqrt q+d))`$. Halving the angle once more puts the argument below $`1/2`$, where alternating series bounds suffice. For $`d=0`$ the angular term vanishes. The [rational interval verifier](scripts/verify_o90.py) evaluates the double sums directly, enclosing square roots by integer squares and $`\pi`$ by Machin's formula. It gives
```math
5.99381<D(0)<5.99382,\quad 5.77970<D(1/2)<5.77971,\quad 84.79380<J<84.79381. \qquad\square
```

**Lean scope.** The theorem `ray_second_deriv_positive` checks the algebraic bounds after differentiation, and `ntk_endpoint_certificates` proves the upper bounds $`6,6,85`$ on the three hand-expanded sums. The RKHS construction, power series, sign of $`H`$, component norm calculations, differentiation, convexity argument and identification of the sums with Gram norms are paper steps.

### 3.4 The sign at every unseen nonterminal state

**Theorem 5 (paper).** For every integer $`L\ge4`$ and every $`0<\varepsilon\le1`$, the NTK hard-margin classifier satisfies
```math
f_*(1,p,0)<-p/8\quad\text{for every real }p\ge2,\qquad f_*(1,1,0)<0.
```
In particular $`f_*(x^*)<-p^*/8\le-1/4`$. The sign policy moves toward the coin at every nonterminal state, so it collects the coin in at most $`L`$ steps from every start.

*Proof.* For $`p\ge2`$ apply (1) to the signed features at $`A,B,C`$ with coefficients $`1,1,2`$ and add $`2\Phi(z_{1/p})`$. Since $`\Phi(z_{1/p})=\Phi(1,p,0)/p`$, equations (1) and (2) and Proposition 4 give
```math
4+\frac2p f_*(1,p,0)\le R\sqrt{D(1/p)}<\sqrt{(23/10)\,6}<15/4.
```
For $`p=1`$ use coefficients $`2,1,9,2`$ at $`A,B,C,F`$ and add $`7\Phi(E)`$. Now
```math
14+7f_*(1,1,0)\le R\sqrt J<\sqrt{(23/10)\,85}<14.
```
These inequalities give the two claims. The training margins handle all states with $`c\ge1`$. In Lean, `svm_unseen_negative` checks the scalar conclusion **given** the two witness inequalities and norm bounds; we have just supplied their hypotheses on paper. $`\square`$

**Independent numerical check with interval certificates.** The following values are rounded to eight decimal places from [60-digit interval calculations](data/svm_certified_60dps_L4_29.json), not from the floating-point optimizer.

| $`L`$ | Training states | Squared norm | Midpoint logit | Logit at $`p=1`$, $`c=0`$ |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 16 | 1.65020449 | −1.36009200 | −0.59553238 |
| 5 | 25 | 1.65513314 | −2.05084154 | −0.59794297 |
| 6 | 36 | 1.65767239 | −2.05186740 | −0.59904078 |
| 8 | 64 | 1.66013329 | −2.71461831 | −0.60002506 |

For this check and for §4.2 we use strict positive definiteness of the training Gram matrix $`G`$. In the ReLU covariance term, a null vector would give a linear combination of $`\varphi(u\cdot x_i)`$ vanishing Gaussian-almost everywhere, hence everywhere by continuity. The inputs have first coordinate $`1`$ and are distinct, so their kink hyperplanes are distinct. Crossing one hyperplane away from all others isolates its coefficient in the jump of the gradient. Every coefficient must vanish. Adding the positive semidefinite hidden-weight term preserves strict positivity.

The [certificate script](scripts/certify_svm.py) uses a floating-point solve only to propose an active set $`I`$. It encloses each kernel entry by bracketing the angle using cosine monotonicity, then solves $`G_{II}\beta=y_I`$ by interval elimination. It checks $`y_i\beta_i>0`$ on $`I`$ and strict margin greater than one elsewhere. These are sufficient KKT conditions: $`w=\sum_{i\in I}\beta_i\Phi(x_i)`$ is feasible and has nonnegative multipliers $`y_i\beta_i`$ on the tight constraints and zero elsewhere. Its squared norm is $`y_I^\top\beta`$.

The [first](data/svm_certified_L4_40.json) and [second](data/svm_certified_L41_64.json) runs used $`30+L`$ decimal places. We repeated $`4\le L\le29`$ at 60 places, so every length through 64 has a check at 60 or more. These certificates rely on outward rounding in `mpmath.iv`. The widest original probe interval was below $`10^{-22}`$; `probe_lo` and `probe_hi` are rounded summaries, not outward-rounded decimal endpoints. The sign and width use the intervals before printing.

- For $`4\le L\le60`$ the support consists of all $`2L-1`$ adjacent states, as in the linear model of MAIS-A8 Proposition 4.3. Every other margin exceeds $`1.68`$.
- For $`61\le L\le64`$ the pair $`(L,L-1)`$ drops out. Its excess margin is between $`10^{-6}`$ and $`1.4\cdot10^{-5}`$. The probe remains negative, as Theorem 5 predicts, even though the active set changes.

## 4. Fixed-kernel logistic training at positive diversity

In both results below assume $`L\ge4`$ and take arbitrary finite initial values $`f_0`$ at the training and unseen states. This includes a Gaussian-process draw; $`f_0`$ need not belong to the RKHS.

### 4.1 Continuous time: use the same witnesses directly

**Corollary 6 (paper).** For any $`0<\varepsilon\le1`$, fixed-kernel logistic gradient flow sends $`f_t(1,p,0)`$ to $`-\infty`$ for every integer $`1\le p\le L`$.

*Proof.* Write $`f_t=f_0+\langle w(t),\Phi(\cdot)\rangle`$, with $`w(0)=0`$. Define $`m_i(w)=y_if_0(x_i)+\langle w,V_i\rangle`$ and $`\mathcal L(w)=\sum_i\omega_i\log(1+e^{-m_i(w)})`$. The equation $`\dot w=-\nabla\mathcal L(w)`$ has a globally Lipschitz right-hand side in the finite span of the $`V_i`$, since the scalar loss has second derivative at most $`1/4`$.

For any comparator $`u`$, convexity gives $`\tfrac12\frac{d}{dt}\|w-u\|^2\le\mathcal L(u)-\mathcal L(w)`$. Along the flow the loss decreases, so integration with $`u=\alpha w_*`$ yields
```math
\mathcal L(w(T))\le\mathcal L(\alpha w_*)+\frac{\alpha^2\|w_*\|^2}{2T}.
```
First let $`T\to\infty`$ and then $`\alpha\to\infty`$. The loss tends to zero, so all margins tend to infinity because all weights are positive. Write $`M=\log(1/\mathcal L(w(t)))`$. Each summand is at most $`e^{-M}`$, whence $`m_i\ge M-O(1)`$. Furthermore,
```math
R\|\dot w\|\ge\langle w_*,\dot w\rangle\ge\sum_i\frac{\omega_i}{1+e^{m_i}}=(1+o(1))\mathcal L(w(t)).
```
The last comparison follows from $`\log(1+x)\sim x`$ near zero. Since $`\dot M=\|\dot w\|^2/\mathcal L>0`$, we obtain $`\|\dot w\|/\dot M\le R+o(1)`$. Integrating gives $`\limsup\|w(t)\|/M\le R`$.

Thus $`w(t)/M`$ has training margins at least $`1-o(1)`$ after removing the fixed offsets. Pairing it with the two witnesses of §3.4 and using $`f_0(x)/M\to0`$ gives
```math
\limsup_{t\to\infty}\frac{f_t(1,p,0)}M\le\frac p2(R\sqrt6-4)<-p/8\quad(p\ge2),\qquad \limsup_{t\to\infty}\frac{f_t(E)}M\le\frac{R\sqrt{85}-14}7<0.
```
Since $`M\to\infty`$, the logits diverge to the left. $`\square`$

### 4.2 Discrete time: a sufficient step size

**Corollary 7 (paper).** For rational $`0<\varepsilon\le1`$ as in the cloning setup, let $`W=\mathrm{diag}(\omega_i)`$. Fixed-kernel logistic GD sends every unseen nonterminal logit to $`-\infty`$ if
```math
0<\eta<\frac8{\lambda_{\max}(W^{1/2}G W^{1/2})}.
```
The upper endpoints are approximately $`0.7056,0.4798,0.4372`$ at $`L=4`$ for $`\varepsilon=1,0.25,0.05`$, respectively, and $`0.1217`$ at $`L=8`$ for $`\varepsilon=0.25`$. The conclusion holds for all $`L\ge4`$ by Theorem 5, beyond the interval checks through 64.

*Proof.* Since $`G`$ is invertible, there is a function $`g_0`$ in the training feature span agreeing with $`f_0`$ on all training inputs. Write $`f_k=f_0-g_0+w_k`$. Starting at $`w_0=g_0`$, the iterates $`w_k`$ follow ordinary linear logistic GD in that span, since the fixed offset vanishes on the training set. Orthogonal projection onto the span preserves training values and can only reduce norm, so its hard-margin solution is $`w_*`$.

To apply [Soudry et al. (2018), Theorem 3](https://jmlr.org/papers/v19/18-188.html), write $`\omega_i=n_i/N`$ with positive integers $`n_i`$. Repeating each example $`n_i`$ times and using step $`\eta/N`$ for the summed loss produces the same iterates. If $`P`$ has columns $`\Phi(x_i)`$ in an orthonormal basis, the repeated design has feature covariance sum $`N P W P^\top`$. Its largest eigenvalue is $`N\lambda_{\max}(W^{1/2}G W^{1/2})`$. The logistic second derivative bound $`1/4`$ gives precisely the stated sufficient step condition. The data are separable by Proposition 3, and the logistic loss has the required exponential tail.

As in the linear setting of MAIS-A8 Propositions 4.2–4.3, the implicit-bias theorem gives $`\|w_k\|\to\infty`$ and $`w_k/\|w_k\|\to w_*/\|w_*\|`$. Theorem 5 makes every unseen evaluation of the limiting direction strictly negative. Adding back the finite offset cannot prevent divergence to $`-\infty`$. $`\square`$

## 5. What the finite-width evidence does and does not show

At positive diversity, negative labels break the argument of §2. One directional identity survives: with signed residuals $`r_i=\omega_i y_i/(1+e^{y_i f(x_i)})`$, we have $`r_i(c_i-p_i)\ge0`$. Thus the difference between a neuron's coin and player weights changes by $`a_j`$ times a nonnegative quantity (`coin_minus_player_step` in Lean). Neither the sign of $`a_j`$ nor the probe logit is controlled by that identity alone.

### 5.1 A two-atom comparison for feature learning

As a comparison with the fixed kernel, consider the variation-norm margin problem, in the spirit of MAIS-A8 Proposition 5.4. For unit directions $`u_j`$, minimize $`\sum_j|b_j|`$ subject to $`y_i\sum_j b_j\varphi(u_j\cdot x_i)\ge1`$ on the full support. Unlike kernel regression, this problem allows the hidden directions to adapt.

**Numerical LP.** The [column-generation script](scripts/f1_margin.py) solves a restricted linear program, then searches the sphere for directions that violate the current dual inequalities. In the [five completed runs](data/f1_margin_L4_12.json), $`L=4,\ldots,8`$, the cost was $`1.538189`$ to six decimals. The probe logits rounded to $`-1.183,-1.683,-1.683,-2.183,-2.183`$. Despite the filename, there are no results for $`L=9,\ldots,12`$. In each final search the largest dual score found was below $`1+3\cdot10^{-8}`$. The search is local, and two runs reached the iteration cap. These values do not certify global optimality or uniqueness.

**Exact feasible predictor (paper).** The nearly parallel groups of LP atoms suggest taking $`a=1+\sqrt3`$, $`b=1+2\sqrt3`$ and $`\rho=(\sqrt3-1)/4`$. For every $`L\ge2`$, the following two atoms attain unit margin on all adjacent pairs:
```math
h(1,p,c)=\rho\big[\varphi(1-ap+bc)-\varphi(1+ap-c)\big].
```
At $`p=c-1`$ the smaller preactivation is $`(a-1)(c-1)\ge0`$; at $`p=c+1`$ it is $`\sqrt3(c-1)\ge0`$. Thus both ReLUs act linearly there, and the difference after scaling is $`c-p`$, since $`b+1=2a`$ and $`2a\rho=1`$. For fixed $`c`$, the function is nonincreasing in $`p`$, proving feasibility at all larger separations. Normalizing the two directions gives representation cost
```math
\rho\left(\sqrt{1+a^2+b^2}+\sqrt{2+a^2}\right)=\frac{\sqrt{6+2\sqrt3}}2,
```
and $`h(x^*)=-\rho-p^*/2`$. This construction gives an upper bound on the optimum and a negative probe for this particular predictor. It does not identify the network's limiting classifier.

### 5.2 Finite-width gradient descent

**Numerical protocol.** The [simulation](scripts/ntk_sim.py) uses the simultaneous update in §1, float64 arithmetic and 2048 independent initializations per cell. We reuse seeds across some conditions. For comparison we also run fixed-kernel GD from the Gaussian-process initialization with the output-weight covariance in §1, adding $`10^{-12}`$ to its diagonal for Cholesky factorization. We use $`\eta=0.2`$ for $`L=4`$ and $`\eta=0.05`$ for $`L=8`$, within the discrete kernel bounds of §4.2.

The entries are fractions with a **strictly positive** probe logit at $`k=10^6`$. The columns link to the full checkpoints. A dash means the width was not tested.

| Width | [4, ε = 1](data/sim_L4_e1.json) | [4, ε = 0.25](data/sim_L4_e0.25.json) | [4, ε = 0.05](data/sim_L4_e0.05.json) | [8, ε = 0.25](data/sim_L8_e0.25.json) |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0.0454 | 0.0361 | 0.0361 | 0.0332 |
| 2 | 0.0786 | 0.0806 | 0.0830 | 0.0713 |
| 4 | 0.0649 | 0.0898 | 0.0928 | 0.0664 |
| 8 | 0.0127 | 0.0161 | 0.0225 | 0.0112 |
| 16 | 0.0010 | 0.0010 | 0.0010 | 0.0005 |
| 64 | 0 | 0 | 0 | 0 |
| 256 | 0 | 0 | 0 | 0 |
| 1024 | 0 | 0 | 0 | 0 |
| 4096 | 0 | 0 | 0 | — |
| Kernel | 0 | 0 | 0 | 0 |

At the recorded positive-diversity checkpoints from $`10^4`$ through $`10^6`$ the fractions were constant for tested widths $`m\ge16`$ and varied by at most $`0.0025`$ for $`m\le8`$. At $`m\le4`$, between 13% and 68% of the training-state and initialization pairs still had nonpositive margin at the final checkpoint. A small positive-probe fraction need not mean that a narrow network has learned the task: it can also predict zero.

**Zero-diversity control.** For [the control](data/sim_L4_e0.json) with $`L=4`$, $`\eta=0.2`$ and $`k=10^5`$, the fractions at widths $`1,2,4,8,16,64,256`$ were $`0.4395,0.6562,0.8452,0.9404,0.9644,0.9785,0.9854`$. At widths 64 and 256 the observations are below the asymptotic lower bounds of about $`0.9839`$ and $`1.0000`$, respectively. Theorem 1 bounds the limiting probability, not a finite checkpoint or its sample estimate.

**Open question.** For every fixed $`L\ge4`$, every $`0<\varepsilon\le1`$ and all sufficiently small fixed $`\eta>0`$, does the long-time, then wide-network limit satisfy
```math
\lim_{m\to\infty}\liminf_{k\to\infty}q^{\mathrm{ntk}}_\varepsilon(k;m,L,\eta)=0\,?
```
At every tested width of at least 64 we observed zero positive probes out of 2048 at the final positive-diversity checkpoint. These wide networks may still be in the lazy regime, where the features change little. The heuristic time scale $`\exp(\Theta(\sqrt m))`$ comes from comparing logarithmic growth of kernel logits with a $`\sqrt m`$ scale for substantial feature motion; it is not a proved transition time here. A finite horizon cannot establish the inner long-time limit. Even convergence to a stationary point of a nonconvex margin problem would not guarantee the variation-norm optimum.

## 6. Reproduction

The [repository instructions](../README.md#mais-o90-the-coin-line-probe) give commands from the repository root. The [axiom log](../AXIOMS.md#mais-o90) covers every theorem and helper lemma of both Lean 4.33.0 modules. The standard-library Python verifier checks the rational bounds used in §3, independently of the interval SVM solves and the simulations.

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
