# MAIS-O59 · Pure stationary points, failure of alignment and an exact series for frequency selection

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Problem 6.1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O59.md) distinguishes stationarity at a unit vector from the asymptotic behavior of the unprojected flow. Exact cross-entropy is not homogeneous. We keep the two questions distinct.

**Prior work.** The [discussion in issue 27](https://github.com/Math-for-AI-Safety/MAIS/issues/27) gives a mixed local margin maximum and a negative answer to almost-sure purity. Nicola Bernini's comment treats the small-radius expansion, gives the obstruction to pure strict separation and studies several stationary branches. We prove the full classification at unit radius, including all offsets and zero blocks, and give an elementary open box of nonalignment which needs neither a numerical root nor a convergence theorem for margin flows. We also show that every nonzero initial condition has a limiting direction and express the four assignment probabilities by iterated series of rational numbers.

## 1. Fourier field and stationary directions

Take all indices modulo five. Use the real orthonormal basis $e_0=1/\sqrt5$, $e_{k,c}(a)=\sqrt{2/5}\cos(2\pi k a/5)$ and $e_{k,s}(a)=\sqrt{2/5}\sin(2\pi k a/5)$ for $k=1,2$. Denote the two real planes by $E_k$; read indices up to sign. Write $U_i,V_i,W_i$ for the centered parts of $u_i,v_i,w_i$ and $X_i(a,b)=u_i(a)+v_i(b)$. Put $f=\sum_i X_i^2 W_i$, $p=\mathrm{softmax}(f)$ and $D_{abc}=1_{c=a+b}-p_{ab}(c)$. Centering the readouts leaves the loss unchanged. With hats for coordinates in this basis, for each of the five modes $j$ the field is

$$
\begin{aligned}
 \dot {\widehat u}_{ij}&=2\mathbb E_{a,b}\ e_j(a) X_i(a,b)\sum_c D_{abc} W_i(c),\\
 \dot {\widehat v}_{ij}&=2\mathbb E_{a,b}\ e_j(b) X_i(a,b)\sum_c D_{abc} W_i(c),\\
 \dot {\widehat w}_{ij}&=\mathbb E_{a,b}\ X_i(a,b)^2\sum_c D_{abc} e_j(c).
\end{aligned} \tag{1}
$$

Each input function is reconstructed by the same five basis vectors. Expectations over input pairs are uniform. The weights follow negative Euclidean gradient flow for the **mean** loss $L$. Smoothness and $\int_0^T\|\dot\theta\|^2\le L(0)$ imply global existence by Cauchy–Schwarz on finite intervals.

**Classification.** Suppose $0<\|\theta\|\le1$ and for each $i$, $U_i,V_i,W_i$ belong to a single $E_{k_i}$, with arbitrary constant offsets. Then the gradient is parallel to $\theta$ if and only if

1. $f$ vanishes identically;
2. for each neuron at most one of $U_i,V_i,W_i$ is nonzero.

The gradient itself is then zero. In particular, at unit radius all stationary directions with positive centered energy in each neuron are strict saddles of the loss on the sphere, with an unstable tangent mode. No ordered assignment attracts an open set of the projected flow to pure limits. The result is about the actual unit-sphere test in the question, not a truncation of the exponential at small logits.

### 1.1. The complementary-mode equations

Let $\omega=e^{2\pi i/5}$ and $\phi_k(c)=\omega^{kc}$. The complex notation below combines the two coordinates of a real plane. Write $W_i=\operatorname{Re}(w_i'\phi_{k_i})$, $\rho_i=|w_i'|=\sqrt{2/5}\|W_i\|$. Define $A_i=\rho_i X_i^2$, $H=A_1+A_2$, $M=\max H$, $m=\mathbb E H$. For $n_i$ the Euclidean norm of the whole neuron,

$$
 M\le\tfrac65\sqrt{2/5}\,\tfrac{2}{3\sqrt3}\sum_i n_i^3 < .30,\qquad
 m\le\tfrac25\sqrt{2/5}\,\tfrac{2}{3\sqrt3}\sum_i n_i^3 < .10. \tag{2}
$$

Indeed, point evaluation on the constant and one plane has squared norm $3/5$, and $\mathbb E X_i^2\le(2/5)(\|u_i\|^2+\|v_i\|^2)$. We used $xy^2\le2(x^2+y^2)^{3/2}/(3\sqrt3)$. Also $M\le5m$ by point evaluation on the five-dimensional space of a constant plus additive harmonics on the input pair, with uniform probability norm.

At a parallel gradient, projection of the last row of (1) to the complementary frequency gives

$$ \mathbb E_{a,b} A_i \sum_c p_{ab}(c)\overline{\phi_{2k_i}(c)}=0. \tag{3} $$

Indeed $\mathbb E X_i^2\overline{\phi_{2k_i}(a+b)}=0$ by expanding the square; even its cross term vanishes by orthogonality. The next estimates show (3) forces $f=0$.

### 1.2. Two elementary harmonic estimates

For a single harmonic logit $\operatorname{Re}(z\phi_k)$, $r=|z|\le .30$, its probability vector satisfies

$$ \sum_c p(c)\overline{\phi_{2k}(c)}=h(z)(z^2+e(z)),\quad
 (8\cdot1.025)^{-1}\le h\le .126,\quad |e|\le .17 r^3. \tag{4} $$

To verify this, expand the exponential as a double series in $z\phi_k/2$ and its conjugate. The terms whose two powers differ by $2$ give $K z^2$ in the numerator averaged over $c$, with $K=\sum_{j\ge0}(r^2/4)^j/[4j!(j+2)!]$ between $1/8$ and $e^{r^2/12}/8<.126$. Difference $-3$ contributes at most $K r^3/6$ termwise. Other contributing differences have magnitude at least seven, giving at most $e^{.30}r^7/7!$. Divide by $K$ for the error bound. The averaged denominator lies in $[1,1.025]$ by convexity and Taylor expansion: for any centered logit $g$ here, $\mathbb E_c g^2\le M^2/2$, $|g|\le M$, so $\mathbb E_c e^g\le1+(e^{.30}-1-.30)/2<1.025$. This also applies to a sum of two harmonics. All decimal constants are rational bounds; $e^{.30}<1.35$ follows by summing through degree four and majorizing the tail by a geometric series.

For two real functions $P,Q$ in the same additive input space (constant plus one frequency in either argument),

$$ \mathbb E P^2 Q^2\ge\tfrac19 \mathbb E P^2\,\mathbb E Q^2. \tag{5} $$

To see this, let their means be $d,e$, their centered norms $x,y$ in uniform probability, and their centered inner product $r$. Split into the two independent coordinate blocks, with corresponding $x_j,y_j,r_j$. In each block a cosine of norm one has fourth moment $3/2$, and all centered third moments vanish, by summing harmonics of degrees at most four. Expanding the fourth moment by polarization and independence gives

$$
\mathbb E P^2Q^2=(d^2+x^2)(e^2+y^2)+4de r+2r^2-\tfrac12\sum_j(x_j^2 y_j^2+2r_j^2).
$$

The sum is at most $\frac32(x^2y^2+r^2)$ by $r_j^2\le x_j^2y_j^2$ and $x_1^2 y_2^2+x_2^2 y_1^2\ge2|r_1 r_2|$. Write $u=|de|$, $v=|r|$, $z=xy$. Since $(d^2+x^2)(e^2+y^2)\ge(u+z)^2$, 36 times the excess in (5) is at least

$$ 2(5v-4u)^2+(z-v)(5(z+v)+64u)\ge0. $$

### 1.3. Same-frequency readouts

This argument also covers one vanishing contribution, choosing its phase freely. Rotate the complex **coefficient plane** to put the bisector of the two phases on the positive real axis. The logit coefficient in the rotated coordinates is

$$ Z=\kappa H+i\sqrt{1-\kappa^2}\, P Q,\quad
 P=\sqrt{\rho_1}X_1+\sqrt{\rho_2}X_2,\quad Q=\sqrt{\rho_1}X_1-\sqrt{\rho_2}X_2, $$

with $0\le\kappa\le1$, $H=(P^2+Q^2)/2$. One can interchange $P,Q$ so that $p_0^2=\mathbb E P^2\ge q_0^2=\mathbb E Q^2$. Rotate the left side of (4) by twice the phase change; the same bounds hold with $Z$ and a rotated error. The equations (3) hold with either weight $H$ or $\bar Z$, by linear combination. Put $W=\mathbb E h H |Z|^2$, $k=.17$. If $W=0$ the logits vanish. Otherwise, taking real parts with the two weights yields

$$ \kappa W\le k\mathbb E h |Z|^4,\qquad
 |W-2\kappa^2\mathbb E h H^3|\le k M W. \tag{6}
$$

In particular $0<\kappa\le kM$. The ratio of the bounds on $h$ is below $1.04$, so

$$ \mathbb E H|Z|^2\le 2.3\kappa^2 M^2 m,\qquad
 \mathbb E H P^2Q^2\le 1.2\kappa^2 M^2 m. \tag{7} $$

For the second estimate subtract $\kappa^2\mathbb E h H^3$ before dropping the weight and divide by $1-\kappa^2$; the multiplier is at most $1.04(1+kM)/[(1-kM)(1-\kappa^2)]$. As $|Z|\le H$, (6) implies $\kappa\le k\max|Z|$. Taking cubes and using $\max|Z|^3\le25\mathbb E H|Z|^2$ gives $\kappa\le25k^3\cdot2.3 M^2m<.0026$.

Cauchy–Schwarz and (5) give $\mathbb E P^4Q^2\ge p_0^4q_0^2/81$ and the exchanged bound. Hence $\mathbb E HP^2Q^2\ge m p_0^2 q_0^2/81$. Since $p_0^2\ge m$ and $M\le5m$, (7) implies $q_0^2\le81\cdot1.2\cdot5 M\kappa^2\le145.8\kappa^2$. Point evaluation gives $\max Q^2\le5q_0^2$. Wherever $H>0$,

$$ |Z|^2/H\le \kappa^2 M+2Q^2\le1459\kappa^2. $$

The first inequality in (6) now gives $1\le .17\cdot1459\kappa$, impossible. Thus $W=0$.

### 1.4. Different frequencies

Suppose both contributions are nonzero. Write $A=A_1,B=A_2$, $f=A\psi_1+B\psi_2$, where the $\psi_i$ are unit-amplitude cosines at distinct frequencies. With $F_i=\sum_c p(c)\psi_i(c)$, (3) gives $\mathbb E AF_2=\mathbb E BF_1=0$. The derivative of $F_1$ in $A$ is the variance of $\psi_1$ under $p$, at least $e^{-.30}/(2\cdot1.025)>.36$ by comparison with uniform measure in the variational formula for variance. At $A=0$, (4) gives $F_1\ge-.134 B^2$. Thus

$$ \mathbb E AB\le\tfrac38\min(\mathbb E A^3,\mathbb E B^3). \tag{8} $$

Normalize each $X_i$ to have second moment one, calling the result $Y_i$, with mean $d_i$ and variance $b_i=1-d_i^2$. Put $a_i=\mathbb E A_i>0$. Then

$$ a_i(2-d_i^2)\le\tfrac25\sqrt{2/5}\,\tfrac{2}{3\sqrt3}\, n_i^3<.098 n_i^3,\qquad
 \mathbb E Y_i^6\le6(2-d_i^2). \tag{9} $$

The first bound uses $\|u_i\|^2+\|v_i\|^2\ge\frac52(2-d_i^2)\mathbb E X_i^2$ by splitting constants and centered parts. For the second, write $Y=d+Z_1+Z_2$ with independent harmonic coordinates of variances $r_1^2,r_2^2$ summing to $b$. For one coordinate of unit variance the fourth, absolute value of the signed fifth, and sixth moments are $3/2,\le1/(2\sqrt2),5/2$, by expanding a cosine. Thus for the sum of centered coordinates the respective bounds are $9b^2/4,b^{5/2}/(2\sqrt2),25b^3/4$ by independence and $r_1^2r_2^2\le b^2/4$. Expansion gives the upper bound

$$ d^6+15d^4 b+\tfrac{135}4 d^2b^2+\tfrac3{\sqrt2}|d| b^{5/2}+\tfrac{25}4 b^3.$$

Bound the mixed odd term by $\frac32d^2 b^2+\frac34 b^3$ and compare with $6(d^2+2b)(d^2+b)^2$; $9d^4b+5b^3\ge(21/4)d^2b^2$ suffices.

By (8) and the geometric mean bound, $\mathbb E AB/(a_1a_2)\le(3/8)6\cdot.098(n_1 n_2)^{3/2}\le(3/8)6\cdot.098/(2\sqrt2)<.08$. Yet distinct frequencies imply

$$ \mathbb E Y_1^2 Y_2^2\ge1-\sqrt2(|d_1|\sqrt{b_1} b_2+|d_2|\sqrt{b_2} b_1)\ge1-3\sqrt6/8>.08. $$

Indeed, the centered squares across the two frequencies have zero covariance: on each coordinate their nonconstant frequencies are distinct, and the two-coordinate cross terms are orthogonal. Pairing a centered harmonic of one frequency with the other's square costs at most $\sqrt{b_1} b_2/\sqrt2$ or its exchange by the double-angle formula and Cauchy–Schwarz. To maximize the displayed deficit, put $z_i=|d_i|/\sqrt{b_i}$, $w=z_1+z_2$. After dividing by $\sqrt2$ the expression is $w/[(1-z_1z_2)^2+w^2]$. For $w\ge2$ it is at most $1/2$; for $w\le2$ it is at most $w/(1+w^2/4)^2$, maximized at $2/\sqrt3$. Use continuity at $b_i=0$. This contradicts (8)–(9).

### 1.5. The zero-logit cone and stability

When $f=0$, the radial derivative vanishes by homogeneity, so a parallel gradient must vanish. The log-normalizer of centered logits has zero first derivative there. The target term $\mathbb E f_{ab}(a+b)$ is the sum of $2\mathbb E U_i(a)V_i(b)W_i(a+b)$. On the chosen plane this is a nonzero constant times the real part of the product of the first two complex amplitudes and the conjugate of the third. Its full gradient vanishes precisely when each neuron has at most one nonzero centered block. This proves both implications of the classification.

To see instability, the loss Hessian is the positive log-normalizer form in the differential of $f$, minus the Hessian of the cubic target term. If a neuron has just a centered input block, vary the other input block: the differential of $f$ is zero, but coupling this variation with a readout variation gives a nonzero mixed target derivative by the product formula. If the active block is a readout and its constant preactivation $m_i$ is zero, use the two input variations instead. If $m_i\ne0$, cancellation $\sum m_j^2 W_j=0$ forces both neurons to have centered readouts and constant preactivations. Vary the first inputs of both by $m_j h$ with a common centered harmonic $h$; the differential of $f$ vanishes. Couple with the second input of neuron $i$. In every case the first variation has zero quadratic form and a nonzero cross term, producing both signs. The variations are tangent to the sphere. The projected negative gradient has a positive eigenvalue there. This argument requires one nonzero centered block somewhere and also covers a dead second neuron.

If **all** centered blocks vanish, neither neuron has an assignment. These stationary points have positive semidefinite loss Hessian but are still unstable. Choose scalars $a_1,a_2$, not both zero, with $\sum_i m_i^2a_i=0$ and a nonzero harmonic $W$. Perturb the readouts by $\varepsilon a_i W$ and the two input vectors of one neuron with $a_i\ne0$ by $\varepsilon$ times harmonics in the same plane. Normalize back to the sphere. The centered logits are $O(\varepsilon^2)$ because the linear terms cancel. Thus the log-normalizer changes by $O(\varepsilon^4)$, whereas the target term has a cubic coefficient of either sign by the product formula. Arbitrarily close points have lower loss. By the local Łojasiewicz gradient inequality every nearby critical point has the original loss, so a trajectory from such a lower point must exit a fixed neighborhood: otherwise compactness and dissipation give a critical accumulation point of lower loss.

For completeness, a set of such points cannot attract an open set to pure limits. Around each strict saddle the local center-stable manifold theorem confines all forward orbits staying in a sufficiently small neighborhood to a positive-codimension graph. A countable subcover and integer-time inverse flow maps show that convergence to any of these saddles is a null event for surface measure. The spherical flow is an analytic gradient flow on a compact sphere, so it also converges by the Łojasiewicz gradient inequality. In particular there is no pure attracting assignment.

## 2. The unprojected flow: an explicit positive-probability obstruction

Call a score a strict separator if every correct logit exceeds every incorrect one. With two neurons and pure centered readouts this is impossible, even with arbitrary inputs. A strict separator must have every point $(W_1(c),W_2(c))$ strictly maximizing a nonnegative linear functional for some input. Hence neither readout has a tie, and the orders must be opposite. Distinct frequencies violate this by orthogonality: summing pairwise products of differences gives zero, whereas each would be negative. For the same frequency, linearly dependent readouts allow at most two strict winners. For independent readouts, the effective complex coefficients of the logits belong to a sector of width less than $\pi$ spanned by the two readout amplitudes. The five strict-winner sectors are the consecutive open arcs of width $2\pi/5$ centered at the five roots of unity. Meeting all five requires an arc longer than $6\pi/5$, a contradiction.

Here is an integer separator for comparison, with the two rows of each matrix indexing neurons:

$$
 u=\begin{pmatrix}-6&6&-4&1&3\\-6&3&1&-4&6\end{pmatrix},\quad
 v=\begin{pmatrix}-4&1&3&-6&6\\1&-4&6&-6&3\end{pmatrix},\quad
 w=\begin{pmatrix}3&-2&4&1&-7\\-2&3&-7&1&4\end{pmatrix}.
$$

The 100 integer margins have minimum $4$ and the squared parameter norm is $550$. Double every entry and allow a change of less than $10^{-3}$ per coordinate. Each margin is then greater than $25$: the absolute change is at most $2[(24.002)^2(.002)+22(.002)(48.002)]<7$. The norm stays below $47$. This open box has standard Gaussian probability at least $(.002)^{30}(2\pi)^{-15}\exp(-47^2/2)$.

For the next argument rescale time to use the sum loss $\mathcal L=25 L=\sum_j\log(1+s_j)$, where $s_j$ sums the exponentials of the negative margins for input $j$. Let $g=-\log(e^{\mathcal L}-1)$ and $r=\|\theta\|$. Every margin is at least $g$, initially greater than $19$ on our box since $\mathcal L\le100e^{-25}$. As loss decreases, $g$ increases. The sum of wrong-label probabilities is at least $1-e^{-\mathcal L}$ by the union bound. Euler's identity and Cauchy–Schwarz give

$$ \dot r\ge3g(1-e^{-\mathcal L})/r,\qquad
 \dot g=\|\nabla\mathcal L\|^2/(1-e^{-\mathcal L})\ge 3g\dot r/r. $$

Thus $g/r^3$ never decreases, so every normalized margin at every time is at least $19/47^3$. Projecting each normalized centered readout onto a frequency containing all but $\delta$ of its neuron's centered energy changes a margin by at most $2\sqrt{2\delta}$, since $\sum_i X_i(a,b)^2\le2$ on the unit sphere. Taking $\delta=10^{-9}$ would preserve strict separation. Hence no normalized direction or limit point on this box can have both neurons that pure, refuting almost-sure alignment.

## 3. Directional convergence and the exact selection law

The alternative to alignment is not a failure of the direction to settle. **Every nonzero initialization has a limiting direction.** We give the same-frequency probability as an iterated absolutely convergent series with rational terms. Its coefficients require finite arithmetic; they involve neither an unknown basin, a limiting trajectory, nor an integral to be evaluated. The formula gives the unconditional probability as well as the conditional law when defined. We have no effective outer tail estimate or decimal evaluation.

### 3.1. Controlling the angular length

The potential $L$ is analytic and definable in the real exponential field. The origin is an equilibrium and uniqueness prevents any other trajectory from reaching it at finite time. Thus the theorem of Do, Jentzen and Kuckuck, [*Finite spherical length for gradient trajectories of definable potentials*](https://arxiv.org/abs/2610.29211v2), Theorem 1.1, applies to $q=\theta/\|\theta\|$ on the entire positive time axis. Its finite length gives the limit $q_*$.

We use the stronger fact that the length bound is **uniform in the initialization**. In polar coordinates $r,q$ the equations are $r'=-L_r$, $q'=-r^{-2}\nabla_S L$, writing $L=L(rq)$. On each component of $r<1$ use $\rho=r$, and on each component of $r>1$ use $\rho=1/r$. In both cases $|d\rho/dr|=\rho/r$. With $H(\rho,q)=L(rq)$ and $\alpha=r^{-2}$ the equations are $\rho'=-\alpha\rho^2 H_\rho$ and $q'=-\alpha\nabla_S H$. Apply Proposition 5.8 of the same paper with $M=S^{29}$, $R=1$, $A=I$, $a=b=1$ to each of the two definable potentials. We obtain $0<\eta<1/2$ and a finite bound on the angular length over the times with $\rho\le\eta$ **per component**, uniform over all such components and trajectories.

On the compact annulus $\eta\le r\le1/\eta$, cover the critical set by finitely many neighborhoods on each of which $\|\nabla L\|\ge c|L-v|^\beta$ with $c>0$, $0<\beta<1$ and $v$ the critical value at the center, by the analytic Łojasiewicz gradient inequality. Away from the neighborhoods the gradient norm is bounded below. For a nonconstant orbit, $-dL/dt=\|\nabla L\|^2>0$, so the length spent in any one neighborhood is at most the integral of $c^{-1}|u-v|^{-\beta}$ over the loss range of the annulus. There is no multiplicity factor since the loss is strictly decreasing. The compact remainder has the analogous constant bound. Thus the Euclidean length in the annulus is uniformly bounded, say by $K$, and the angular length there is at most $K/\eta$. Apart from a possible initial component, every component reaching $\rho\le\eta$ must traverse at least $1-\eta$ of Euclidean length in the annulus on its way from $r=1$. At most $1+K/(1-\eta)$ components therefore contribute to the two end estimates. This gives a uniform bound $C_*$ for the total angular length. Constant trajectories have length zero.

### 3.2. The answer

For $k,l\in\{1,2\}$ let $x,y$ be the respective energies of neuron 1 in plane $k$ and neuron 2 in plane $l$, computed on a unit vector by summing the squared orthogonal projections of its three blocks. Let $b$ be the sum of their energies in the *other* planes. For each of the four quadratic forms

$$ U\in\{b,\ b+x,\ b+y,\ b+x+y\} $$

define the following number using the rational coefficient rule in §3.3:

$$
 \begin{aligned}
 T_n(U)&=Q_{n,0}(U)+\sum_{j=0}^\infty\big[Q_{n,j+1}(U)-Q_{n,j}(U)\big],\\
 Z(U)&=1-\sum_{n=0}^\infty T_n(U),\\
 P_{kl}&=Z(b)-Z(b+x)-Z(b+y)+Z(b+x+y).
 \end{aligned} \tag{10}
$$

Then the probability that **both choose the same frequency** is

$$ \boxed{\displaystyle 2P_{11}.} \tag{11} $$

The different-frequency probability is $2P_{12}$; the mass outside pair alignment is $1-2P_{11}-2P_{12}$. Conditional on alignment the same-frequency probability is $P_{11}/(P_{11}+P_{12})$ if the denominator is positive. One cannot normalize the four assignments to total mass one in the unconditional law: §2 gives a strictly positive lower bound on the omitted mass. Relabeling $a,b,c$ by multiplication by two preserves both the loss and the Gaussian measure and interchanges the planes, giving $P_{11}=P_{22}$ and $P_{12}=P_{21}$.

Here is why the series works. For an increasing sequence of observation times tending to infinity, let $q_j$ be the successive directions; the precise times are given in §3.3. Put $d_n(u)=u(1-u)^n$. The coefficient rule will guarantee

$$ |Q_{n,j}(U)-\mathbb E\, d_n(U(q_j))|\le 2^{-j}. \tag{12} $$

Every $U$ is the squared norm of an orthogonal projection, hence is $2$-Lipschitz between unit vectors and belongs to $[0,1]$. As $|d_n'|\le n+1$ there, the exact expectations have total variation in $j$ at most $2(n+1)C_*$. The errors in (12) add at most four to this bound. Thus the inner series converges absolutely to give $T_n(U)=\mathbb E\,d_n(U(q_*))$ by bounded convergence. The outer terms are nonnegative, with sum at most one: $\sum_{n\ge0}u(1-u)^n=1_{u>0}$. Hence $Z(U)=\Pr[U(q_*)=0]$ by monotone convergence. The four terms in $P_{kl}$ count exactly $b=0,x>0,y>0$, enforcing the agenda's dead-neuron convention. These arguments justify the order of summation displayed in (10); no interchange of the two infinite sums is needed.

### 3.3. Finite rational coefficient rule

We specify the coefficients to distinguish (10) from a basin-volume prescription requiring the dynamics to be solved first. Use ordinary coordinates. Let $F$ denote the table of centered cubic logits, and $B(y,p)$ the vector field (1) evaluated on parameters $y$ with the probability table replaced by the independent variable $p$. The map $B$ is quadratic in $y$ and affine in $p$. Use the variables and clock

$$ h=(1+\|\theta\|^2)^{-1/2},\qquad y=h\theta,\qquad dt/ds=h^4. $$

Here $y$ denotes a vector, unrelated to the scalar energy in (10). The clock covers the full trajectory: $s(t)=\int_0^t(1+\|\theta(u)\|^2)^2\,du$ is finite for finite $t$ and at least $t$. Define a rational polynomial vector field $V$ in $Y=(h,y,p)$ by

$$
 \begin{aligned}
 g&=\langle y,B(y,p)\rangle, \qquad D=DF(y)B(y,p),\\
 h'&=-h^4 g,\qquad y'=h^3(B(y,p)-y g),\\
 p_{abc}'&=p_{abc}\left(D_{abc}-\sum_d p_{abd}D_{abd}\right).
 \end{aligned} \tag{13}
$$

These are the exact $s$-equations: $d\theta/ds=h^2 B(y,p)$ by homogeneity, so $dF(\theta)/ds=D$. Differentiating softmax gives the last row. In particular it is the lifted system, rather than the original cross-entropy gradient in $\theta$ alone, that is polynomial. The identities $h^2+\|y\|^2=1$ and $\sum_c p_{abc}=1$ are preserved; the nonnegative orthants for $h,p$ are invariant in both time directions by the factors in their equations. Thus any such real initial datum stays in the unit coordinate box for all real $s$, including negative $s$, by continuation.

**One power series at the initial data.** Let $C$ equal one plus the sum of $|c|2^{|\nu|}$ over monomials $cY^\nu$ in the coordinates of $V$ and their first partial derivatives. On the complex box $\|Y\|_\infty\le2$, both field norm and induced derivative norm are at most $C$. Around any real time, Picard iteration on the complex time disc of radius $1/(2C)$ maps the closed ball of radius one about the constant initial function to itself and contracts by at most $1/2$. The resulting analytic solutions agree on overlaps by real uniqueness and the identity theorem. They give one solution bounded by two throughout the strip $|\operatorname{Im}s|<1/(2C)$.

Put $\alpha=1/(2C)$ and $s=\alpha\operatorname{artanh} z$. This maps $|z|<1$ inside the strip since $|\operatorname{Im}\operatorname{artanh} z|<\pi/4$. By Cauchy's inequalities the Taylor coefficients $Y_d$ in $z$ have norm at most two. Set $Y_{-1}=0$, initialize $Y_0$ from the input $\xi$ using $h_0=(1+\|\xi\|^2)^{-1/2}, y_0=h_0\xi, p_0=\mathrm{softmax}(F(\xi))$, and use

$$ (d+1)Y_{d+1}=\alpha[z^d]V\Big(\sum_{i=0}^d Y_i z^i\Big)+(d-1)Y_{d-1},\quad d\ge0. \tag{14} $$

This follows by multiplying the differential equation by $1-z^2$. Use the rational points $z_j=1-2^{-j}$, corresponding to $s_j=\alpha\operatorname{artanh} z_j\to\infty$. The truncation after degree $N$ has coordinate error at most $2z_j^{N+1}/(1-z_j)$, uniformly in the input.

**A rational integration rule.** The following choices fix all precision and grid decisions up to harmless choices of elementary interval arithmetic. Write $\epsilon=2^{-j}$, $R=2^{j+8}$ and $r=2^{-j-4}$. Discard the exterior of $[-R,R]^{30}$ and the inner cube $[-r,r]^{30}$. Their total Gaussian mass is at most $30/R^2+2r<\epsilon/4$ by the second moments and the density bound one for the first coordinate. Boundaries can be assigned either way. On the retained compact region perform the following finite calculation:

1. Split each coordinate at $-r,r$. At refinement $m=1,2,\ldots$ bisect each retained starting box $m$ times in every coordinate. Use rational interval arithmetic enclosing each elementary operation, with exact rational endpoints for field operations and endpoint errors at most $2^{-m}$ for elementary functions and constants. The exponential can be enclosed by scaling to $[0,1]$, Taylor summation with geometric remainder, squaring and reciprocals; square roots by bisection, $\pi$ by the alternating arctangent series, and the projection entries by $\frac25\cos(2\pi k(a-b)/5)$ using the quadratic radicals for the fifth roots' real parts.
2. On each box compute the first $m+1$ coefficients by (14) using intervals. For **each** truncation $0\le N\le m$, enclose the polynomial at the rational $z_j$ and add the rational tail bound above. Intersect the resulting enclosures coordinatewise with the unit coordinate box. If a denominator interval contains zero, skip the affected bound. In particular the unit coordinate box always gives an initial bound.
3. Using the enclosed $y$, enclose $d_n(U(y)/\|y\|^2)$ in $[0,1]$, taking that entire range if the denominator is unresolved. Multiply by an interval for $(2\pi)^{-15}\exp(-\|\xi\|^2/2)$ and by the box volume. Sum over boxes. At the first $m$ with total interval width $\le\epsilon$, return its midpoint as $Q_{n,j}(U)$.

For termination, $y$ at the prescribed finite time is continuous and nonzero on the retained region by uniqueness, so its norm has a positive minimum. For any desired uniform width first fix $N$ with sufficiently small analytic tail. At this fixed $N$ all the finite interval expressions converge uniformly as $m$ increases, since their true denominators are bounded away from zero on the compact region. Intersecting all truncations preserves that fixed-$N$ accuracy even if longer expansions suffer interval overestimation. Consequently the enclosure widths for the integrand tend uniformly to zero and so does the summed width, as the region has fixed finite volume. The midpoint error plus the discarded mass gives (12). This completes the arithmetic specification of (11).
