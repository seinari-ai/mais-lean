# MAIS-O5: Representation selection in group multiplication

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Answer to Problem 5.1 of MAIS-A5

Fix a finite group $G$ of order $g$, width $m\ge1$, activation $x^2$ or ReLU, decay $\lambda>0$ and Gaussian scale $\tau>0$. For ReLU fix **any measurable selection of complete Clarke trajectories** as in the agenda.

- **(a)** Every spectral weight has a limit on every trajectory. The key-set law converges outside a countable set of positive cutoffs for the fixed ensemble and selection.
- **(b)** For almost every sufficiently small positive cutoff, the limit is a point mass exactly when $g=1$. For $g>1$ the empty set and the full set both have positive mass. For the square activation every subset has positive mass. For ReLU we exhibit open sets of initial conditions giving the key sets of the fixed-vector spaces of every proper subgroup, throughout training.
- **(c)** Take $G=\mathrm{SL}_2(\mathbb F_{32})$, activation $x^2$, $m=1$, $\lambda=\tau=1$, $\varepsilon=1/200$. At every time including the limit the law assigns **one to the empty set and zero to every other set**. With $\mathbb F_{256}$ the same answer holds for both activations. These fixed cutoffs lie above detector bounds; the small-cutoff range in (b) depends on the group.

**Prior work.** Minrui Xu, [*Normalized logits and representation selection on finite multiplication tables*](https://doi.org/10.5281/zenodo.25305528), version 2, and the [proof of the ReLU endpoint result](https://github.com/nuodeng33/open-math-lean-studies/blob/3a4ce09acae2f98884dff7d4fa407751348d39b0/NeuralNetworkResearch/MAIS-O5/RELU-ZERO-ENDPOINTS.md) linked from [MAIS issue 41](https://github.com/Math-for-AI-Safety/MAIS/issues/41) address the convergence, non-determinism and a finite-cutoff example. We use the radial quotient, spectral-gap estimate and linear switching test of that work. Below we give a proof using a tensor lift for cancellations and a gradient estimate on a bounded open domain for resonance. We also give the subgroup basins, detector bounds and an iterated Gaussian limit. The convergence proof is in §§1–4; §§5–6 answer (b) and (c). The Lean companion verifies finite-dimensional identities and inequalities; its scope is detailed in §8.

## 1. Observable and convergence in parameter space

Use unnormalized Euclidean sums, and inner products linear in the first slot for complex functions. Let $u_i,v_i,w_i:G\to\mathbb R$ be the three parameter vectors of neuron $i$, and write $w_i^\circ$ for subtraction of its mean. Define the centered logit, loss and linear score by

$$
 F(\theta)_{abc}=\sum_{i=1}^m\sigma(u_i(a)+v_i(b))w_i^\circ(c),\qquad
 Q(V)=g^{-2}\sum_{a,b} V_{ab,ab},\qquad q=Q\circ F,
$$
$$
 \ell(V)=g^{-2}\sum_{a,b}\left(\log\sum_c e^{V_{abc}}-V_{ab,ab}\right),\qquad
 E(\theta)=\ell(F(\theta))+\lambda\|\theta\|^2 .
$$
Here $V_{ab,ab}$ means the entry at input $(a,b)$ and answer $ab$. Centering leaves the objective unchanged. On the space of centered logits $D\ell(0)=-Q$. The Hessian of $\ell$ is positive definite there: each row contributes a positive multiple of the variance under its strictly positive softmax probabilities.

Let $\mathcal R$ denote the classes $[\rho]=\{\rho,\bar\rho\}$ of nontrivial irreducible representations. For $\psi_\rho(a,b,c)=\chi_\rho(abc^{-1})$ put

$$
 b_{[\rho]}^2=\frac{\sum_{\eta\in[\rho]}|\langle F,\psi_\eta\rangle|^2}{g^3\|F\|^2},\qquad
 K_\varepsilon=\{[\rho]:b_{[\rho]}\ge\varepsilon\}.
$$

The weights are nonnegative and set to zero at $F=0$. Character orthogonality gives the denominator normalization. The law of $K_\varepsilon(\theta(t))$ is $\mu_t$. For $g=1$ it is always $\delta_\emptyset$; take $g>1$ below.

### A uniform gradient estimate

We record the elementary version of the Kurdyka–Łojasiewicz argument we need, including at a missing boundary. Consider finitely many bounded definable smooth submanifolds $M_i$ of Euclidean spaces and definable $C^1$ functions $h_i$ on them. Use the induced metric. For any fixed level $l$, on some interval $0<u<\eta$ there is a continuous $p(u)\ge1$ with finite integral at zero such that

$$
 p(u)\,\|\nabla_{M_i}h_i(y)\|\ge1\qquad(h_i(y)=l+u). \tag{1}
$$

Here and below definability may be taken in the o-minimal structure of restricted analytic functions: all exponentials and logarithms in these applications have arguments in compact subsets of their domains before any division by a small radial variable. We use the standard definable choice and one-variable monotonicity theorems, including piecewise $C^1$ regularity (see van den Dries, *Tame Topology and o-minimal Structures*).

Indeed the set of attained $u$ either misses a right neighborhood of zero or contains one. In the latter case let $a(u)$ be the infimum of the displayed gradient norms at that level over the finite family. This is definable. If it vanishes arbitrarily close to zero it vanishes on a whole initial interval. Choose definably a point on each such level with gradient norm $<u$. After shortening the interval the index is fixed and the curve $y(u)$ is $C^1$ with monotone coordinates. It has finite length by boundedness, whereas differentiating $h_i(y(u))=l+u$ gives $\|y'(u)\|>1/u$, a contradiction. Thus $a>0$ near zero. Choosing instead gradients of norm $\le 2a(u)$ proves that $1/a$ is integrable by the same length argument. Take $p=1+1/a$ and shorten the interval for continuity. This proof needs neither compact level sets nor a continuous extension of $h_i$ across the boundary. Write $P(u)=\int_0^u p(v)\,dv$.

### Face equations

For ReLU take the finitely many relatively open faces cut out by the signs, including zero, of all gates $u_i(a)+v_i(b)$. For the square take one face. Write $L_i$ for a face's linear span, $F_i$ for its homogeneous polynomial formula on $L_i$ and $E_i$ for the corresponding restriction. Adjacent formulas agree on the span of their common closed face by polynomial identity. At almost every time in a face the velocity lies in $L_i$: each absolutely continuous gate has derivative zero almost everywhere on its zero set. All nearby chamber gradients project to the same gradient on $L_i$, hence so does every Clarke subgradient. The inclusion $-\dot\theta\in\partial_C E(\theta)$ therefore gives, almost everywhere on the actual face,

$$
 \dot\theta=-\nabla_{L_i}E_i(\theta),\qquad \dot E=-\|\dot\theta\|^2. \tag{2}
$$

The chain rule here also follows by differentiating the equality of two locally absolutely continuous functions on the times when they agree. These arguments allow infinitely many switches and sliding along ties.

The Clarke field has nonempty compact convex values, is locally bounded and upper semicontinuous; the usual existence theorem for differential inclusions gives local solutions. Since $E\ge\lambda\|\theta\|^2$, (2) gives a compact sublevel set and bounded speed there, so solutions extend globally. Write $l=\lim E$. Apply (1) on the faces inside a ball strictly containing this sublevel. Unless $E$ reaches $l$ and motion stops, $-\frac{d}{dt}P(E-l)\ge\|\dot\theta\|$ on a tail. Thus $\theta\to\theta_\infty$ with finite length. A sequence of times satisfying the inclusion with speed tending to zero exists by (2); closedness of the Clarke graph gives criticality of the limit.

If $F$ has degree $d$ under positive dilations ($d=3$ for the square, $2$ for ReLU), every Clarke gradient has radial pairing

$$
 2\lambda\|\theta\|^2+d\,D\ell(F)[F]. \tag{3}
$$

In particular a nonzero critical point has $F\ne0$. There the weights converge by continuity. At zero the field is $O(\|\theta\|)$; Gronwall precludes arrival or departure in finite time. We next treat nonzero trajectories tending to zero.

## 2. The square activation at zero

Write $\dot\theta=-2\lambda\theta-R(\theta)$, where $R=\nabla(\ell\circ F)$ is real analytic and $O(\|\theta\|^2)$. For $r=\|\theta\|$ one has $(\log r)'=-2\lambda+O(r)$. First $r=O(e^{-\lambda t})$ on a tail, then integration shows $e^{2\lambda t}r$ tends to a positive finite constant. With $s=e^{-2\lambda t}$, $z=\theta/s$ we obtain

$$
 \frac{dz}{ds}=\frac{R(sz)}{2\lambda s^2} . \tag{4}
$$

The right side is analytic at $s=0$ for bounded $z$ by the Taylor expansion of $R$. Bounded derivative gives a limit, and the analytic ODE through that value continues $z$ across zero. Thus $s^{-3}F(\theta)=F(z(s))$ either vanishes identically near zero or has a first nonzero Taylor coefficient which determines the limiting unit logit tensor.

We will use the endpoint map $\Phi_\lambda(\theta_0)=z(0)$ on the basin of zero. Near zero, solving (4) from $s=1$ to $s=0$ gives an analytic local diffeomorphism with derivative $I$ at zero, by analytic dependence and the vanishing of the linear part of $R$. The basin is open by local attraction and continuous dependence. At any other point of the basin, flow for a fixed finite time $T$ into this neighborhood and use $\Phi_\lambda(\theta_0)=e^{2\lambda T}\Phi_\lambda(\theta(T))$. Finite-time maps are local analytic diffeomorphisms by ODE uniqueness in both time directions along a compact trajectory segment. This proves the local assertion everywhere on the basin. The same identity and eventual entry into a common injectivity neighborhood give injectivity, so the map is a diffeomorphism onto its open image.

## 3. ReLU at zero: switches and cancellations

On face $i$ write $q(\theta)=\langle\theta,A_i\theta\rangle$ with $A_i$ self-adjoint on $L_i$. Taylor expansion at zero and (2) give

$$
 \dot\theta=M_i\theta+e,\qquad M_i=2(A_i-\lambda I),\qquad
 \|e\|\le C\|\theta\|\,\|F(\theta)\| . \tag{5}
$$

Indeed $DF_i=O(\|\theta\|)$ and the residual $D\ell(F)-D\ell(0)$ is $O(\|F\|)$. Importantly the latter uses the **sum** of all centered neuron outputs.

Set $s=\|\theta\|^2$, $x=\theta/\sqrt{s}$, $J=(\ell(sF(x))-\log g)/s$ and $\delta=\lambda+J$. Since $E=\log g+s\delta$ decreases to $\log g$, we have $\delta\ge0$. Convexity gives $J_s\ge0$. On the current face sphere the polar equations are

$$
 \dot s=-4s(\delta+sJ_s),\qquad
 \dot x=-\nabla_{\mathbb S(L_i)}J,\qquad
 \dot\delta=-\|\dot x\|^2+J_s\dot s\le0 . \tag{6}
$$

These follow by differentiating in the radial and tangential directions in (2). Uniformly on the finitely many faces, including first angular derivatives,

$$
 J=-q(x)+s B(x)+O(s^2),\qquad J_s=B(x)+O(s),\qquad B(x)=\frac{\|F(x)\|^2}{2g^3}. \tag{7}
$$

This is Taylor's formula for row log-sum-exp at uniform probabilities. Hence $q(x)\to c=\lambda-\lim\delta\le\lambda$. If $c<\lambda$, (6) gives exponential decay of $s$; if $c=\lambda$ we use §4.

### 3.1 A finite-family lemma for the exponential case

Here is a convenient way to peel **logit** modes directly. In a finite-dimensional Euclidean space take a locally absolutely continuous curve $Y$ on a time tail. At almost every time assign one of finitely many labels $i$, each with a subspace $V_i$, a self-adjoint operator $D_i$ on $V_i$ and a linear readout $T_i$ on $V_i$ into a common Euclidean space. Write $C_i$ for the relative closure of the times assigned label $i$. These closed sets cover the tail. Suppose

1. $Y\in V_i$ on $C_i$. On $C_i\cap C_j$ the vector $Y$ lies in a fixed subspace $V_{ij}\subset V_i\cap V_j$ on which the readouts agree and the bilinear forms $\langle u,D_i v\rangle,\langle u,D_j v\rangle$ agree for all $u,v\in V_{ij}$.
2. With $U=T_iY$ on $C_i$, the actual label satisfies almost everywhere
   $$\dot Y=D_iY+E_0,\qquad \|E_0\|\le C e^{-bt}\|U\|,\qquad b>0 . \tag{8}$$

Then $U$ is identically zero on a tail or $U=e^{\nu t}(U_0+o(1))$ for a nonzero $U_0$.

**Pasting convention.** A quantity given by smooth formulas in the curve on the finitely many closed sets, agreeing on overlaps, is locally absolutely continuous. Indeed, extend subspace formulas by projection. On any compact interval the change between two times is bounded by the sum of the variations of the finitely many formulas between these times: the intersection graph of the nonempty closed pieces covering that subinterval is connected, so use a simple chain between the endpoint pieces. This gives absolute continuity. At almost every time of any piece the derivative equals the derivative of its formula by the zero-set rule in §1. The assertion applies locally also to normalized curves away from zero.

**First mode.** The error is $O(e^{-bt}\|Y\|)$, so touching zero makes $Y$ zero thereafter by Gronwall. Otherwise put $X=Y/\|Y\|$, $d=\langle X,D_iX\rangle$, $z=e^{-bt}$. These formulas for $d$ paste, and on assigned times

$$
 \dot X=(D_i-dI)X+O(z),\qquad \dot d/2=\langle (D_i-dI)X,\dot X\rangle .
$$

Take $H=-d/2+A z^2$ with $A$ large. Young's inequality gives $-\dot H\ge a(\|\dot X\|^2+z^2)$ for $a>0$. Thus $d\to\nu$; a subsequence with $\dot X\to0$, a fixed label and convergent $X$ shows $\nu$ is a face eigenvalue. For any fixed real $v$, expansion in an eigenbasis gives, uniformly over the finite family,

$$
 |d-v|\le C_v\|(D_i-vI)X\|^2=C_v\left(\|(D_i-dI)X\|^2+(d-v)^2\right). \tag{9}
$$

Use the reciprocal of the smallest positive distance from $v$ to an eigenvalue different from $v$; if there is none the left side vanishes. With $v=\nu$, absorb the final square for large $t$. Then $h=H-H_\infty>0$ satisfies $h\le C(\|\dot X\|^2+z^2)$. Hence $h$ decays exponentially and $-(\sqrt h)'\ge a'(\|\dot X\|+z)$. This bounds the angular length after $t$ by an exponentially decaying function. Also $d-\nu=O(h+z^2)$ and $(\log\|Y\|)'=d+O(z)$. Integration proves

$$
 Z=e^{-\nu t}Y=W+O(e^{-\gamma t}),\qquad W\ne0,\quad \gamma>0. \tag{10}
$$

**Common eigenvector through switches.** Discard bounded $C_i$ by shortening the tail, and likewise discard bounded pairwise overlaps. Thus $W\in V_i$ for every label left and $W\in V_{ij}$ on every remaining overlap, by taking limits in these closed subspaces. The values $T_iW$ agree, since they agree on every edge of the connected intersection graph. Define

$$
 b_i=(D_i-\nu I)W,\qquad p_0(t)=\langle b_i,Z-W\rangle\quad(t\in C_i).
$$

The bilinear matching on $V_{ij}$ makes this a single locally absolutely continuous function. By (8) and (10), almost everywhere

$$
 \dot p_0=\|b_i\|^2+O\big(\|b_i\|(\|Z-W\|+e^{-bt})\big).
$$

There are finitely many nonzero $b_i$, so on a tail $\dot p_0\ge0$, bounded below by a fixed positive number whenever the assigned $b_i$ is nonzero. Since $p_0\to0$, such times have finite total measure. A time with $b_i=0$ therefore occurs, giving $p_0=0$ then. Monotonicity and the zero limit imply $p_0=0$ thereafter, and $D_iW=\nu W$ for almost every assigned time thereafter. This argument eliminates even arbitrarily short late visits of positive total measure to incompatible labels; it requires no lower bound on visit lengths.

**Cancellation.** If the common $T_iW$ is nonzero, (10) gives the required output. Otherwise replace $Y$ by $Y-e^{\nu t}W$. Keep the labels on the full-measure tail where $D_iW=\nu W$ and take their closures again. These are subsets of the old closed pieces. The subspace and overlap conditions persist by membership of $W$, and the readout $U$ is unchanged. Thus (8) holds with the **same error**. The residual is $o(e^{\nu t})$, so any next nonzero mode has strictly smaller exponent. All exponents belong to the original finite union of spectra. Iteration must therefore end in zero residual or a visible mode. This proves the lemma.

### 3.2 Application to centered logits

Take $Y=\theta\otimes\theta$ with the Euclidean tensor norm, $V_i=L_i\otimes L_i$ and

$$
 D_i=M_i\otimes I+I\otimes M_i .
$$

Polarize each quadratic $F_i$ to define the linear map $T_i$ with $T_i(v\otimes v)=F_i(v)$. Use the actual face labels on the full-measure set of (5). At a time in two closures the parameter belongs to the intersection of the two closed faces. Take $K$ to be the span of that intersection and use $V_{ij}=K\otimes K$. The restrictions of $F_i,F_j$ and of $q_i,q_j$ to $K$ coincide. Polarization gives agreement of the readouts and of the bilinear forms of $M_i,M_j$ on $K$; expanding on simple tensors gives the required agreement for $D_i,D_j$ on $K\otimes K$. This uses equality of **compressed forms**, even if the operators send vectors out of $K$.

The error after differentiating $Y$ is $e\otimes\theta+\theta\otimes e$, bounded by $C s\|F(\theta)\|$. For $c<\lambda$, $s$ decays exponentially, so (8) holds with $U=F(\theta)$. After subtraction the residual tensor need not have rank one: all subsequent arguments use linear subspaces and the unchanged linear readout. This proves convergence of the unit centered logits or eventual exact silence, including arbitrary cancellations among neurons.

## 4. ReLU at zero: the resonant case $c=\lambda$

Now $q(x)\to\lambda>0$, so $B(x)$ is bounded below by a positive constant on a tail (use $q=Q(F)$). Thus $0<c_0\le J_s\le C_0$ there. Applying (9) to $A_i,x,q$ at $v=\lambda$ and absorbing the square gives

$$
 |q-\lambda|\le C\|(A_i-qI)x\|^2\le C'(\|\dot x\|+s)^2 . \tag{11}
$$

The last inequality is (6)–(7). It holds almost everywhere with the **current** face, even if that face lacks the eigenvalue $\lambda$.

Introduce slow time $d\xi=s\,dt$, initially without assuming its range is infinite. Write $R=\delta/s\ge0$ and $D=\|x_\xi\|=\|\dot x\|/s$. From (6), (7) and (11),

$$
 s_\xi=-4s(R+J_s),\quad R_\xi=-D^2+4(R+J_s)(R-J_s),\quad
 |R-J_s|\le C s(1+D^2). \tag{12}
$$

Indeed $R-J_s=(\lambda-q)/s+O(s)$. For a fixed $A>C$ take $H=R+As$. Then

$$
 H_\xi\le -[1-4Cs(R+J_s)]D^2-4(A-C)s(R+J_s)\le -a(D^2+s) \tag{13}
$$

on a tail for some $a>0$: $s(R+J_s)=\delta+sJ_s\to0$. Thus $H$, hence $R$, is bounded **before** any time-scale estimate. Now $\frac{d}{dt}(1/s)=4(R+J_s)$ is bounded above and below by positive constants. Consequently $s\asymp1/t$, $\xi\to\infty$, and $s$ decays exponentially in $\xi$. In particular $D^2$ and $s$ are integrable in slow time by (13).

To bound the length, set $z=\sqrt{s}$ and regard $H$ as the function

$$
 H_i(x,z)=\frac{\lambda+J_i(x,z^2)}{z^2}+A z^2
$$

on the current relatively open face sphere times $0<z<z_0$. These form a finite family of bounded **domains** with definable smooth functions. Formula (1) applies without extending this quotient at $z=0$. Its angular gradient is $-x_\xi$, and (12) gives

$$
 |\partial_z H_i|=\left|2(J_s-R)/z+2Az\right|\le C' z(1+D^2). \tag{14}
$$

In particular the radial gradient error is integrable in slow time, since $z$ decays exponentially and $D^2$ is integrable. Let $u=H-\lim H>0$, strictly positive by (13). Where $D\le1$, (1) and (14) imply $1\le C''p(u)(D+z)$. Where $D>1$ this bound follows from $p\ge1$. Combining with (13) yields

$$
 -\frac{d}{d\xi}P(u)\ge a p(u)(D^2+z^2)\ge a'(D+z).
$$

This is a single length estimate across all switches. For comparison, on $D\le1$ one can project onto $K_i=\ker(A_i-\lambda I)$: (11) and (6)–(7) give $\|(A_i-\lambda I)x\|=O(s)$, so the finite spectral gap gives $\|x-P_{K_i}x\|=O(s)$ and $K_i\ne0$ on a late tail there. For $y=P_{K_i}x/\|P_{K_i}x\|$, the space $K_i\cap y^\perp$ is perpendicular to $x$ and to $(A_i-qI)x$. Projecting $\dot x=2(A_i-qI)x-s\nabla_{\mathbb S(L_i)}B_i(x)+O(s^2)$ onto that space gives the projected slow velocity $-\nabla_{\mathbb S(K_i)} B_i(y)+O(s)$ by polynomial smoothness, even if $y$ leaves the face. Here $O(s)$ is integrable; on $D>1$ length is bounded by $\int D^2\,d\xi$. The quotient argument avoids differentiating a changing projection.

Thus $x\to x_*$ and $q(x_*)=\lambda>0$, so $F(x_*)\ne0$. Since $F(\theta)=sF(x)$ this finishes the unit-logit argument.

**Passage to the law.** In all cases each weight has a limit $B_{[\rho]}$, measurable for the chosen path family by taking integer-time limits. Exclude the union of the positive atoms of these finitely many real random variables, a countable set. For any other positive cutoff the key set stabilizes almost surely to $\{[\rho]:B_{[\rho]}\ge\varepsilon\}$. Bounded convergence of the indicators of its possible values proves (a). This argument applies to each fixed selection and its own exceptional set.

## 5. Positive-probability sets of initial conditions

All nonempty open sets here have strictly positive Gaussian measure for every $\tau>0$. An event on which a fixed key set eventually occurs gives a lower bound on its limiting mass by Fatou's lemma, whenever the law exists. This distinction also gives positive lower limits of probabilities at exceptional cutoffs.

### 5.1 The square: all subsets

The image of the local map $\Phi_\lambda$ in §2 contains a ball about zero. Every direction with nonzero centered logits and strict detector inequalities therefore gives an open set of initial conditions: scale the direction into this ball, use continuity and degree-zero homogeneity of the weights away from $F=0$, and take the preimage. On that set $F(z(0))\ne0$ in (4).

For the empty set take one neuron with constant $u=1$, $v=0$, $w^\circ\ne0$ and the others zero. The output is orthogonal to all the character tensors, so this works for every $\varepsilon>0$. For a nonempty set of classes let $T$ be their union as individual irreducibles, $D=|T|$. Use one neuron

$$
 u=v=\mathbf 1_{\{e\}},\qquad w=\sum_{\rho\in T}\chi_\rho .
$$

Conjugation closure makes $w$ real, and it is centered with $\|w\|^2=gD$. The squared norm of the hidden output is $16+2(g-1)=2g+14$. In pairing with $\psi_\rho$, the two terms depending on one input vanish and the product term gives $2g\,\mathbf 1_{\rho\in T}$ by orthogonality and inversion. Thus for selected classes

$$
 b_{[\rho]}^2=\frac{4|[\rho]|}{g^2(2g+14)D},
$$

and the other weights vanish. All subsets have positive limiting mass at nonexceptional cutoffs

$$
 0<\varepsilon<\frac{2}{g\sqrt{2g+14}\sqrt{|\mathrm{Irr}(G)|-1}} .
$$

### 5.2 ReLU: subgroup basins for every decay

If all entries of all $u_i,v_i$ are negative the trajectory is pure decay and $F=0$ forever. This event has probability $2^{-2mg}$. More generally put neurons $2,\ldots,m$ in that orthant; their parameters undergo pure decay independently of the first neuron. The strict signs persist since the exponential coordinates cannot reach zero at a finite time. We now work with one neuron.

For any proper subgroup $H<G$ put $h=|H|$, $k=g/h$, $a_0=1/(2\sqrt g)$, $b_0=k/\sqrt{2g(k-1)}$ and define a direction $x_H=(u_H,v_H,w_H)$ by

$$
 u_H=v_H=a_0(2\mathbf1_H-1),\qquad w_H=b_0(\mathbf1_H-1/k).
$$

Each of the two blocks $(u_H,v_H)$ and $w_H$ has squared norm $1/2$. The hidden output is $2a_0\mathbf1_{H\times H}$. Thus

$$
 q_H=q(x_H)=\frac{\sqrt{k-1}}{\sqrt2\,g k^2},\qquad
 b_{[\rho]}(x_H)^2=\frac{|[\rho]|\,(\dim V_\rho^H)^2}{k^2(k-1)} . \tag{15}
$$

Indeed the constant term in $w_H$ pairs to zero; for $a,b\in H$, $ab c^{-1}$ ranges over $H$ as $c$ does. The absolute pairing is $2a_0 b_0 h^3\dim V_\rho^H$ by the trace of the averaging projection $h^{-1}\sum_{c\in H}\rho(c)$. The squared logit norm is $(2a_0)^2 h^2 b_0^2 h(1-1/k)$. This gives (15). Write $S(H)=\{[\rho]:\dim V_\rho^H>0\}$, nonempty since the permutation action on the $k$ cosets has a nonconstant constituent with $H$-fixed vectors (equivalently sum $d_\rho\dim V_\rho^H=k$ using the regular character). Take $0<\varepsilon<\min_{[\rho]\in S(H)} b_{[\rho]}(x_H)$, so the key set is constant in a neighborhood of this direction.

**A common local estimate.** For $r\ge0$ define the score

$$
 C_r(y)=-D\ell(F(r x_H))[F(y)],\qquad M=2a_0 b_0 r^2,\qquad \eta=\frac{k}{e^M+k-1} .
$$

We show that $C_r$ on the unit sphere has a strict local maximum at $x_H$, with value $\eta q_H$. At $r=0$ this is $q$. On $H\times H$ the softmax is uniform within each of $H,H^c$, with total mass $(k-1)/(e^M+k-1)$ outside $H$. Off $H\times H$ it is uniform on $G$. For each fixed $a\in H$, the average target as $b$ ranges over $H$ is uniform on $H$, and likewise with $a,b$ interchanged. Thus the average target minus softmax on each such row or column equals $\eta$ times the corresponding difference at $r=0$.

The tied pairs are $\mathcal Z=(H\times H^c)\cup(H^c\times H)$. Near $x_H$ every other sign is fixed. Let $T$ be the subspace where $u(a)+v(b)=0$ on $\mathcal Z$. Make a quadratic extension $L_r$ by replacing the tied ReLUs by their arguments times $p=\eta(k-1)/k\in(0,1)$. This common slope is a legitimate convex combination of neighboring chamber gradients: a uniform small upward or downward shift of $u$ resolves all ties together. The contribution of $H\times H$ to $C_r$ is $\eta$ times its contribution to $q$ for *any* parameters near the direction, since the multiplier $u(a)+v(b)$ splits into a row term and a column term. The tied terms of the extension have the same scaling, so $L_r=\eta L_0$ as forms. Also, in a sufficiently small neighborhood of $x_H$,

$$
 C_r(y)\le L_r(y)-c_r\,\operatorname{dist}(y,T),\qquad c_r>0 . \tag{16}
$$

In fact $w^\circ(ab)$ on every tie is near $-b_0/k$ and $t_+-pt\ge\min(p,1-p)|t|$. The sum of the absolute gate values on $\mathcal Z$ controls distance to their common kernel by compactness of the unit sphere in $T^\perp$.

For clarity, $\nabla L_0(x_H)=2q_Hx_H$: each row derivative multiplied by $g^2$ equals $h b_0(k-1)/k-(g-h)b_0(k-1)/k^2$ on $H$ and $-h b_0(k-1)/k^2$ outside, giving opposite values as required. Columns agree. The corresponding output derivative multiplied by $g^2$ is $2a_0 h(\mathbf1_H-1/k)$. Further, $L_0(d)\le0$ for $d=(U,V,W)\in T\cap x_H^\perp$. Indeed $U,V$ take respective constants $A,B$ on $H$ and $-B,-A$ outside. Orthogonality gives

$$
 b_0\sum_{H} W^\circ=-a_0 g(A+B),\qquad
 g^2 L_0(d)=h(A+B)\sum_H W^\circ\le0 .
$$

Consequently for $y\in T$ the orthogonal decomposition along $x_H$ gives $L_r(y)\le\eta q_H\|y\|^2-\eta q_H\|P_{x_H^\perp} y\|^2$. For arbitrary unit $y$ near $x_H$, write $y=t+n$ with $t\in T,n\in T^\perp$. The mixed term in $L_r$ between $x_H$ and $n$ vanishes by the gradient identity, so $L_r(y)-L_r(t)=O((\|t-x_H\|+\|n\|)\|n\|)$. Shrink the neighborhood to absorb this into half the penalty in (16). This proves strictness, including all transverse directions.

**Trapping for $\lambda\ge q_H$.** Take a small closed spherical cap about $x_H$ with constant key set, $q\le q_H$, and $q\le q_H-\alpha$ on its boundary for some $\alpha>0$. Convexity gives $\delta\ge\lambda-q\ge0$ inside. Equations (6) hold locally for any nonzero trajectory, so $s$ and $\delta$ are nonincreasing while in the cap. An initial direction in its interior with $\delta(0)<\lambda-q_H+\alpha$ cannot reach its boundary. These initial conditions form a nonempty open set by (7) at small positive radii.

**Trapping for $0<\lambda<q_H$.** Choose $r>0$ by $2a_0 b_0 r^2=\log(1+k(q_H/\lambda-1))$, giving $\eta q_H=\lambda$. Convexity at $F(r x_H)$ yields

$$
 E(y)-E(r x_H)\ge \lambda\|y\|^2-C_r(y)
$$

since the right side vanishes at $r x_H$. By homogeneity and the strict maximum this is positive near $r x_H$ off its ray. At other points of the ray the centered logits differ, so strict convexity makes the inequality strict there. Thus $r x_H$ is a strict local minimum. Take a closed ball about it small enough for the same key set and strict minimum. The energy on the boundary has a positive gap; the open part of the ball below that boundary minimum is invariant by (2).

In both regimes every selected trajectory from the constructed open set has $K_\varepsilon=S(H)$ for all $t\ge0$. With $H=\{e\}$, $\dim V_\rho^H=d_\rho$, so $\varepsilon<1/(g\sqrt{g-1})$ suffices for the full set. Together with §5.1 and the empty-set events this proves (b). In fact at any positive cutoff at which the limiting law exists, a nonempty point mass is excluded by the empty-set event.

### 5.3 Examples

For $S_3$, $H=A_3,S_2,\{e\}$ yield respectively sign, standard, and both. With the inactive event, all four subsets have positive limiting mass at every nonexceptional $0<\varepsilon<1/(6\sqrt5)$ for ReLU.

For $S_5$ write $s$ for sign, $v$ for standard, $a$ for the complement of $1\oplus v$ in the permutation action on two-element subsets, and $d=\bigwedge^2v$. Juxtaposition with $s$ denotes twisting by sign. These are the six nontrivial irreducibles $s,v,vs,a,as,d$ of dimensions $1,4,4,5,5,6$. One can check the list by the character inner products: for $f$ fixed points and $t$ two-cycles, the three characters $v,a,d$ have values $f-1,\binom f2+t-f,((f-1)^2-(f+2t-1))/2$. Averaging over each subgroup gives (15):

| Subgroup | Index | $S(H)$ | Minimum positive weight |
|:---|---:|:---|---:|
| $A_5$ | 2 | $s$ | 0.50000 |
| $S_4$ | 5 | $v$ | 0.10000 |
| $F_{20}$ | 6 | $as$ | 0.07454 |
| $A_4$ | 10 | $s,v,vs$ | 0.03333 |
| $S_3\times S_2$ | 10 | $v,a$ | 0.03333 |
| $D_{10}$ | 12 | $s,a,as$ | 0.02513 |
| $S_3$ | 20 | $v,a,d$ | 0.01147 |
| $\{e\}$ | 120 | all six | 0.00076 |

The last column is rounded. Here $F_{20}$ is the affine group on five points and $D_{10}$ uses slopes $\pm1$; the other permutation subgroups act on the indicated blocks. Thus there are nine distinct sets including the empty set at sufficiently small generic cutoffs. At $1/200$ the first seven rows and the inactive event give eight positive probability lower bounds at every finite time.

## 6. Width-one bounds and the finite law

At width one write $F=z\otimes w^\circ$ with $z_{ab}=\sigma(u(a)+v(b))$. Suppose $F\ne0$. For either activation the pairing of any such unit product with $\psi_\rho/g^{3/2}$ is at most $1/d_\rho$ in absolute value. Indeed

$$
 \chi_\rho(abc^{-1})=\sum_{j,k}\rho(ab)_{jk}\overline{\rho(c)_{jk}} .
$$

By matrix-coefficient orthogonality the two lists are orthogonal with respective norms $g/\sqrt{d_\rho}$ and $\sqrt{g/d_\rho}$. Normalizing gives a matrix of operator norm $1/d_\rho$ in the input-versus-answer flattening. This bounds $b_{[\rho]}$ by $\sqrt{|[\rho]|}/d_\rho$.

**Square activation.** A stronger bound is

$$
 b_{[\rho]}^2\le\frac{|[\rho]|}{2d_\rho^3}. \tag{17}
$$

Put $U=u^\circ,V=v^\circ,W=w^\circ$. The hidden matrix $z$ splits orthogonally into $2U\otimes V$ and an additive matrix $R$ (a row plus a column term). The sum of entries of $R$ is at least $g(\|U\|^2+\|V\|^2)$ by expanding with the constant $\bar u+\bar v$. Cauchy–Schwarz thus gives $\|R\|^2\ge4\|U\|^2\|V\|^2$, hence $\|z\|^2\ge8\|U\|^2\|V\|^2$. The additive part pairs to zero. Put $\widehat l=\sum_{a} l(a)\overline{\rho(a)}$; the pairing is $2\operatorname{tr}(\widehat U\widehat V\widehat W^*)$. Its modulus is at most $2\|\widehat U\|_F\|\widehat V\|_F\|\widehat W\|_F$, with $\|\widehat l\|_F^2\le(g/d_\rho)\|l\|^2$ by Plancherel. Divide the square by $g^3\|z\|^2\|W\|^2$ and sum over the class. The zero-logit convention covers the omitted case.

The single-character constant in (17) is attained in every dimension $d$: take the group of all signed permutation matrices on $\mathbb R^d$ in its defining representation. It is irreducible over $\mathbb C$ since independent sign changes give the coordinate projections by averaging and permutations act transitively. Take $e$ the first coordinate vector and $b$ the unit all-ones direction, and use the three functions $\sqrt d\,p^\top\rho(\cdot)q$ for $(p,q)=(e,b),(b,e),(e,e)$, respectively. All are centered with squared norm $g$; the first two take values $\pm1$. The Fourier matrices are $(g/\sqrt d)pq^\top$ by orthogonality. Thus both the hidden norm bound and the trace bound are equalities.

**Application to $\mathrm{SL}_2(\mathbb F_q)$, $q=2^j$.** Every element is conjugate to its inverse in this group. A nonscalar two-by-two matrix and its inverse have the same trace and determinant and both have cyclic bases, so are conjugate over $\mathrm{GL}_2$. Multiply the conjugator by a scalar to make its determinant one, using bijectivity of squaring. A scalar element is its own inverse. Hence all characters are real valued. A nontrivial irreducible representation has degree at least $q-1$: the upper unitriangular subgroup $U\cong(\mathbb F_q,+)$ cannot act trivially since its conjugates generate the group (upper and lower elementary matrices suffice by elimination). The diagonal matrices act on $U$ by all nonzero scalings. The orbit of a nontrivial additive character has size $q-1$, since invariance under a scalar $a\ne1$ would make the character trivial on $(a-1)\mathbb F_q$. All these distinct weights must occur upon restriction to $U$.

The order is $q(q^2-1)$ by choosing a nonzero first column and a determinant-one second column; upper and lower elementary matrices need not commute. For $q=32$ this gives a nonabelian group of order $32{,}736$, and (17) gives

$$
 b_{[\rho]}^2\le 1/(2\cdot31^3)=1/59582<1/40000.
$$

For $q=256$ the order is $16{,}776{,}960$, and the two-activation bound gives $b_{[\rho]}\le1/255<1/200$. Thus the laws in (c) follow pointwise for all parameters, in fact for every $\lambda,\tau>0$.

**Other cutoffs.** For a nontrivial sign character $\chi$ and ReLU, pair the two cosets of $\ker\chi$ in each input. Each two-by-two block $z_{ij}=(u_i+v_j)_+$ has $(z_{11}+z_{22}-z_{12}-z_{21})^2\le\sum z_{ij}^2$: order the rows by $u$ and subtract the two nonnegative column differences, each bounded by the corresponding larger entry. Cauchy–Schwarz over the $g^2/4$ blocks and against $\chi(c)$ gives $b_\chi\le1/2$, attained by (15). Thus on $S_3$ the maximum over classes and parameters is $1/2$ for ReLU (the standard class uses the rank bound) and $1/\sqrt2$ for the square by (17) with $u=v=w=\chi$ attaining the latter. On $A_5$ the real character table has degrees $1,3,3,4,5$, so (17) gives the square upper bound $1/(3\sqrt6)$. Above each bound the corresponding law is $\delta_\emptyset$.

## 7. Additional regimes

### 7.1 Sufficient decay for collapse

**Square.** At a nonzero critical point, (3) gives $2\lambda\|\theta\|^2\le3\log g$. Indeed $-D\ell(F)[F]$ is bounded above by the mean softmax entropy, since the correct logit is at most row log-sum-exp. Also $\|p-e_{ab}\|\le\sqrt2$ for any row softmax $p$. With $X_i=\|u_i\|^2+\|v_i\|^2$ and $Y_i=\|w_i\|^2$,

$$
 -D\ell(F)[F]\le g^{-2}\sum_i 2gX_i\sqrt{2Y_i}\le\frac{4\sqrt2}{3\sqrt3 g}\|\theta\|^3,
$$

using $\sum_{a,b}(u_i(a)+v_i(b))^2\le2g X_i$, $27X_i^2Y_i\le4(X_i+Y_i)^3$ and the norm inequality for the sum of cubes. Thus $\|\theta\|^2\ge3g^2\lambda^2/8$ and $\lambda^3\le4\log(g)/g^2$. For

$$
 \lambda>\Lambda_2=(4\log(g)/g^2)^{1/3}
$$

all parameters converge to zero. The image of the initial Gaussian by $\Phi_\lambda$ is absolutely continuous by §2. The silent set is null since $\|F\|^2$ is a nonzero polynomial. For each $\varepsilon>0$ the equation $b_{[\rho]}=\varepsilon$ away from silence is also a polynomial zero set on clearing the denominator, with polynomial nonzero by the empty-set witness in §5.1. Thus the limiting weights have no positive atoms and **every** positive cutoff works here.

**ReLU.** For one neuron let $Z_{ab}=(u(a)+v(b))_+$ and let $Z_{\rm dc}$ subtract both marginal means and add the grand mean. Sorting the $2g$ numbers $u(a),-v(b)$ gives breakpoints $t_i$ and lengths $\Delta_i=t_{i+1}-t_i$. Put $A_i=\mathbf1_{u>t_i}$, $B_i=\mathbf1_{-v\le t_i}$. Counting intervals in $[-v(b),u(a))$ gives $Z=\sum_i\Delta_i A_i\otimes B_i$, with $\sum_i\Delta_i A_i^\circ=u^\circ$ and $\sum_i\Delta_i B_i^\circ=v^\circ$. Each family is nested, hence its pairwise covariances under uniform measure belong to $[0,1/4]$ (for nested events of probabilities $p\le q$ the covariance is $p(1-q)$). For the two covariances $a,b$ at each pair of indices, $ab\le(a+b)/8$. Expanding the squared norm of $\sum_i\Delta_i A_i^\circ\otimes B_i^\circ$ therefore gives

$$
 \|Z_{\rm dc}\|^2\le(g/8)(\|u^\circ\|^2+\|v^\circ\|^2).
$$

The matrix $w^\circ(ab)$ is double-centered with squared norm $g\|w^\circ\|^2$. Applying Cauchy–Schwarz and $2ab\le a^2+b^2$ and summing neurons gives

$$
 |q(\theta)|\le \Lambda_R\|\theta\|^2,\qquad \Lambda_R=1/(4\sqrt2\,g).
$$

Equality occurs for (15) at index two. Since $D\ell(F)[F]\ge D\ell(0)[F]=-q(\theta)$ by convexity, (3) implies exponential norm decay at rate at least $2(\lambda-\Lambda_R)$ when $\lambda>\Lambda_R$. The origin is then the unique critical point. For groups with an index-two subgroup the positive-radius minimum in §5.2 exists below $\Lambda_R$.

### 7.2 An iterated Gaussian limit for the square

Fix $g>1$ and $\lambda>\Lambda_2$. First take the infinite-time law, then $\tau\downarrow0$ at each fixed $m$, then $m\to\infty$. The ordering matters. Near zero, (4) gives $\|\Phi_\lambda(y)-y\|\le C\|y\|^2/\lambda$ for small $y$: integrate $\|z'\|\le C\|z\|^2/\lambda$ on $[0,1]$, which keeps $\|z\|\le2\|y\|$ for sufficiently small data. Thus $\Phi_\lambda(\tau Z)/\tau\to Z$ for a standard Gaussian vector $Z$; almost surely the squared-activation detector is continuous there at each fixed positive cutoff by the polynomial argument in §7.1.

At fixed $g,m,\lambda$ this also gives an $O_{g,m,\lambda}(\tau)$ total variation bound. To see it, the scaled inverse $U(x)=\Phi_\lambda^{-1}(\tau x)/\tau$ on $\|x\|<r/\tau$ satisfies $U=x+O(\tau\|x\|^2)$ and $DU=I+O(\tau\|x\|)$ by analyticity. Choose fixed $r$ small enough that the segment from $x$ to $U(x)$ has norm at least $\|x\|/2$ throughout. The Gaussian density difference after change of variables, including the Jacobian, is bounded there by $C\tau(\|x\|+\|x\|^3)e^{-\|x\|^2/8}$. Outside, both probability tails are exponentially small in $1/\tau^2$ by continuity at zero and Gaussian tails. Applying the detector cannot increase total variation.

A standard Gaussian neuron's centered logit has mean zero and covariance $M\otimes(I-\mathbf1\mathbf1^\top/g)$. The Gaussian fourth-moment formula gives

$$
 M_{ab,a'b'}=4+2\mathbf1_{a=a'}+2\mathbf1_{b=b'}+4\mathbf1_{a=a'}\mathbf1_{b=b'} .
$$

On constants, centered one-input effects, and double-centered matrices the eigenvalues are respectively $4(g^2+g+1),2g+4,4$ with multiplicities $1,2(g-1),(g-1)^2$. Every nontrivial character tensor is centered in all three coordinates. In the real space, each conjugation class spans $|[\rho]|$ orthogonal directions after taking normalized real and imaginary parts as appropriate. All such directions lie in the eigenvalue-four space. Apply the fixed-dimensional multivariate central limit theorem to $m^{-1/2}F(Z)$, a sum of independent centered neuron outputs with this covariance after scaling. Orthogonal Gaussian projections and cancellation of the factor four give the limiting joint law

$$
 b_{[\rho]}^2\ \overset{d}{=}\ \frac{Y_{[\rho]}}{\sum_C Y_C+W},\qquad
 Y_C\sim\chi^2_{|C|},\qquad
 W\ \overset{d}{=}\ \chi^2_{(g-1)^3-K}+\frac{g+2}{2}\chi^2_{2(g-1)^2}+(g^2+g+1)\chi^2_{g-1},
$$

where $K=|\mathrm{Irr}(G)|-1$, all chi-squares on the right are independent and zero degrees of freedom means zero. The denominator is positive almost surely and every positive cutoff is a continuity point for thresholding. This formula is an iterated limit; the laws in §6 are finite-parameter identities.

## 8. Verification scope

`MAIS_O05.lean` checks 27 named theorems and their supporting lemmas. These include the matrix trace and hidden norm inequalities for (17), the characteristic-two conjugator, numerical cutoff comparisons, the subgroup identities behind (15)–(16), the scalar radial identity, step-covariance and collapse implications, and the covariance eigenvalue calculations. The trace theorem takes the Plancherel bounds as inputs. The analytic arguments, including the switched tensor lemma, the resonant length estimate and the passage to laws, are given in this note.

`verify_o05.py` checks an inverse conjugator for every one of the 504 elements of $\mathrm{SL}_2(\mathbb F_8)$, verifies the eight nonempty $S_5$ rows, samples the $S_3$ Gaussian limit and measures detector drift for five forward Euler runs. For $S_3$ the nuisance term is $\chi^2_{123}+4\chi^2_{50}+43\chi^2_5$. At cutoff $1/200$, 200,000 seeded samples give frequencies near 0.009, 0.082, 0.084 and 0.825 for empty, sign, standard and both. The two singleton probabilities agree in the limit law by exchangeability. See the README for reproduction commands.
