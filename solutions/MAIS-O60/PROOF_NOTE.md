# MAIS-O60 · An open chamber with every gate active and no frequency alignment

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Answer: no.** For every integer $p\ge5$ there is an open set of positive Gaussian probability on which the trajectory is unique, all $p^2$ gates stay strictly active forever, the weights converge to a finite nonzero point, and even the first table of its direction stays outside every constant-plus-one-frequency space. The counterexample works for every measurable selection.

[Memana's resolution](https://arxiv.org/abs/2608.04451) established the negative answer by different mechanisms, including death and unbounded single-entry memorization. This proof uses an entirely smooth, bounded branch. It also gives a four-entry test that excludes arbitrary real frequencies, without projecting onto a Fourier basis.

## 1. Flow on the chamber

Write $u,v,w:C_p\to\mathbb R$ for the three tables. The loss is the average of $\log\sum_c e^{h_{ab}w_c}-h_{ab}w_{a+b}$, with $h_{ab}=\max(u_a+v_b,0)$. Put
$$
 q_s(c)=\frac{e^{s w_c}}{\sum_i e^{s w_i}},\quad m(s)=\sum_c q_s(c)w_c,\quad g_{ab}=w_{a+b}-m(h_{ab}).
$$
Where all gates are positive, differentiation gives
$$
 p^2\dot u_a=\sum_b g_{ab},\qquad p^2\dot v_b=\sum_a g_{ab},\qquad
 p^2\dot w_c=\sum_{a,b} h_{ab}([c=a+b]-q_{h_{ab}}(c)).
$$
On this open set the Clarke inclusion has a single continuous right-hand side. Absolutely continuous solutions satisfy the displayed equations pointwise in its interior by the fundamental theorem of calculus. The vector field is smooth there.

For $s\ge0$, $m(s)\ge\bar w$. Indeed the pairwise products $(q_s(c)-q_s(i))(w_c-w_i)$ are nonnegative; sum over both indices. Each row and column of the addition table is a permutation, so **every** $\dot u_a,\dot v_b$ is nonpositive. Multiplying the last equation by $w_c$ and summing gives
$$
 E'=2\sum_a u_a\dot u_a+2\sum_b v_b\dot v_b,\qquad E=\sum_c w_c^2.
$$
While all $u_a,v_b>1$, this implies $E'\le0$, $E'\le\dot u_a$ and $E'\le\dot v_b$ for each entry.

## 2. A forward-invariant region

Use the following open set of initial states:
$$
 \min_a u_a>2,\quad\min_b v_b>2,\quad E<1,\quad u_0>16,\quad u_1,u_2,u_3<4.\tag{1}
$$
It contains $u_0=17$, all other input entries equal to $3$, and $w=0$. Independent standard Gaussian coordinates assign it positive mass. For example, putting $P(a,b)=\Pr(a<Z<b)$ for standard normal $Z$, a lower bound is $P(16,18)P(2,4)^{2p-1}P(-1/\sqrt p,1/\sqrt p)^p$. Conditioning on activity can increase this bound.

Up to a putative first exit through an input entry equal to $1$, each input entry $z$ satisfies
$$
 z(0)-1< z(0)-E(0)+E(t)\le z(t)\le z(0).
$$
This contradicts the exit. The trajectory stays in a compact subset of the smooth chamber: inputs are bounded between their initial values minus one and their initial values, and $E(t)\le E(0)$. Local ODE existence, uniqueness and continuation therefore give a unique global trajectory. All inputs converge by monotonicity.

The output table converges as well. Its mean is conserved. With $V=\sum_c(w_c-\bar w)^2$ we have $V'=E'$. For $0\le s\le2$, $|w_c|<1$ gives $q_s(c)\ge e^{-4}/p$ and
$$
 m'(s)=\sum_c q_s(c)(w_c-m(s))^2\ge e^{-4} V/p.
$$
Here the arithmetic mean minimizes the unweighted sum of squares. For larger $s$, $m'(s)\ge0$. Every $h_{ab}>2$, so $m(h_{ab})-\bar w\ge 2e^{-4}V/p$. Since $\sum_{a,b}h_{ab}(w_{a+b}-\bar w)=0$ by row and column sums, $V'\le-8e^{-4}V/p$. Thus $w\to\bar w(0)\mathbf1$ exponentially. The limit lies inside the active chamber.

## 3. A four-entry obstruction

For $f(k)=d+A\cos(kt)+B\sin(kt)$ with **any** real $t$,
$$
 f(0)-f(3)=(1+2\cos t)(f(1)-f(2)).
$$
Hence $T(f):=f(0)-f(3)-3|f(1)-f(2)|\le0$. If four entries are within $\eta$ of such a wave, $T\le8\eta$.

On (1), forever $u_0>15$, $u_3<4$ and $|u_1-u_2|<3$. The full Euclidean norm $R$ is positive and nonincreasing. Consequently $T(u/R)\ge1/R(0)>0$ at every time and in any directional limit. Purity for every $\delta>0$ gives a wave approximant to the first table with squared residual at most $\delta$ times the combined centered energy: add the mean back to the isotypic projection. Each of the four errors then tends to zero. The test rules this out, including for a frequency chosen anew at each tolerance.

The positive-mass set (1) lies in the conditioning event. On it the direction converges and fails the asserted purity for every choice of trajectory. This refutes the conjunction in [MAIS-O60](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O60.md). Primality was unnecessary.

## Formal scope

`AllActive.lean` proves the negative answer directly, without requiring the extra convergence assertion in §2. It imposes the smooth equations whenever the path is all-active, and continuity globally; it makes no choice at kinks. `invariant` and `uniform_test` cover all times. `Spectral` permits arbitrary real frequencies and any finite energy bound, a relaxation of the necessary spectral condition. `refutation` rules out almost-sure success under the product Gaussian for every trajectory selection satisfying the equations almost everywhere in initialization. The differentiation of the loss, the identification of Clarke paths with classical paths on a smooth open set, and the additional ODE convergence argument are given above.
