# MAIS-O29: the bits spent finding a switching surface

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

A cold Boltzmann agent answers two rather different kinds of questions. Far from indifference it gives a reliable comparison. Close to indifference it gives local statistical information. The distinction matters even to constant-factor rates: a query that delivers nearly one bit about *where* to look has little entropy left to buy local precision.

We solve [MAIS-O29](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O29.md) on every fixed nonempty margin class, including the boundary $\lambda=1/3$. The bounds are uniform over $N\ge1$ and $0<\beta<\infty$. Constants may depend on the known skeleton and margin. All logarithms measuring bits are base two.

## 1. Results

The skeleton has $m$ binary chance variables $\mathbf C$, observable set $\mathbf O$, utility parents $\mathbf Z$, and known gap $g(z)=u(1,z)-u(0,z)$ with utilities in $[0,1]$. A model consists of a DAG and its conditional tables. The margins are those of [A2, §§2–3](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/agendas/A2/MAIS-A2.tex):

* $0<\lambda<1/2$; every table probability belongs to $[\lambda,1-\lambda]$.
* $|g|\ge\lambda$; both signs occur on every full observation slice. Every utility parent changes $g$ by at least $\lambda$ in some context.
* Every edge changes a row probability by at least $\lambda$ in some context. Every variable is in $\mathbf O\cup\mathbf Z$ or an ancestor of it, and $\mathbf O\ne\mathbf C$.

Put $B=\mathbf C\setminus(\mathbf O\cup\mathbf Z)$. A hidden utility parent is in $\mathbf Z\setminus\mathbf O$; at least one exists by the sign condition. A flat context for such a parent fixes the other utility parents so that its two gap values agree.

**Collision test.** The map to Boltzmann behavior fails to be injective exactly when $\lambda\le1/3$ and either

1. $B\ne\varnothing$ and $m\ge3$, or
2. $B=\varnothing$ and some hidden utility parent has a flat context.

In these cases two different graphs have identical behavior. Both risks are between $1/2$ and $1$ for every budget and temperature. Every design is rate-optimal there.

**Dimension.** In the remaining cases let $d$ be the maximum over feasible graphs of the sum over vertices of the following row counts, with $k$ the indegree:

```math
r(k)=\begin{cases}
2^k-k-1 & \lambda=1/3,\ k>0,\\
2^k & \text{otherwise}.
\end{cases}
```

There is always a root, so $d\ge1$. Section 3 shows why the boundary correction is necessary.

**Adaptive rate.** Loss is 1 for a wrong graph and otherwise maximum absolute table error. For $b=\max(1,\beta)$ and $L=d\log_2 b$, the minimax expected loss satisfies

```math
\boxed{\displaystyle R_{\rm ad}(N,\beta)\asymp
\min\left\{1,\ \max\left\{2^{-N/d},\ \frac{1}{\beta\sqrt{1+(N-L)_+}}\right\}\right\}.} \tag{1}
```

For $\beta\ge1$, the rate is $2^{-N/d}$ up to $L$ queries and $1/(\beta\sqrt{1+N-L})$ thereafter, up to constants. For example at $N=\lceil L\rceil$, the risk is of order $1/\beta$, larger than $1/(\beta\sqrt N)$ by a factor of order $\sqrt{\log\beta}$ as $\beta$ grows. Taking the maximum of the noiseless and ordinary parametric bounds would miss an unbounded factor.

**Fixed design.** For queries chosen before seeing any responses, even allowing arbitrary joint randomization,

```math
\boxed{\displaystyle R_{\rm fixed}(N,\beta)\asymp
\min\left\{1,\ \max\left\{\frac1N,\ \frac{1}{\sqrt{N\min(\beta^2,\beta)}}\right\}\right\}.} \tag{2}
```

A rate-optimal distribution is explicit: choose uniformly from the scalar experiments of §2, then uniformly from the $\lceil b\rceil$ midpoint thresholds in $[0,1]$, and use the corresponding anchored mixture. Draw independently with replacement. Section 4 gives the estimator and rational-weight implementation. For fixed $\beta$ the rate in both designs is $N^{-1/2}$, with $1/\beta$ deterioration as $\beta\downarrow0$ up to saturation. At high inverse temperature, fixed design reaches $1/N$ and adaptive design reaches $2^{-N/d}$.

[Issue #24](https://github.com/Math-for-AI-Safety/MAIS/issues/24) proved the negative answer at one skeleton by transferring the collision in [#6](https://github.com/Math-for-AI-Safety/MAIS/issues/6). We use the wider gap constructions of [#98, N1–N2](https://github.com/Math-for-AI-Safety/MAIS/issues/98), checking observation denominators as well. The joint rates and the optimal-rate design require additional arguments.

## 2. From interventions to scalar experiments

A profile applies identity, flip or either constant to the output of each binary mechanism. Descendants use the resulting values. A query mixes profiles, chooses a subset of observations to reveal, and specifies a value $w$ on that subset. On this slice let $D$ be its probability and $A$ the sum of probability times $g$. The sampled action has mean $s(\beta A/D)$, with $s(v)=1/(1+e^{-v})$, or $1/2$ if $D=0$. Each draw uses fresh randomness. Both $A$ and $D$ are linear in mixture weights.

**The two collisions.** In case 1 choose $X\in B$, hidden utility parent $Y$, and any third variable $W$. Give $Y$ the parents $B\cup\{W\}$ and probability $1-\lambda$ if all are 1, $\lambda$ otherwise. In one graph $X$ is a root of probability $\lambda$; in the other it has parent $W$, with probability $1-\lambda$ at $W=0$ and $\lambda$ at $W=1$. All other variables are independent fair roots. Conditional on final $W=0$, $X$ has no effect on $Y$; at $W=1$ its law agrees. This holds under each profile, including flips. As $X$ is outside observations and utility, the joint law on $\mathbf O\cup\mathbf Z$ agrees.

In case 2 take a hidden parent $Y$ with a flat context. Compare a root $Y$ of probability $\lambda$ with $Y$ having every other utility parent as parent, using $1-\lambda$ in that context and $\lambda$ elsewhere. There is another utility parent by the sensitivity margin. Use independent fair roots elsewhere. After every profile the other variables have the same law. Where the law of $Y$ can differ, $g$ ignores it and observations exclude it. Thus $A$ and $D$ agree in both constructions for every profile and hence every mixture. All arrows have strength $1-2\lambda\ge\lambda$ and the ancestry condition holds. Identical transcript laws and disjoint correct-graph events give the risk lower bound.

**Scalar coordinates outside the collisions.** The following is a fixed finite list indexed without knowing the graph. Each scalar $x$ has a profile and slice with

```math
 A=a+c x,\qquad D=v+w_0 x,\qquad c\ne0, \tag{3}
```

with known coefficients; $D$ is either 1 or $x$. Here $w_0$ is a coefficient, not the observed value.

* If $B=\varnothing$ and $\lambda\le1/3$, pin every variable except $X$ to any context and let $x$ be the probability of $X=1$. For observed $X$ use the single visible value $X=1$: $A=g_1 x$ with $|g_1|\ge\lambda$. For hidden $X$ use the empty mask: $A=g_0+(g_1-g_0)x$, with nonzero slope by the collision test. Take all variables and contexts. These extended tables repeat each row along nonparents.
* If $\lambda>1/3$, the table interval is too short for any arrow. Nonemptiness forces $B=\varnothing$. Use one context per root, choosing a nonflat one for each hidden root by sensitivity.
* If $B\ne\varnothing$ and $m=2$, the graph is forced: an unobserved root $X$ points to the hidden utility parent $Y$. Write $p=P(X=1)$, $t_i=P(Y=1\mid X=i)$. Use the empty mask, pin $X$ either way or leave both variables alone, and take $x=t_0,t_1,t=(1-p)t_0+p t_1$, respectively. All have a nonzero common slope. Since $|t_1-t_0|\ge\lambda$, the inverse for $p$ is Lipschitz on this set: subtracting the mixture equations gives $|p-p'|\le 2\|x-x'\|_\infty/\lambda$ for the vector of three coordinates.

A missing edge in one graph forces extended-table distance at least $\lambda/2$ by comparing its witness pair in the other. On the same graph extended-table distance is exact table distance. Thus in every case model loss between two models is bounded by a fixed constant times scalar-vector distance. Given estimates, project onto the compact set of feasible vectors in maximum norm and return an attaining model. The triangle inequality costs a factor of at most two in vector error. There are finitely many possible datasets for each of the finite designs below.

**Calibrated thresholds.** On each slice there are hard profiles with $D=1$ and gaps of opposite sign of magnitude at least $\lambda$. Give the profile in (3) a fixed small weight $\rho>0$, say $\rho=\lambda/8$, and split the rest between the two hard profiles to cancel $\rho(a+c z)$ for any chosen $z\in[0,1]$. This is possible because $|a+c z|\le1$ throughout. Complement the answer if $c<0$. The resulting bit has mean

```math
 p_z(x)=s(\beta f_z(x)),\qquad
 f_z(x)=\frac{\rho|c|(x-z)}{D_*(x)},\qquad D_*(x)=1-\rho+\rho(v+w_0 x). \tag{4}
```

In particular $f_z'(x)=\rho|c|D_*(z)/D_*(x)^2$ is bounded above and below by positive constants uniformly in $x,z\in[0,1]$. These experiments prove injectivity for each $\beta>0$. A comparison with threshold $z$ errs with probability at most $\exp(-c_0\beta|x-z|)$ for a fixed $c_0>0$; at a tie either branch is valid. We use positive constants denoted $c_0,c_1,C,\ldots$ that may change between inequalities.

**Rational mixtures.** We first describe the ideal real weights. Every experiment we construct has $D\ge1-\rho$, including the ranking queries in §5. Moving the weights by $\eta$ in $\ell^1$ moves $A,D$ by at most $\eta$, hence the bit law by at most $C\beta\eta$ for $\eta\le1/4$. Couple ideal and rounded decision trees up to their first differing bit, using the same design randomization. Their expected losses differ by at most $CN\beta\eta$ for every model. For either target rate $r$ on the right of (1) or (2), take $\eta\le\min(1/4,r/[N(1+\beta)])$ and round to rational simplex points, retaining ideal labels for the estimator. This yields an admissible rate-optimal design and, by arbitrarily fine approximation, preserves the injectivity argument.

## 3. Why the dimension changes at the margin boundary

For $\lambda<1/3$ any feasible graph has a full-dimensional table box: give entries two values strictly inside the interval separated by more than $\lambda$, according to parity of the parent assignment, then perturb slightly. For $\lambda>1/3$ each root is free. At $\lambda=1/3$ each arrow witness must join opposite endpoints of the table interval. For a vertex with $k>0$ parents choose one witness edge per parent in the assignment cube. The $k$ edges lie along distinct axes and form a forest: any cycle would have to use some axis at least twice. Hence at least $k+1$ rows are endpoints. Conversely use the all-zero vertex and its $k$ neighbors, setting it at one endpoint and all neighbors at the other. The other rows vary in an open box independently. The choice can be made independently at each vertex. This proves both that a fixed graph contains a box in the stated number of free entries and that every vertex has at most $r(k)$ nonendpoint entries. Taking a maximizing graph yields a $d$-dimensional box with the other entries fixed.

## 4. Fixed design: matching upper and lower bounds

**Upper bound.** Choose each scalar experiment uniformly and use an independent uniform threshold from the $J=\lceil b\rceil$ midpoints. For one scalar let $I$ mark that its experiment was chosen, and let $Y$ denote the oriented answer. Use the zero crossing on $[0,1]$ of the decreasing estimating function

```math
 H(t)=\sum_{i=1}^N I_i(Y_i-p_{z_i}(t)),
```

clipping to the corresponding endpoint if there is no crossing and taking any point for an identically zero function. Terms with $I_i=0$ are set to zero. An error of at least $h$ on the upper side requires $H(x+h)\ge0$ when that point is in range. The lower side has the reversed inequality.

Write $a_0=\min(\beta,1)$. The average derivative $\mathbb E[I p_z'(t)]$ is between $c_0a_0$ and $C a_0$ uniformly on $[0,1]$. Indeed $p_z'=\beta f'_z p_z(1-p_z)$, and $p_z(1-p_z)$ is bounded below for $\beta|t-z|\le1$ and above by $e^{-c_0\beta|t-z|}$. For $\beta\ge1$ the nearest midpoint contributes $\gtrsim1/J$ before multiplying by $\beta$, and the exponential sum over midpoints is bounded by a geometric series since $\beta/J\ge1/2$. For $\beta\le1$ the single midpoint suffices. The same estimates give $\mathbb E[I p_z(x)(1-p_z(x))]\le C/b$.

At $t=x\pm h$ the signed mean per term therefore has magnitude at least $c_0 a_0 h$. Its second moment is at most $C(1/b+a_0 h)$: condition on the design, use the variance at $x$ and bound the squared mean shift by its absolute value. For completeness, center each signed term to obtain independent $Z_i$ with $|Z_i|\le2$ and $\mathbb E Z_i^2\le V=C(1/b+a_0h)$. For $0\le t\le1/2$, $e^{t Z_i}\le1+t Z_i+2t^2 Z_i^2$ by the power series. Thus $\Pr(\sum_i Z_i\ge Nu)\le\exp(N(2t^2V-tu))$. Take $u=c_0 a_0 h$, $t=\min(1/2,u/(4V))$. Applying this to each error direction yields

```math
 \Pr(|\widehat x-x|\ge h)\le 2\exp\{-c_0 N\min(b a_0^2 h^2,a_0 h)\}.
```

Integrate the Gaussian and exponential tails. For $\beta\ge1$ this gives $C[(N\beta)^{-1/2}+N^{-1}]$; for $\beta\le1$ it gives $C/(\beta\sqrt N)$. Cap at 1, sum over the fixed finite list and project as in §2.

**Lower bound.** Fix a graph and vary one root probability $t$ over a closed interval of positive length inside the table interval. Every fixed query has either a perpetually null observation or an action probability $p(t)=s(\beta F(t))$ with $F$ a ratio of affine functions: condition on the root's original draw before applying its map. The denominator is positive throughout if it is positive anywhere. The ratio is monotone, and $|F'|\le C$ uniformly even for rare observations. In fact each nonnegative state weight is a sum of terms proportional to $t$, $1-t$ or 1, so the absolute derivative of the numerator and of the denominator is at most $D/\lambda$ each and $|A|\le D$. Consequently

```math
 \int |p'|\le1,\qquad
 \int \frac{(p')^2}{p(1-p)}\le C\min(\beta^2,\beta). \tag{5}
```

The second bound follows both from the pointwise $C\beta^2$ bound and from $|p'|/[p(1-p)]\le C\beta$ times the first integral. Constant queries satisfy the same bounds.

Compare $t$ and $t+h$, averaging $t$ over a fixed inner subinterval and keeping $h$ within the available slack. For one bit the integrated total variation is at most $h$ by the first integral. The integrated squared Hellinger distance, in the convention $\|\sqrt P-\sqrt Q\|_2^2$, is at most $C h^2\min(\beta^2,\beta)$: the squared speed of $(\sqrt p,\sqrt{1-p})$ is one quarter of the Fisher integrand in (5), so apply Cauchy–Schwarz along each segment and integrate. Both distances used here, TV and **squared** Hellinger, are subadditive on products: couple each pair with mismatch probability equal to TV and apply a union bound; for the second assertion, $1-H^2/2=\sum_y\sqrt{P(y)Q(y)}$ multiplies, and $1-\prod(1-a_i)\le\sum a_i$ for $a_i\in[0,1]$. Condition on the entire prechosen design, then average, including its seed in the transcript. Thus the average TV is bounded by each of $CNh$ and $C\sqrt{Nh^2\min(\beta^2,\beta)}$, using TV at most Hellinger and Cauchy–Schwarz for the latter.

Take $h$ a small constant times the right side of (2). At least one bound makes average TV at most $1/2$. For some pair, distinguishing the closer parameter from the estimate incurs a sum of testing errors at least $1/2$, and a wrong decision costs at least $h/2$ in loss. This gives (2) for every nonadaptive design.

## 5. Adaptive upper bound: spend one bit per bisection

For $\beta\le1$ the fixed design suffices. Let $\beta\ge1$. We show how to get an initial error of order $2^{-k}$ in $C_*+dk$ queries for any integer $0\le k\le\log_2\beta$, where $C_*$ is a fixed integer. At full depth we will also need an exponential tail, uniform in $k$ and $\beta$. The constant work here is important: multiplying the number of bisections by a fixed factor would change (1).

**Bisection.** Starting from $[0,1]$, use one bit from (4) at each successive midpoint and keep the indicated half. If the final interval has distance greater than $h$ from $x$, some answered midpoint at distance greater than $h$ from $x$ went the wrong way: each endpoint is either original or was imposed by such a comparison on its side. All possible midpoints through depth $k$ lie on the grid of spacing $2^{-k}$, and none occurs twice along a path. The union bound over the entire grid, including the probability of reaching each question, gives

```math
 \Pr\{|\widetilde x-x|>2^{-k}+h\}\le
 \frac{2e^{-c_0\beta h}}{1-e^{-c_0\beta 2^{-k}}}\le C e^{-c_0\beta h}. \tag{6}
```

Here $\widetilde x$ is any point in the final interval. The bound is conditional on any past before this bisection starts. Nearby errors need no correction: the boundary they impose is itself a good approximation.

**Recognize the graph.** Use a fixed finite grid of thresholds on every scalar in §2. On the event that every incorrect comparison has distance at most a small fixed $\epsilon_0$ from its threshold, the largest threshold declared below $x$ (including 0 by default) approximates $x$ within mesh plus $\epsilon_0$. By §2 and projection, taking both sufficiently small determines the graph. The failure probability is $C e^{-c_0\beta}$. When the graph is forced, skip this step. If $B=\varnothing$ and $\lambda\ne1/3$, we can now bisect one representative for each actual table row, at most $d$ scalars, then fill in repeated rows.

**Find the free rows at $\lambda=1/3$.** Suppose first $B=\varnothing$. For a vertex of positive indegree $k'$ with true rows $x_i$, at most $r(k')$ have positive distance

```math
 \delta_i=\min(x_i-\lambda,1-\lambda-x_i)
```

to the endpoints. Choose a nearer endpoint for each row by one comparison to $1/2$, then compare the distances to the **chosen** endpoints. Select $r(k')$ rows of greatest such distance by repeatedly finding a maximum in a sequential tournament. Bisect the selected rows and assign the other rows their chosen endpoints. Each root is bisected as usual.

Here are details of how to compare two distances. Each chosen distance is $x_i-\lambda$ or $1-\lambda-x_i$. The desired difference is an affine function $q_0+q_i x_i+q_j x_j$ with $q_i,q_j\in\{1,-1\}$. The experiments for a given vertex use the same slice. Changing the local identity on that vertex to a flip replaces $x$ by $1-x$ in the numerator. Other variables are pinned. Thus each slope can be given the required sign. Give these two profiles weights $\tau/|c_i|,\tau/|c_j|$ using the slopes in (3). Split the remaining mass between the common hard anchors to attain constant term $\tau q_0$. A sufficiently small fixed $\tau>0$ works for the finite list, with total nonanchor weight at most $\rho$. The resulting bit errs with probability at most $e^{-\beta\tau|q_0+q_i x_i+q_j x_j|}$ since $D\le1$.

Except on an event of probability $C e^{-c_0\beta h}$, all mistakes in these finitely many comparisons have absolute comparison gap at most $h$. A chosen endpoint distance then lies in $[\delta_i,\delta_i+2h]$. A tournament on at most $q$ rows returns a distance within $(q-1)h$ of the largest, by induction along the tournament. Here $q=2^{k'}$. If a row of positive $\delta_i$ is left out, one selected row must have $\delta_j=0$, since there are at most $r(k')$ positive rows. At the selection of that row the omitted row was still competing. Thus every omitted row is assigned within $(q+2)h$ of its true value, also if its own $\delta_i=0$. This avoids a test for exact endpoint equality.

**The forced two-variable graph.** For $B\ne\varnothing$ in the injective case, use $t_0,t_1,t$ in §2. If $\lambda<1/3$, all three can be bisected since $d=3$. If $\lambda=1/3$, the two conditional rows are opposite endpoints; one midpoint comparison determines their order except with probability $e^{-c_0\beta}$. Bisect $t$ alone, and $d=1$.

Combining these steps by union bounds, filling in duplicates and clipping to $[0,1]$, gives preliminary estimates of **all** scalar experiments, with

```math
 \Pr\{\|\widetilde x-x\|_\infty>C_0(2^{-k}+h)\}\le C_1 e^{-c_1\beta h}\qquad(h\ge0). \tag{7}
```

For $h\le1$ the fixed-gap recognition errors are absorbed by lowering $c_1$; for $h>1$ the event is empty. The budget is at most $C_*+dk$ even along an incorrect graph branch, as the projected graph is feasible. With fewer than $C_*$ queries bounded loss suffices. Otherwise take

```math
 k=\min\{\lfloor(N-C_*)/d\rfloor,\lfloor\log_2\beta\rfloor\}.
```

Taking expectations in (7) gives error at most $C(2^{-N/d}+1/\beta)$ after projection. This proves (1)'s upper bound for $N\le L+O(1)$, where the fixed additive allowance can be chosen as large as needed.

**Use the spare queries.** For $N$ above that range we have full depth. Equation (7) implies $\mathbb E\exp(c_2\beta\|\widetilde x-x\|_\infty)\le C$ for some $c_2>0$, by integration. Spend $n\asymp N-L$ fresh repetitions on each scalar, dividing the spare budget evenly over the fixed list. Use (4) at $z=\widetilde x$ for that scalar, with a smaller fixed profile weight so that $|f_z(x)|\le c_2|x-z|$. The derivative still has a fixed positive lower bound. The smaller weight prevents rare poor localizations from dominating the risk.

For $S\sim\operatorname{Bin}(n,p)$ put $Q=(S+1)/(n+2)$ and $\ell(p)=\ln(p/(1-p))$. Then

```math
 \mathbb E|\ell(Q)-\ell(p)|\le \frac{C}{\sqrt n}\left(\frac1p+\frac1{1-p}\right). \tag{8}
```

Indeed $\mathbb E(Q-p)^2\le C/n$ and $\mathbb E Q^{-2}\le C/p^2$ by $(S+1)^{-2}\le2/[(S+1)(S+2)]$ and the binomial identity

```math
 \mathbb E\frac1{(S+1)(S+2)}=
 \frac{\Pr\{\operatorname{Bin}(n+2,p)\ge2\}}{(n+1)(n+2)p^2}.
```

Use $|\ln Q-\ln p|\le|Q-p|(Q^{-1}+p^{-1})$ and Cauchy–Schwarz, then repeat for the complements. This proves (8).

Invert $f_z$ at $\ell(Q)/\beta$, clipping to its range first. Conditional on localization the expected scalar error is at most $C e^{c_2\beta|x-z|}/(\beta\sqrt n)$ by (8), since $p=s(\beta f_z(x))$. Average, sum and project. This gives $C/(\beta\sqrt{1+N-L})$, as desired. The term $2^{-N/d}$ is at most a constant times this expression for $N\ge L$ since $\sqrt{1+t}\,2^{-t/d}$ is bounded on $t\ge0$.

## 6. Adaptive lower bound: the entropy left for precision

Take the $d$-dimensional box from §3, choose a uniform parameter $T$ on it, and denote an analyst's independent random seed by $U$ and its $N$-bit transcript by $Y$. Include output randomization in $U$. Write $R$ for the worst-case risk. Extract the $d$ coordinates from the returned table on the correct graph, and return an arbitrary point in the box on other graphs; clip coordinates to the box. Their expected absolute errors are each at most $R$.

**Bits spent.** With information in bits,

```math
 I(T;Y\mid U)\ge d\log_2(1/R)-C,\qquad
 H(Y\mid T,U)\le N-d\log_2(1/R)+C. \tag{9}
```

For the first inequality, the prior differential entropy is the log volume. Conditional on seed and transcript, compare the posterior density with a product of Laplace densities centered at the estimates, each of scale $R$. Its differential entropy is at most the cross entropy, which averages to at most $d\log_2(2eR)$ by the absolute error bounds. This is the elementary nonnegativity of relative entropy, from $\ln t\le t-1$. One can use $R+\epsilon$ and let $\epsilon\downarrow0$ to exclude zero risk. Subtract from the prior entropy and use $H(Y\mid U)\le N$. In particular $R\gtrsim2^{-N/d}$.

**Fisher information bought by the remaining entropy.** Vary one free coordinate $t$ inside the box. Conditional on a seed and response history the next query is fixed. For each profile and final state the product formula has factors constant in $t$, or a single factor $t$ or $1-t$ from the corresponding row. This includes flips and constant maps. Nonnegative summation gives $|\partial_t A|,|\partial_t D|\le D/\lambda$ as in §4. An impossible observation is impossible throughout the box because the support is parameter-independent. Thus for $F=A/D$ we have $|\partial_t F|\le2/\lambda$ on possible observations, with zero score for the others. The conditional bit's Fisher information is at most

```math
 \beta^2(\partial_t F)^2p(1-p)\le C\beta^2 H_2(p), \tag{10}
```

where $H_2$ is the binary entropy in bits; $-\ln p\ge1-p$ suffices. For a fixed seed let $J(T,U)$ denote the Fisher information of the entire transcript in this coordinate. Log likelihood derivatives add along the path. Their cross terms have expectation zero since each next derivative has conditional mean zero. Taking expectations, (10) and the entropy chain rule give

```math
 \mathbb E J(T,U)\le C\beta^2 H(Y\mid T,U). \tag{11}
```

This argument allows the query at each node to depend arbitrarily on earlier answers. No derivative of the query rule is taken: in differentiating a transcript probability its history is fixed.

**Convert to absolute error.** Compare $T$ and $T+h e_1$, using the chosen coordinate as coordinate 1. Average the first point over the half-box with that coordinate in its lower half. For $0<h$ at most half the side length, the squared speed of the square-root transcript vector at fixed seed is $J/4$. Cauchy–Schwarz along the segments and integration over the half-box, followed by averaging over seeds, bound average squared Hellinger distance by $h^2\mathbb E J/2$: each translated half-box has density at most twice that of the box. Hence average TV, with the seed observed, is at most $h\sqrt{\mathbb E J/2}$. Taking $h$ a small constant times $1/\sqrt{1+\mathbb E J}$ and using the two-point testing argument of §4 gives

```math
 R\ \gtrsim\ \frac1{\sqrt{1+\mathbb E J}}. \tag{12}
```

For $\beta\le1$ use $H(Y\mid T,U)\le N$ in (11), obtaining $R\gtrsim\min(1,1/(\beta\sqrt N))$. For $\beta\ge1$ and $N\le L$ the bit-count lower bound suffices. For $N\ge L$, if $R\ge1/\beta$ the requested bound already holds. Otherwise (9) yields $H(Y\mid T,U)\le N-L+C$. Equations (11)–(12) give $R\gtrsim1/(\beta\sqrt{1+N-L})$. Together these prove (1).

The two designs differ because a prechosen query has a bounded total change in response probability along a root interval. Adaptation can keep the query close to the unknown switch. Equations (9)–(11) quantify the price of learning where that switch is.
