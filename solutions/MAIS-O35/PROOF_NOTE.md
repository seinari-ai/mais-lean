# MAIS-O35 · Search, testing and the cost of the last digit

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## 1. Answer

Use the [agenda's experiment and loss](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex). Fix the utility, margin and a nonempty compact target $K$. The analyst knows all three. A wrong graph costs one, a correct graph costs maximum table error, and reports are graphs with probability tables. They need not lie in the restricted target. Write $e$ for this metric, $R_n$ for the infimum of worst expected error with $n$ calls, and $N$ for the least budget attaining error at most $\varepsilon$, with the empty minimum infinity. Use natural logs except where indicated. Set
$$
 z=\zeta,\qquad b=1-2z>0,\qquad D=-\log(2\sqrt{z(1-z)}),\qquad D(0)=+\infty.
$$

Here are three forms of the sample law. The first works throughout, including targets with gaps, finite targets, and arbitrarily narrow transition windows. The next two evaluate it in familiar geometric regimes.

1. **Every budget and compact target.** Sections 2–3 give quantities $L_n(a)\le R_n\le U_n(a)$ with $U_n(a)-L_n(a)\le a$ for any $a>0$. At positive regret these are finite linear programs up to explicit mesh errors. At zero regret they use a bounded number of points of $K$ and realizable sign patterns. Thus $\min\{n:L_n(a)\le\varepsilon\}\le N\le\min\{n:U_n(a)<\varepsilon\}$. Taking all precisions gives the exact infimum test; §3 gives the attainment test when equality matters. Section 4 gives the infinite-budget floor. For small regret it is **half** the largest distance between two models in $K$ sharing a policy, denoted $W(\delta)/2$. A radius computed using alternatives outside $K$ can overstate the obstruction.
2. **Search on arbitrary compact sets.** Under the uniform radius hypothesis of the question let $P(t)$ be the maximum cardinality of a subset of $K$ with mutual distances greater than $t$, and $B=\operatorname{diam}K$. For $0<\varepsilon\le B/16$, $0\le\delta\le c\varepsilon$,
   $$
   N(\varepsilon,\delta,z)\asymp
   b^{-2}\log P(\varepsilon)+D^{-1}\log(B/\varepsilon).                 \tag{1}
   $$
   Constants are independent of the three varying parameters. At $\delta=z=0$ the sharper answer is $\log_2 P(\varepsilon)+O(1)$. The second term in (1) matters even on two points. See §5.
3. **Sharp constants and crossover.** For fixed $z$ put
   $$
   E_d=\rho\log 2-(1+\rho)\log\big(z^\alpha+(1-z)^\alpha\big),
   \quad \rho=1/d,\quad \alpha=(1+\rho)^{-1}.
   $$
   If Hausdorff and upper box dimensions agree at $d\ge1$, then
   $$
   N(\varepsilon,0,z)\sim \log(1/\varepsilon)/E_d.                     \tag{2}
   $$
   This covers every infinite compact semialgebraic locus. With $P(t)\le C t^{-d}$ and a probability on $K$ giving every radius-$t$ ball mass at most $Ct^d$, for some constants $c,C,A>0$,
   $$
    \max\{W(\delta)/2,c n^{-1/d} e^{-nE_d}\}\le R_n
      \le C n^A(e^{-nE_d}+\delta).                                    \tag{3}
   $$
   Here and below expressions with $n^{-1}$ use $n\ge1$. Sections 6–8 prove a stronger positive-part estimate, carry the search right to the width scale, and give a criterion for resolving jumps in that width. In particular for infinite compact semialgebraic $K$, reaching $(1+o(1))W(\delta)/2$ as $\delta\downarrow0$ has sharp leading cost $\log(1/\delta)/E_d$: there exists such a sequence of budgets and every such sequence satisfies the corresponding lower bound. A specified speed for the $o(1)$ can cost more.

For a full three-dimensional parity box, write $r=7\delta/[4(1+\delta)^2]$. At **every** $0<\eta\le\delta$, $0<\delta\le1/16$,
$$
 N(r+\eta,\delta,z)\asymp b^{-2}\big[\log(1/\delta)+(\delta/\eta)^2\big],   \tag{4}
$$
and $N(r,\delta,z)=\infty$. This includes $\eta\ll\delta^2$ (§9). Section 10 illustrates a different transition on a compact subset. The uniform inverse condition alone does not prescribe a dimension, a rate of change of $W$, or a common excess-error law.

**Capacity.** At $0<z<1/2$, $E_d<(\log 2-h(z))/d$, where $h$ is binary entropy in nats. Thus the sharp multiplicative cost in (2) is $(\log 2)/(d E_d)>1/(1-H_2(z))$. Giving the right answer with high fixed probability and minimizing expected distance under a hard budget are different problems.

## 2. The exact experiment as finite games

Let $v(M)\in[-1,1]^{16}$ be the known vector-valued function of model $M$ giving the action-1 minus action-0 utility gaps on pure profiles. It is polynomial on each graph, hence Lipschitz. For a rational probability vector $q$, write $g=q\cdot v(M)$. A **world** consists of $M$ and a number $p_q$ for every $q$, subject to
$$
 p_q\in I_\delta(g)=\{p\in[0,1]:(1-p)g\le\delta,\ -pg\le\delta\}.
$$
Each call at $q$ yields an independent draw of mean $z+b p_q$, conditional on the world and history. Unqueried irrational mixtures can always be assigned an optimal policy. The space $\Omega$ of worlds is a closed subset of a compact metrizable product, even at zero regret. Each fixed depth-$n$ tree has continuous risk on it.

For finite question, report and world lists $Q,A,S$, form a matrix. A row is a depth-$n$ binary tree using $Q,A$; padding is free. A column is **one** world in $S$. Start at each leaf with its loss and evaluate backwards using that column's observed means. Write $V_n(Q,A,S)$ for the minimum over row distributions of the largest column expectation. This is a finite linear program, with a matching lower certificate by its dual.

One can avoid listing trees. Use states $h$ recording the two answer counts for each $q$. Under fair reference bits, send unit initial mass through nonnegative flows $x_{h,q}$: their sum at a node equals its incoming mass, each sending half to each successor. At terminal states divide mass among reports. For column $w$ multiply the terminal flow times loss by
$$
  \prod_q [2(z+bp_q)]^{h_{q,1}}[2(1-z-bp_q)]^{h_{q,0}}.
$$
Sum to get its risk. The factor is common to all histories with that count vector, with $0^0=1$. Thus aggregating a lottery gives these flows and normalizing any such flows gives a randomized analyst with exactly these risks. Precommitment and fresh draws are essential here.

General private randomness and finite lotteries have the same infimum. Predraw the seed for every possible branch. There are countably many question-labelled skeletons. Retain a finite list of total probability at least $1-a$ and use a default tree on the tail. On each retained skeleton and leaf, randomize over the two graphs with the conditional graph probabilities and use coordinate means conditional on the reported graph. Convexity of the loss for each graph can only improve risk; the chance to reach a leaf given the skeleton is independent of that report seed. This gives a finite lottery at cost at most $a$. Consequently, for every $n$,
$$
 R_n\le\varepsilon\quad\Longleftrightarrow\quad
 \forall a>0\ \exists Q,A\text{ finite nonempty}\ \forall S\text{ finite},\quad
 V_n(Q,A,S)\le\varepsilon+a.                                            \tag{5}
$$
Indeed the forward implication uses finite support. For the reverse, net the bounded vectors consisting of all observed means on $Q$ and losses on $A$ by finitely many actual worlds in max norm at accuracy $t$. Couple each answer while histories match. The risk error is at most $(n+1)t$; take $t\downarrow0$. This works without any continuity in the query.

### Positive regret: explicit meshes

Take $\delta>0$. Use internal nets of rational questions with $\ell_1$ mesh $u$, models with metric mesh $s$, and reports with mesh $t$. For each net model and each net question grid its allowed **observed** interval at mesh $j$, including endpoints. A column chooses the model and one grid value per question. Extend it optimally elsewhere. If $C$ is a Lipschitz constant for $v$ and $V$ is the finite value, then
$$
 V-t-nb\frac{u}{\delta+u}\ \le R_n\ \le
 V+s+n\left(j+b\frac{Cs}{\delta+Cs}\right).                              \tag{6}
$$
Choose meshes so the sum of the error terms is at most $a$. Internal nets are geometric data of the given compact set; semialgebraic inputs permit finite construction by real algebra.

For the left inequality take an arbitrary analyst and replace each question by its representative. Given a column, assign an admissible law at **every original question** from the corresponding representative law: a gap perturbation at most $u$ costs at most $u$ extra regret, repaired by mixing in an optimal action with weight $u/(\delta+u)$. The resulting world is fixed before play. The observed means move by at most $bu/(\delta+u)$, so coupling and report rounding prove the bound. For the right inequality use a minimizing row lottery. Move any true model to a net model; repair every representative law with $Cs$ in place of $u$, then round. Couple to that one column. These two constructions use opposite directions of simulation.

## 3. Zero regret, finite support and exact equality

At $\delta=0$ merely rounding questions can move a probability by one. Instead use **priors**. For any $\delta$,
$$
 R_n=\sup_{\nu\in\mathcal P(\Omega)}\inf_{T}\int \operatorname{risk}_T\,d\nu,       \tag{7}
$$
where $T$ is a deterministic tree. The right side is bounded above by the left. For the other direction, for any number strictly above the right side, the open sets of priors on which individual trees beat that number cover the compact space of priors in its weak topology. Use a finite subcover. Their vector of integrated risks ranges over a compact convex set disjoint from the closed orthant where all coordinates exceed or equal that number. Strict separation gives a nonnegative normal; normalize it to a tree lottery.

At zero regret one may compute (7) with priors on $K$ and the deterministic convention **ties go to 1**. This convention is a legal adversary. Conversely, for any prior on worlds and any finite tree for the convention, dilute every question by a positive rational weight tending to zero on a fixed hard pin of positive gap. For each model every old tie becomes strictly positive, and each strict sign is eventually preserved. Thus the risks converge pointwise for every assignment of tie laws and the integrated risks converge by bounded convergence. This proves equality of the two suprema, without asserting a single perturbation works for every model simultaneously.

Here is a bounded-dimensional expression at precision $0<a<1$. For an ordered sample of $m$ models, duplicates allowed, list all its realizable strict signs of $q\cdot v$ as $q$ ranges over the real simplex. These equal the patterns with the preceding tie convention and rational questions: tilt toward the positive pin, then approximate by rationals. Compute the minimum average loss over deterministic trees on these patterns with independent flips and arbitrary reports. This is a finite recursion: minimize over patterns, updating the unnormalized sample weights by their two branch probabilities and adding child values. At a leaf minimize separately on each graph by a linear program for the weighted maximum-coordinate losses and take the smaller value. Call the supremum of this number over $K^m$ **$J_m$**.

Choose a report mesh of radius $a/8$ and size $R\le2(2+8/a)^3$, and any $m$ such that
$$
 ma^2\ge128,\qquad 4\big[R(2m+1)^{17}\big]^{2^n}\exp(-ma^2/128)<1.
$$
Then
$$
                         J_m\le R_n\le J_m+a.                            \tag{8}
$$
For the lower bound use empirical priors in (7). For the upper bound, under any model prior there exists a sample whose averages for **all** deterministic trees differ from their true averages by at most $a$. To see this, restrict reports to the mesh. On $2m$ sampled points there are at most $(2m+1)^{17}$ patterns by the hyperplane arrangement bound in the coefficient space (or the VC bound for affine cuts of 16 coordinates). Thus at most $[R(2m+1)^{17}]^{2^n}$ different risk vectors occur. If a sample violates accuracy $a/2$ for any mesh tree, a second independent sample is within $a/4$ of the true mean for that witness with probability at least half, by Hoeffding. The trees are countable, so a first witness can be selected. Randomly swap the two samples independently inside each pair of positions. Conditional on the pooled pairs, the probability that a fixed vector gives a difference exceeding $a/4$ is at most $2\exp(-ma^2/32)$ by the random-sign bound. A union bound and the display give the desired sample. Rounding a report list changes either average by at most $a/8$. Apply the approximation to the minimizing tree for that sample. For semialgebraic $K$ this expression has finitely many real variables with polynomial conditions for each $n,a$; it involves neither an unbounded family of ties nor an optimization over adaptive stochastic adversaries.

### If the guarantee must be attained

The following test closes the possible equality case in (5)–(8), for every regret and noise. Enumerate rational questions once. Use depth-$n$ skeletons and include the graph labels of all leaves, so the list is countable. Let $\mathcal T_J$ consist of those using the first $J$ questions. For $n=0$ all skeletons belong to every list. There exists a strategy with worst risk $\le\varepsilon$ **if and only if** there are integers $1\le J_1\le J_2\le\cdots$ such that for every $k$ the following finite test succeeds:

* Put a distribution on $\mathcal T_{J_k}$ with mass outside $\mathcal T_{J_i}$ at most $2^{-i}$ for each $i\le k$. Put probability tables at its leaves. Require risk $\le\varepsilon+2^{-k}$ against a finite internal net of columns with approximation error at most $2^{-k}$ in risk. Use a net of the joint vectors of model coordinates with graph label and observed means on the first $J_k$ questions, mesh $2^{-k}/(n+1)$. The constraint is linear after replacing a table by its product with the skeleton mass: each weighted maximum of absolute errors is an epigraph of a maximum of finitely many linear forms.

For necessity condition on the graph-labelled skeleton and replace reports by their conditional means. Choose $J_i$ to capture probability at least $1-2^{-i}$ and move the tail at level $k$ to a fixed skeleton in $\mathcal T_{J_1}$. For sufficiency take a diagonal subsequence converging on every skeleton mass and every leaf table. Tightness gives total mass one and convergence of expected losses against each world by truncation. The column approximation gives loss at most $\varepsilon+2^{1-k}$ before passage to the limit, proving the assertion. Thus the first $n$ passing this test is the literal $N$, even at an infimum plateau.

## 4. What infinite sampling buys

Define $\psi(g,g')=|gg'|/(|g|+|g'|)$ for opposite strict signs, zero otherwise. Put
$$
 d_*(M,N)=\max_{q\in\Delta_{16}}\psi(q\cdot v(M),q\cdot v(N)),\qquad
 W(t)=\max_{M,N\in K:\ d_*(M,N)\le t} e(M,N).
$$
This is the [overlap gauge of Sneiderman](https://github.com/Math-for-AI-Safety/MAIS/issues/4). Indeed for opposite magnitudes $x,y$ the two intervals meet exactly if $1-\delta/x\le\delta/y$; for like signs there is a common optimum. Continuity gives the same supremum over rational questions. A family of models shares an admissible policy exactly when every pair does, since at each question the sets of means are closed intervals. Moreover
$$
 c\|v(M)-v(N)\|_\infty\le d_*(M,N)\le\tfrac14\|v(M)-v(N)\|_\infty.          \tag{9}
$$
For the first inequality mix a most changed profile with a constant pin to cancel the average of the two gaps. The weight retained on the profile is bounded below by the pin margin divided by one plus that margin. For the second use AM–GM. The radius assumption gives $W(t)\le Lt$ for small $t$ and hence a Lipschitz inverse on $K$; extending the constant to larger $t$ uses bounded loss. This implication also holds when the assumption used the larger ambient class.

For any nonempty compact subset $S$ of targets let $r_G(S)$ be half the diameter within each graph represented in $S$. Define
$$
 C(S)=1-\left[\sum_{G\text{ represented}}(1-r_G(S))^{-1}\right]^{-1}.
$$
The exact answer, including graph ambiguity, is
$$
 R_\infty:=\lim_{n\to\infty}R_n
 =\max\{C(S): S\subseteq K,\ 1\le |S|\le4,\ d_*(M,N)\le\delta\text{ for all }M,N\in S\}.     \tag{10}
$$
Indeed on a common law, graph probabilities $p_G$ incur worst loss at least $1-p_G(1-r_G)$ on each graph by a diameter pair. Conditional coordinate midranges attain these bounds. Equalizing gives $C(S)$; at most two witnesses per represented graph preserve the value. For the upper bound fix a slack $a>0$. For every graph pattern of tuples of at most four points whose $C$ is at least the right side plus $a$, some pair has a rational question with disjoint observed intervals. Their strict separation persists in a neighborhood, by continuity at positive regret and strict opposite signs at zero. Compactness gives finitely many questions and a positive uniform separation. Repeat enough to estimate all means within a third of that separation with failure probability below $a$. Retain every model whose intervals meet all confidence intervals. On success this closed set contains truth and has $C$ below the stated threshold by the diameter witnesses. Use its equalizing rule; on empty sets use any bounded report. The finite data give finitely many such rules. Let $a$ tend to zero. In particular when $W(\delta)<1$, (10) equals $r(\delta):=W(\delta)/2$. At $z=1/2$ outside the question's range all data are independent of the world, so every budget has risk $C(K)$.

For a nonempty compact semialgebraic $K$, $W$ is semialgebraic by elimination in the displayed optimization. If infinite, $W(t)=\Theta(t)$ near zero under the inverse hypothesis: a positive-dimensional cell provides pairs at all sufficiently small distances, and $v$ is Lipschitz. More precisely let $S_K$ consist of limits of pairs $(M,(N-M)/e(M,N))$ as distinct same-graph points coalesce in their table coordinates. Then
$$
 \limsup_{t\downarrow0}\frac{r(t)}t
 =\frac{2}{\displaystyle\min_{(M,w)\in S_K}\ \max_{q\cdot v(M)=0}|q\cdot v'(M)w|},                 \tag{11}
$$
with the right side zero on a finite target. The limsup is a limit for semialgebraic sets by one-variable monotonicity. To prove (11) for any infinite compact $K$, on a convergent sequence of such secants with length $l$ the ratio $d_*/l$ tends to a quarter of the inner maximum. A maximizing mixture along a subsequence with positive scaled cost limits to a zero gap and AM–GM gives the upper bound. For the lower bound perturb any limiting zero mixture by a vanishing amount of a constant pin to cancel the average gap exactly. Differentiability gives the asserted ratio. The inner maximum is continuous on the limit set by compactness and the same perturbation; it is positive uniformly by the inverse hypothesis. Take maximizing width pairs for one direction of (11), and $t=d_*$ along the secants for the other.

## 5. Search on a compact locus

### A common chart for both graphs

Write $a_j=P(X=1\mid\mathrm{do}(Y=j))$, $b_i=P(Y=1\mid\mathrm{do}(X=i))$. On either graph one pair is constant. Retain $a_j$ when column $j$ of the utility gap table varies and $b_i$ when row $i$ varies. Sensitivity gives at least one of each kind. With at most three retained entries take them as the chart, padding by zeros. For local bit maps $F,H$, write $p_i(F,a)$ for the chance $F$ sends a Bernoulli-$a$ bit to $i$. The expected gap of this profile is
$$
 \sum_{i,j}g(i,j)p_i(F,a_j)p_j(H,b_i),
$$
by the factorization on each graph. Replace any omitted entry by the other of its kind. For a root this preserves equality; for a child the constant utility row or column removes the dependence on summation. Thus every profile is a common polynomial of the retained entries on both graphs, giving an inverse Lipschitz constant by (9). With four retained entries use, for fixed $0<c<\lambda/2$,
$$
 x=(a_0,b_0,b_1-b_0+c(a_1-a_0)).
$$
The last coordinate has magnitude at least $\lambda$ on the forward graph and at most $c$ on the reverse. It yields the missing child difference, directly or after division by $c$. Both constructions are Lipschitz with Lipschitz inverse. Affinely rescale into the unit cube. Inverting a nearest point of the chart image costs at most twice the inverse Lipschitz constant times the chart error.

Every bounded affine test of this chart is available to arbitrary **gap precision**. Pin the other variable and use identity or complement of the tested one: the two slopes of each retained probability are nonzero and opposite. Use the slope with desired sign, then correct the total intercept by a hard pin of the needed sign. The sum of these nonnegative coefficients is uniformly bounded for bounded forms. Normalize to a mixture and approximate by rational simplex points. Thus the intended form is multiplied by a positive factor bounded below, with arbitrarily small additive error. An identically zero form can instead mix opposite pins. For a unit normal with bounded offset, a threshold distance $u$ from truth gives, outside the roundoff band, wrong-sign probability at most $z+b C\delta/u$. All constants below allow for these chart conversions.

### Proof of (1)

Covering numbers at scales differing by a fixed factor are comparable: on each graph the parameters live in a bounded subset of three-dimensional max space, so each covering ball holds a bounded number of smaller packing points. The same holds under the chart. A packing at $8\varepsilon$ with a uniform prior and a deterministic optimal agent can be decoded with probability of error at most $1/4$ by nearest point. The entropy bound for decoding, or Fano's inequality, gives $n(\log2-h(z))\ge c\log P(8\varepsilon)$ (for two symbols use $\log2-h(1/4)>0$). Each conditional bit carries at most this channel information even with feedback; the random seed is independent. Since $\log2-h(z)\asymp b^2$, this gives the first term. For a pair at distance $B$, at each step the two conditional laws have square-root affinity at least $e^{-D}$. Summing down the common tree gives affinity at least $e^{-nD}$. Their common mass is at least $e^{-2nD}/2$ by Cauchy–Schwarz. Integrate the triangle inequality against it and divide by two to obtain the second term. At zero regret and noise, a deterministic tree with $2^n$ leaves decodes at most that many packing points correctly, and averaging over seeds gives the sharper lower bound.

For the sharper noiseless upper bound, grid chart space into cubes of side $s=c'\varepsilon$. Keep the cubes whose expansions by $s/10$ in each coordinate meet the image. Their number $L$ is at most $C P(\varepsilon)$. Search lexicographically one coordinate at a time. At a prefix with $L_0$ possible cubes, give the next ordered keys weights $L_i/L_0$, where $L_i$ counts completions. An alphabetic binary comparison tree can reach key $i$ in at most $\log_2(L_0/L_i)+2$ comparisons: assign the key a dyadic subinterval of its cumulative weight interval, of length greater than or equal to a quarter of the weight, and use its prefix code. The costs telescope. Use grid boundaries as cuts (in an empty gap choose a boundary adjoining one side). Approximate each with uncertainty less than $s/10$. To see robustness, start each coordinate with a grid cell containing truth. With previously chosen expanded keys still containing truth, that cell is available. Any answer discarding it must be within $s/10$ of the cut and the adjacent cell on the selected side then has truth in its expansion, hence is available. Distinct grid boundaries are $s$ apart, so further cuts in that coordinate preserve an available key. The returned expanded cube contains truth, and $s$ can be chosen to give the desired accuracy.

For the uniform noisy and positive-regret upper bound we give a search that uses few queries even when $P(\varepsilon)$ grows very slowly. Work on one chart coordinate with true value $x$. Let $w=c'\varepsilon$ and use a $w$-net $S$ of its projected range of size $L\le C P(\varepsilon)$, taking points of that range. A singleton is immediate. For each ordered pair $s,s'$ of distinct candidates, $d=|s-s'|$, put two equal-mass uniform components on short intervals around $s\pm d/5$ of radii $d/100$. Normalize the mixture to unit mass. Use $T$ steps with $T$ odd. At each step ask the median threshold of the current density, using an odd block of $k$ fresh calls and taking the majority. Multiply the density by $e^\gamma$ on the side named by that majority and by $e^{-\gamma}$ on the other. Total mass after $T$ steps is $(\cosh\gamma)^T$. Return the candidate nearest the median of the $T$ thresholds.

Fix a net witness $|s-x|\le w$. If the output is $s'$ with $d\ge100w$, at least half the thresholds are at distance at least $d/3$ from truth: the median is at least $d/2$ from $s$ on the side toward $s'$. Consider the two components for this ordered pair. At any threshold within $d/8$ of truth their log multipliers sum to zero, whatever the answer. Farther out, a correct answer gives nonnegative sum, and at distance $\ge d/3$ gives $2\gamma$. A mistake can reduce the sum by at most $4\gamma$. These statements hold for any pair of points, one from each component, off the finite boundary set. If $J$ is the number of mistaken majorities at distance $\ge d/8$, comparison with total mass gives
$$
 \gamma(T-4J)\le 2T\log\cosh\gamma+2\log(2L^2).
$$
Indeed integrate the product of the two likelihood multipliers over the two original components. Choose a fixed small $\gamma>0$ and $T\ge C\log(2L)$. Then $J\ge T/8$ is necessary.

Use roundoff much smaller than $w$. At such a threshold the single-bit mistake probability is bounded by $p=z+b C\delta/d<1/2$ for $\delta\le c\varepsilon$. The block probability is at most $(2\sqrt{p(1-p)})^k$. Uniformly,
$$
 -\log(2\sqrt{p(1-p)})\ge c_1\min\{D,\log(d/(C_1\delta))\},
$$
where a zero denominator gives infinity. For $z$ bounded away from zero use $1-2p\ge b/2$ and $D\asymp b^2$ there; for small $z$ use $p\le2\max(z,C\delta/d)$ and shrink the cutoff and $c$ to absorb absolute constants. Conditional union bounds over subsets of mistaken steps give a factor $2^T$ times the block bound to power $T/8$. Take $k$ the next odd integer above $C_2 b^{-2}$ so this factor is absorbed. Summing over wrong candidates, the expected coordinate error is at most
$$
 101w+C L B e^{-c_2 kTD}
        +C L w\left(C_3\delta/w\right)^{c_2 kT},
$$
using the projected diameter $\le C B$ and increasing $kT$ to make the power greater than one. With $c$ small enough and
$$
 T=\text{next odd integer above }C_4\left(\log(2L)+\frac{\log(B/\varepsilon)}{kD}\right)
$$
the last two terms are $O(w)$; constants can depend on $c'$. Sum over three coordinates and invert the chart, fixing $c'$ sufficiently small. This proves (1), including $z=0$ where the first exponential term vanishes. For a singleton target zero calls suffice. For two models with zero regret and a strict separating query, repeating that query is exactly optimal for testing: every conditional answer of any tree under deterministic optimal policies is a postprocessing of a fresh bit naming the true model through the flip channel. Conversely the repeated query supplies these bits. For equal graph loss metric, the minimax distance risk is their distance times the fair-prior majority error with random tie breaking, by common mass and the triangle inequality; this also holds across graphs.

## 6. The exponent converse

Use a probability $\pi$ with $\pi(B(x,t))\le Ct^d$, and the deterministic optimal policy even at ties. Fix the analyst's random seed. Under a reference law of fair bits let $f$ be the likelihood of the current transcript at each model relative to that law. Each step multiplies $f$ by $u=2(1-z)$ or $v=2z$, one for each answer in some order. Thus, with $\alpha=d/(d+1)$,
$$
 \mathbb E_{\rm fair}\int f_n^\alpha\,d\pi
  =[(u^\alpha+v^\alpha)/2]^n=e^{-n\alpha E_d}.
$$
For leaf report $y$ take $w(M)=e(M,y)+t$. Hölder gives
$$
 \left(\int f^\alpha d\pi\right)^{1/\alpha}
  \le \int f w\,d\pi\ \left(\int w^{-d}d\pi\right)^{1/d}
  \le C(1+\log(1/t))^{1/d}\int f w\,d\pi .
$$
Use the radius-$t$ ball and doubled shells; balls about external reports inherit the same bound up to doubling the radius. Average over fair transcripts, use Jensen on the left, and average over seeds. The last integral averages to the Bayes error plus $t$. Taking $t=e^{-n(1+E_d)}$ gives the search lower bound of (3), decreasing its constant for small $n$ if needed.

For positive $z$ differentiation gives
$$
 E_d=\min_{0<q<1}\{D_{\rm KL}(q\Vert z)+(\log 2-h(q))/d\},\qquad
 q_* = z^\alpha/(z^\alpha+(1-z)^\alpha).
$$
Since $q_*\ne z$, substitution of $z$ is strictly suboptimal, giving the claimed strict capacity gap. In addition $E_d\le E_1=-\log((1+e^{-D})/2)<D/2$ for $d\ge1$. The last strict inequality follows by AM–GM. This slack pays for testing distant alternatives in the construction below.

## 7. Achieving the moment exponent with rational affine cuts

We prove the following stronger assertion for fixed $z$ and $P(t)\le Ct^{-d}$, $1\le d\le3$. There is a fixed polynomial $P_0$ such that with $n$ calls one can have
$$
 \sup_{\Omega}\mathbb E (e-P_0(n)\delta)_+\le P_0(n)e^{-nE_d}.               \tag{12}
$$
The construction has two kinds of scores. One assigns mass at many scales to neighborhoods of the actual prior, so it sees dimension $d$ even for a thin set in the three-dimensional chart. The others protect distant pairs. Controlling one sum of small powers suffices. We give the proof as the exponent is decisive for the capacity question.

### 7.1. Smoothing and likelihood cells

By (7), applied to the positive-part loss, work with any fixed prior on worlds. Constants and polynomial powers below are uniform in that prior. Put $m=n+1$, $a=\delta+2^{-n^2}$, $h=m^6 a$. In the virtual experiment smooth the chart prior by adding independent uniform noise on $[-a,a]^3$; call the resulting absolutely continuous probability $\pi$. Work in a fixed enclosing cube of side, say, 4. If a cutoff specified below is too large for the cube, the desired estimate follows by bounded loss after increasing the polynomial. In particular assume $h<1$. For $z=0$ add private flips at rate $m^{-2}$, otherwise use the given noise. Denote the working rate by $z'$, use $u=2(1-z'),v=2z'$, and write $E'$ for $E_d$ at that rate. Then $n|E'-E_d|=O(1)$ since $2\alpha\ge1$.

Each step uses a unit normal and a central offset, with a stack of $m^4$ equally spaced offsets across $[-h,h]$ relative to it. Use one uniformly selected offset and **forget which one** for the update. The virtual answer is a flipped exact sign at the smoothed point. Both virtual probabilities are at least $z'$. For a true model coupled to any of its smoothed points, implement the same random test by §5 with gap error at most $a$. A fraction $O(m^{-3})$ of offsets have virtual form within $O(m^3a)$ of zero. For the others the actual gap has the same sign and magnitude at least $c m^3a$, hence wrong-action probability before flipping $O(m^{-3})$. Thus conditional bit probabilities differ by $O(m^{-3})$. For all large $n$, every real leaf probability is at most $(1+C/m)^n$ times the corresponding virtual one, uniformly in the coupled point and policy. Future cuts depend on the bits alone. The pointwise comparison can therefore be integrated, adding $O(a)$ in chart distance on undoing smoothing.

Under fair bits $f$ now denotes the virtual likelihood, initially one, updated by **one** multiplier in $[v,u]$ for each stack. Write $\mu(U)=\int_U f\,d\pi$. Along a fixed path the stack planes and central planes partition the enclosing cube into polynomially many full-dimensional convex cells $C$ of constant $f_C$; ignore null boundaries. Indeed $L$ planes cut three-space into at most $\sum_{j=0}^3\binom Lj$ regions by induction on adding a plane. Here $L\le n(m^4+1)$. Extend $f$ to the ambient space using the same updates.

At each node choose the new normal outside bands of distance $\tau=c m^{-3}$ about all planes spanned by pairs of previous directions and coordinate axes. There are $O(m^2)$ such bands of spherical probability $O(\tau)$, costing less than $1/4$ in total. A further requirement is imposed in §7.3. Every triple of distinct directions in the enlarged list has determinant in absolute value at least $\tau^3$: insert in time order and use Gram–Schmidt, extending any one old direction to a pair with an axis. Write $\gamma=\tau^3/6$. For a segment in a cell closure with endpoints attaining its max-norm diameter $l$, at most two directions have absolute dot product below $\gamma$ with its Euclidean unit direction, by expanding a determinant along the segment direction. Every plane of every other stack is at least $\gamma l/2$ from its midpoint, since none cuts the segment interior transversely. In the ball of radius $\gamma l/4$ there, $f\ge(v/u)^2 f_C$ almost everywhere. If $l>T_0:=8h/\gamma$, every point of this ball has been in at most two of the strips of half-width $h$ about past central planes.

### 7.2. A multiscale measure and retirement

Use dyadic scales starting at 4 and ending at the last $r\ge R:=\max(T_0,mh,e^{-n(1+E_d)})$. Assume $R<4$, since otherwise a polynomial times $\delta+2^{-n^2}$ or the exponential term covers the bounded risk. There are $O(m)$ scales. For each aligned cube $U$ of side $r$ with mass $p=\pi(U)>0$, put mass $r^\alpha p^\alpha$ uniformly on its concentric fivefold enlargement, adding these measures across cubes and scales. Call the result $\nu$. There are at most $C r^{-d}$ occupied cubes per scale by the packing bound and $a\le r$. Consequently
$$
 \nu(\mathbb R^3)\le\sum_r C r^\alpha(r^{-d})^{1-\alpha}=O(m).
$$
Let $j(x)$ count past strips containing $x$, and put $c_0=(u^\alpha+v^\alpha)/2=e^{-\alpha E'}$. The first score is
$$
 A^\alpha=\int f^\alpha c_0^{j(x)}\mathbf1_{j(x)<3}\,d\nu(x).
$$
Outside a new strip the mean $\alpha$-power of the two multipliers is $c_0$; inside it is at most one by concavity, and the extra factor $c_0$ or retirement pays for it. Thus the mean next $A^\alpha$ is at most $c_0 A^\alpha$ for every cut.

For every cell with $l$ at least the last scale,
$$
                              l\mu(C)\le m^{O(1)} A.                    \tag{13}
$$
Use $r\in[l,2l]$ from the list. The cell meets at most eight such grid cubes in positive volume. One has mass at least $\pi(C)/8$, and its fivefold enlargement contains the entire midpoint ball above. The ball occupies at least $c\gamma^3$ of that enlargement's volume. Its points have $j\le2$ and density at least $(v/u)^2 f_C$ almost everywhere. Since $u/v$ is polynomially bounded this proves (13); if $l=T_0$ the distance estimate still gives at least $2h$ for all the good directions. Notice why $\nu$ extends beyond the support of $\pi$: a cell can have a long segment in a region where the original prior has no mass.

### 7.3. Delayed pairs and balancing

At scale $r$ use a finer grid of side $r/m$. For boxes $U,V$ whose centers have max distance in $[r/2,3r]$, set $B_{UV}=r\sqrt{\mu(U)\mu(V)}$. Activate such a pair permanently the first time **either** box meets a cell of diameter at most $r$ in positive volume, including time zero. At any time the number ever activated on a path is polynomial: each short cell meets $O(m^3)$ boxes, each with $O(m^3)$ possible partners, and there are polynomially many cells, scales and times. Immediately before a new activation every cell meeting either box in positive volume had diameter greater than $r$. By (13), summing over old cells and paying at most $u$ for an update gives $B_{UV,\mathrm{new}}\le m^{O(1)}A_{\mathrm{old}}$. Charging to the **old** score works even if retirement erases the new one. Initial scores are bounded by a polynomial.

Choose fixed $0<\xi\le\alpha$ so small that $\sqrt{(u^\xi+v^\xi)/2}<e^{-\xi E'}$ with strict uniform slack for large $n$. At positive $z$ the negative log of the left side divided by $\xi$ tends to $D/2>E_d$; when $z=0$ first take the limit $m\to\infty$ at fixed small $\xi$, obtaining $2^{(\xi-1)/2}$. Choose an inverse polynomial $\kappa$ small enough that all new powered pair costs sum to at most $m^{-4} A_{\rm old}^\xi$ at each step. Use
$$
 F^\xi=A^\xi+\sum_{\rm active}(\kappa B_{UV})^\xi.
$$
Thus $F_0$ is polynomial. Freeze the list for one step. The mean of the two next $A^\xi$ is at most $e^{-\xi E'} A^\xi$ by concavity. For a positive pair, the two mass ratios of either box average to one; their mean $\xi$-power is at most one. If the entire box misses the transition strip it equals $(u^\xi+v^\xi)/2$. By Cauchy–Schwarz the mean of the powered pair ratios is at most one and is at most $\sqrt{(u^\xi+v^\xi)/2}$ if at least one box misses. Zero masses stay zero.

For a random unit normal, the probability that **some** offset can put both boxes in contact with the strip is $O(1/m)$: the projected center difference must have magnitude at most $\sqrt3 r/m+2h$, and $r\ge mh$. Weight by the current powered terms and use Markov's inequality. There is a direction passing §7.1 for which all potentially bad pairs together have weight at most $O(F^\xi/m)$, uniformly in the offset. Slide the central plane in that direction. The difference between the two next frozen sums varies continuously by absolute continuity of $\nu,\pi$ and dominated convergence. At the extremes past both supports its signs reverse, since the multipliers are $u,v$ in opposite orders and there is no new retirement. Choose an offset making the difference zero. All offsets and normals are bounded independently of $n$ by the fixed supports. Real choices are allowed in the virtual calculation; the actual finite lottery uses the rational approximations from §7.1. Including activations, **each** answer now satisfies
$$
 F_{t+1}^\xi\le(e^{-\xi E'}+O(1/m)) F_t^\xi.
$$
The zero case follows directly from the same bounds. Hence $F_n\le m^{O(1)} e^{-n E_d}$ on every path.

### 7.4. Decoding

Use a representative of a largest-$\mu$ cell $C_*$ as the estimate $y$. Let $p_i,l_i,x_i$ be masses, diameters and representatives of all other cells, and $s_i=\|x_i-y\|_\infty$. Charge $p_i l_i$ to (13) for long cells; short ones cost at most the last scale pointwise. When $s_i$ exceeds sixteen times the last scale choose $r\le s_i<2r$. If $l_i$ or $l_*$ exceeds $r/8$, (13) and $p_i\le p_*$ pay for $p_i s_i$. Otherwise each cell splits among $O(m^3)$ fine boxes, so choose boxes carrying at least an inverse polynomial fraction of each cell's mass. The centers differ from the representatives by at most $r/8+r/(2m)$, hence form an active pair. Then $p_i s_i\le2r\sqrt{p_i p_*}\le m^{O(1)} B_{UV}$. Smaller distances cost at most sixteen times the last scale pointwise. Include $C_*$ itself using its diameter. Summing over the polynomial cell count bounds the integrated positive part of distance above $O(R)$ by $m^{O(1)} F_n$.

Average over fair transcripts. The nominal likelihood mass averages to one, so the $O(e^{-n(1+E_d)})$ part of the cutoff can go into the exponential error. Use the transcript comparison of §7.1, then project to the chart image and invert. This gives (12) by (7), with slack absorbed by increasing the polynomial. It implies the upper bound in (3).

For (2) use Frostman's lemma at any positive dimension below $d$ in §6, and the upper box bound with any dimension above $d$ in this construction. At $d=3$ use the ambient bound itself. Let the dimensions approach $d$ by continuity. The same argument and (1) apply to zero noise. For a compact semialgebraic set of dimension $d\ge1$, the standard bounded semialgebraic parametrization theorem (the $C^1$ case of Yomdin–Gromov) gives finitely many Lipschitz charts of dimensions at most $d$, hence the packing upper bound, and an embedded smooth patch contains a bi-Lipschitz copy of a small $d$-cube giving the lower probability bound. Whenever also $W(\delta)\asymp\delta$, (3) has sharp exponent $\min(E_d,\beta)$ for $\delta=\exp(-\beta n+o(n))$ tending to zero.

## 8. From coarse location to the regret floor

Write $T=\log(1/\delta)$ and assume small positive $\delta$. For $0<h\le1$,
$$
 R_n\ge\max\{r(\delta),(1-C b\sqrt n\,h)_+ r((1+h)\delta)\}.              \tag{14}
$$
Take a pair witnessing the enlarged width. Precommit common means when available and nearest interval endpoints elsewhere. In the latter case opposite magnitudes $x,y$ exceed $\delta$ and satisfy $x+y\le C\delta$ by Lipschitz continuity and $W(2\delta)=O(\delta)$. Each endpoint is bounded away from both zero and one, since both wrong-action allowances are at least $1/C$ and sum to less than one. The observed difference is $b(1-\delta/x-\delta/y)\le bh$. Conditional relative entropy is $O(b^2h^2)$ even at $z=0$ by the Bernoulli chi-square bound. The chain rule and Pinsker bound total variation by $C b\sqrt n\,h$. Use the triangle inequality on the common part.

**Localization.** One can get within $B_0\delta$ of truth with failure probability $p$ using $C b^{-2}(T+\log(1/p))$ calls. Threshold each chart coordinate. Outside distance $A\delta$ from truth an individual comparison is correct with probability at least $1/2+b/4$ for fixed large $A$, using gap error at most $\delta$. Use three grids with spacing $9A\delta$, staggered by $3A\delta$; at least two have all boundaries farther than $A\delta$ from truth. Search for a bin on each and take medians. Here are details for a good grid on a known interval of length $l$:

* Use a balanced search tree of height $O(1+\log(1+l/\delta))$, with a descending chain below each leaf. At every step use the current interval's internal boundaries to test membership. Move up if outside, staying at the root if necessary; otherwise branch by a split comparison, or descend the chain at a leaf. The chain can be longer than all steps. A majority of $C b^{-2}$ calls per comparison makes all tests in one step jointly correct with conditional probability $\ge7/8$.
* Score a node by the depth of its last common ancestor with the true chain minus the distance from that ancestor. Correct steps add one, others lose at most one. After $C(1+\log(1+l/\delta)+\log(1/p))$ steps a conditional Chernoff bound gives score above the tree height except with probability $p$, which implies the correct bin. This follows also by bounding the conditional moment generating function of the error count by that of a binomial with parameter $1/8$.

Choose the constants for the union over coordinates and grids and project to the nearest chart point. For fixed $z$ there is a sharper version after (12): given $m$ preliminary calls let $U=P_0(m)\delta$. When preliminary error $L\le2U$, restrict attention to the $2U$ model ball about the estimate in $K$. Use the grid search over its coordinate ranges, length $O(U)$, with failure probability $1/[P_0(m)(k+1)]$, projecting within that ball. Keep the subsequent report inside the preliminary window up to a constant, by clipping to its coordinate ranges on represented graphs (when $2U\ge1$, bounded loss suffices). On $L>2U$ the loss is at most $L+O(U)=O((L-U)_+)$; on grid failure inside the window it is $O(U)$. Thus
$$
 m+O(\log(m+1)+\log(k+1))
$$
calls suffice before local work with total exceptional contribution $O(P_0(m)e^{-mE_d}+\delta/(k+1))$. Successful localization yields a model in $K$ and a ball of radius $B_0\delta$ containing truth, with one graph. Use this interpretation of localization in what follows.

**Local upper bounds.** Given such a ball, with $k\ge1$ additional calls the local minimax risk satisfies
$$
 R^{\rm loc}_k\le r((1+h)\delta)+C\delta\exp(-c b^2 k h^2),\qquad C_0\delta\le h\le1.     \tag{15}
$$
If $W((1+h)\delta)\le W(\delta)+A\delta h$ for $0\le h\le1$, one also has
$$
 R^{\rm loc}_k\le r(\delta)+C_A\delta\left(\delta+1/(b\sqrt k)\right).                 \tag{16}
$$
To prove both, fix the ball center $M_0$. Enumerate the vertices $q_j$ of the simplex section $q\cdot v(M_0)=0$. Each uses at most two profiles, by the two equality constraints. Write $t_j(M)=q_j\cdot v(M)/\delta$, bounded by a fixed $B_1$ throughout the ball. For local pairs,
$$
 \left|4d_*(M,N)/\delta-\max_j |t_j(M)-t_j(N)|\right|\le C\delta.                    \tag{17}
$$
Indeed an opposite-sign query has center gap $O(\delta)$. Move it onto the section by mixing $O(\delta)$ of a pin. Its **difference** of gaps changes by $O(\delta^2)$ since the pin is constant. Maximize absolute differences at vertices and apply AM–GM. Conversely, move a vertex by $O(\delta)$ to cancel the pair-average gap, attaining AM–GM up to the same perturbation.

For each vertex update a scalar $s\in[-B_1,B_1]$. Query a gap $\delta(t_j-s)+O(\delta^2)$ by putting weight $\delta|s|/|g_{\rm pin}|$ on a pin of the appropriate sign and rounding; dilution of the old gap is $O(\delta^2)$. Write $Y\in\{-1,1\}$ for the observed sign. At truth put $I=[t_j-2-C\delta,t_j+2+C\delta]$ and $d_s=s-\operatorname{proj}_I s$. Then
$$
 d_s\,\mathbb E[Y\mid\text{past}]\le-c b d_s^2.
$$
For $d_s>0$ the gap is at most $-\delta(2+d_s)$, so the conditional mean is at most $-b d_s/(2+d_s)$; exchange signs for $d_s<0$. Inside $I$ the inequality is automatic. At step $l=0,1,\ldots$ project $s+Y/[cb(l+2)]$ onto the bounded range. Comparing with the old nearest point in $I$, which lies in the range, gives
$$
 \mathbb E[d_{s_{l+1}}^2\mid\text{past}]\le(1-2/(l+2))d_{s_l}^2+(cb(l+2))^{-2}.
$$
Induction gives mean square $O(1/(b^2(l+1)))$. Divide calls among the bounded number of vertices. The maximal excess $u(M)=\max_j(|s_j-t_j(M)|-2-C\delta)_+$ has second moment $O(1/(b^2k))$ at truth.

For (15) use blocks of $\lceil C/(b^2h^2)\rceil$ calls, each giving excess at most $h/2$ at truth with conditional probability at least $7/8$. Use coordinate medians across blocks. Except with probability $C\exp(-c b^2kh^2)$, truth lies in the retained set $u\le h/2$ for those medians. By (17) every pair there has $d_*\le(1+h)\delta$ for $C_0$ large. Report coordinate midranges, using the center for an empty set. Failure costs $O(\delta)$, also covering insufficient calls for a block. For (16) use one run. By (17), the width assumption and the bounded local diameter,
$$
 e(M,N)\le W(\delta)+C_A\delta(\delta+u(M)+u(N)).
$$
In each coordinate give every local model $M$ an interval centered on its value of radius $r(\delta)+C_A\delta(\delta+u(M))$. These intervals intersect pairwise and hence jointly. Clip a point of the intersection to the local range. The true interval and the moment estimate give (16).

**Consequences.** Suppose $W(\delta)\asymp\delta$. Given the local ball, $o(T)$ calls suffice uniformly over centers for risk $r(\delta)+o(\delta)$ exactly when for each fixed $a>0$,
$$
 W((1+a/\sqrt T)\delta)-W(\delta)=o(\delta).                              \tag{18}
$$
Take $B_0$ large enough to include any witness pair at $2\delta$ centered on one member. Necessity is (14) on that ball. For sufficiency let $a$ tend to infinity slowly by diagonalization, $a=o(\sqrt T)$, and use $h=a/\sqrt T$, $k=\lceil T/a\rceil$ in (15) at fixed $z$. For a positive-dimensional semialgebraic target (11) guarantees (18) and even $W((1+o(1))\delta)/W(\delta)\to1$. In that case take $m=\lceil T/E_d+C\log T\rceil$, $k=\lceil\log T\rceil$, $h=k^{-1/4}$. Equations (12), (15) and the sharper localization give the assertion of §1 with $T/E_d+O(\log T)$ calls. The matching leading lower bound is §6. For prescribed higher precision (6) works even below the resolution of (17).

## 9. An exact three-parameter transition down to arbitrary excess

Take $\lambda=1/8$, gap $+1$ on unequal bits and $-1$ on equal bits (pay the winning action one and the other zero). Restrict to $X\to Y$ and
$$
 1/4\le a\le3/4,\qquad (u,v)=(1-b_0,b_1)\in[5/8,B]^2,\qquad B=7/8.
$$
The edge margin holds. Pure profiles read $2p-1$ and its negative for $p=a,u,v$, and both constant signs. This gives the inverse hypothesis even against the ambient class: both interventional pairs are read, and a different graph would make the child pair constant. On the slice $a=1/2$ every gap is affine in $u,v$, bounded by one on their full probability square. This follows by conditioning on the intervened root, whose distribution is fixed independently of the children.

For $0<\delta\le1/16$ set
$$
 s=(1-\delta)/(1+\delta),\qquad C=(1+s^2)/2,\qquad S=(1-s^2)/2.
$$
Then $W(\delta)=2BS$ and $r=BS$. Indeed for a child pair $p_1=t^2 p_2<p_2$ the gap $p/(t p_2)-1$ is available in the closure by mixing the reading with $-1$, since $t p_2\ge1/2$. Its overlap threshold is $(1-t)/(1+t)$, so compatible pairs have width at most $p_2(1-s^2)$. For the root use $(p-w)/\max(w,1-w)$ at the arithmetic midpoint $w$, giving threshold at least the distance divided by three. Since $3\delta\le2BS$ the child bound dominates.

For equality take one child from $B$ to $Bs^2$ with the others fixed. More generally, along any radial segment from a child vector to $s^2$ times that vector the gap has form $Ar+c$, $s^2\le r\le1$, $|c|\le1$. Opposite endpoint magnitudes $x$ at $s^2$, $y$ at $1$ satisfy $x+s^2y\le1-s^2$ by extrapolation to zero, in either sign order. Since
$$
 (x+s^2y)(x+y)-(1+s)^2xy=(x-sy)^2,
$$
the threshold is at most $\delta$. The same extrapolation holds along the one-child segment by extending that probability to zero. All chosen endpoints are in the box. This proves the exact floor $7\delta/[4(1+\delta)^2]$.

### The extra sample lower bound

For $0<t\le\delta/10$, put $q=B-t$, take $a=1/2$ and choose two independent fair signs $\sigma,\tau$. The four child vectors are
$$
                 (q+\tau t,q-\tau t)(C+\sigma S).
$$
They lie in the box since $s\ge15/17$. For each $\tau$ use a precommitted policy shared over $\sigma$, possible by radial overlap. Moreover the two such policies can be chosen close. Here are details that also handle exact zero channel noise.

For each query the interval common to two models has constraints $(1-p)x\le\delta$, $p y\le\delta$, where $x$ is the larger signed gap and $y$ the larger negated gap. Changing $\tau$ changes each by at most $8t$ since the affine slopes are at most two in magnitude. Choose common means for the two intervals when they meet; otherwise choose their nearest endpoints $p>p'$. Write $X,Y$ for the two constraints' coefficients of the upper interval and $X',Y'$ for the lower. Then $(1-p)X=\delta$ and $p'Y'=\delta$, whereas $pY\le\delta$ and $(1-p')X'\le\delta$. Subtraction gives
$$
 p-p'\le (8t/\delta)\min(p,1-p').
$$
For example $(p-p')Y'\le p(Y'-Y)$ and $Y'\ge\delta$; the other inequality uses $X$. After flipping, the difference is multiplied by $b$ and each larger probability used here falls by at most a factor two. The squared difference of square roots is bounded by the squared probability difference divided by the larger probability. Thus one minus the Bernoulli affinity is at most $(16bt/\delta)^2$. Summing conditional affinity losses gives total variation of the two transcript laws at most $\sqrt{2n}\,16bt/\delta$, including arbitrary adaptation and private randomization.

For a reported pair write $U,V$ for its half-sum and half-difference. Its maximum error equals
$$
 |U-q(C+\sigma S)|+|V-\tau t(C+\sigma S)|.
$$
Wrong graphs can first be replaced by any child report in the box. Since $\sigma$ is hidden even conditional on $\tau$ and the entire transcript, its average loss is at least $qS+|V-\tau t C|$. Integrate the second term against the common part of the two laws. This gives the finite inequality
$$
 R_n\ge BS+t\{C(1-16\sqrt{2n}\,bt/\delta)-S\}.                            \tag{19}
$$
Taking $t=c\delta/\max(1,b\sqrt n)$ gives $R_n\ge r+c'\delta/\max(1,b\sqrt n)$. This lower bound retains the **exact** floor before adding testing loss. For the search term in (4) use the packing converse at error $r+\eta\le3\delta$ for small $\delta$. For $\delta$ away from zero, the two root endpoints still force $\Omega(b^{-2})$ calls: the common mass must be at most $2(r+\eta)/(1/2)\le 3/4$, and one-bit affinity is at least $\sqrt{1-b^2}$, giving this order as $b\to0$ and at least one call otherwise. This also covers $\eta$ a fixed fraction of $\delta$ in inverting (19).

### Matching upper bound

Use §8 localization with failure probability at most $\eta/4$; its cost is $O(b^{-2}(\log(1/\delta)+\log(\delta/\eta)))$. Clip each coordinate bracket to its box, with starting width $O(\delta)$. Put $d_0=2BS$. At width $d_0+l$, $l>0$, keep either end interval of width $d_0+3l/4$. The inner endpoints of the two discarded tails are $d_0+l/2$ apart. Use the scalar witness above at those two endpoints. Its threshold is at least $\delta+c l$: for the root use $d_0/3\ge\delta$, and for children the inverse width $4p_2 x/(1+x)^2$ at threshold $x$ has derivative at most $4B$. The gap is increasing in that probability. The possible observed means on the two tails are therefore separated by at least
$$
 b(1-\delta/(\delta+c l))\ge c' b l/\delta.
$$
Round the mixture finely enough to retain half this separation and compare the sample mean to the midpoint of the forbidden interval. A point in the overlap needs no correct classification.

Stop when $l\le\tau\delta$, skipping shorter starting brackets. At a step with excess $l$ take
$$
 \left\lceil C b^{-2}(\delta/l)^2[1+\log(l/(\tau\delta))]\right\rceil
$$
samples, so the conditional probability of first exclusion is at most $(\tau\delta/l)^2$. After a first exclusion the final midpoint costs at most $d_0/2+l$, since all subsequent intervals are nested inside this parent with widths at least $d_0$. Without exclusion it costs at most $d_0/2+\tau\delta/2$. The geometric progression over $l$ bounds the expected maximum excess by $O(\tau\delta)$ and the number of calls by $O(b^{-2}\tau^{-2})$. Take $\tau=c\eta/\delta$. This proves (4). For fixed $z$, substituting the sharper localization after (12) also yields
$$
 R_{m+\lceil C'\log(m+1)\rceil+k}\le r+C'\delta/\sqrt k+C'm^A e^{-mE_3};
$$
the extra $O(\log(k+1))$ localization calls fit in half of $k$ for large $k$ and bounded $k$ is covered by adjusting constants.

## 10. A discontinuous transition with the same utility

Keep the preceding parity model but vary a single child $p=b_1$, fixing $a=1/2,b_0=1/8$. Use $B=7/8$, $B_0=3/4$ and
$$
 K_p=[5/8,B_0]\cup\{B\}\cup\{B-t_j:j\ge3\},\quad
 t_j=2^{-2^j},\quad d_j=\frac{\sqrt B-\sqrt{B-t_j}}{\sqrt B+\sqrt{B-t_j}},\quad
 T_j=\log(1/d_j),\quad \delta_j=(1-1/T_j)d_j.
$$
The scalar witness and extrapolation in §9 give exact $d_*(p,q)=(\sqrt q-\sqrt p)/(\sqrt q+\sqrt p)$ for $p\le q$. At $t=\delta_j$ and $t=(1+1/(2T_j))\delta_j$ the width is $4 B_0 t/(1+t)^2$ for large $j$. Indeed the interval is apart from the sequence, and any pair involving an index $\le j$ in the sequence has spacing at least $t_j-t_{j+1}$. The allowed width there is bounded by $4Bt/(1+t)^2$, smaller than $t_j=4B d_j/(1+d_j)^2$ by order $t_j/T_j$, whereas $t_{j+1}=t_j^2$. All later spacings are at most $t_{j+1}=t_j^2$, whose ratio to the displayed interval width tends to zero. At $d_j$ the width is exactly $t_j$.

By (14) any $n=o(b^{-2}T_j^2)$ gives $\liminf R_n(\delta_j)/r(\delta_j)\ge B/B_0=7/6$. For every fixed relative tolerance strictly between zero and $1/6$, the required budget is $\Theta(b^{-2}T_j^2)$: the lower constant follows from (14) with $h=1/(T_j-1)$, and localization followed by (15) with $h=1/(2T_j)$ gives the upper. Thus even a locus containing an interval and having linear width can require a quadratic rather than a linear logarithmic budget. The finite values in §§2–3 apply on either side of such jumps and in their transition windows.

## Sources and formal scope

The problem is [MAIS-O35](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md). Relevant prior work includes [Richens and Everitt](https://arxiv.org/abs/2402.10877), [Sneiderman on overlap](https://github.com/Math-for-AI-Safety/MAIS/issues/4), [Haslam on two-point recovery and the scalar capacity converse](https://github.com/Math-for-AI-Safety/MAIS/issues/51#issuecomment-7385171298), and [the compatibility-radius and finite-game results for O2](https://github.com/Math-for-AI-Safety/MAIS/issues/69). The Gallager moment function appears in [Merhav's modulation-estimation bounds, especially (81)](https://www.ee.technion.ac.il/people/merhav/papers/p156.pdf); see also [Shayevitz and Feder](https://arxiv.org/abs/0909.4828) for posterior matching. Here the achievability proof uses rational interventions under a hard query budget. We use the standard Frostman measure lemma and the bounded semialgebraic parametrization theorem solely to convert dimension into the stated ball and packing hypotheses.

`Recovery.lean` proves the risk comparison and finite-game equivalence (5) for general bounded experiments with finite lotteries, the coupled precommitted-world mesh bound underlying (6), interval overlap, the adaptive affinity test bound, and the entire four-world inequality (19) for any question family satisfying the affine slice and table-loss properties verified at the start of §9. `Radial.box_lower` quantifies over budgets, regret, channel and the auxiliary displacement. The compactness, geometry, asymptotics, search constructions and upper bounds are proved in this note. The file checks the axiom dependencies of its main results.
