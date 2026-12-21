# MAIS-O35: the exact noisy error exponent for three causal probabilities, the regret floor, and the two-point risk

This note proves that, at zero regret and with each answer flipped independently with probability $`z \in (0, 1/2)`$, the minimax expected error for recovering the three parameters of the two-variable causal model in [MAIS-O35](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md) decays like $`e^{-nE}`$ up to polynomial factors, where

```math
E = \tfrac13\log 2 - \tfrac43\log\bigl(z^{3/4} + (1-z)^{3/4}\bigr).
```

Both directions are proved on paper, and the analytic identities the proofs rely on are machine-checked in Lean 4. We then extend the result to an unknown graph, a general utility and positive regret $`\delta`$, where the risk is $`\max(e^{-nE}, \delta)`$ up to polynomial factors, and we show that an analyst who may only pin variables, with the order of coordinates fixed in advance, achieves only the smaller exponent $`E_0(1)/3`$, where $`E_0`$ is Gallager's function of the binary symmetric channel (Section 1). Finally, we determine the constant at the regret floor: on the parity box the risk with an unlimited budget is exactly $`7\delta/(4(1+\delta)^2)`$, and we show how many answers it takes to come close to this floor, there and on general compact targets. We also solve Haslam's two-point problem exactly at every finite budget (Sections 10–13).

**Credits.** Seinari's AI-assisted research group divided this work as follows. The attainment proof, the fair-transcript converse and the extensions to an unknown graph and positive regret (Sections 1–8, except Section 2.2), and the results on the regret floor, on compact targets and on the two-point problem (Sections 10–13), come from Sara's part of the group. Talya's part of the group checked Sections 1–13 line by line, wrote out the channel-change converse of Section 2.2 in full from a sketch by Sara's part of the group, proved the fixed-schedule theorem for coordinate pins (Section 9), formulated the compact-target example of Section 12.2 on a causal locus, formalized the analytic core in Lean 4, and ported the Lean certificates of Section 10.2 from Sara's part of the group (Section 14). The work builds on Benjamin Haslam's (`@humanaiconvention`) results in [issue #51](https://github.com/Math-for-AI-Safety/MAIS/issues/51), in particular his scalar converse and his two-point problem, on Rob Sneiderman's overlap analysis for MAIS-O34 in [issue #4](https://github.com/Math-for-AI-Safety/MAIS/issues/4), and on earlier work of Merhav and of Shayevitz and Feder; Section 15 describes these connections. A few clarifications added during checking are marked *Editorial remark* below; none of them changes a statement or a constant.

Logarithms are natural throughout.

## 0. Setting and results

**Setting.** We use the two-variable family $`\mathcal M_2(\lambda)`$ of MAIS-O35 ([MAIS-A2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex), Definition 5.1). For Theorem A the graph is known to be $`X \to Y`$ and the utility is the parity utility, whose action gap is $`+1`$ when the two bits differ and $`-1`$ when they agree. The unknown parameter is $`\theta = (a, b_0, b_1)`$, where $`a = P(X = 1)`$ and $`b_i = P(Y = 1 \mid X = i)`$, and it ranges over the box

```math
B = [1/4, 3/4] \times [1/8, 3/8] \times [5/8, 7/8].
```

An analyst asks $`n`$ questions. Each question names a rational mixture of the sixteen intervention profiles, in which each variable is left alone, complemented, or pinned to $`0`$ or $`1`$. The answer is the agent's action, which is optimal for that mixture; at a mixture where both actions are optimal, the adversary may return either bit or any precommitted mixture of them. Each returned action is then flipped independently with probability $`z \in (0, 1/2)`$, which is the problem's corruption level $`\zeta`$. Questions may depend on earlier answers and on private randomness, the budget $`n`$ is a hard cap, and computation between questions is unrestricted. After $`n`$ answers the analyst reports $`\hat\theta`$ and pays $`\|\theta - \hat\theta\|_\infty`$. The minimax risk $`R_n`$ is the smallest worst-case expected loss, where the worst case is over $`\theta \in B`$ and over admissible tie behaviour.

**Theorem A (known graph, zero regret).** Fix $`z \in (0, 1/2)`$ and put

```math
E = E(z) = \tfrac13\log 2 - \tfrac43\log\bigl(z^{3/4} + (1-z)^{3/4}\bigr) = \min_{0 < q < 1}\Bigl[D_{\mathrm{KL}}(q \Vert z) + \tfrac13\bigl(\log 2 - h(q)\bigr)\Bigr],
```

where $`h`$ is binary entropy in nats and $`D_{\mathrm{KL}}`$ is binary relative entropy. There are positive constants $`c`$, $`C`$ and $`k`$, depending only on $`z`$, such that for all sufficiently large $`n`$

```math
c\,n^{-1/3}e^{-nE} \le R_n \le C\,n^{k}e^{-nE}.
```

The lower bound holds even if the analyst may ask arbitrary measurable yes/no questions about $`\theta`$. The upper bound is attained by a finite private lottery over deterministic question trees whose questions are rational mixtures, and it holds against arbitrary tie responses.

In words, each additional decimal digit of accuracy asymptotically costs $`\log(10)/E`$ answers. At $`z = 0.1`$ we have $`E = 0.10173`$, so a digit costs $`22.63`$ answers, compared with $`9.97`$ answers without noise and $`18.77`$ answers predicted by the reciprocal of the channel capacity. The capacity prediction is too optimistic for every $`z \in (0, 1/2)`$: the inequality $`E(z) < \tfrac13(\log 2 - h(z))`$ holds because the minimizing $`q`$ in the formula above is $`q_* = z^{3/4}/(z^{3/4} + (1-z)^{3/4})`$, which differs from $`z`$ (at $`z = 0.1`$, $`q_* = 0.1614`$).

**Theorem B (unknown graph, general utility, positive regret; Section 8).** Fix a utility whose gap table satisfies the margin conditions (M2), (M3) and (M6) of MAIS-A2, and a compact locus in $`\mathcal M_2(\lambda)`$ on which $`r_M(\delta) \le L\delta`$ for all sufficiently small $`\delta > 0`$, uniformly over the locus. Measure error by the problem's model distance, which is $`1`$ for a wrong graph and the maximum table error otherwise, and let $`R_n(\delta)`$ be the minimax risk against regret-$`\delta`$ adversaries with flip probability $`z`$. Then, with constants depending on the utility, the locus and $`z`$, and uniformly for sufficiently small $`\delta \ge 0`$,

```math
R_n(\delta) \le C\,n^{k}\bigl(e^{-nE} + \delta\bigr),
```

and if the locus contains a three-dimensional cube of parameters for at least one of the two graphs, also $`R_n(\delta) \ge c\max\{n^{-1/3}e^{-nE}, \delta\}`$. In particular, under this interior-cube hypothesis, if $`\delta = \exp(-\beta n + o(n))`$ with $`\beta > 0`$, the error exponent is exactly $`\min(E, \beta)`$. The polynomial factors hide the constant in front of $`\delta`$; Theorem D determines it on the parity box.

**Theorem C (coordinate pins with a fixed schedule; Section 9).** Suppose that in the setting of Theorem A every question reads a single coordinate through a threshold (pin one variable and mix with hard pins), and that which coordinate is read at each step is fixed before any answer arrives, possibly by private randomization, while the thresholds may adapt. Then the error exponent is exactly one third of Gallager's function at $`\rho = 1`$,

```math
E_{\mathrm{fix}}(z) = \tfrac13 E_0(1) = \tfrac13\Bigl(\log 2 - \log\bigl(1 + 2\sqrt{z(1-z)}\bigr)\Bigr),
```

which is strictly smaller than $`E(z)`$ for every $`z \in (0, 1/2)`$. At $`z = 0.1`$ a decimal digit then costs $`30.96`$ answers instead of $`22.63`$.

**Theorem D (regret floor on the parity box; Section 10).** Let $`0 \le z < 1/2`$ and $`0 < \delta \le 1/16`$. On the box $`B`$ with the parity utility, the minimax risk with an unlimited budget is exactly

```math
R_\infty(\delta) = \frac{7\delta}{4(1+\delta)^2},
```

which is half the largest distance between two models of the box that a regret-$`\delta`$ agent can make indistinguishable. With $`n + \lceil C\log n\rceil + N`$ answers the risk exceeds this floor by at most $`C\delta/\sqrt N + C\,n^ke^{-nE}`$, so coming within a factor $`1 + o(1)`$ of the floor as $`\delta \to 0`$ costs $`\log(1/\delta)/E + O(\log\log(1/\delta))`$ answers.

**Theorem E (compact targets; Sections 11–12).** For a compact locus as in Theorem B, the risk with an unlimited budget is, for small $`\delta`$, half the *ambiguous width* $`W_K(\delta)`$, the largest model distance between two models of the locus that a regret-$`\delta`$ agent can make indistinguishable. For semialgebraic loci the coefficient $`\lim_{\delta \to 0} W_K(\delta)/(2\delta)`$ exists and has an explicit formula, but for general compact loci it need not converge. How many answers it takes to approach the floor depends on how fast $`W_K`$ grows just above $`\delta`$. We give a two-sided finite-budget law, a criterion for when $`O(\log(1/\delta))`$ answers suffice, and a compact causal locus with an interior interval that needs on the order of $`\log^2(1/\delta)`$ answers to come within a fixed relative tolerance of its floor.

**Theorem F (Haslam's two-point problem; Section 13).** For Haslam's two models at distance $`s`$, with regret $`\delta < s/2`$, flip probability $`z`$, witness error $`p = z + (1-2z)\delta/s`$ and $`\gamma = 1 - 2p`$, the unrestricted adaptive minimax risk with $`n`$ queries equals $`s`$ times the value of an explicit finite recursion over a one-parameter family of tilted witness questions, (16)–(17). For $`\gamma > s`$ and two queries,

```math
\frac{R_2^*}{s} = p - \frac{p - z}{2}\Bigl[1 - s\gamma - \sqrt{(1-s^2)(1-\gamma^2)}\Bigr],
```

attained by asking the witness first and then tilting toward the observed answer; at Haslam's triple $`(s, \delta, z) = (1/8, 1/32, 0)`$ this is $`(17 + 3\sqrt{21})/128 = 0.24021661785\ldots`$, strictly below the best randomized nonadaptive value $`0.24171696386\ldots`$. For long budgets the witness alone attains the best exponent, $`-\log\bigl(2\sqrt{p(1-p)}\bigr)`$.

**Status of each claim.**

- Theorem A is a paper proof (Sections 1–6). The analytic identities it uses, including the exact one-answer identity behind the converse for arbitrary adaptive question trees over a finite parameter set, are machine-checked in Lean 4 (Section 14). The measure-theoretic parts are not formalized.
- Theorem B is a paper proof (Sections 7–8) and is not formalized.
- Theorem C is a paper proof (Section 9); the strict inequality $`E_0(1)/3 < E`$ is machine-checked (Section 14).
- Theorem D is a paper proof (Section 10). The overlap inequality at a child coordinate, its extremal question and its inversion are machine-checked in Lean 4 (Section 14). The excess-loss bound of Section 10.3 is written as a proof sketch that modifies Sections 3–8.
- Theorem E is a paper proof (Sections 11–12) and is not formalized.
- Theorem F is a paper proof (Section 13) and is not formalized. At Haslam's triple, an exact rational enumeration of all two-call trees over a menu of seven questions (which gives $`123/512`$, just above the infimum over the full menu) checks the endpoint reduction, and we checked the two-call formula numerically against the recursion (16), on a discretized menu at three parameter triples, to within $`10^{-7}`$.
- Whether adaptive coordinate pins attain $`E`$ is open (end of Section 9).

## 1. A general halfspace theorem, and how the causal experiment fits it

**Setting for Sections 1–6.** An unknown point $`x`$ lies in a bounded set in $`\mathbb R^d`$ that contains a cube of positive side. The analyst asks adaptive *rational affine sign queries*: it names a rational affine function of $`x`$, and the noiseless answer is its sign, with either bit or any mixture allowed at equality. Each answer passes through an independent flip of probability $`z`$. The loss is $`\|x - \hat x\|_\infty^s`$ for a fixed $`s > 0`$. We put

```math
\rho = s/d, \qquad \alpha = \frac{1}{1+\rho}, \qquad E_0(\rho) = \rho\log 2 - (1+\rho)\log\bigl(z^\alpha + (1-z)^\alpha\bigr), \qquad D = -\log\bigl(2\sqrt{z(1-z)}\bigr).
```

Here $`E_0`$ is Gallager's function of the binary symmetric channel and $`D`$ is the Chernoff information between the two answer laws $`\mathrm{Bern}(z)`$ and $`\mathrm{Bern}(1-z)`$.

**Theorem 1 (halfspace theorem).** If $`E = E_0(\rho) < D/2`$, then for all sufficiently large $`n`$, with positive constants independent of $`n`$,

```math
c\,n^{-\rho}e^{-nE} \le R_n \le C\,n^{k}e^{-nE}. \qquad \text{(1)}
```

The lower bound allows arbitrary measurable binary questions with feedback.

The condition $`E_0(\rho) < D/2`$ holds for every $`0 < s \le d`$. To see this, note that differentiation gives the variational formula

```math
E_0(\rho) = \min_{0 < q < 1}\bigl\{D_{\mathrm{KL}}(q \Vert z) + \rho\bigl(\log 2 - h(q)\bigr)\bigr\},
```

with minimizer $`q = z^\alpha/(z^\alpha + (1-z)^\alpha)`$. Because $`\log 2 - h(q) \ge 0`$, the function $`E_0`$ increases with $`\rho`$, and $`E_0(1) = -\log\bigl((1 + e^{-D})/2\bigr) < D/2`$ by the strict inequality between arithmetic and geometric means. At positive noise the minimizer differs from $`z`$, which gives a strict loss against the Shannon prediction $`\rho(\log 2 - h(z))`$.

**Realizing affine signs with interventions.** Write $`\theta = (a, b_0, b_1)`$ for the root probability and the two child probabilities of $`X \to Y`$. Under the parity utility, pinning $`Y = 0`$ and leaving $`X`$ intact gives the action gap $`2a - 1`$. Pinning $`X = i`$ and leaving $`Y`$ intact gives $`2b_0 - 1`$ for $`i = 0`$ and $`-(2b_1 - 1)`$ for $`i = 1`$. Complementing the unpinned variable changes the sign of the gap; for the root query one can instead pin $`Y = 1`$. Two hard pins give a constant gap of either sign. Now expand any rational affine form in the basis $`1`$, $`2a - 1`$, $`2b_0 - 1`$, $`2b_1 - 1`$, and mix the signed profiles in proportion to the absolute values of the coefficients. The resulting gap is a positive multiple of the form, so the agent's optimal action realizes its sign exactly.

On the box $`B`$ we apply (1) with $`d = 3`$ and $`s = 1`$ and clip reports to $`B`$. For the converse, the adversary always chooses the deterministic optimal action, even at ties. This covers all mixtures of the sixteen profiles, including those whose gap is a nonlinear function of $`\theta`$, because the lower bound in (1) allows arbitrary measurable questions. Inverting (1) gives $`N(\varepsilon, 0, z) \sim \log(1/\varepsilon)/E`$. Without noise ($`z = 0`$), ordinary coordinate bisection and volume packing give the exponent $`(\log 2)/3`$. For the scalar problem of the root probability with known children, the same theorem with $`d = s = 1`$ gives the exponent $`E_0(1)`$.

*Editorial remark.* "The deterministic optimal action, even at ties" should be read as one fixed tie rule, for example action $`0`$ whenever the gap is $`0`$. With such a rule every noiseless answer is a fixed measurable function of $`\theta`$, which is what Section 2 uses.

## 2. Converse

### 2.1 Fair transcripts

We work first on the unit cube with the uniform prior. Under a reference law, draw independent fair answer bits. Conditional on the analyst's seed, let $`f(x)`$ be the likelihood of the transcript so far at the point $`x`$, relative to this reference law; initially $`f = 1`$. At the next answer, the two possible updates $`f_+`$ and $`f_-`$ multiply $`f`$ pointwise by

```math
u = 2(1-z), \qquad v = 2z,
```

in one order or the other, depending on whether the answer agrees with the noiseless answer at $`x`$. Write $`\mu(S) = \int_S f`$ for the likelihood mass of a set $`S`$, write $`\bar\mu = \mu([0,1]^d)`$ for the total mass, and define the volume score

```math
A(f) = \Bigl(\int f^\alpha\Bigr)^{1/\alpha}.
```

Averaging $`\int f_\pm^\alpha`$ over the two answers multiplies $`\int f^\alpha`$ exactly by $`(u^\alpha + v^\alpha)/2 = e^{-\alpha E}`$, whatever the question was. By induction over the question tree and convexity of the $`1/\alpha`$ power (Jensen's inequality), $`\mathbb E_{\mathrm{fair}} A(f_n) \ge e^{-nE}`$.

To relate $`A`$ to the risk, fix a reported point $`y`$, clipped to the cube, and put $`\Phi(x) = \|x - y\|_\infty^s + \xi^s`$ with $`0 < \xi < 1`$. Hölder's inequality with exponents $`1/\alpha`$ and $`1/(1-\alpha)`$ gives

```math
A(f) \le \Bigl(\int f\Phi\Bigr)\Bigl(\int \Phi^{-d/s}\Bigr)^{s/d} \le C\bigl(1 + \log(1/\xi)\bigr)^{\rho}\Bigl(\int f\Phi\Bigr).
```

The second inequality holds because the ball of radius $`\xi`$ around $`y`$ and each successively doubled shell contribute a bounded amount to $`\int \Phi^{-d/s}`$. Under fair averaging, $`\int f\Phi`$ is the true Bayes risk plus $`\xi^s`$. Taking $`\xi = e^{-n(1+E)/s}`$ therefore proves the lower bound in (1). A cube inside the target set changes only the constant, by scaling, and private randomization averages the same inequality.

### 2.2 A second converse by change of channel

This second proof gives only the exponent, without the polynomial prefactor, but it explains the formula for $`E`$ as an optimization over an auxiliary flip rate. At $`d = 1`$ it is Haslam's scalar converse. Write $`\mathrm{Cap}(q) = \log 2 - h(q)`$ for the capacity of a binary symmetric channel with flip probability $`q`$. We take $`d = 3`$ and $`s = 1`$, as in Theorem A; the same argument works for general $`d`$ and $`s`$ with $`\rho = s/d`$ in place of $`1/3`$.

Fix the deterministic tie rule of Section 1, so that every question is a yes/no question "$`\theta \in S`$" for some measurable set $`S`$; the questions need not be halfspaces. Take a cube $`K_0`$ of side $`1/4`$ inside the box (for example $`[1/4, 1/2] \times [1/8, 3/8] \times [5/8, 7/8]`$). Fix the analyst's seed, which leaves a deterministic tree of depth $`n`$; because the $`o(1)`$ error terms below depend only on the number of flips and not on the tree, averaging over seeds preserves the resulting lower bound.

Fix $`q \in (z, 1/2)`$, a rate $`R > \mathrm{Cap}(q)`$, and $`\tau > 0`$. Pack $`K_0`$ with a grid of $`N_{\mathrm{grid}}`$ points at spacing $`2\varepsilon`$, where $`\varepsilon = e^{-nR/3}`$, so that $`\log N_{\mathrm{grid}} = nR + O(1)`$. Draw the index $`J`$ of a grid point uniformly; then the expected loss is at least $`\varepsilon`$ times the probability that nearest-grid-point decoding of the report differs from $`J`$. We compare three laws of the answers:

- Under the fair reference law, the answers are fair bits independent of $`J`$, so decoding succeeds with probability $`1/N_{\mathrm{grid}}`$.
- Under the auxiliary law $`\mathbb P_q`$, the answers are the noiseless answers flipped with probability $`q`$. For every adaptive tree the number of flips $`N_{\mathrm{flip}}`$ is $`\mathrm{Bin}(n, q)`$, since each flip is a fresh coin given the past. The log-likelihood ratio against the fair law is $`(n - N_{\mathrm{flip}})\log(2(1-q)) + N_{\mathrm{flip}}\log(2q)`$, which by the weak law of large numbers is at most $`n(\mathrm{Cap}(q) + \tau)`$ outside an event of $`\mathbb P_q`$-probability $`o(1)`$. Hence $`\mathbb P_q(\text{success}) \le o(1) + e^{n(\mathrm{Cap}(q) + \tau)}/N_{\mathrm{grid}}`$, which tends to $`0`$ when $`\mathrm{Cap}(q) + \tau < R`$.
- Similarly, the log-likelihood ratio of $`\mathbb P_q`$ against the true law $`\mathbb P_z`$ is at most $`n(D_{\mathrm{KL}}(q \Vert z) + \tau)`$ outside an event of $`\mathbb P_q`$-probability $`o(1)`$. Changing measure on the failure event gives $`\mathbb P_z(\text{failure}) \ge (1 - o(1))e^{-n(D_{\mathrm{KL}}(q \Vert z) + \tau)}`$.

So the risk is at least $`(1 - o(1))\exp\bigl(-n(R/3 + D_{\mathrm{KL}}(q \Vert z) + \tau)\bigr)`$. Letting $`R`$ decrease to $`\mathrm{Cap}(q)`$ and $`\tau`$ to $`0`$, and optimizing over $`q`$, shows that the exponent is at most $`\min_q\bigl[D_{\mathrm{KL}}(q \Vert z) + \mathrm{Cap}(q)/3\bigr] = E_0(1/3)`$ by the variational formula. The optimizer $`q_* = z^{3/4}/(z^{3/4} + (1-z)^{3/4})`$ lies in $`(z, 1/2)`$, so restricting $`q`$ to that interval loses nothing.

At $`d = 1`$, Haslam's bit-valued $`C_1(\zeta) = -\log_2\bigl(\tfrac12 + \sqrt{\zeta(1-\zeta)}\bigr)`$ equals $`E_0(1)/\log 2`$, so this argument specializes to his scalar converse.

## 3. Keeping likelihood cells thick

From here on we prove the upper bound in (1), and all queries are planes. Along one path of the tree, the first $`t`$ planes partition the cube into $`O_d((t+1)^d)`$ full-dimensional convex cells: adding a plane creates at most as many new cells as the induced arrangement on that plane has, which gives the bound by induction. We ignore cell boundaries, which have Lebesgue measure zero. Within each cell $`Q`$ the likelihood $`f`$ is constant.

At each step we choose a unit normal so that **every** determinant of $`d`$ distinct directions, taken from the normals used so far on the path together with the $`d`$ coordinate directions, has absolute value at least $`1/P(n)`$ for some fixed polynomial $`P`$. This leaves room for one further constraint in Section 5. Here and below, a *direction* means a line, so two opposite faces of the cube use the same direction. In dimension one there is only one direction, and we use it at every step.

For $`d \ge 2`$, exclude the normals at distance at most $`\tau = c_d(n+1)^{-d}`$ from the span of any set of $`d - 1`$ old directions, including coordinate directions. Each excluded band has spherical probability $`O_d(\tau)`$, so for small enough $`c_d`$ the bands together cost less than $`1/4`$. A smaller independent subset extends to $`d - 1`$ directions using coordinate axes. Gram–Schmidt orthogonalization in order of insertion therefore gives a determinant of at least $`\tau^d`$. The directions that remain admit rational vectors before normalization.

**Thickness lemma.** With this choice of normals, there is a polynomial $`P_1`$ such that every cell $`Q`$ at every time satisfies

```math
\mu(Q)\,\bigl(\mathrm{diam}_\infty Q\bigr)^s \le P_1(n)^s A(f). \qquad \text{(2)}
```

The proof below also handles the parallel planes needed in Section 8. We allow each query direction to carry a stack of parallel planes, with one multiplier in $`[v, u]`$ for the entire stack that is constant between successive planes, and define cells using all of these planes.

Take a cell whose max-norm diameter is $`\ell`$, and two points of its closure attaining this diameter. Let $`c`$ be their midpoint and $`\nu`$ their Euclidean unit direction. At most $`d - 1`$ distinct normal directions $`\omega`$ satisfy $`|\omega \cdot \nu| < \gamma = 1/(2dP(n))`$: otherwise, expanding the determinant of $`d`$ such directions along $`\nu`$ would give an absolute value of at most $`d\gamma`$, contradicting the determinant bound. Every plane in any other direction does not cross the segment between the two points, so it lies at distance at least $`\gamma\ell/2`$ from $`c`$. In the ball of radius $`\gamma\ell/4`$ about $`c`$, intersected with the unit cube, the density is therefore at least $`(v/u)^{d-1}`$ times the value of $`f`$ on the cell, almost everywhere, and the volume of this region is at least $`c_d(\gamma\ell)^d`$. Writing $`f_Q`$ for the value of $`f`$ on the cell, we get

```math
\int f^\alpha \ge c_{d,z,\alpha}(\gamma\ell)^d f_Q^\alpha, \qquad \mu(Q)\ell^s \le f_Q\ell^{d+s}, \qquad \text{(2a)}
```

and since $`d/\alpha = d + s`$, these two inequalities give (2), both for single cuts and for stacks.

*Editorial remark.* The volume bound $`c_d(\gamma\ell)^d`$ uses that the ball has radius $`\gamma\ell/4 \le 1/4`$, which holds because $`\ell \le 1`$ and $`\gamma \le 1`$, and that its center lies in the closed cube.

## 4. Protecting distant alternatives as they first become relevant

The volume score $`A`$ alone does not control the risk: two small, well-separated regions can both keep appreciable likelihood mass while $`A`$ is small. We therefore add pair scores for such regions, but only from the moment they could matter, because introducing all of them from the start would require exponentially many.

Let $`m = n + 1`$. We use dyadic scales $`r = 1, 1/2, \ldots, 2^{-J}`$ with $`J = \lceil n(1+E)/(s\log 2)\rceil`$. At each scale, grid the cube into boxes of side $`r/m`$. A *potential pair* at scale $`r`$ consists of two boxes $`U`$ and $`V`$ whose centers are at max-norm distance in $`[r/2, 3r]`$; each box has $`O_d(m^d)`$ possible partners. The score of a pair is

```math
B_{r,U,V}(f) = r^s\sqrt{\mu(U)\,\mu(V)}.
```

We activate a pair permanently the first time **either** of its boxes meets a cell of diameter at most $`r`$ in positive volume; this includes time zero. Along any path, the number of pairs ever activated is polynomial in $`m`$: at a fixed scale each qualifying cell meets $`O_d(m^d)`$ boxes, and there are polynomially many cells, scales and times. Partners can be generated on activation, without listing the full grid.

*Editorial remark.* When $`r/m`$ does not divide $`1`$, boxes stick out of the cube; masses are taken inside the cube, so nothing changes. The rule is also applied once more after the $`n`$-th answer, which the decoding step of Section 6 uses.

**Entry cost.** For some fixed $`K`$, the number of active pairs and every ratio $`B/A`$ *at the time of entry* are bounded by $`m^K`$ for all large $`n`$. Indeed, immediately before a pair enters, **all** cells meeting either of its boxes in positive volume had diameter greater than $`r`$. So $`r^s`$ times the mass of either box was at most the number of old cells times $`P_1(n)^s A(f)`$, by (2). One answer multiplies each mass by at most $`u`$ and multiplies $`A`$ by at least $`v > 0`$, and at time zero the bound is immediate. This is why activation uses either box rather than waiting until both boxes meet small cells.

*Editorial remark.* In particular, the number of pairs entering at a single time is at most $`m^K`$, since this follows from the bound on the total number.

Choose a fixed $`0 < \eta \le \alpha`$ so small that

```math
e^{-\eta H} := \sqrt{(u^\eta + v^\eta)/2} < e^{-\eta E}.
```

This is possible because $`H \to -(\log u + \log v)/4 = D/2 > E`$ as $`\eta \downarrow 0`$. Set

```math
\kappa = m^{-(2K+4)/\eta}, \qquad F = \Bigl(A^\eta + \sum_{\mathrm{active}}(\kappa B)^\eta\Bigr)^{1/\eta}.
```

New entries at one time multiply $`F`$ by at most $`(1 + m^{-4})^{1/\eta}`$, because the existing list already contains $`A`$ and $`\eta \le 1`$. Even over all $`n + 1`$ entry times this costs only a factor $`e^{o(1)}`$. At termination, every active score is bounded by $`F/\kappa`$, and $`1/\kappa = m^{O(1)}`$.

## 5. One plane for all scores

The key step chooses a single plane that makes the combined potential $`F`$ fall by nearly $`e^{-E}`$ under **both** answers. At the current node, let $`S_i`$ run over $`A`$ and the active scores $`\kappa B`$, and use the weights $`w_i = S_i^\eta/\sum_j S_j^\eta`$. For a proposed cut, with this list of scores frozen, write $`T_i^\pm = \bigl(S_i(f_\pm)/S_i(f)\bigr)^\eta`$; these ratios lie in $`[v^\eta, u^\eta]`$. The plane is chosen in four steps, of which the first two bound the average over the two answers, the third chooses a direction for which those bounds apply to almost all the weight, and the fourth balances the two answers against each other.

1. **Volume score.** The two ratios for $`A`$, raised to the power $`\alpha`$, average to $`e^{-\alpha E}`$ by Section 2. By concavity of the $`\eta/\alpha`$ power, $`(T_A^+ + T_A^-)/2 \le e^{-\eta E}`$.
2. **Pair scores.** Write $`\vartheta_U^\pm = \mu_\pm(U)/\mu(U)`$ and $`\vartheta_V^\pm = \mu_\pm(V)/\mu(V)`$ for the mass ratios of the two boxes. Each averages to one over the two answers, because $`u + v = 2`$, so its $`\eta`$-th power averages to at most one. When a box lies entirely on one side of the plane, up to null sets, its powered ratios average to $`(u^\eta + v^\eta)/2`$. By Cauchy–Schwarz,
   ```math
   \tfrac12\bigl(T_i^+ + T_i^-\bigr) = \tfrac12\sum_\pm (\vartheta_U^\pm)^{\eta/2}(\vartheta_V^\pm)^{\eta/2} \le \sqrt{\Bigl(\tfrac12\sum_\pm (\vartheta_U^\pm)^\eta\Bigr)\Bigl(\tfrac12\sum_\pm (\vartheta_V^\pm)^\eta\Bigr)}.
   ```
   This is at most $`e^{-\eta H}`$ if the plane misses the interior of at least one of the boxes, and at most one otherwise.
3. **Direction.** For a unit normal $`\omega`$, some translate of the plane can hit both boxes only if $`|\omega \cdot (c_U - c_V)| \le \sqrt d\,r/m`$, where $`c_U`$ and $`c_V`$ are the box centers. Because the centers are at distance at least $`r/2`$, this event has spherical probability $`O_d(1/m)`$; in one dimension it is impossible for large $`m`$. Therefore the expected total weight of such pairs, for a random direction, is $`O_d(1/m)`$. Markov's inequality, together with the exclusions of Section 3, leaves a set of directions of positive measure whose total bad weight is $`O_d(1/m)`$ and which satisfy the determinant bound. We avoid the finitely many band boundaries and take a rational vector in the resulting open set. This controls the exceptional pairs **for every offset** of the plane.
4. **Offset.** Slide the plane along the chosen direction. The quantity $`\sum_i w_i(T_i^+ - T_i^-)`$ varies continuously with the offset, because all the relevant integrals have densities, and at the two extremes it equals $`\pm(u^\eta - v^\eta)`$. We take a rational offset at which its absolute value is at most $`1/m`$. Combining this with the first three steps, **each** answer satisfies $`\sum_i w_i T_i^\pm \le e^{-\eta E} + O(1/m)`$.

These choices use only the transcript and the known channel, not the unknown point. They can be implemented by searching over rational directions and offsets with strict slack in the inequalities, since all the likelihood integrals reduce to volumes of clipped polytopes times known constants. When applying the direction test, one can bound the indicator of each bad band from above by counting every pair that is not certified clear. No decision at an exact equality is needed in this search.

For either answer, before new activations,

```math
(F_{\mathrm{next}}/F)^\eta = \sum_i w_i T_i^\pm \le e^{-\eta E} + O(1/m).
```

Multiplying over the path, including the entry costs of Section 4, and starting from $`A = 1`$, **every transcript** satisfies

```math
F_n \le \exp\{-nE + O(1)\}. \qquad \text{(3)}
```

The small power $`\eta`$ is what lets a single moving plane balance a whole sum of scores while preserving the volume exponent, and the distant pairs can afford this power because $`D/2 > E`$.

## 6. Decoding, then removing the prior

The analyst reports an interior point $`y`$ of a final cell $`Q_*`$ of maximum mass. For every final cell $`Q_i`$, with mass $`\mu_i`$ and diameter $`\ell_i`$, pick an interior representative $`x_i`$, taking $`x_* = y`$, and avoid grid boundaries. By the triangle inequality and the bound $`(a + b)^s \le 2^{\max(s-1, 0)}(a^s + b^s)`$, it suffices to bound the sums of $`\mu_i\ell_i^s`$ and of $`\mu_i t_i^s`$, where $`t_i = \|x_i - y\|_\infty`$. The first sum is at most a polynomial times $`A`$, by (2). For the second sum we distinguish three cases.

- If $`t_i < 2^{-J}`$, the sum of these terms is at most $`2^{-Js}\bar\mu`$.
- Otherwise take the scale $`r`$ in the list with $`r \le t_i < 2r`$. If $`\max(\ell_i, \ell_*) > r/8`$, then $`\mu_i \le \mu_*`$ and (2) bound the term by $`16^s P_1(n)^s A`$.
- If both diameters are at most $`r/8`$, each of the two cells is split across at most $`(m+2)^d`$ boxes of the scale-$`r`$ grid. Choose for each cell one box carrying at least the corresponding fraction of its mass. The two chosen centers differ from the representatives by at most $`r/8 + r/(2m)`$ each, so their separation lies in $`[r/2, 3r]`$ for large $`m`$. This pair is therefore active, and
  ```math
  \mu_i t_i^s \le 2^s r^s\sqrt{\mu_i\mu_*} \le 2^s(m+2)^d B_{r,U,V}.
  ```

There are polynomially many cells. So the integrated loss at each leaf is at most a polynomial times $`F_n/\kappa`$ plus a constant times $`2^{-Js}\bar\mu`$. Averaging over fair transcripts, using $`\mathbb E_{\mathrm{fair}}\bar\mu = 1`$ and (3), proves the upper bound for the uniform prior on the cube.

**A finite private lottery removes the prior.** By a rational affine rescaling, put the entire target set inside $`[0, 1/2]^d`$. For a fixed truth $`x`$, simulate the unit-cube tree at $`x + \Theta`$ and translate the report back, where $`\Theta`$ is uniform on $`[0, 1/2]^d`$. The translated truth has density at most $`2^d`$, so its expected loss is at most $`2^d`$ times the uniform-prior guarantee. To implement this with rational queries and finitely many seeds, couple $`\Theta`$ with its rounding down $`\tilde\Theta`$ on a grid of spacing $`1/(2N_0)`$, where $`N_0 = \lceil e^{n^2}\rceil`$. For each of the fewer than $`2^n`$ planes of the tree, the chance that the segment from $`x + \Theta`$ to $`x + \tilde\Theta`$ touches the plane is $`O_d(1/N_0)`$, uniformly in $`x`$; to see this, condition on all coordinates except one with the largest absolute normal coefficient. Outside the union of these events, the same flips produce the same path, with strict inequalities. Translating back changes the loss by $`O_s(N_0^{-\min(s,1)})`$ on the bounded cube, and inside the union the loss is bounded even with adversarial ties. Both charges are negligible, and the rounded translation is exactly a finite lottery. Undoing the fixed rescaling proves (1). ∎

*Editorial remarks.* The rounded translation $`\tilde\Theta`$ is exactly uniform on its grid, because $`N_0`$ is an integer and $`1/(2N_0)`$ divides $`1/2`$, so the lottery has equal rational weights. The proof does not name the polynomial exponent $`k`$: the cell count is $`O(n^d)`$, $`P_1`$ is a polynomial in $`1/\tau`$ with $`\tau`$ of order $`n^{-d}`$, and $`1/\kappa = m^{(2K+4)/\eta}`$, so $`k`$ is finite but large and depends on $`z`$ through $`\eta`$. Only the exponent $`E`$ is determined exactly.

**Remark (the boundary case $`E_0(\rho) = D/2`$).** This case can only occur for $`s > d`$ and is not needed for MAIS-O35. Take $`\eta = \sqrt{\log m/n}`$ for sufficiently large $`n`$. Then $`H = E + O(\eta)`$ by Taylor expansion, and the same proof gives $`\log F_n \le -nE + O(n\eta + 1/\eta)`$, since the direction and offset costs contribute $`O(1/(m\eta))`$ per step. Now $`\log(1/\kappa) = O(\sqrt{n\log m})`$, so the upper bound is $`\exp\{-nE + O(\sqrt{n\log m})\}`$ and the exponent is still exact.

## 7. Unknown graph and general utility still take three coordinates

We now use the general definitions of [MAIS-A2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex) for the two-variable family. Write $`g(i, j)`$ for the action gap (utility of action $`1`$ minus utility of action $`0`$) when $`X = i`$ and $`Y = j`$. The margin conditions we use are:

- (M2): $`|g(i,j)| \ge \lambda`$ for all $`i, j`$;
- (M3): $`g`$ takes both signs;
- (M6): the utility is sensitive to each variable, that is, some pair of entries of $`g`$ differing only in $`X`$ differs by at least $`\lambda`$, and likewise for $`Y`$.

The loss is one for a wrong graph and otherwise the maximum table error. Fix the known gap table $`g`$ and a compact target locus on which $`r_M(\delta) \le L\delta`$ uniformly for all sufficiently small positive $`\delta`$. The reduction below constructs a vector of length three, computed from the model, whose coordinates can be read by affine signs and whose inverse is Lipschitz on the locus.

Write $`a_j = P(X = 1 \mid \mathrm{do}(Y = j))`$ and $`b_i = P(Y = 1 \mid \mathrm{do}(X = i))`$. In the forward graph $`X \to Y`$, the two values $`a_0 = a_1`$ are the root probability and $`b_0, b_1`$ form the child table; in the reverse graph the roles are interchanged. We retain $`a_j`$ if column $`j`$ of $`g`$ (the entries with $`Y = j`$) is not constant, and we retain $`b_i`$ if row $`i`$ (the entries with $`X = i`$) is not constant. By (M6) at least one entry of each kind is retained.

- **At most three retained entries.** We use them directly, padding with zeros. Every gap is then uniformly Lipschitz in the retained entries, across both graphs. To see this, for local maps $`\phi`$ on $`X`$ and $`\psi`$ on $`Y`$ (identity, complement or a pin), let $`p_i(\phi, a)`$ be the probability that $`\phi`$ sends a Bernoulli-$`a`$ bit to $`i`$. The gap of the profile $`(\phi, \psi)`$ is
  ```math
  \sum_{i,j} g(i,j)\,p_i(\phi, a_j)\,p_j(\psi, b_i).
  ```
  This is the ordinary causal expansion, because in each graph one pair of these parameters is constant. Replace every omitted entry by the retained entry of its kind. For the root this preserves equality; for a child, the corresponding row or column of $`g`$ is constant, so summing over that child removes the dependence. The resulting polynomial is common to both graphs. Consequently, if the retained vectors of two models differ by $`t`$ in max norm, every mixture gap differs by at most $`Ct`$. A deterministic optimal policy family for the first model then has regret at most $`Ct`$ on the second, so the radius hypothesis gives model distance at most $`LCt`$ for small positive $`t`$. For $`t = 0`$ the second model is then admissible at every positive regret, so letting the regret tend to zero gives model distance zero; at larger distances we use that the loss is bounded.
- **Four retained entries.** Take a rational $`0 < \lambda' < \lambda/2`$ and set
  ```math
  \theta = \bigl(a_0,\ b_0,\ (b_1 - b_0) + \lambda'(a_1 - a_0)\bigr). \qquad \text{(4)}
  ```
  The third coordinate has magnitude at least $`\lambda`$ in the forward graph and at most $`\lambda'`$ in the reverse graph, so it identifies the graph. It also gives the child difference, directly in the forward graph and after division by $`\lambda'`$ in the reverse graph. Thus (4) has a Lipschitz inverse even without the radius hypothesis.

After estimation, the analyst projects to a nearest point of the compact image of the locus and inverts. This costs at most twice the inverse Lipschitz constant times the error of the vector. The vector itself is Lipschitz in the model distance by construction.

**Implementing affine signs.** Pin the other variable, and either leave the chosen variable alone or complement it. For each retained entry these two choices give gaps with opposite nonzero slopes in that entry, plus known constants. Use the slope of the desired sign, and cancel the aggregate intercept error with a hard pin of the required sign, which exists by (M3). Normalize the nonnegative weights to sum to one. For any affine form with bounded coefficients and intercept, the unnormalized total weight is bounded above by a constant depending on those bounds and on the fixed utility. Thus the gap has the requested sign and magnitude at least a fixed multiple of the absolute value of the form. For the zero form, use a mixture of opposite anchors. For general real utilities, approximate the weights by rational points of the simplex to arbitrary uniform gap tolerance, which is possible since all primitive gaps are bounded. In Section 8 the random offset absorbs this approximation, including at zero regret. We use bounded forms throughout: the query normal can have length between one and two, the sliding offset need only travel just past the unit cube, and rescaling, translating and pulling back by (4) have bounded coefficients.

## 8. Exponential crossover under positive regret

Consider a locus as in Section 7, fix $`0 < z < 1/2`$ and $`E = E_0(1/3)`$, and write $`R_n(\delta)`$ for the minimax risk in the original model metric. Uniformly for sufficiently small $`\delta \ge 0`$,

```math
c\max\{n^{-1/3}e^{-nE}, \delta\} \le R_n(\delta) \le C\,n^k\bigl(e^{-nE} + \delta\bigr), \qquad \text{(5)}
```

where the lower bound assumes that the locus contains a three-dimensional cube of parameters on at least one graph, and the upper bound holds without that assumption.

**Lower bounds.** The first lower bound applies Section 2 on one graph, with reports of the wrong graph incurring loss one. For the second, choose two points in the interior cube at distance proportional to $`\delta`$, close enough that every mixture gap changes by at most $`\delta`$, which is possible because the gaps have bounded derivatives. The same optimal policy of the first model is then admissible for both, so the triangle inequality gives half their distance as a lower bound.

**Dither each cut, and discard the dither after asking.** Put $`m = n + 1`$ and $`\bar\delta = \delta + 2^{-n^2}`$, and take a rational $`\Delta`$ between $`m^2\bar\delta`$ and $`2m^2\bar\delta`$. We may assume $`\Delta < 1`$, since for larger $`\Delta`$ the polynomial bound follows from bounded loss. Each query is replaced by a uniform private choice among $`m^2`$ equally spaced offsets in $`[-\Delta, \Delta]`$, added to the central offset. The analysis uses a *virtual* experiment: a noisily flipped exact sign at that random plane, averaged over the choice of offset. Future actions in the virtual tree depend on past bits alone. Each query therefore produces one stack of parallel planes as in Section 3, with a multiplier in $`[v, u]`$ and one factor per stack, and the arrangement of $`O(nm^2)`$ planes still has polynomially many cells.

For a true parameter, the probability over offsets that the affine form has magnitude at most $`m\bar\delta`$ is $`O(1/m)`$. Elsewhere, Section 7 with rational approximation error at most $`\bar\delta`$ gives a gap of magnitude at least $`c'm\bar\delta`$ with the correct sign, for large $`m`$. Regret $`\delta`$ bounds the probability of a suboptimal action by $`\delta/(c'm\bar\delta) = O(1/m)`$. Hence the probability of either answer differs from its virtual value by $`O(1/m)`$, uniformly and even conditionally on past bits. Every virtual answer probability is at least $`z`$, so real transcript probabilities are at most $`(1 + O(1/m))^n = O(1)`$ times the corresponding virtual ones. This comparison requires that the analyst actually forget the offset when updating. All offsets and the initial translation can be drawn in advance, which gives a finite lottery of legal trees.

**Virtual risk.** We apply Sections 3–6 with $`d = 3`$ and $`s = 1`$, using the likelihood of the averaged virtual answers; constants below may depend on the utility, the dimension and the noise. We increase $`K`$ to cover the polynomial cell count, and keep scales down to the last dyadic $`r \ge \max(2^{-J}, m\Delta)`$; if $`m\Delta > 1`$ we use bounded loss. The last scale is at most twice this maximum, so decoding adds $`O(m\Delta + 2^{-J})\bar\mu`$. Entry costs still use (2). For a pair to have **both** boxes meet the transition strip of the stack, the bad-direction band of Section 5 widens by at most $`2\Delta`$ on either side, which still gives probability $`O(1/m)`$ because $`r \ge m\Delta`$. Outside that band one of the boxes has a constant exact sign across the stack, so the pair bound and the continuous offset balancing still hold.

The new cost in the volume score comes from the strip $`\mathcal S`$ of points within distance $`\Delta`$ of the central plane; outside the strip the old answer multipliers are exact. For any single cell $`Q`$ of diameter $`\ell`$ and density $`f_Q`$, slicing along a largest normal coordinate and then using (2a) gives

```math
\int_{Q \cap \mathcal S} f^\alpha \le C_d\,\Delta\,\ell^{d-1}f_Q^\alpha \le \mathrm{poly}(m)\,\frac{\Delta}{\ell}\int f^\alpha.
```

Take $`\ell_0 = m^{a}\Delta`$ for a fixed exponent $`a`$ large enough that all cells of diameter at least $`\ell_0`$ together contribute at most $`m^{-1}\int f^\alpha`$ to the strip. For a smaller cell, $`\int_Q f^\alpha = \mu(Q)^\alpha|Q|^{1-\alpha} \le \bar\mu^\alpha\ell_0^\alpha`$, since $`s = 1`$ gives $`d(1-\alpha) = \alpha`$. Because the extra multiplier inside the strip is bounded by a constant, this yields

```math
\tfrac12\sum_\pm A(f_\pm)^\alpha \le \bigl(e^{-\alpha E} + O(1/m)\bigr)A(f)^\alpha + \mathrm{poly}(m)(\Delta\bar\mu)^\alpha.
```

Raising this bound to the power $`\eta/\alpha`$, using concavity and subadditivity, controls the mean of $`A(f_\pm)^\eta`$. We balance the same weighted difference as in Section 5, and then both updates, including new entries, satisfy

```math
F_{t+1}^\eta \le \bigl(e^{-\eta E} + O(1/m)\bigr)F_t^\eta + \mathrm{poly}(m)\,\Delta^\eta\bar\mu_t^\eta.
```

Now take the $`L^{1/\eta}`$ norm under fair transcripts. Its triangle inequality gives the same recursion for $`(\mathbb E F_t)^\eta`$, with the last factor $`\bar\mu_t^\eta`$ replaced by one, since $`\mathbb E\bar\mu_t = 1`$. Summing the geometric progression yields $`\mathbb E F_n \le Ce^{-nE} + \mathrm{poly}(m)\Delta`$. We decode as in Section 6, whose finite translation argument now takes a union over at most $`m^2 2^n`$ virtual planes, which is still negligible. Multiplying by the transcript comparison and projecting as in Section 7 proves (5). ∎

## 9. Coordinate pins: a fixed schedule loses a constant factor

The attainment proof uses **oblique** cuts, whose normals are chosen adaptively, in general position, and away from the boxes of the active pairs. The most natural questions in the causal experiment are instead *pins*: pin $`Y`$ to read the root, or pin $`X`$ to read one of the child probabilities. Mixed with hard pins, these give coordinate thresholds $`\theta_i \gtrless c`$. We call a policy a *pin policy* if every query has a gap that is a positive multiple of $`\pm(\theta_i - c)`$ for a single coordinate $`i`$ and a rational $`c`$.

**Theorem C (restated).** Suppose a pin policy fixes the coordinate queried at each step before any answer arrives, possibly by private randomization, while its thresholds may adapt. Then the worst-case expected max-coordinate error on the box has exponent exactly $`E_{\mathrm{fix}}(z) = E_0(1)/3`$, and $`E_{\mathrm{fix}} < E_0(1/3)`$ for every $`z \in (0, 1/2)`$.

*Proof of the converse.* Fix the seed, which fixes the numbers $`n_0 + n_1 + n_2 = n`$ of questions on each coordinate, and use the uniform product prior on a cube together with the fixed tie rule of Section 1. Fix a coordinate $`i`$, and condition on the other two coordinates $`\theta_{-i}`$ and on the flips of all questions that read other coordinates. Each such answer is then a deterministic function of the earlier answers about coordinate $`i`$, because its threshold depends only on the past. So the run becomes a deterministic adaptive one-dimensional tree of depth $`n_i`$ on $`\theta_i`$, whose flips are still independent $`\mathrm{Bern}(z)`$ and independent of the conditioning. The one-dimensional converse (Section 2.1 with $`d = s = 1`$) gives $`\mathbb E|\theta_i - \hat\theta_i| \ge c\,n^{-1}e^{-n_iE_0(1)}`$. Since $`\min_i n_i \le n/3`$, we get $`\mathbb E\|\theta - \hat\theta\|_\infty \ge \max_i\mathbb E|\theta_i - \hat\theta_i| \ge c\,n^{-1}e^{-nE_0(1)/3}`$, and averaging over seeds preserves this bound.

*Proof of attainment.* Give each coordinate $`\lfloor n/3\rfloor`$ or $`\lceil n/3\rceil`$ questions and run the optimal one-dimensional procedure on each. This is Theorem 1 with $`d = s = 1`$, which applies because $`E_0(1) < D/2`$; in one dimension its affine sign queries are exactly coordinate thresholds. Then $`\mathbb E\|\theta - \hat\theta\|_\infty \le \sum_i\mathbb E|\theta_i - \hat\theta_i| \le 3C\,n^k e^{-\lfloor n/3\rfloor E_0(1)}`$. The strict inequality $`E_0(1)/3 < E_0(1/3)`$ is machine-checked (Section 14). ∎

So adaptivity in the *choice of coordinate* is necessary for pins to approach $`E`$. At $`z = 0.1`$ a decimal digit costs $`30.96`$ answers with a fixed schedule, $`22.63`$ at the optimum $`E`$, and $`18.77`$ at the Shannon rate $`\mathrm{Cap}(z)/3`$.

**Open question: do adaptive pins attain $`E`$?** We conjecture that they do. A heuristic supports this. Suppose coordinate $`i`$ receives $`n_i`$ questions with empirical flip fraction $`q_i`$. By the list-size heuristic its posterior then has width about $`e^{-n_i\mathrm{Cap}(q_i)}`$, and this noise pattern costs probability $`e^{-\sum_i n_iD_{\mathrm{KL}}(q_i \Vert z)}`$. A scheduler that equalizes the observed widths sets $`n_i\mathrm{Cap}(q_i) = L_*`$ for a common value $`L_*`$, with $`\sum_i n_i = n`$, so nature's best exponent is

```math
\min_{q_0, q_1, q_2}\ \frac{1 + \sum_i D_{\mathrm{KL}}(q_i \Vert z)/\mathrm{Cap}(q_i)}{\sum_i 1/\mathrm{Cap}(q_i)}.
```

This minimum equals $`E_0(1/3)`$, and that step is rigorous. The bound $`(1 + \sum_i y_i)/\sum_i x_i \ge E`$, with $`x_i = 1/\mathrm{Cap}(q_i)`$ and $`y_i = D_{\mathrm{KL}}(q_i \Vert z)/\mathrm{Cap}(q_i)`$, is equivalent to $`\sum_i (D_{\mathrm{KL}}(q_i \Vert z) - E)/\mathrm{Cap}(q_i) \ge -1`$, and each term is at least $`-1/3`$ because $`D_{\mathrm{KL}}(q \Vert z) + \mathrm{Cap}(q)/3 \ge E_0(1/3)`$ by the variational formula; equality holds at $`q_i = q_*`$. A fixed schedule instead fixes $`n_i = n/3`$, so nature tilts a single coordinate, which costs $`(n/3)(D_{\mathrm{KL}}(q \Vert z) + \mathrm{Cap}(q))`$ and gives $`E_0(1)/3`$. The difference between the two exponents is what reacting to the observed widths buys.

Two ingredients of the oblique proof behave differently for pins. The pair scores cause no difficulty: boxes separated in coordinate $`i`$ are never cut together by a threshold on coordinate $`i`$, and the scores $`r\sqrt{\mu_i(U)\mu_i(V)}\prod_{j \ne i}A_j`$ contract at the needed rate under every pin question, whatever the schedule. The thickness lemma, however, fails for product cells: a cell $`I_0 \times I_1 \times I_2`$ can pair a tiny peak interval with a long tail interval, and then $`\mu(Q)\,\mathrm{diam}(Q)`$ exceeds $`A`$ by a factor of order $`\mathrm{diam}(Q)/\mathrm{vol}(Q)^{1/3}`$. A proof for adaptive pins therefore needs one more ingredient, namely a scheduler invariant that bounds the mass of thin product cells by a polynomial times $`F`$. By Theorem C, no such invariant can hold for a fixed schedule.

## 10. Regret floor on the parity box: the exact constant

Theorem B shows that at positive regret the risk is $`\max(e^{-nE}, \delta)`$ up to polynomial factors, but those factors hide the constant in front of $`\delta`$. This section determines that constant on the box $`B`$ of Theorem A: once the budget is large, the minimax risk equals half the largest distance between two models that a regret-$`\delta`$ agent can make indistinguishable, and on the box this half-width is exactly $`7\delta/(4(1+\delta)^2)`$. We also show how many answers it takes to come within a factor $`1 + o(1)`$ of this floor.

**Setting for Sections 10–12.** We keep the experiment of Theorem B: the agent's action on each question may be suboptimal, but its expected regret on every question is at most $`\delta`$, and its answer law is fixed per question before the interrogation starts (each call samples afresh). Write $`G_M`$ for the vector of action gaps of the sixteen pure intervention profiles under a model $`M`$, so that a mixture $`\sigma`$ has gap $`\sigma \cdot G_M`$, and write $`e(M, N)`$ for the model distance of Theorem B. The flip probability $`z`$ now ranges over $`[0, 1/2)`$, so the noiseless case is included. Let $`R_\infty(\delta)`$ be the infimum over $`n`$ of the minimax risk $`R_n(\delta)`$, that is, the risk with an unlimited budget.

**Theorem D (restated, with the finite-budget bound).** Let $`0 \le z < 1/2`$ and $`0 < \delta \le 1/16`$. On the box $`B`$ with the parity utility,

```math
R_\infty(\delta) = \frac{7\delta}{4(1+\delta)^2}.
```

Moreover, let $`E`$ be the exponent of Theorem A, with $`E = (\log 2)/3`$ at $`z = 0`$. There are constants $`C`$ and $`k`$, depending only on $`z`$, such that for all integers $`n \ge 2`$ and $`N \ge 1`$

```math
R_\infty(\delta) \le R_{n + \lceil C\log n\rceil + N}(\delta) \le R_\infty(\delta) + \frac{C\delta}{\sqrt N} + C\,n^{k}e^{-nE}. \qquad \text{(6)}
```

In words, coming within a factor $`1 + o(1)`$ of the floor as $`\delta \to 0`$ costs $`\log(1/\delta)/E + O(\log\log(1/\delta))`$ answers: take $`n`$ about $`\log(1/\delta)/E`$ and $`N`$ of order $`\log n`$, and use the converse of Theorem A for the matching lower bound. Equivalently, the ratio of the risk to the floor tends to one whenever $`nE - \log(1/\delta)`$ is much larger than $`\log n`$; in the transition window where $`nE - \log(1/\delta) = O(\log n)`$, the theorem says nothing about this ratio. At $`\delta = 1/32`$ the floor is $`56/1089 \approx 0.05142`$.

The proof has four parts. Section 10.1 identifies the infinite-budget risk with half the largest ambiguous width, for any compact target, and Section 10.2 computes that width on the box; these two parts give the formula for $`R_\infty`$. Sections 10.3 and 10.4 then prove (6): the first strengthens the attainment proof of Sections 3–8 so that its error has a light tail, and the second uses that tail to zoom in to the floor with $`O(\log n)`$ further answers.

### 10.1 The infinite-budget risk is half the ambiguous width

Fix one question, a mixture $`\sigma`$, and two models $`M`$ and $`N`$ whose gaps $`\sigma\cdot G_M`$ and $`\sigma\cdot G_N`$ have opposite signs, with magnitudes $`x`$ and $`y`$. A regret-$`\delta`$ agent may play the wrong action with probability up to $`\min(1, \delta/x)`$ under $`M`$ and up to $`\min(1, \delta/y)`$ under $`N`$, so the two models admit a common action law on this question if and only if

```math
\delta \ge \frac{xy}{x+y}.
```

We call $`xy/(x+y)`$ the *overlap threshold* of the question, and set it to zero when the two gaps have the same sign or one of them vanishes. Let $`\mathcal T(M, N)`$ be the maximum of the overlap threshold over the closed simplex of mixtures. For a compact target $`K`$ define the *ambiguous width*

```math
W_K(t) = \max\bigl\{e(M, N) : M, N \in K,\ \mathcal T(M, N) \le t\bigr\}.
```

This is the overlap gauge of Rob Sneiderman's analysis of MAIS-O34 ([issue #4](https://github.com/Math-for-AI-Safety/MAIS/issues/4)). Because the overlap threshold is continuous, rational mixtures give the same supremum. The comparison here is between pairs of models that both lie in the actual target $`K`$.

**Lemma 10.1.** For every compact target $`K`$ and every $`\delta > 0`$ with $`W_K(\delta) < 1`$, the infinite-budget risk is $`R_\infty(\delta) = W_K(\delta)/2`$.

*Proof.* For the lower bound, take a pair attaining $`W_K(\delta)`$. The adversary may choose its action law separately for each question, so the two models can share one complete behaviour, and then every randomized adaptive experiment produces the same transcript law under both. By the triangle inequality, every report has expected loss at least $`W_K(\delta)/2`$ under one of them.

For the upper bound, fix $`\varepsilon > 0`$. Every pair of models in $`K`$ at distance at least $`W_K(\delta) + \varepsilon`$ has $`\mathcal T > \delta`$, so some rational question gives them disjoint closed intervals of possible observed means; the flips only rescale the separation by $`1 - 2z`$. The set of such pairs is compact, so finitely many questions, each strictly separating the pairs in a neighbourhood, cover it with a uniform positive gap. For $`\delta > 0`$ the interval endpoints depend continuously on the gaps, and strict opposite signs persist under small perturbations. Repeat each of these questions often enough to estimate its observed mean within a third of the gap, with total failure probability tending to zero, and retain all models whose intervals meet the confidence intervals. On success the retained set contains the truth and has diameter at most $`W_K(\delta) + \varepsilon`$; for small $`\varepsilon`$ this is less than one, so all retained models share the graph. Report that graph and the midpoint of each coordinate range, which costs at most half the diameter in max-norm loss. On failure, or if the retained set is empty or mixes graphs, any bounded report will do. ∎

The problem scores a graph and its tables, so the report need not lie in the target; on the parity box it does.

### 10.2 The extremal question is a threshold at the geometric mean

On the box we can read $`2p - 1`$ for each of $`p = a`$, $`p = 1 - b_0`$ and $`p = b_1`$ by pinning and relabelling (Section 1), and we can mix in a constant gap of either sign. When the other two coordinates are held fixed, the gap of every profile is affine in $`p`$, and its absolute value is at most one even at $`p = 0`$ and $`p = 1`$, as one sees by conditioning on the corresponding Bernoulli draw.

Consider first a child coordinate, at the two values $`p_1 = \varsigma^2 p_2 < p_2`$ with $`0 < \varsigma < 1`$ and $`1/2 \le p_1`$. Orient a question with opposite gaps so that they are $`-x`$ at $`p_1`$ and $`y`$ at $`p_2`$. Extrapolating the affine gap to probability zero, where it is at least $`-1`$, gives $`x + \varsigma^2 y \le 1 - \varsigma^2`$. Since

```math
(x + \varsigma^2 y)(x + y) - (1+\varsigma)^2 xy = (x - \varsigma y)^2,
```

the overlap threshold of the question is at most $`(1-\varsigma)/(1+\varsigma)`$. Equality holds for the gap $`p/(p_2\varsigma) - 1`$, which is the reading $`2p - 1`$ mixed at weight $`1/(2p_2\varsigma)`$ with the constant $`-1`$; its sign changes at the geometric mean $`\sqrt{p_1p_2} = p_2\varsigma`$. So the best question for separating two child values is a threshold at their geometric mean. Rational mixtures approach this value, and this witness question works even when the other coordinates of the two models differ, because its gap depends only on $`p`$. Inverting the threshold gives

```math
\mathcal T \le \delta \quad\text{implies}\quad p_2 - p_1 \le \frac{4p_2\delta}{(1+\delta)^2}.
```

The affine bound, the witness and the inversion are machine-checked (`affine_bound`, `attain` and `inverse` in Section 14, where the ratio $`\varsigma`$ is called `s` and $`p_2`$ is called `b`).

For the root, two values at distance $`t`$ are separated by the gap $`(p - c)/\max(c, 1-c)`$, where $`c \in [1/4, 3/4]`$ is their arithmetic midpoint; this gap is a legal mixture, and its overlap threshold is at least $`t/3`$. So the root's ambiguous width is at most $`3\delta`$.

*Proof of the formula for $`R_\infty`$.* Both child coordinates read probabilities in $`[5/8, 7/8]`$, so by the inversion their ambiguous widths are at most $`w_\star = (7/2)\delta/(1+\delta)^2`$, with $`p_2 = 7/8`$ the worst case; for $`\delta \le 1/16`$ this dominates the root's $`3\delta`$, and it fits inside the child interval. The width $`w_\star`$ is attained by moving $`b_1`$ inward from $`7/8`$ by $`w_\star`$ while holding the other two coordinates fixed. Hence $`W_B(\delta) = w_\star`$, and Lemma 10.1 gives $`R_\infty(\delta) = w_\star/2 = 7\delta/(4(1+\delta)^2)`$. ∎

*Editorial remark.* The upper bound on $`W_B`$ applies the coordinate bounds to pairs that may differ in all three coordinates. This is legitimate because the root gap and the child witnesses each depend on one coordinate only, so a pair at max-norm distance $`t`$ is separated at least as well as the pair of its most distant coordinate values. The witness also needs $`p_2\varsigma \ge 1/2`$, so that its weight $`1/(2p_2\varsigma)`$ is at most one; this holds because $`p_1 \ge 5/8`$.

### 10.3 An excess-loss bound for the attainment proof

To zoom in to the floor we need more than an expected error of order $`\mathrm{poly}(n)\delta`$: we need the error to exceed a polynomial multiple of $`\delta`$ only on an exponentially unlikely event. The attainment proof of Sections 3–8 gives this after one change to the volume score.

**Lemma 10.3.** For the compact targets of Section 7, with the chart of that section, there is a fixed polynomial $`P`$ such that after $`n`$ calls the analyst can produce an estimate whose error $`\mathcal E`$ satisfies

```math
\mathbb E\bigl(\mathcal E - P(n)\delta\bigr)_+ \le P(n)\,e^{-nE}.
```

*Proof sketch.* We work on a cube in chart coordinates as in Section 8, with $`d = 3`$ and $`s = 1`$, so $`\alpha = 3/4`$, and we keep the dither stacks, the determinant bound, the delayed pairs and the offset balancing. Write $`f`$ for the virtual density under fair transcripts, $`\mu`$ for its mass, and $`\Delta`$ for the dither half-width of Section 8. Only the volume score changes. At time $`t`$, let $`j(x)`$ count the stacks so far whose central plane lies within $`\Delta`$ of $`x`$, and replace $`A`$ by

```math
A_*^\alpha = \int f(x)^\alpha\,e^{-\alpha E j(x)}\,\mathbf 1\{j(x) < d\}\,dx.
```

So a point loses a factor $`e^{-\alpha E}`$ each time it falls in a strip, and it is *retired* after $`d`$ strip hits.

1. **One-step contraction without a source term.** Outside the new strip the two exact multipliers have mean $`\alpha`$-power $`e^{-\alpha E}`$, as in Section 2.1. Inside the strip the two virtual multipliers average to one, so their mean $`\alpha`$-power is at most one, and the extra factor $`e^{-\alpha E}`$, or retirement, makes up the difference. Hence the mean of the next $`A_*^\alpha`$ is at most $`e^{-\alpha E}A_*^\alpha`$, without the additive term of Section 8. Sliding the stack changes these integrals continuously, by dominated convergence, so we can balance against the active pair scores as in Section 5. We use unnormalized powered scores, so that a zero term needs no division, and at the extremes we push the whole strip past the cube. Pair masses use the full $`f`$, including retired points.
2. **Thickness for long cells.** Take a cell of diameter $`\ell`$, with the segment midpoint, unit direction and determinant parameter $`\gamma`$ of Section 3, and include the central plane in each arrangement even when it has zero sampling weight. Except for at most $`d - 1`$ directions, every stack plane lies at distance at least $`\gamma\ell/2`$ from the midpoint. So if $`\ell > T = 8\Delta/\gamma`$, every point of the midpoint ball of radius $`\gamma\ell/4`$ in the cube has $`j \le d - 1`$, and its density is at least $`(v/u)^{d-1}`$ times the value on the cell almost everywhere. Consequently $`\mu(Q)\ell \le \mathrm{poly}(n)A_*`$ for every cell $`Q`$ longer than $`T`$; short cells need no volume bound.
3. **Entry costs.** Keep the dyadic pair scales down to the last $`r \ge \max(T, m\Delta, 2^{-J})`$, with $`J`$ and $`m = n+1`$ as in Section 4. Immediately before a pair is activated, all cells meeting either of its boxes in positive volume were longer than $`r`$, hence longer than $`T`$. Section 4 bounded the entry cost using a lower bound on the update of the volume score, which retirement can destroy, so instead we charge each new $`(\kappa B_{\mathrm{next}})^\eta`$ directly to the *preceding* $`A_*^\eta`$: each box mass grows by at most the factor $`u`$, so $`B_{\mathrm{next}} \le \mathrm{poly}(n)A_*`$. Choosing the inverse polynomial $`\kappa`$ as in Section 4 makes the total new powered cost at most $`m^{-4}F^\eta`$. The contraction of Section 5, with its additive error $`O(1/m)`$ in the multiplier, still gives $`F_n \le Ce^{-nE}`$ on every path, with the small fixed power $`\eta`$ of Section 4.
4. **Decoding.** Decode with a maximum-mass cell as in Section 6. Charge a cell's own diameter to $`A_*`$ if it is longer than $`T`$; otherwise its contribution to pointwise distance is at most $`T`$. For representative separations of at least sixteen times the last retained scale, the chosen dyadic scale has $`r/8 \ge T`$, so a diameter exceeding $`r/8`$ is chargeable as before, and two short cells at that separation have an active box pair. All smaller separations contribute at most sixteen times the last scale pointwise. This bounds the integrated *positive part*, after subtracting a constant times the last scale, by $`\mathrm{poly}(n)F_n`$; if the cutoff exceeds the size of the cube, we use bounded loss directly.

The averaging, the finite private translation, the comparison of real and virtual likelihoods and the chart inversion transfer the positive part of the loss exactly as in Sections 6–8, because it is bounded and Lipschitz in the error. Powers of $`n`$ times $`2^{-J}`$ or $`2^{-n^2}`$ go into the exponential term. ∎

*Zero noise.* At $`z = 0`$ the analyst flips each answer privately with probability $`n^{-2}`$ during this preliminary stage and uses this effective noise in $`u`$, $`v`$ and $`E`$. The loss is small, since $`n(E(0) - E(n^{-2})) = O(n^{-1/2})`$, and the density ratio $`u/v`$ costs only a polynomial. The pair contraction keeps a strict margin, for instance at $`\eta = 1/2`$ in the limit. For the dither we take $`\bar\delta = \delta + 2^{-n^2}`$, a rational half-width $`\Delta`$ between $`n^6\bar\delta`$ and $`2n^6\bar\delta`$, and $`n^4`$ offsets. The fraction of offsets within $`n^3\bar\delta`$ of a given cut is $`O(n^{-3})`$, and elsewhere the regret error is $`O(n^{-3})`$. Relative to a virtual answer probability of at least $`n^{-2}`$, this costs a factor $`1 + O(1/n)`$ per call. All counts and entry costs stay polynomial, and the same wider dither also works for positive noise.

*Editorial remark.* Step 2 uses that distinct queries have distinct normal directions, so that the at most $`d - 1`$ bad directions carry at most $`d - 1`$ stacks and $`j \le d - 1`$ on the midpoint ball. Section 3's exclusion of normals near the span of old directions guarantees this for $`d \ge 2`$, which covers the case $`d = 3`$ used here.

### 10.4 From a polynomial window to the floor

*Localize to $`O(\delta)`$ with $`O(\log n)`$ further calls.* Take a window of radius $`P(n)\delta`$ around the estimate of Lemma 10.3, increasing $`P`$ as needed, and keep all later reports within a constant multiple of this radius from it. On the event $`\mathcal E > 2P(n)\delta`$ the resulting expected loss is $`O(P(n)e^{-nE})`$ by Lemma 10.3. On the complementary event each chart coordinate lies in a known interval of length $`O(P(n)\delta)`$, clipped to its global range. By the affine implementation of Section 7, with rational gap error at most $`\delta`$, a threshold farther than $`\bar C\delta`$ from the truth gives the correct sign with probability bounded above $`1/2`$, uniformly and conditionally on the transcript, provided the constant $`\bar C`$ is large.

We use three grids with step $`9\bar C\delta`$, staggered by $`3\bar C\delta`$, so that on at least two of them every threshold is more than $`\bar C\delta`$ from the truth. On each grid we search for the bin containing the truth, and we report the median of the three bin centres. On a good grid the search costs $`O(\log n)`$ calls:

1. The consecutive bins form the leaves of a balanced binary search tree of height $`O(\log n)`$. Attach to every leaf a descending chain longer than the walk below, and let each node represent an interval of bins. Outer boundaries that are known from the initial bracket are ignored.
2. Start at the root. At each step, test membership in the current node's interval using its two boundaries, and move up if the truth is outside (staying at the root if necessary); otherwise use a split comparison to move down, or descend the chain of the bin. Amplify each comparison by a majority vote of fixed size, so that all tests at a step are correct with conditional probability at least $`7/8`$.
3. Score a node by the depth of its last common ancestor with the true chain minus its distance from that ancestor. A correct step adds one, and an incorrect one subtracts at most one. By a conditional Chernoff bound, after $`C\log n`$ steps the score exceeds the tree height, which places the walk on the true bin, except with probability at most $`n^{-a}`$ for any fixed $`a`$, by choosing $`C`$ large. On failure we return a bounded candidate from the current interval.

The coordinate medians and inversion to a nearest point of the chart image then give a model within $`C_0\delta`$ of the truth, except with probability $`O(n^{-a})`$ on the good coarse event. We restrict the inversion to the window of radius $`2P(n)\delta`$, which contains the truth on that event, so the failure costs $`O(P(n)\delta\, n^{-a})`$, which is $`O(\delta/n)`$ for large $`a`$. To get the term $`\delta/\sqrt N`$ in (6) for arbitrary $`N`$, we take $`C(\log n + \log(N+1))`$ steps, with failure probability $`O(1/(P(n)\sqrt N))`$; for large $`N`$ the extra $`O(\log(N+1))`$ calls fit in half of the $`N`$ refinement calls, and for bounded $`N`$ we increase the constant in (6).

*Refinement on the parity box.* Start each coordinate in a clipped interval of width at most $`2C_0\delta`$ that contains the truth on success. While the current width $`D_0`$ exceeds $`w_\star`$, put $`h_0 = D_0 - w_\star`$ and keep either the left or the right subinterval of width $`w_\star + 3h_0/4`$; the two candidates overlap in an interval of length $`w_\star + h_0/2`$. Ask the witness of Section 10.2 for the two inner endpoints of the candidates. Its overlap threshold is at least $`\delta + c_0h_0`$ for a uniform $`c_0 > 0`$: for the root, the threshold at the separation $`w_\star + h_0/2`$ is at least $`w_\star/3 + h_0/6 \ge \delta + h_0/6`$, because $`w_\star \ge 3\delta`$; for the children, the width $`4p_2t/(1+t)^2`$ allowed at threshold $`t`$ has derivative at most $`4p_2`$ on $`[0, 1]`$, so a width exceeding $`w_\star`$ by $`h_0/2`$ forces a threshold of at least $`\delta + h_0/(8p_2)`$. Because the gap is monotone in the probability and the two discarded tails lie beyond the inner endpoints, the intervals of observed means for the two tails are separated by at least

```math
(1-2z)\Bigl(1 - \frac{\delta}{\delta + c_0h_0}\Bigr) \ge c_1\frac{h_0}{\delta}.
```

A close rational approximation of the witness keeps half this separation. We compare the sample mean with the midpoint of the forbidden interval to choose the subinterval; if the truth lies in the overlap, either choice is correct.

We stop once the excess width is at most $`\tau\delta`$. At a step with excess $`h_i`$ we take

```math
\Bigl\lceil C\Bigl(\frac{\delta}{h_i}\Bigr)^2\Bigl(1 + \log\frac{h_i}{\tau\delta}\Bigr)\Bigr\rceil
```

samples, so that Hoeffding's inequality bounds the conditional probability of excluding the truth by $`(\tau\delta/h_i)^2`$. If the first exclusion happens at this step, all later intervals are nested inside its parent and have width at least $`w_\star`$, so the final midpoint misses by at most $`w_\star/2 + h_i`$. With no exclusion it misses by at most $`w_\star/2 + \tau\delta/2`$. Since the $`h_i`$ decrease geometrically, the expected excesses sum to $`O(\tau\delta)`$ over all three coordinates, and the numbers of calls sum to $`O(\tau^{-2})`$ by the same progression read backwards. Taking $`\tau = C'/\sqrt N`$ with a large enough constant, and skipping the refinement for small $`N`$, proves (6). ∎

## 11. General utilities and compact targets: the floor coefficient

The method of Section 10 extends to every compact target of Section 7, with a general known utility and an unknown arrow. Here the answer is the ambiguous width $`W_K`$ itself rather than a closed formula, and an example shows that the leading coefficient $`R_n(\delta)/\delta`$ need not have a limit as $`\delta \to 0`$.

**Theorem 11.1.** For $`K`$ as in Section 7, there are constants $`C`$ and $`k`$ such that for small $`\delta > 0`$ and $`0 < \varepsilon < 1/2`$

```math
\tfrac12 W_K(\delta) \le R_{n + \lceil C(\log n + \varepsilon^{-8}\log(2/\varepsilon))\rceil}(\delta) \le \tfrac12 W_K\bigl((1+\varepsilon)\delta\bigr) + C\varepsilon\delta + C\,n^{k}e^{-nE}. \qquad \text{(7)}
```

*Proof.* The lower bound is Lemma 10.1. For the upper bound, first use Lemma 10.3 and the grid search of Section 10.4 with $`O(\log n + \log(2/\varepsilon))`$ steps to come within $`C_0\delta`$ of the truth, charging $`O(\varepsilon\delta)`$ for a failure of the grid search. For small $`\delta`$ the resulting candidate ball contains models of a single graph; intersect it with $`K`$ and keep reports within the original coarse window, up to a constant. Inside the ball, take a net of mesh $`c\varepsilon\delta`$ and size $`O(\varepsilon^{-3})`$. For each pair of net points choose a rational mixture that attains its overlap maximum up to $`c\varepsilon\delta`$, for example by the two-profile reduction of [issue #4](https://github.com/Math-for-AI-Safety/MAIS/issues/4).

The scalar overlap threshold is Lipschitz in both gaps: within each quadrant of opposite signs each partial derivative is at most one in absolute value, and the function joins continuously at zero. The finite table of profile gaps is uniformly Lipschitz in the model error. So for small enough $`c`$, every candidate pair with $`\mathcal T > (1+\varepsilon)\delta`$ has a listed witness whose threshold exceeds $`(1 + \varepsilon/2)\delta`$, even at the original, unrounded pair, and their intervals of observed means are separated by $`\Omega(\varepsilon)`$. Using $`O(\varepsilon^{-2}\log(2/\varepsilon))`$ samples per witness, we enforce simultaneous confidence intervals as in Section 10.1 with failure probability $`O(\varepsilon)`$, and we report the coordinate midranges of the retained continuum of models. On this last failure, or if the retained set is empty, a bounded local report costs $`O(\delta)`$, given successful localization. This proves (7); no continuity of the agent's policy is used. ∎

**A formula for the coefficient.** If $`K`$ is semialgebraic, the exact leading coefficient exists. Indeed $`W_K(t)`$ is then a semialgebraic function of $`t`$, by elimination over the compact polynomial model and the mixture simplex, and $`W_K(t)/t`$ is bounded by the radius assumption, so it has a limit because semialgebraic functions of one variable are eventually monotone. The limit can be computed without optimizing over small-regret policies:

```math
\lim_{t \downarrow 0}\frac{W_K(t)}{2t} = \frac{2}{\min_{(M, w) \in \mathcal U_K}\ \max_{\sigma\cdot G_M = 0}\bigl\vert\sigma\cdot G'_M w\bigr\vert}. \qquad \text{(8)}
```

Here $`G'_M`$ is the derivative of the gap vector in graph coordinates, $`\sigma`$ ranges over the simplex, and $`\mathcal U_K`$ consists of the limits of $`\bigl(M_i, (N_i - M_i)/e(M_i, N_i)\bigr)`$ along sequences of distinct same-graph pairs in $`K`$ that come together. If there are no such directions, the coefficient is zero. On a full box every unit direction in max norm occurs, including at boundary base points.

To see (8), follow such a sequence, with distances $`l_i`$. For opposite gaps the threshold is at most a quarter of the absolute difference of the signed gaps, so a limiting maximizing mixture with a positive scaled threshold must have zero gap at $`M`$. Conversely, start from any mixture with zero gap at $`M`$ and mix in a vanishing weight of a hard anchor of the appropriate sign so that the average of the two gaps is exactly zero; this attains one quarter of the absolute signed difference. Differentiability then gives $`\mathcal T(M_i, N_i)/l_i \to \max\vert\sigma\cdot G'_Mw\vert/4`$. The inner maximum varies continuously, by the same anchor adjustment, and is bounded away from zero on $`\mathcal U_K`$ by the radius hypothesis. Taking worst pairs and, conversely, setting $`t_i = \mathcal T(M_i, N_i)`$ along each limiting direction gives (8) for the limit superior on every compact $`K`$; semialgebraicity turns it into a limit. This is the diagonal gauge of MAIS-O34, used here with moving pairs rather than a fixed base model. By (7) and (8), the same coefficient governs $`R_n(\delta)/\delta`$ as $`\delta \to 0`$ with $`nE - \log(1/\delta) \gg \log n`$, taking $`\varepsilon \to 0`$ slowly enough.

**Compactness alone does not give one constant.** Take the parity subbox $`[0.45, 0.55] \times [0.25, 0.35] \times [0.65, 0.75]`$ and add the models $`(1/2, 1/4, 7/8 - t)`$ for $`t = 0`$ and for $`t = t_j = 2^{-2^j}`$ with $`j \ge 3`$. By Section 10.2 with the child endpoint $`3/4`$, the subbox alone has floor coefficient $`3/2`$ (the root bound improves to $`t/2.2`$ here). The added sequence and its limit stay at a fixed positive distance from the subbox. At $`\delta_j = \mathcal T(M(0), M(t_j))`$ the floor coefficient tends to $`7/4`$ along this subsequence. At $`\delta = \sqrt{t_jt_{j+1}}`$, on the other hand, every ambiguous pair within the added sequence has width at most $`t_{j+1} = o(\delta)`$: any larger spacing is at least $`t_j - t_{j+1}`$, while Section 10.2 requires the width to be at most $`3.5\delta`$. Hence the limit inferior of the coefficient is $`3/2`$, while its limit superior is $`7/4`$. By (7) and the full-box upper bound, the same holds for the finite-budget ratio along the two sequences in the same regime of excess budget. The example has an interior cube, the same utility and the same uniform linear radius bound.

## 12. Compact targets: how many answers it takes to reach the floor

Theorem D shows that on the parity box the floor is reached with $`O(\log\log(1/\delta))`$ answers beyond the zero-regret budget. This section shows that this is not true for every compact target. What matters is how fast the ambiguous width grows when the regret is increased slightly *above* $`\delta`$: a relative change $`\varepsilon`$ in the regret takes on the order of $`1/\varepsilon^2`$ samples to detect locally. We give a two-sided finite-budget law, a criterion in terms of the width alone for when the refinement cost is negligible, an exact finite-game criterion for logarithmic total cost, and an example of a compact locus that needs a number of answers quadratic in $`\log(1/\delta)`$ to approach its floor.

**Setting.** Let $`K`$ be a compact target in the family of Section 7, with loss $`e`$ (one for a wrong graph, otherwise the maximum table error). We assume that the gap vector $`G_M`$ is Lipschitz on $`K`$, that two fixed profiles have known constant gaps of opposite signs (the hard anchors of Section 7), and that $`W_K(t) \le Lt`$ for all small $`t > 0`$. Reports may use the whole box. Constants below may depend on this fixed experiment, and we write $`\Lambda = \log(1/\delta)`$ for small $`\delta > 0`$. The radius condition is exactly inverse Lipschitz control by the gap vector, because

```math
c\,\Vert G_M - G_N\Vert_\infty \le \mathcal T(M, N) \le \tfrac14\Vert G_M - G_N\Vert_\infty. \qquad \text{(9)}
```

The upper bound is the inequality between arithmetic and geometric means. For the lower bound, mix the most changed profile with a constant so as to cancel the average of its two gaps; boundedness keeps a uniformly positive weight on the profile. So the condition concerns only pairs inside $`K`$; it needs no differentiability, no interior and no model outside the target.

**Theorem 12.1 (finite-budget law).** For $`0 < \varepsilon \le 1`$,

```math
R_n(\delta) \ge \max\Bigl\{\tfrac12 W_K(\delta),\ \bigl(1 - C\sqrt n\,\varepsilon\bigr)_+\tfrac12 W_K\bigl((1+\varepsilon)\delta\bigr)\Bigr\}. \qquad \text{(10)}
```

Suppose that $`n_0`$ calls localize the truth to a ball of radius $`\bar C\delta`$ except with probability $`p_{\mathrm{fail}}`$; then $`n_0 \le C(\Lambda + \log(1/p_{\mathrm{fail}}))`$ suffices. For $`C_0\delta \le \varepsilon \le 1`$ and $`N \ge 1`$ further calls,

```math
R_{n_0 + N}(\delta) \le \tfrac12 W_K\bigl((1+\varepsilon)\delta\bigr) + C\delta\,e^{-cN\varepsilon^2} + p_{\mathrm{fail}}. \qquad \text{(11)}
```

If moreover $`W_K((1+\varepsilon)\delta) \le W_K(\delta) + C_1\delta\varepsilon`$ for all $`0 \le \varepsilon \le 1`$, there is also a bound on the mean without the confidence logarithm:

```math
R_{n_0 + N}(\delta) \le \tfrac12 W_K(\delta) + C\delta\bigl(N^{-1/2} + \delta\bigr) + p_{\mathrm{fail}}, \qquad \text{(12)}
```

with $`C`$ depending on $`C_1`$. The term $`\delta^2`$ is the cost of freezing a section of the mixture simplex (Section 12.1 below).

*With the chart of Section 7.* For the three-coordinate targets of Section 7, Lemma 10.3 and the staggered grids of Section 10.4 (with conditional failure probability at most $`1/(P(n)(N+1))`$, keeping the final report in the coarse window) let us replace $`n_0`$ by $`n + \lceil C(\log n + \log(N+1))\rceil`$ and $`p_{\mathrm{fail}}`$ by $`C\delta/(N+1) + C\,n^ke^{-nE}`$ in (11) and (12). So whenever $`W_K(\delta)`$ is of order $`\delta`$ and $`W_K((1+o(1))\delta)/W_K(\delta) \to 1`$, taking $`N`$ of order $`\log n`$ and $`\varepsilon = N^{-1/4}`$ shows that $`\log(1/\delta)/E + O(\log\log(1/\delta))`$ calls suffice for risk $`(1 + o(1))W_K(\delta)/2`$. An interior cube gives the matching leading lower bound through the zero-regret converse. This covers every semialgebraic target that contains a cube, by (8); the existence of a limiting width coefficient is not needed.

### 12.1 Proof: finitely many local readings

*Lower bound.* Take a pair attaining $`W_K((1+\varepsilon)\delta)`$. The adversary precommits common means wherever possible and the nearest endpoints elsewhere. In the latter case the gaps satisfy $`x, y > \delta`$ and, by Lipschitz continuity and the radius bound, $`x + y \le C\delta`$. So both endpoint probabilities are bounded away from zero and one, even at $`z = 0`$: each wrong-action probability is at least $`1/C`$ before flipping, and their sum is below one. The difference of the observed means is

```math
(1-2z)\Bigl(1 - \frac{\delta}{x} - \frac{\delta}{y}\Bigr) \le \varepsilon,
```

since the pair's threshold is at most $`(1+\varepsilon)\delta`$. So the conditional Bernoulli relative entropy per call is at most $`C\varepsilon^2`$. The chain rule, including the private seed, and Pinsker's inequality bound the total variation between the two transcript laws by $`C\sqrt n\,\varepsilon`$, and integrating the triangle inequality against the common part of the two laws gives (10).

*Localization.* To threshold profile $`i`$ at a level $`c`$, cancel $`c`$ with a known anchor; this gives a fixed positive multiple of the difference between the profile's gap and $`c`$, uniformly over the bounded range, and rational approximation to error $`\delta`$ suffices. Outside distance $`\bar C\delta`$, for a large fixed $`\bar C`$, the answers are biased toward the correct side uniformly. Apply the three staggered searches of Section 10.4 to each profile on its global interval: at least two of the offset grids have all their cuts outside the bad band, and a checked descent with backtracking for $`O(\Lambda + \log(1/p_{\mathrm{fail}}))`$ steps per grid reaches the correct bin on each such grid, with total failure probability at most $`p_{\mathrm{fail}}`$. Take coordinate medians and a nearest feasible gap vector, and use (9). All models in the resulting ball share one graph, and its diameter is $`O(\delta)`$.

*Freezing the indifference section.* Fix the centre $`M_0 \in K`$ of the ball and enumerate the vertices $`\sigma_j`$ of the polytope

```math
\Bigl\{\sigma \ge 0 : \textstyle\sum_i\sigma_i = 1,\ \sigma\cdot G_{M_0} = 0\Bigr\}.
```

Because of the two equalities, a vertex uses at most two profiles, so we can enumerate the zero entries and the pairs of profiles with strictly opposite gaps. Put $`\tau_j(M) = \sigma_j\cdot G_M/\delta`$, which is bounded by a fixed $`B_1`$ on the ball. For all models $`M`$ and $`N`$ in the ball,

```math
\Bigl\vert\frac{4\mathcal T(M, N)}{\delta} - \max_j\bigl\vert\tau_j(M) - \tau_j(N)\bigr\vert\Bigr\vert \le C\delta. \qquad \text{(13)}
```

Indeed, a question giving opposite signs has a gap of size $`O(\delta)`$ at the centre. Mixing in $`O(\delta)`$ of an opposite anchor moves it onto the section and changes its gap *difference* by only $`O(\delta^2)`$; on the section, the absolute difference is maximized at a vertex, and we then apply the inequality between arithmetic and geometric means. Conversely, any vertex can be moved by $`O(\delta)`$ so as to cancel the average of the pair's two gaps, which gives equality in that inequality up to the same perturbation. So a fixed number of readings suffices, even for a curved or disconnected target.

*Estimating a permissible centre rather than the unknown value.* For each $`j`$ we maintain an estimate $`\hat\tau_j \in [-B_1, B_1]`$. We ask for the gap $`\delta(\tau_j - \hat\tau_j)`$ up to $`C\delta^2`$, by mixing the vertex with a weight $`\delta\vert\hat\tau_j\vert/\vert\text{anchor gap}\vert`$ on the appropriate constant and rounding to rational weights; this dilution costs only $`O(\delta^2)`$ because the vertex gap is already small. Write $`Y = \pm1`$ for the observed sign, let $`I = [\tau_j - 2 - C\delta, \tau_j + 2 + C\delta]`$, and let $`\mathrm{dist}`$ be the signed distance from $`\hat\tau_j`$ to its projection onto $`I`$. Then

```math
\mathrm{dist}\cdot\mathbb E[Y \mid \text{past}] \le -c\,\mathrm{dist}^2.
```

For a positive distance the gap is at most $`-\delta(2 + \mathrm{dist})`$, so a regret-$`\delta`$ agent gives $`\mathbb E Y \le -(1-2z)\,\mathrm{dist}/(2 + \mathrm{dist})`$; the other sign follows by exchanging the actions, and inside $`I`$ no particular reply is required. At step $`l = 0, 1, \ldots`$ we update $`\hat\tau_j`$ to the projection of $`\hat\tau_j + Y/(c(l+2))`$ onto the bounded range. The projection cannot increase the distance to $`I`$, since $`\tau_j`$ lies inside the range, and comparing with the old nearest point of $`I`$ gives

```math
\mathbb E\bigl[\mathrm{dist}_{l+1}^2 \bigm\vert \text{past}\bigr] \le \Bigl(1 - \frac{2}{l+2}\Bigr)\mathrm{dist}_l^2 + \frac{c^{-2}}{(l+2)^2}.
```

By induction $`\mathbb E\,\mathrm{dist}_l^2 \le C/(l+1)`$ from any bounded start. We divide the calls among the finitely many vertices, so the maximal excess $`\mathrm{exc}(M) = \max_j\bigl(\vert\hat\tau_j - \tau_j(M)\vert - 2 - C\delta\bigr)_+`$ has second moment $`O(1/N)`$ at the truth. This argument uses only the regret bound on each question, without any continuity of the agent's policy.

*Decoding.* For (11), use blocks of $`\lceil C/\varepsilon^2\rceil`$ calls, each of which gives $`\mathrm{exc} \le \varepsilon/2`$ with probability at least $`7/8`$ by the moment bound. By conditional concentration, the coordinate medians over the blocks fail with probability at most $`Ce^{-cN\varepsilon^2}`$; if fewer calls are available, the local diameter is absorbed in the constant. Retain the continuum of candidates with $`\mathrm{exc} \le \varepsilon/2`$ for those medians. By (13) any two of them have $`\mathcal T \le (1+\varepsilon)\delta`$ when $`\varepsilon \ge C_0\delta`$, so we report the coordinate midranges, and the centre if the set is empty; a failure costs $`O(\delta)`$ locally.

For (12) we use one run. By (13), the assumed width bound and the local diameter, every pair satisfies

```math
e(M, N) \le W_K(\delta) + C\delta\bigl[\delta + \mathrm{exc}(M) + \mathrm{exc}(N)\bigr].
```

In each coordinate, give each candidate $`M`$ the interval centred at its coordinate with radius $`W_K(\delta)/2 + C\delta[\delta + \mathrm{exc}(M)]`$. These intervals intersect pairwise, hence all together; we choose a point in the common intersection, clipped to the local coordinate range. The radius of the true candidate and the Cauchy–Schwarz inequality give (12). This avoids paying for simultaneous high confidence in the mean risk. ∎

### 12.2 When does a logarithmic search reach the floor?

Assume first that $`W_K(\delta)`$ is of order $`\delta`$. Suppose the analyst is told the centre of a ball of radius $`\bar C\delta`$ that contains the truth, with $`\bar C`$ also large enough that the ball contains every pair of threshold at most $`2\delta`$ when centred on one of its members, and asks for worst local risk at most $`W_K(\delta)/2 + o(\delta)`$, uniformly in the centre. This takes $`o(\Lambda)`$ calls if and only if

```math
\text{for every fixed } a > 0,\qquad W_K\bigl((1 + a/\sqrt\Lambda)\delta\bigr) - W_K(\delta) = o(\delta). \qquad \text{(14)}
```

Necessity is (10) on the witnessing ball. For sufficiency, choose $`a \to \infty`$ slowly, by diagonalization, so that (14) still holds and $`a = o(\sqrt\Lambda)`$, and take $`\varepsilon = a/\sqrt\Lambda`$ and $`N = \lceil\Lambda/a\rceil`$ in (11). So (14) suffices for logarithmic *total* cost, including the exact leading coefficient in the chart setting, by choosing $`n = \Lambda/E + C\log\Lambda`$ and adding $`o(\Lambda)`$ calls. More generally, $`\Lambda`$ can be replaced throughout this local equivalence by any diverging budget scale $`S`$ with $`\delta\sqrt S \to 0`$.

For a budget that is a constant multiple of $`\Lambda`$, (10) rules out every jump of order $`\delta`$ in the width across a relative regret change $`\varepsilon = o(1/\sqrt\Lambda)`$. This obstruction is different from (14): a transition on the scale $`1/\sqrt\Lambda`$ itself can consume a positive fraction of the budget. Section 12.3 gives a test that is necessary and sufficient even at that boundary.

**A compact locus that needs quadratically many answers.** Fix the graph $`X \to Y`$, the parity utility, $`a = 1/2`$ and $`b_0 = 1/4`$, and let only $`b_1`$ vary. For values $`1/2 \le p_1 \le p_2 \le 3/4`$ of $`b_1`$, Section 10.2 gives the overlap threshold exactly:

```math
\mathcal T(p_1, p_2) = \frac{\sqrt{p_2} - \sqrt{p_1}}{\sqrt{p_2} + \sqrt{p_1}}.
```

Let $`t_j = 2^{-2^j}`$ for $`j \ge 3`$, and take the target

```math
K = \bigl\{b_1 \in [1/2, 9/16]\bigr\} \cup \bigl\{b_1 = 3/4\bigr\} \cup \bigl\{b_1 = 3/4 - t_j : j \ge 3\bigr\}.
```

Write $`\delta^\circ_j = \mathcal T(3/4 - t_j, 3/4)`$, $`\varepsilon_j = 1/\log(1/\delta^\circ_j)`$ and $`\delta_j = (1 - \varepsilon_j)\delta^\circ_j`$. For large $`j`$, at both $`\delta_j`$ and $`(1 + \varepsilon_j/2)\delta_j`$, the width is the width $`4(9/16)t/(1+t)^2`$ of the interval piece at the respective argument $`t`$. Indeed, the two pieces are far apart, and any pair in the sequence that involves an index at most $`j`$ has spacing at least $`t_j - t_{j+1}`$, while the allowed spacing $`4(3/4)t/(1+t)^2`$ is smaller than $`t_j = 4(3/4)\delta^\circ_j/(1+\delta^\circ_j)^2`$ by an amount of order $`\varepsilon_jt_j`$, which exceeds $`t_{j+1} = t_j^2`$; later spacings are negligible. At $`\delta^\circ_j`$ itself the width is exactly $`t_j`$, which is $`4/3`$ times the interval width.

Hence along $`\delta_j`$ every budget $`n = o(\Lambda^2)`$ has $`\liminf R_n/R_\infty(\delta_j) \ge (3/4)/(9/16) = 4/3`$, by (10) with relative change $`\varepsilon_j/(1 - \varepsilon_j)`$. The matching upper bound on the limit superior follows for $`n/\Lambda \to \infty`$ from (11) with $`\varepsilon \to 0`$ and $`N\varepsilon^2 \to \infty`$, using the width of the enclosing interval $`[1/2, 3/4]`$. At any fixed relative tolerance strictly between zero and $`1/3`$, the budget needed is therefore of order exactly $`\Lambda^2`$: (10) supplies the lower bound and (11) with $`\varepsilon = \varepsilon_j/2`$ the upper bound. For a relative error tending to zero, any $`n`$ with $`n/\Lambda^2 \to \infty`$ suffices. This compact locus has an interior interval, two hard anchors and a uniform linear inverse.

*Editorial remark.* For two causal models that differ only in $`b_1 \ge 1/2`$, Section 10.2 gives the overlap formula above: the affine bound applies with the other coordinates fixed, and the witness weight $`1/(2\sqrt{p_1p_2})`$ is at most one because $`\sqrt{p_1p_2} \ge 1/2`$. With $`a = 1/2`$, $`b_0 = 1/4`$ and $`b_1 \in [1/2, 3/4]`$, every parameter lies in $`[1/4, 3/4]`$ and $`b_1 - b_0 \ge 1/4`$, so $`K \subset \mathcal M_2(1/8)`$.

### 12.3 An exact test, even in the transition window

Here is a finite matrix criterion for logarithmic *total* cost. It also handles thin compact sets and targets where the widths alone leave slack. Its computational cost is large, but when $`W_K`$ is of order $`\delta`$ the local discretization needs a resolution polynomial in the number of calls rather than exponential in it. As above, we take internal nets of arbitrary compact sets as given; semialgebraic data permit their construction by elimination.

Take $`n \ge 2`$ and the mesh $`\varpi = n^{-2}`$. Cover $`K`$ by a $`\bar C\delta`$-net with centres in $`K`$, and for each centre take its closed ball of radius $`2\bar C\delta`$ intersected with $`K`$. We build a matrix game, in units of $`\delta`$:

1. Take an internal $`\varpi\delta`$-net of the local models, and a $`\varpi\delta`$-mesh of reports in the bounding box of the ball's models, on the given graph.
2. Drop the questions whose gap has the same weak sign throughout the ball, since a common constant optimal action before flipping is then admissible. For the remaining questions take an internal $`\varpi`$-net of the pairs $`(\sigma, \sigma\cdot G_{\mathrm{centre}}/\delta)`$ in max norm, with rational questions as representatives. These pairs are uniformly bounded by Lipschitz continuity, and the normalized gaps of neighbours differ by $`O(\varpi)`$ throughout the ball, as one sees by subtracting the centre. Include a dummy call if needed.
3. A column chooses a net model and, independently for each representative question, a point on a mesh of spacing at most $`\varpi`$ of its allowed interval of observed means, endpoints included. A row is any deterministic binary tree of depth at most $`n`$ on the representatives, with mesh reports at the leaves. The entry is the sum of the leaf errors divided by $`\delta`$, weighted by the products of branch probabilities from that one column. Let $`\mathcal G_n(\delta)`$ be the largest, over centres, of the value of this game (the minimum over row distributions of the largest column expectation).

With constants independent of $`\delta`$ and $`n`$,

```math
\delta\bigl(\mathcal G_n - C/n\bigr) \le R_n(\delta), \qquad R_{n + \lceil C(\Lambda + \log n)\rceil}(\delta) \le \delta\bigl(\mathcal G_n + C/n\bigr). \qquad \text{(15)}
```

For the lower bound, restrict to a ball and clip all reports to its bounding box, replacing wrong graph labels first. Extend each column to all questions: project the nearest representative's mean onto the true interval, and on discarded questions use the common action through the channel; this is a legitimate precommitment. The interval endpoints are 1-Lipschitz in the normalized gap (constant until magnitude one, then reciprocal), so replacing every question by its representative, or by a private dummy draw, changes each conditional mean by $`O(\varpi)`$. Coupling along the common history, the total probability of disagreement is $`O(n\varpi)`$, and the normalized local loss is bounded. After rounding the reports, the resulting randomized row has worst column expectation at least the value of the matrix. For the upper bound, localize within $`\bar C\delta`$ with failure probability at most $`\delta/n`$ and choose a nearest net centre, so that on success the truth lies in its enlarged ball, and run the optimal row distribution. For any true model and policy, rounding the model and projecting and rounding all representative means forms one column, and the same coupling and the triangle inequality give a normalized cost of $`O(n\varpi + \varpi)`$. Conditioning on the localization history preserves the fresh draws. This proves (15).

Consequently, $`R_{O(\Lambda)}(\delta) \le W_K(\delta)/2 + o(\delta)`$ if and only if, for some fixed $`A > 0`$, $`\mathcal G_{\lceil A\Lambda\rceil}(\delta) \le W_K(\delta)/(2\delta) + o(1)`$. This test uses bounded local sets and finite linear programs in place of an optimization over continuum policies, and a failing matrix gives a distribution of adversaries by the finite minimax theorem. For a relative criterion when $`0 < W_K \ll \delta`$, use $`\varpi = n^{-2}\min(1, W_K/\delta)`$ and localization failure $`\min(W_K, \delta)/n`$, replace $`C\delta/n`$ by $`C\min(W_K, \delta)/n`$, and add $`O(\log(\delta/W_K))`$ calls if $`W_K < \delta`$. At fixed $`z > 0`$ and with two distinct models, logarithmic total cost for relative accuracy requires $`W_K \ge \delta^A`$ for some $`A`$, because the common part of any two transcript laws is at least $`(2z)^n`$ by conditional coupling; under that condition the modified test is again equivalent. For any noise level and precision one may instead play the same matrix game on the whole target, in original units, with model mesh $`\varpi\delta`$, report mesh $`\varpi`$, question mesh $`\varpi\delta`$ and mean mesh $`\varpi`$. Both couplings then give absolute error $`Cn\varpi`$ at the same budget, without localization, which also covers zero widths with arbitrary absolute tolerances.

## 13. Two models: the exact finite-budget risk

This section answers the first open question of [§8 of Haslam's note](https://github.com/user-attachments/files/35524951/MAIS-O35-note.md) in issue #51, repeated in his [follow-up](https://github.com/Math-for-AI-Safety/MAIS/issues/51#issuecomment-7385171298): in his two-point problem with $`\gamma > s`$, what is the unrestricted adaptive minimax risk with $`n`$ queries, when the first query need not be the balanced witness? Haslam, working with AI collaborators, introduced the diamond of experiments, the regret and Blackwell thresholds, the two-call construction that starts with the witness, and a strict adaptive gap at one parameter triple. Below, Theorem 13.1 together with (17) determines the unrestricted value for every finite budget, (18) gives the optimum with two calls, and (21) gives the best possible exponential rate. In short, with two calls one should ask the balanced question first and then tilt toward the answer just observed; for positive regret and $`\gamma > s`$ this beats every fixed list of two questions, including randomized lists. For long runs, the balanced question alone attains the best possible exponential rate, so the advantage of adaptation shows up at finite budgets. The method first solves a general decision problem with two possible worlds.

**Setting and notation.** We follow Haslam's notation, with one change: the corruption level $`\zeta`$ is written $`z`$, as elsewhere in this note. The graph is $`X \to Y`$ with the parity utility, the child probabilities are $`1/4`$ and $`3/4`$, and the root probability is $`(1 \pm s)/2`$ in the two worlds $`-`$ and $`+`$, with $`0 < s \le 1/8`$; here $`s`$ denotes the distance between the two models, not the loss power of Sections 1–6. The model distance is $`e(M_-, M_+) = s`$, and an estimate costs its model distance to the truth. Each question is a rational mixture of the sixteen profiles; the agent's regret on every question is at most $`\delta`$, its action law is precommitted, and each returned action is flipped independently with probability $`z \in [0, 1/2)`$. In this section $`\alpha`$ and $`\beta`$ denote the two error probabilities of a question, as in Haslam's note; the exponent $`\alpha`$ of Sections 1–6 does not appear here.

### 13.1 One fixed worst adversary, even when the next question depends on the answer

We first consider an abstract problem. The unknown world is $`-`$ or $`+`$, at metric distance $`s > 0`$, and each allowed question has a closed interval of possible probabilities of the answer $`1`$ under each world. Nature may precommit, independently across questions, to any means in these intervals, and each fresh reply has the stipulated conditional law given the past. The analyst may randomize privately, has a hard cap of $`n`$ queries, and pays the expected metric error; either world is a legal estimate.

If a question's two intervals intersect, nature uses one common point for both worlds. Otherwise, complementing the returned bit if needed so that the interval of world $`-`$ lies lower, nature takes the nearest endpoints, which we write $`\alpha`$ for world $`-`$ and $`1 - \beta`$ for world $`+`$. These choices define a single pair of precommitted laws on the whole menu of questions. Let $`\mathcal I`$ be the set of resulting informative pairs $`(\alpha, \beta)`$, so that $`\alpha + \beta < 1`$. Assume for now that $`\alpha, \beta > 0`$ and that the menu is finite. For unnormalized prior weights $`\pi_-, \pi_+ \ge 0`$ define

```math
\mathcal V_0(\pi_-, \pi_+) = \min(\pi_-, \pi_+), \qquad \mathcal V_n(\pi_-, \pi_+) = \min\Bigl\{\mathcal V_0(\pi_-, \pi_+),\ \min_{(\alpha, \beta) \in \mathcal I}\bigl[\mathcal V_{n-1}\bigl(\pi_-(1-\alpha), \pi_+\beta\bigr) + \mathcal V_{n-1}\bigl(\pi_-\alpha, \pi_+(1-\beta)\bigr)\bigr]\Bigr\}. \qquad \text{(16)}
```

**Theorem 13.1 (endpoint theorem).** The quantity $`s\,\mathcal V_n(\pi_-, \pi_+)`$ is the infimum of the worst weighted sum of the two conditional expected losses. If the menu contains the reflection $`(\beta, \alpha)`$ of every informative pair, the minimax risk is

```math
R_n^* = s\,\mathcal V_n(1/2, 1/2).
```

*Proof.* Against the fixed pair of laws, the weighted terminal cost of any estimate is at least $`s\min(\pi_-, \pi_+)`$ by the triangle inequality, and reporting the more likely world attains it. The two possible answers update the weights as in (16), and conditioning on a private seed shows that randomization cannot improve this Bayes value. Replies with a common law can be simulated privately. This proves the lower bound, including for estimates outside the pair of worlds.

For the upper bound, we run a Bayes-optimal tree computed against these same laws and prove that *both* conditional errors are bounded by their nominal values, whatever means nature actually uses. This holds at the leaves. At an internal node with positive weights, let the optimal continuation trees after the answers $`0`$ and $`1`$ have nominal conditional error pairs $`(A_0, B_0)`$ and $`(A_1, B_1)`$. Their posterior odds of world $`+`$ are $`o_0 = \pi_+\beta/(\pi_-(1-\alpha))`$ and $`o_1 = \pi_+(1-\beta)/(\pi_-\alpha)`$, and $`o_0 < o_1`$ because $`\alpha + \beta < 1`$. Each continuation was an available choice on the other branch, so

```math
A_0 + o_0B_0 \le A_1 + o_0B_1, \qquad A_1 + o_1B_1 \le A_0 + o_1B_0.
```

Adding the two inequalities gives $`B_1 \le B_0`$, and then the first gives $`A_0 \le A_1`$. Under world $`-`$, the probability of the branch $`1`$, which has the higher error for that world, is at most $`\alpha`$; under world $`+`$, the probability of the branch $`0`$ is at most $`\beta`$. Applying the inductive bounds on both children and averaging proves the claim at the node; zero prior weights use a constant decision. The argument holds even if nature may choose its means anew after each history, so in particular the same endpoint assignment works when the analyst revisits a question. Finally, mix the equal-prior optimal tree with its reflection, exchanging worlds and bit labels throughout, with equal probabilities. This equalizes the two nominal errors, so their average also bounds the worst error. ∎

The comparison between *different* continuation trees is the crux. Ordering the outcomes of a single experiment by likelihood ratio would not by itself show that a policy which changes experiments is robust.

*Infinite menus.* Take the infimum in (16), equivalently the minimum over the compact closure in $`[0, 1]^2`$. For the fixed laws each $`\mathcal V_n`$ is an infimum of linear functions whose two coefficients lie in $`[0, 1]`$, so it is continuous. For the upper bound, a finite tree that comes arbitrarily close to the nominal error uses finitely many of the original questions; we add their reflections and reoptimize on this finite menu before applying the theorem. This proves the formula for $`R_n^*`$ with the infimum. Quantitatively, replacing each endpoint pair in an optimal tree by a menu pair within $`\varepsilon_1`$ in max norm costs at most $`n\varepsilon_1`$ in normalized equal-prior error, by coupling along the common transcript up to the first differing bit. These limits use continuity of the chosen endpoint experiment, never continuity of nature's actual policies.

### 13.2 All sixteen interventions reduce to a single tilt

For completeness, condition a pure profile on the original root draw. Its mean action gap is affine in the root probability, with both endpoint values in $`[-1, 1]`$. Evaluated at the two roots, these affine maps fill at most the convex hull of $`(1, 1)`$, $`(-1, -1)`$, $`(-s, s)`$ and $`(s, -s)`$, which is Haslam's diamond. All four vertices are realized: pinning both variables gives the constants, and leaving $`X`$ alone while pinning $`Y`$ to $`0`$ or to $`1`$ gives the other two. Real mixtures fill the diamond, and rational mixtures include the four vertices and are dense on the edges.

Equal signs or a zero gap permit a common optimal action. Orient opposite signs as $`(-x, y)`$ with $`x, y > 0`$. The probabilities of a wrong action are at most $`\delta/x`$ and $`\delta/y`$, so a common policy exists on this question if and only if $`\delta \ge xy/(x+y)`$. Since $`x + y \le 2s`$ on the diamond, the largest such threshold is $`s/2`$, attained at the *witness* $`(x, y) = (s, s)`$. Below that threshold we write, as Haslam does,

```math
p = z + (1-2z)\frac{\delta}{s}, \qquad \gamma = 1 - 2p.
```

So $`p`$ is the error probability of the witness, and $`p - z = (1-2z)\delta/s`$. For an informative question the endpoint errors are $`\alpha = z + (1-2z)\delta/x`$ and $`\beta = z + (1-2z)\delta/y`$. Pushing $`(x, y)`$ radially out to the boundary of the diamond decreases both errors. Moreover, in the fixed endpoint problem a noisier ordered pair can be obtained from a better one by stochastic postprocessing: interpolate the desired output probabilities at the two input means, which gives an affine map with slope in $`[0, 1]`$ that maps $`[0, 1]`$ into itself, because the input interval contains the desired one.

Thus for $`0 < \delta < s/2`$ the full menu needed in (16) is the pair of arcs

```math
x = s - (1+s)t, \quad y = s + (1-s)t, \qquad (\alpha, \beta) = \Bigl(z + (1-2z)\frac{\delta}{x},\ z + (1-2z)\frac{\delta}{y}\Bigr) \text{ and its reflection}, \qquad 0 \le t \le t_0. \qquad \text{(17)}
```

Here $`t_0`$ is the first positive solution of $`\delta/x + \delta/y = 1`$ before $`x`$ reaches zero; along the arc this sum increases strictly from $`2\delta/s`$ to infinity, and the endpoint $`t_0`$ gives a useless experiment. The first arc mixes the witness at weight $`1 - t`$ with the positive constant at weight $`t`$, and the other arc uses the negative constant. Every rational $`t`$ on either arc is legal, even for irrational $`s`$. Both arcs have endpoint slopes at most $`(1-2z)(1+s)/\delta`$ in absolute value, because $`x, y \ge \delta`$. So rounding down to a rational mesh of step $`1/k`$ and solving the finite recursion gives an upper bound within $`sn(1-2z)(1+s)/(k\delta)`$ of the exact risk. This also shows why one need not round each question of an arbitrary adversarial policy by continuity. For algebraic inputs, (16) and (17) are a finite real-algebraic specification at every $`n`$: minimize recursively over the compact interval, or eliminate quantifiers. There is no restriction on the first query, and the value is an infimum when an optimal tilt is irrational.

*Endpoints.* With zero calls the risk is $`s/2`$. For $`\delta \ge s/2`$ it stays there at every budget, as it does at $`z = 1/2`$. Below the threshold, one call costs $`sp`$ in risk, because the witness minimizes the sum of the errors by $`1/x + 1/y \ge 2/s`$. At $`\delta = 0`$ every informative experiment has errors $`(z, z)`$, and the exact risk is $`s`$ times the error of a majority vote on $`n`$ independent flips, counting ties as one half; this includes perfect recovery in one noiseless call. At positive regret and $`\gamma \le s`$, Haslam's garbling result gives the same majority formula with flip probability $`p`$. One direct check of that regime: a pair with $`\alpha \ge \beta`$ is a garbling of $`(p, p)`$ if and only if $`p\alpha + (1-p)\beta \ge p`$ (the other required inequality follows from the ordering), and on (17) the left side is convex in $`t`$ with derivative $`(p-z)(s - \gamma)/s`$ at zero.

### 13.3 Two calls: optimizing the first question too

**Theorem 13.2 (two calls).** For $`0 < \delta < s/2`$ and $`\gamma > s`$,

```math
\frac{R_2^*}{s} = p - \frac{p - z}{2}\Bigl[1 - s\gamma - \sqrt{(1-s^2)(1-\gamma^2)}\Bigr]. \qquad \text{(18)}
```

The optimum over the closed menu starts with the witness and then uses opposite tilts depending on the answer. At Haslam's triple $`s = 1/8`$, $`\delta = 1/32`$, $`z = 0`$, the unrestricted ratio is $`R_2^*/s = (17 + 3\sqrt{21})/128 = 0.24021661785\ldots`$, which is the value Haslam found for his mirrored witness-first family; so that family is optimal among all adaptive two-query strategies. For every parameter triple in this regime the value (18) lies strictly below the infimum over nonadaptive lists.

*Last question.* Suppose the posterior favours one world with bias $`\chi \in [0, 1)`$, so that the two weights are $`(1-\chi)/2`$ and $`(1+\chi)/2`$ in increasing order, and orient the more probable world as $`+`$. The final rule can ignore the answer or follow the ordered bit. Ignoring never beats the best rule that follows the bit: if the first pair was $`(\alpha, \beta)`$ and the observed bit was $`1`$, the unnormalized weights are $`(\alpha, 1-\beta)`$, and following a second question with errors $`(\beta, \alpha)`$ costs $`\alpha\beta + (1-\beta)\alpha = \alpha`$, exactly the cost of ignoring; the other branch follows by reflection. For the rule that follows the bit, the smaller error should fall on the likelier world, so on (17) we minimize $`z + (1-2z)\delta\bigl[(1-\chi)/x + (1+\chi)/y\bigr]/2`$ subject to $`(1-s)x + (1+s)y = 2s`$ and $`x \le y`$. By strict convexity the minimizer is the witness if $`\chi \le s`$, and otherwise

```math
\frac{y}{x} = \sqrt{\frac{(1+\chi)(1-s)}{(1-\chi)(1+s)}}.
```

This unconstrained calculation on $`0 < x \le s`$ yields an informative or boundary question, since any $`\alpha + \beta > 1`$ would cost strictly more than ignoring. Substitution gives the conditional error $`p - (p-z)f(\chi)/2`$, where

```math
f(\chi) = 0 \ \text{ for } \chi \le s, \qquad f(\chi) = 1 - s\chi - \sqrt{1-s^2}\sqrt{1-\chi^2} \ \text{ for } \chi > s. \qquad \text{(19)}
```

*First question.* By reflection we may use the first arc of (17). Put $`\kappa = \alpha - \beta`$ and $`\Gamma = 1 - \alpha - \beta`$; then $`\kappa`$ increases strictly with $`t`$. The posterior biases after the two answers are $`\chi_+ = \Gamma/(1 - \kappa) \ge \chi_- = \Gamma/(1 + \kappa)`$, with probabilities $`(1-\kappa)/2`$ and $`(1+\kappa)/2`$, so we must maximize

```math
F(\kappa) = (1-\kappa)f(\chi_+) + (1+\kappa)f(\chi_-).
```

A tilt can increase the larger bias, but what matters is the weighted gain on both branches. Put $`\bar s = \mathrm{atanh}\,s`$ and $`r_\pm = \mathrm{atanh}\,\chi_\pm`$. Differentiating along (17) gives

```math
T := -\frac{d\Gamma}{d\kappa} = \tanh\Bigl[\bar s + \log\frac{\alpha - z}{\beta - z}\Bigr], \qquad r_+ - r_- = \frac12\log\frac{\alpha(1-\alpha)}{\beta(1-\beta)}.
```

The first equality follows from the ratio $`\alpha'/(-\beta') = \bigl[(1+s)/(1-s)\bigr]\bigl[(\alpha - z)/(\beta - z)\bigr]^2`$ of the derivatives in $`t`$. Where $`r_+ > \bar s`$, set $`\underline r = \max(r_-, \bar s)`$. On the active part, the derivatives of $`\nu f(\Gamma/\nu)`$ in $`\nu`$ and in $`\Gamma`$ are $`1 - \sqrt{1-s^2}\cosh r`$ and $`\sqrt{1-s^2}(\sinh r - \sinh\bar s)`$, with $`r = \mathrm{atanh}(\Gamma/\nu)`$, and both vanish at the join. Thus

```math
\frac{F'(\kappa)}{\sqrt{1-s^2}} = \cosh r_+ - \cosh\underline r - T\bigl(\sinh r_+ + \sinh\underline r - 2\sinh\bar s\bigr).
```

Let $`\phi = (r_+ - \underline r)/2`$ and $`\psi = (r_+ + \underline r)/2`$. The ratio of the two positive terms to compare is

```math
\frac{\cosh r_+ - \cosh\underline r}{\sinh r_+ + \sinh\underline r - 2\sinh\bar s} = \frac{\sinh\psi\,\sinh\phi}{\sinh\psi\,\cosh\phi - \sinh\bar s} \le \tanh(\bar s + \phi).
```

At fixed $`\phi > 0`$ the middle expression decreases in $`\psi`$, so we may insert $`\psi = \bar s + \phi`$, its smallest allowed value; for $`\phi = 0`$ the ratio is zero. At any positive tilt, $`\phi \le (r_+ - r_-)/2 < \log\bigl((\alpha - z)/(\beta - z)\bigr)`$ because $`\alpha > \beta`$. Therefore $`F' < 0`$ wherever the larger bias is active, and elsewhere $`F`$ is zero. At the witness $`F(0) = 2f(\gamma) > 0`$, which proves that the witness is the unique optimum along the arc, and hence (18).

*Strict adaptive gain.* A fixed pair of experiments can be moved onto the two compact arcs by postprocessing dominance, and an experiment with a common law can be discarded. The endpoint Bayes error is continuous, so a best fixed pair exists in this relaxation. To tie (18), its first experiment must be the witness. Both posterior biases are then $`\gamma`$, and both strictly prefer following a bit to ignoring it. The optimal second error pairs are unique by strict convexity, and since $`\gamma > s`$ they are opposite, distinct tilts, which a single fixed second experiment cannot supply. This positive gap also bounds randomized lists, by averaging under the same endpoint adversary. ∎

**The exact price of fixing both questions in advance.** In the same regime, the best fixed pair in the closed menu repeats one tilt and decides by AND, or uses its reflection with OR. Put

```math
s_\pm = \frac{1 \pm s}{2}, \qquad \epsilon_\pm = z + s_\pm(p - z), \qquad H_\star = s_-s_+(p-z)^2,
```

and let $`w`$ be the unique root above $`s_+(p-z)`$ of

```math
w^4 + \epsilon_-w^3 - (1 - \epsilon_+)H_\star w + H_\star^2 = 0.
```

Then the randomized nonadaptive minimax risk is

```math
\frac{R_2^{\mathrm{na}}}{s} = \frac12\Bigl[(\epsilon_- + w)^2 + 2\Bigl(\epsilon_+ + \frac{H_\star}{w}\Bigr) - \Bigl(\epsilon_+ + \frac{H_\star}{w}\Bigr)^2\Bigr]. \qquad \text{(20)}
```

At Haslam's triple this is $`0.24171696386\ldots`$, against $`0.24021661785\ldots`$ for the best adaptive strategy and $`0.25`$ for the repeated witness; the quartic changes sign between $`w = 0.19782420866485`$ and $`w = 0.19782420866486`$. A fair coin between the two reflected lists at the rational mixture weight $`t = 0.02068842`$ comes within $`10^{-15}`$ of the infimum.

*Proof.* Against the endpoint adversary, a best decision rule on two informative bits is increasing in both, by likelihood ratios. Constant and single-bit rules cost at least $`p`$ in normalized equal-prior risk. By reflection it suffices to optimize AND, whose twice-risk is $`\alpha_1\alpha_2 + \beta_1 + \beta_2 - \beta_1\beta_2`$. In each pair $`i`$ the coefficient of $`\beta_i`$ is $`1 - \beta_j \ge \alpha_j`$, so the smaller error should be placed there. On the arc, the relation $`(1-s)x + (1+s)y = 2s`$ gives $`(\alpha - \epsilon_-)(\beta - \epsilon_+) = H_\star`$. Put $`w_i = \alpha_i - \epsilon_-`$, which ranges from $`s_+(p-z)`$ to the endpoint where $`\alpha_i + \beta_i = 1`$. At a fixed product $`w_1w_2`$ the twice-risk is affine in $`w_1 + w_2`$ with the positive coefficient $`\epsilon_- + (1 - \epsilon_+)H_\star/(w_1w_2)`$, so both may be replaced by their geometric mean. The derivative of the resulting risk has the sign of the quartic. At $`w = s_+(p-z)`$ the derivative is $`p - (1-p)s_-/s_+ < 0`$, since $`\gamma > s`$, so this beats a single bit; at the useless endpoint it is $`(\epsilon_- + w)(1 - H_\star/w^2) > 0`$. The quartic is strictly convex on the positive axis, which proves uniqueness of the root above $`s_+(p-z)`$. By monotonicity, the AND rule has its maximal error at the nominal endpoints under each world. Mixing with the reflected list and rule in equal proportions equalizes the risks, using rational approximations as in Section 13.2, and attains the lower bound as an infimum. ∎

*Finite arithmetic check.* At the same triple, restrict $`t`$ to $`0`$, $`1/41`$, $`1/33`$ and $`1/20`$, with both tilts, which gives seven experiments. There are $`7^3 \cdot 2^4 = 5{,}488`$ deterministic two-call trees, including all leaf decoders. For each world, either end of the allowed response interval may be chosen at each of the seven experiments, fixed across revisits, which gives $`1{,}404{,}928`$ evaluations of a tree under a world and an assignment; all single-query endpoint probabilities have the common denominator $`190{,}080`$. Averaging, for each tree, the two world-specific maximum errors over those assignments, the minimum is $`123/512`$, and it is unchanged when only the nearest endpoints are used; requiring the two second questions to coincide gives $`71381/294912`$. The enumeration checks endpoint assignments only; Section 13.1 covers intermediate means and randomized strategies.

### 13.4 Long budgets: the witness has the best exponent

For $`p \in (0, 1/2)`$ in the informative regime,

```math
\lim_{n \to \infty} -\frac1n\log\frac{R_n^*}{s} = -\log\bigl(2\sqrt{p(1-p)}\bigr) = -\tfrac12\log(1 - \gamma^2). \qquad \text{(21)}
```

So the budget needed to reach a target error $`\varepsilon_0`$ is asymptotic to $`\log(s/\varepsilon_0)`$ divided by (21) as $`\varepsilon_0 \to 0`$ at fixed parameters. This is the reliability of binary hypothesis testing; Haslam's [scalar note](https://github.com/humanaiconvention/MAIS-O35/blob/main/scalar-capacity-counterexample.md) concerns a different question, the expected localization error on an interval, where Shannon information per reply does not give the right multiplier either. The general result on controlled testing is [Nitinawarat, Atia and Veeravalli, Proposition 1](https://arxiv.org/abs/1205.0858); here we identify the maximizing experiment explicitly and prove the converse directly for the continuum of tilts.

*Maximizing the Chernoff information.* On (17) write $`P_- = \alpha`$ and $`P_+ = 1 - \beta`$ for the means of the answer under the two worlds, so $`P_- < P_+`$ away from the useless endpoint, and let $`\mathrm{logit}(v) = \log(v/(1-v))`$. The number $`\varrho`$ with equal Bernoulli divergences $`D_{\mathrm{KL}}(\varrho \Vert P_-) = D_{\mathrm{KL}}(\varrho \Vert P_+)`$ is the average of the logistic function over $`[\mathrm{logit}\,P_-, \mathrm{logit}\,P_+]`$, as one sees by subtracting the two divergences and integrating the derivative of $`\log(1 + e^x)`$. In particular $`P_- < \varrho < P_+`$, and $`\varrho \ge 1/2`$ because $`P_- + P_+ \ge 1`$. Write $`U_- = \mathrm{logit}\,\varrho - \mathrm{logit}\,P_-`$, $`U_+ = \mathrm{logit}\,P_+ - \mathrm{logit}\,\varrho`$ and $`\lambda_\star = U_+/(U_- + U_+)`$. By differentiation at $`\varrho`$, the common divergence $`D(\alpha, \beta)`$ equals the minimum over $`v`$ of $`\lambda_\star D_{\mathrm{KL}}(v \Vert P_-) + (1-\lambda_\star)D_{\mathrm{KL}}(v \Vert P_+)`$. This is the Chernoff information of the experiment, because any other weight gives a minimum at most the value at $`\varrho`$. When $`\alpha = \beta`$ it equals $`-\log\bigl(2\sqrt{\alpha(1-\alpha)}\bigr)`$, the formula for $`D`$ of Section 1 with $`z`$ replaced by $`\alpha`$.

Differentiate $`D(\alpha, \beta)`$ along the arc. The term from $`\varrho`$ vanishes by stationarity and the term from $`\lambda_\star`$ by the equality of the divergences. Hence $`D' \le 0`$ exactly when

```math
\frac{P_-'}{P_+'} \ge \frac{U_-}{U_+}\cdot\frac{P_+ - \varrho}{\varrho - P_-}\cdot\frac{P_-(1-P_-)}{P_+(1-P_+)} = \frac{\sinh(U_+/2)/(U_+/2)}{\sinh(U_-/2)/(U_-/2)}\sqrt{\frac{P_-(1-P_-)}{P_+(1-P_+)}}.
```

The identity uses $`v - w = 2\sqrt{v(1-v)w(1-w)}\,\sinh\bigl((\mathrm{logit}\,v - \mathrm{logit}\,w)/2\bigr)`$. If $`U_+ \le U_-`$, the ratio of the bracketed terms is at most one, and the right side is then at most $`P_-/\beta`$, since $`P_- \ge \beta`$ and $`1 - P_- \le P_+`$. Otherwise that ratio is at most $`\exp((U_+ - U_-)/2)`$, because $`(1 - e^{-x})/x`$ decreases; since $`\mathrm{logit}\,\varrho \ge 0`$, this gives at most $`\exp\bigl((\mathrm{logit}\,P_- + \mathrm{logit}\,P_+)/2\bigr)`$ for the ratio and again at most $`P_-/\beta`$ for the whole right side. But $`P_-'/P_+' = \bigl[(1+s)/(1-s)\bigr]\bigl[(P_- - z)/(\beta - z)\bigr]^2 > P_-/\beta`$ at positive regret. So the Chernoff information is maximized at the witness, where $`\varrho = 1/2`$ and it equals (21). At zero regret there is a single informative pair.

*Adaptive converse.* Use the compact endpoint menu of Section 13.2. Under an auxiliary law $`\mathbb Q`$, draw each next bit with the equal-divergence mean $`\varrho`$ of the current question, keeping the analyst's seed and choices. For each world, the increment of the log-likelihood ratio of $`\mathbb Q`$ against that world has conditional expectation at most the witness value of the Chernoff information. All increments are uniformly bounded for fixed positive $`p`$: on the informative arcs both error probabilities are at least $`z + (1-2z)\delta/(2s) > 0`$ and their sum is at most one, and on useless questions we use the identical law. By the martingale variance bound, with $`\mathbb Q`$-probability $`1 - o(1)`$ both log-likelihood ratios are at most $`n D(p, p) + n^{2/3}`$. Integrating the triangle inequality over this event bounds the equal-prior risk below by $`(s/2)(1 - o(1))\exp(-nD(p, p) - n^{2/3})`$, uniformly over adaptive strategies. Repeating the witness with majority decoding has worst error at most $`\exp(-nD(p, p))`$ by the binomial Chernoff bound. This proves (21). ∎

**Scope.** [Richens and Everitt, Appendix B](https://arxiv.org/abs/2402.10877), invert an indifference mixture for a hidden two-variable environment. [Karp and Kleinberg](https://dl.acm.org/doi/10.5555/1283383.1283478) locate a crossing of ordered coin biases under a different loss and sampling contract. [Fauß, Zoubir and Poor](https://arxiv.org/abs/2105.09836) survey least-favourable laws in robust testing. In the present problem the intervention can change after each bit and a single policy must work across repeated visits; Section 13.1 shows why fixed endpoints solve that game. Together with Sections 10–12, this shows that a single point, a pair of points and an interval have different budget laws.

## 14. What is machine-checked

The following statements are proved in Lean 4 with Mathlib in [`MAIS/O35/O35Exponent.lean`](../MAIS/O35/O35Exponent.lean), [`MAIS/O35/O35Scheduler.lean`](../MAIS/O35/O35Scheduler.lean) and [`MAIS/O35/RegretConstant.lean`](../MAIS/O35/RegretConstant.lean), in the namespaces `MAIS.O35` and `MAIS.O35.RegretConstant`, with no `sorry`, no `native_decide`, and only the standard axioms `propext`, `Classical.choice` and `Quot.sound` (see [`AXIOMS.md`](../AXIOMS.md)).

- `variational_identity`: $`D_{\mathrm{KL}}(q \Vert z) + \rho\,\mathrm{Cap}(q) = E_0(\rho) + (1+\rho)D_{\mathrm{KL}}(q \Vert q_*)`$, so that $`E_0(\rho) = \min_q[D_{\mathrm{KL}}(q \Vert z) + \rho\,\mathrm{Cap}(q)]`$ (`E0_le`, `E0_eq_at_tilt`); also monotonicity in $`\rho`$ (`E0_mono`).
- `fair_average`: the one-answer factor $`\bigl((2(1-z))^\alpha + (2z)^\alpha\bigr)/2 = e^{-\alpha E_0(\rho)}`$ of Section 2.1.
- `fairPow_eq`: for an arbitrary adaptive tree of arbitrary yes/no questions over a finite parameter set, the fair-transcript average of $`\sum f^\alpha`$ at the leaves equals $`\bigl((u^\alpha + v^\alpha)/2\bigr)^n\sum f^\alpha`$. This is the finite version of the exact identity behind the converse.
- `E0_lt_shannon`: $`E_0(\rho) < \rho\,\mathrm{Cap}(z)`$ for $`\rho > 0`$ and $`z \ne 1/2`$.
- `E0_one_lt_half_chernoff` and `E0_third_lt_half_chernoff`: $`E_0(1) < D/2`$ and $`E_0(1/3) < D/2`$, the slack used in Sections 4–5 and in Section 9.
- `timeshare_lt`: $`E_0(1)/3 < E_0(1/3)`$ (Theorem C).
- `scheduler_bound` and `scheduler_tight`: the lower bound and its equality case in the scheduler computation of Section 9.
- `RegretConstant.affine_bound`: at two child values $`\varsigma^2p_2 < p_2`$, every affine gap that is at least $`-1`$ at probability zero and takes the values $`-x`$ and $`y`$ has overlap threshold $`xy/(x+y) \le (1-\varsigma)/(1+\varsigma)`$ (Section 10.2).
- `RegretConstant.attain`: the mixture of the reading $`2p - 1`$ at weight $`1/(2p_2\varsigma)`$ with the constant $`-1`$ attains this bound.
- `RegretConstant.inverse`: $`(1-\varsigma)/(1+\varsigma) \le \delta`$ if and only if $`(p_2 - \varsigma^2p_2)/2 \le 2p_2\delta/(1+\delta)^2`$, which at $`p_2 = 7/8`$ is the floor of Theorem D.

The measure-theoretic arguments (the converse on the continuum, the thickness lemma, the potential argument, the decoding and the lottery, and Sections 7–8) are paper proofs, and so are Sections 10–13 apart from the three scalar certificates above.

## 15. Sources and scope

- [MAIS-O35](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md) (Problem 5.3 of [MAIS-A2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex)) and [§8 of Haslam's note](https://github.com/user-attachments/files/35524951/MAIS-O35-note.md) in issue #51 ask about continuous causal parameters. The box of Theorem A has nonempty interior, a known graph and the parity utility, and Sections 7–8 extend the result to recovery of the graph and to the exponential crossover at positive regret. Sections 10–12 determine the constant at the regret floor, exactly on the parity box and in terms of the ambiguous width on general compact loci, and Section 13 answers the other open question of Haslam's §8, the unrestricted adaptive risk for his two-point problem. Section 10.1 uses the overlap gauge of [Rob Sneiderman's analysis of MAIS-O34](https://github.com/Math-for-AI-Safety/MAIS/issues/4), and Section 13 starts from Haslam's diamond of experiments, his regret and Blackwell thresholds and his witness-first construction.
- [Haslam's scalar note](https://github.com/humanaiconvention/MAIS-O35/blob/main/scalar-capacity-counterexample.md) proves the scalar converse by a change of channel and explicitly leaves matching achievability out of that note; the [issue #51 follow-up](https://github.com/Math-for-AI-Safety/MAIS/issues/51#issuecomment-7385171298) links this converse. His note mentions a longer work by title. The scalar corollary of Theorem 1 follows from the general construction here; priority for a scalar proof is undetermined. The one-dimensional problem is also closely related to classical work on interval estimation with noisy controlled observations, notably M. V. Burnashev and K. Sh. Zigangirov, *An interval estimation problem for controlled observations*, Problemy Peredachi Informatsii 10(3):51–61 (1974); we have not checked whether their loss criterion and exponent coincide exactly with the scalar case of Theorem 1.
- [Merhav (2012), §§2–3 and §6, especially (81)](https://arxiv.org/abs/1212.4649), already has the Gallager function and the moment divided by the dimension in modulation–estimation bounds; his encoder maps a parameter to a channel-input vector without response feedback. [Shayevitz and Feder, Example III.2](https://arxiv.org/abs/0909.4828), describe Horstein's posterior matching, which achieves capacity with feedback. The contribution here is attaining the moment bound with **adaptive affine sign queries** under a deterministic budget and worst-case expected loss. The thickness bound, the delayed insertion of pairs and the joint balancing of powered scores are the ingredients that turn control of the volume score into localization.

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
