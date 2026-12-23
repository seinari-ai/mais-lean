# MAIS-O28: the price of exceptional tasks

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

How much of a disagreement can two models hide? If they disagree on an interval, each can take the blame for half. If they disagree at a single task of positive mass, one of them must take the whole charge. The sampling rule in [MAIS-O28](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O28.md) produces both kinds of disagreement.

**Answer.** For every nonempty margin class, exactly one of the following holds, with a test given in §4:

* The graph can already be ambiguous at zero regret and zero exception mass. Then $\varphi(\delta,\kappa)=1$ throughout.
* Otherwise $\varphi(\delta,\kappa)\asymp_{\mathsf{s},\lambda}\min(1,\delta+\kappa)$. In particular the zero-regret rate is linear in $\kappa$.

Sections 1–2 give an exact finite calculation of both the radius and the graph threshold at *every* regret level, including equality at the threshold. It works with all observation masks and stochastic policies. Section 3 gives a quantitative bound before solving the finite calculation.

## 1. Price a pair of models

Use the [A2 definitions](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/agendas/A2/MAIS-A2.tex#L175-L215). There are $m$ binary variables, $P=4^m$ profiles (identity, flip, or either constant at each variable) and $H=2^{|\mathbf O|}$ visible sets. A task consists of a mixture of profiles and a visible set $D$. For each visible value $w$, write

```math
v_w=\sum_{c:c_D=w}P_M(c;\sigma)g(c_{\mathbf Z}),\qquad g=u(1,\cdot)-u(0,\cdot).
```

A vector $p\in[0,1]^{2^{|D|}}$ gives the probabilities of choosing action 1. Its regret is

```math
r_v(p)=\sum_w(\max(v_w,0)-p_w v_w).
```

For models $M,M'$ with vectors $v,v'$, mark the task **in conflict** if the linear inequalities $r_v(p)\le\delta$ and $r_{v'}(p)\le\delta$ have no common solution in this cube. The test uses total regret over the observations; separately bounding regret at each observation would change it. For $\delta=0$ the test reduces to $v_w v'_w<0$ for at least one $w$.

Set $a=1/(HP^2)$. For each mask, drawing a profile twice puts mass $a$ at its vertex. An unordered pair of distinct profiles puts mass $2a$ uniformly on its open edge. These interiors are disjoint in the simplex. Reversing the two draws gives the same task, and a probability at a vertex cannot depend on the invisible mixing weight used to produce it.

Let $h$ count conflicting vertices over all masks. Let $c$ be the sum, over masks and unordered distinct pairs, of $2a$ times the length of the conflicting subset of the edge parameter $q\in(0,1)$. Define

```math
K_\delta(M,M')=\max\left\{a\left\lceil\frac h2\right\rceil,\ \frac{ah+c}{2}\right\}. \tag{1}
```

**Pair criterion.** The models share a $(\kappa,\delta)$-admissible family if and only if $K_\delta(M,M')\le\kappa$.

Indeed every conflict incurs at least one failure. Total failure mass across the two models is at least $ah+c$, and one model fails on at least $\lceil h/2\rceil$ whole atoms. Conversely split the atoms into piles of sizes $\lfloor h/2\rfloor$ and $\lceil h/2\rceil$. If both bounds hold, each pile fits its budget and the sum of the spare capacities is at least $c$. Partition the conflicting intervals accordingly, cutting an interval if needed. On each piece use an optimal policy for the model *not* charged. On every nonconflict use a feasible common policy, for instance the lexicographically first feasible vector. Such choices are measurable: on each segment the feasible sets are compact polytopes with piecewise polynomial coefficients, and lexicographic minimization is semialgebraic by real quantifier elimination. Off the support of the task law choose any fixed policy. This constructs a single family indexed by tasks, rather than by draws.

## 2. Exact radius and graph threshold

Write $e(M,M')=1$ for different graphs, and use maximum table-entry distance otherwise. The two finite optimization problems are

```math
\begin{aligned}
\varphi(\delta,\kappa)&=\max_{K_\delta(M,M')\le\kappa} e(M,M'),\\
\kappa_G(\delta)&=\min_{G(M)\ne G(M')} K_\delta(M,M'). \tag{2}
\end{aligned}
```

Both models range over the margin class. Use $+\infty$ for a minimum over no pairs. The graph is certain exactly for $\kappa<\kappa_G(\delta)$. At a finite threshold a minimizing pair and the allocation of §1 witness ambiguity.

Here is an explicit elimination procedure for (2), so the formulas need neither a policy search nor an integration oracle.

1. Enumerate labeled DAGs. Impose (M1)–(M6) on each table. Compute all pure $v_w$ by summing products of intervened table entries times $g$. On an edge interpolate the two vectors affinely in $q$.
2. For each edge and mask, split on the signs of the gaps. Enumerate all choices of as many active inequalities as there are policy coordinates, including the box constraints. For each nonsingular choice use Cramer's rule and test the proposed vertex against all inequalities. A nonempty bounded polytope has a vertex with this many independent active constraints. Thus conflict is a Boolean combination of polynomial sign tests, including tests for vanishing determinants.
3. Order the distinct roots in $(0,1)$ of all nonzero univariate polynomials in these tests. Treat identically zero polynomials as zero. Test the intervening intervals at their midpoints and add the lengths of the conflicting intervals. Test vertices directly. This calculates $c$ and $h$ in (1). With parameters left symbolic, one can quantify the sorted root lists, asserting that each contains every root, with length bounded by the sum of the degrees. All endpoint and length constraints are first-order over the reals.
4. Substitute (1) into (2) and eliminate the table variables. This gives semialgebraic answers in the input parameters, and exact algebraic values for algebraic input whenever finite. Real quantifier elimination and sample points also give extremizing tables. The procedure trades speed for exact treatment of singular cases.

Attainment requires care at ties. The smallest possible maximum of the two regrets is continuous in the model pair for each task, by compactness of the policy cube. Conflict is its strict superlevel set. The indicator is lower semicontinuous, so the integral $c$ is lower semicontinuous by Fatou's lemma, as is the finite count $h$. The integer ceiling in (1) preserves this property on integer counts. The margin class is compact on each graph, and there are finitely many graphs. This proves attainment and the assertion at equality.

## 3. A wide gap costs an interval

Let $d$ be the largest absolute difference of pure gaps over profiles, masks and visible values. For every pair sharing a family,

```math
\lambda d\ \le\ 8\kappa/a+16\delta. \tag{3}
```

To see this, choose a maximizing coordinate with values $x\le y$. Interchanging models and reversing the action labels if necessary, arrange $y\ge0$ and $d\le 2(y-v)$ where $v=\max(x,0)$. Condition (M3) lets us fix all variables to a state with the chosen visible value and a negative gap $-b$, common to the models, with $\lambda\le b\le1$ by (M2). If $d>0$ this hard profile differs from the maximizing profile.

Mix in the hard profile with weight $q$. On the interval

```math
L=\frac{v+2\delta}{v+b}<q<\frac{y-2\delta}{y+b}=U
```

the two mixed gaps are respectively below $-2\delta$ and above $2\delta$. This open interval lies in $(0,1)$ whenever nonempty. Every action probability is at least $1/2$ or at most $1/2$, so one regret exceeds $\delta$ even at this single coordinate. Hence $2a\max(0,U-L)\le2\kappa$. Clearing denominators gives

```math
b(y-v)=(U-L)(y+b)(v+b)+2\delta(v+y+2b)
\le 4\kappa/a+8\delta,
```

which proves (3). In particular, if the minimum transform distance between distinct graphs is $d_G$, then $\kappa_G(\delta)\ge a\max(0,\lambda d_G-16\delta)/8$.

## 4. Which skeletons have a floor?

For clarity we give the needed zero-regret classification and its proof. It uses the constructions in [#98, Propositions N1 and N2](https://github.com/Math-for-AI-Safety/MAIS/issues/98), extending the collision in [#6](https://github.com/Math-for-AI-Safety/MAIS/issues/6). Write $B=\mathbf C\setminus(\mathbf O\cup\mathbf Z)$ and call a utility parent hidden if it is outside $\mathbf O$. At least one hidden utility parent exists by (M3).

**The radius is identically 1** if $\lambda\le1/3$ and either condition holds:

* $B$ is nonempty and $m\ge3$;
* $B$ is empty and some hidden utility parent has zero gap difference in some context of the other utility parents.

For the first case take $X\in B$, a hidden utility parent $Y$ and a third variable $W$. Give $Y$ parents $B\cup\lbrace W\rbrace$ and probability $1-\lambda$ when all its parents are 1, otherwise $\lambda$. In one graph $X$ is a root of probability $\lambda$; in the other it has parent $W$, with probability $1-\lambda$ at $W=0$ and $\lambda$ at $W=1$. All other variables are independent roots of probability $1/2$. Every edge has strength $1-2\lambda\ge\lambda$ and all variables are ancestors of observations or utility parents, or belong to those sets. At final $W=0$ the value of $X$ has no influence on $Y$; at $W=1$ its law agrees. This persists after every local map, including flips. Since $X$ enters neither observations nor utility, the transforms agree.

For the second case take the hidden parent $Y$ and a context where changing it leaves $g$ fixed. Compare a root $Y$ of probability $\lambda$ with a mechanism having all other utility parents as parents, using $1-\lambda$ in that one context and $\lambda$ elsewhere. All other variables are independent fair roots. There is at least one such other parent by (M6); each new edge has strength $1-2\lambda$. The changed distribution is invisible to the gap and to every observation, after every local map. Both constructions preserve (M1)–(M6), and identical gaps permit a common optimal policy on every task.

**In all other nonempty cases, $e(M,M')\le C d$** for a fixed finite $C=C(\mathsf{s},\lambda)$. Here are direct inverses.

* If $B$ is empty, fix every variable except $X$ and leave $X$ unchanged. For observed $X$, read its probability of 1 from the visible singleton slice $X=1$ by dividing the pure gap by the known nonzero utility gap. For hidden $X$, the empty-mask gap is $g_0+(g_1-g_0)p_X$. Divide by the nonzero difference for that context. The resulting rows indexed by all other variables repeat the true conditional table along nonparents. The maximal row error is at most $d/\eta$, where $\eta$ is the minimum absolute divisor used. Different graphs force row error at least $\lambda/2$: across some pair of settings one row changes by at least $\lambda$ and the other is constant. Thus $C=2/(\lambda\eta)$ suffices.
* If $\lambda>1/3$, (M1) and (M4) forbid edges, so nonemptiness forces $B$ empty. Even if some hidden differences vanish, one context with difference at least $\lambda$ exists for each hidden root by (M6), and suffices. Here $C=1/\lambda$ works.
* If $B$ is nonempty and $m=2$, there is an unobserved root $X$ and a hidden utility parent $Y$, with $X\to Y$ forced by (M5). Write $p=P(X=1)$ and $t_i=P(Y=1\mid X=i)$. Pinning $X$ either way and then leaving both variables alone recovers $t_0,t_1$ and $t=(1-p)t_0+p t_1$ from the gaps with errors at most $d/\lambda$. Subtract the two mixture equations, using $|t_1-t_0|\ge\lambda$, to get $|p-p'|\le2d/\lambda^2$.

These cases exhaust nonempty classes. Together with (3) they prove the upper bound. In particular the threshold in (2) is strictly positive for all sufficiently small $\delta$ in these cases, or infinite for one graph.

## 5. Why linear is sharp

Take any model and vary one root probability $t$ in $(\lambda,1-\lambda)$. This preserves every margin condition: the edge witnesses are differences of conditional table entries, not frequencies of visiting their rows. All pure gap coordinates are affine in $t$. Choose a closed subinterval of positive length avoiding the finitely many roots of the non-identically-zero coordinates. On it each coordinate is identically zero or has a fixed sign and magnitude bounded below by some $\gamma>0$ common to the finite list.

Compare two values distance $s$ apart inside this interval. For any fixed policy and task the expected utility changes by at most $s$, by coupling the root draws and using the same subsequent randomness. The optimal value changes by at most $s$ as well. Thus one model's optimal family has regret at most $2s$ for the other, proving the linear lower bound in $\delta$.

For zero regret there are no conflicting vertices on this interval. An observation can have a strict sign disagreement inside an edge only when the endpoint coordinates have opposite strict signs. An identically zero endpoint does not create such a disagreement. For opposite signs the switch is $|v_0|/(|v_0|+|v_1|)$, Lipschitz in $t$ since the denominator is at least $2\gamma$. The length of disagreement is at most a constant times $s$. Sum over the finite list of masks, observations and edges. Total conflicting mass is at most $C_1s$, with $C_1$ enlarged to at least 1. Hence the two models can share a family for $s\le\kappa/C_1$.

Truncate the two choices of $s$ at the interval length and use the larger one. Their table distance is exactly $s$, giving the claimed joint lower bound. Since (2) is semialgebraic, along any fixed nonzero ray in the nonnegative quadrant the ratio to $\delta+\kappa$ even has a finite positive limit in the linear cases, by one-variable semialgebraic monotonicity.

**Scope and related work.** [Issue #45](https://github.com/Math-for-AI-Safety/MAIS/issues/45) proposed a local zero-regret question without observations and noted the repeated-draw atoms. The result here concerns the global radius, arbitrary masks and positive regret. It is about sharing an admissible family on the task space. A query restricted to rational weights can hit a null set on every interior query; a finite-query recovery guarantee would be a different statement.
