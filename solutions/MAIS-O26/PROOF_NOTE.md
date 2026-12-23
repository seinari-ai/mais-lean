# MAIS-O26: count the dimensions that survive the margins

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

How many binary answers does it take to locate a point on a curved surface if each question can compare just one coordinate to a threshold? The answer for the exact policy oracle is one bit per binary digit of **intrinsic** dimension, even when the coordinates cannot be chosen freely.

**Result and scope.** For every fixed nonempty compact semialgebraic class $\mathcal N$ satisfying the stated small-regret inverse bound, let $d$ be the largest semialgebraic dimension of its table sets, taken over graphs. Then

```math
N(\varepsilon)=d\log_2(1/\varepsilon)+O_{\mathcal N,\mathsf{s},\lambda,L}(1). \tag{1}
```

The queries are rational points on the two-profile segments of A2, Proposition 3.2. The algorithm bisects a probability address, not necessarily the raw mixing interval. It does not recursively reconstruct tables.

[MAIS-O26](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O26.md) uses $K$ from A2, Definition 3.1: the maximum table count **before** the extra polynomial tests. If the retained class has a box of that dimension, (1) proves the proposed rate with leading constant 1. Without that hypothesis, §4 gives valid shape-specific polynomial lists with $d=0$, or with a full-dimensional box on one graph but $d=m$ versus $K=2^m-1$ at fixed margins and fixed inverse constant.

There is a logical issue with the global convention: [#7](https://github.com/Math-for-AI-Safety/MAIS/issues/7) and [#31](https://github.com/Math-for-AI-Safety/MAIS/issues/31) explain why the list demanded simultaneously for every shape by O24 cannot exist. The theorem works directly with the recovery assumptions; the counterexamples use shapes where *all three* polynomial-list requirements can be met. They distinguish what those requirements imply on a given shape from the nonexistent universal choice.

## 1. Turn each gap into a comparison coordinate

The loss between models is 1 for different graphs and maximum table error otherwise. Suppose for some $L>0$, $\delta_0>0$, models sharing a policy family of regret at most $\delta$ on every task have loss at most $L\delta$ for $0\le\delta<\delta_0$. Fix a pure profile, a mask and one visible value. Its score $x\in[-1,1]$ is the sum over that visible slice of the interventional probability times the utility gap. A positive score forces action 1; a negative score forces 0. The margin conditions give two known hard profiles for the same slice with scores $-b$ and $a$, where $a,b\in[\lambda,1]$.

Use the coordinate

```math
s(x)=\begin{cases}x/(x+b)&x\ge0,\\x/(a-x)&x<0.\end{cases}
```

For a rational threshold $z\in(-1,1)$, mix in weight $|z|$ of the negative anchor when $z\ge0$, or the positive one when $z<0$. The sign of the result is the sign of $s(x)-z$, also when $x,z$ have opposite signs. The query weights are rational even for irrational utilities. At equality either branch is valid. On each side the derivative of $s$ lies between $\lambda/4$ and $1/\lambda$; splitting at zero gives the same two Lipschitz inequalities across zero.

Stack the finitely many coordinates into a vector $S(M)\in[-1,1]^D$. If two such vectors differ by at most $h$ in maximum norm, every pure score differs by at most $4h/\lambda$, hence so does every mixture score. An optimal policy for the first model loses at most $4h/\lambda$ per visible value on the second: a wrong action can cost at most the absolute change of that score. Thus the models share a family at regret at most $Bh$, where $B=4\cdot2^{|\mathbf O|}/\lambda$. For $Bh<\delta_0$, their loss is at most $LBh$.

## 2. Search the feasible grid addresses

Use a uniform rational grid of mesh $h=1/J$ with $LBh\le\varepsilon$ and $Bh<\delta_0$, taking the smallest positive integer $J$ that works. List the $A$ closed grid cubes meeting $S(\mathcal N)$, by their integer addresses in coordinate order. All computations between queries are free in this model. For algebraic input this list and one representative model per cube can be obtained by real quantifier elimination.

A point on a cell face can have several addresses. Retain closed intervals throughout. At each step a threshold comparison discards bins on one side of a grid boundary. At equality, keeping the bin immediately on the chosen side retains an address for the actual point, since its earlier chosen coordinates are unchanged. In particular a point on the boundary of an empty gap cannot force a path into an empty bin: both adjacent closed bins are feasible for that point.

Here is the counting step, an ordered coding argument of the type used in [Fredman's sorting bound, as presented by Mehlhorn, Theorem 3.2](https://people.mpi-inf.mpg.de/~mehlhorn/ftp/SearchingSortingInformationTheory.pdf). Suppose $n$ addresses survive the preceding coordinates. The possible bins of the next coordinate have counts $w_1,\ldots,w_k$, summing to $n$. Place disjoint consecutive blocks of these lengths in $[0,n]$, ordered by bin. For a block $[a,a+w]$ let $l$ be the first integer with $2^l w\ge2n$. The block contains a dyadic interval of length $n/2^l$: take the first dyadic grid point strictly after $a$ as its left endpoint. Moreover $2^l w<4n$.

The intervals have disjoint interiors and lie in bin order, so their binary addresses are prefix-free and in order. At a branching bit the two subtrees split the surviving bins at one grid boundary. One allowed comparison takes that branch. Skip unary nodes. Thus the bin with $w$ surviving addresses costs at most $l<\log_2(n/w)+2$ queries. Multiply the inequalities $2^l w\le4n$ over coordinates: the old count becomes the preceding new count and the last count is 1. This bounds the total by

```math
\lfloor\log_2 A\rfloor+2D. \tag{2}
```

Return the representative of the final closed cube. Section 1 proves **worst-case** error at most $\varepsilon$, for every tie rule. Equation (2) charges the information in the joint address, even when all its coordinates vary.

## 3. Intrinsic dimension gives the sharp coefficient

A bounded semialgebraic set of dimension $d$ meets $O(J^d)$ closed cubes of mesh $1/J$. Here is a short derivation from semialgebraic cell decomposition. Prove the bound uniformly for fibers of any fixed bounded semialgebraic family, by induction on ambient dimension. Zero-dimensional fibers have uniformly bounded cardinality. For positive dimension, a cube meeting the set but not meeting it on its boundary contains a whole connected component; their number is uniformly bounded. All other cubes meet the set on a grid face. Slice in each coordinate by the $O(J)$ grid hyperplanes. Except for uniformly many levels the slices have dimension at most $d-1$: the exceptional levels form a semialgebraic set of dimension zero by the fiber-dimension theorem, hence their number is uniformly bounded by cell decomposition. Apply the induction hypothesis to the two slice families of dimensions at most $d-1$ and at most $d$. Each face belongs to at most two cubes. The resulting bound is $O(1+J\cdot J^{d-1}+J^d)$, as required. See also [Zhang and Kileel, Theorem 2.6](https://arxiv.org/abs/2311.05116) for a quantitative covering theorem.

The map $S$ is semialgebraic on each graph because each pure score is a finite sum of products of table entries and known constants. Its image has dimension at most $d$. Applying the grid bound and (2), with $J=O(1/\varepsilon)$ at fixed input, proves the upper bound in (1).

For a lower bound, some graph's table set projects onto a box with nonempty interior in $d$ coordinates, by the definition of semialgebraic dimension. For $d>0$, take a grid of spacing $5\varepsilon$ in that box and lift each point to one model. The resulting packing has at least $c\varepsilon^{-d}$ points for small $\varepsilon$. Fix a deterministic optimal tie rule, so answers are bits. Under the uniform packing prior, expected error at most $\varepsilon$ gives probability at least $1/2$ of error at most $2\varepsilon$. Any fixed random seed produces at most $2^N$ leaves, each accurate to this tolerance for at most one packing point. Average over seeds to get $2^N\ge c\varepsilon^{-d}/2$. For $d=0$ the upper bound is constant, which suffices. This proves (1).

The additive constant can depend on the recovery threshold, the class and the number of coordinates. The coefficient of $\log_2(1/\varepsilon)$ is exact. A bound uniform in the threshold at fixed accuracy is a distinct question; see [#77](https://github.com/Math-for-AI-Safety/MAIS/issues/77). [Comment 7921871932](https://github.com/Math-for-AI-Safety/MAIS/issues/77#issuecomment-7921871932) gives a $K$-coefficient upper bound, matching for a box on a maximal graph. The address argument replaces the ambient dimension by the retained one, including sets with no full-dimensional table box.

## 4. A list can remove exponentially many dimensions

Take $m\ge2$ variables, observe the first $m-1$, and let the last variable $Y$ be the sole utility parent. For concreteness use reward $\mathbf1_{d=Y}$. The construction of the lists below works for every compatible utility on this shape. We first check the inverse on the entire ambient class.

Fix all variables except $X$. For observed $X$, the score on the visible singleton slice $X=1$ is its conditional probability times a known gap of magnitude at least $\lambda$. For hidden $Y$, the empty-mask score is affine in its conditional probability with slope of magnitude at least $2\lambda$ by (M2)–(M3). These tests read each conditional row indexed by all other variables, repeating entries along nonparents.

If two models share policies of regret at most $\delta$ everywhere, the difference of any one pure score is at most $16\delta/\lambda$. Indeed orient the two values as $x\le y$, reversing signs and interchanging models if needed so $v=\max(x,0)$ satisfies $y-v\ge(y-x)/2$. Mix in a common negative hard score $-b$ with $b\ge\lambda$. The interval

```math
(v+2\delta)/(v+b)<q<(y-2\delta)/(y+b)
```

must be empty, since otherwise the two gaps have opposite signs and magnitudes above $2\delta$, impossible for a common action probability. Clearing denominators yields $b(y-v)\le2\delta(v+y+2b)\le8\delta$. Thus the row discrepancy is at most $16\delta/\lambda^2$. A different graph forces row discrepancy at least $\lambda/2$ by (M4), comparing a witnessing pair of contexts for a missing edge. For $\delta<\lambda^3/32$ the graph therefore agrees and $L=16/\lambda^2$ suffices. This proves (a)–(b) even against ambient rivals.

For each tested probability $x$ use the two rational polynomials $x/2$ and $(1-x)/2$. They meet the sparse size and construction requirements. For every graph the excluded volume in the unit table cube is at most $4K(G)\mu$ by the union bound. Thus (c) holds with $a=3,b=1$ since $S=K(G)+2$; this same $a$ more than suffices in the prescribed bound in (b). Fix $\lambda=\mu=1/4$. Passing both tests forces $x=1/2$.

* **Test every row.** The class contains exactly one model: the edgeless fair roots. All arrows violate (M4). The budget is zero. This addresses the formulation without an additional richness assumption.
* **Test every row on graphs with an edge, and use the constant polynomial 1 on the empty graph.** Now the full edgeless box $[1/4,3/4]^m$ survives, so even the richness assumption of Problem 4.3 holds. Equation (1) has coefficient $m$. The ambient $K$ is $2^m-1$: in a complete topological order use rows $1/4$ and $3/4$ according to parity of the parents; every edge has strength $1/2$. No DAG has more rows, since the $i$-th vertex has at most $i-1$ parents.

Thus at $\lambda=\mu=1/4$ and $L=256$ the ratio of the true coefficient to $K$ can tend to zero. A lower bound uniform in $m$ needs information about the dimension that the margin tests leave available.
