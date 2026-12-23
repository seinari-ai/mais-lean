# MAIS-O30: even the minimal intervention sets change on open regions

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Fix two independent binary variables $X,Y$. Observe $X$ and let both variables enter the utility. Can interventions on $X$ recover everything, including the absence of either arrow? With the *same* graph, utility and margin, the answer is yes throughout one open rectangle of root probabilities and no throughout another.

This refutes the requested almost-everywhere graph-only characterization in [MAIS-O30](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O30.md). The change affects an edge indicator, both root probabilities and the collection of minimal sufficient sets. Section 5 gives an exact finite replacement using parameter regions.

[Shiyue Li in #75](https://github.com/Math-for-AI-Safety/MAIS/issues/75) proposed looking for open regions in a two-variable example with true graph $X\to Y$. Here the **true graph is empty**. The comparison class contains all three graphs, and the edge-strength constraint excludes the two alternatives by different arguments.

## 1. Two rectangles

Take $\lambda=1/4$, $\mathbf O=\lbrace X\rbrace$, $\mathbf Z=\lbrace X,Y\rbrace$, and define

```math
t_0=1/3,\quad t_1=5/9,\quad T(p)=1/3+2p/9,\qquad
g(x,y)=\frac43(y-t_x).
```

Set $u(1,x,y)=\max(g(x,y),0)$ and $u(0,x,y)=\max(-g(x,y),0)$. These lie in $[0,1]$. The smallest absolute gap is $4/9$ and each observed slice has both signs. Changing $X$ changes the gap by $8/27>1/4$; changing $Y$ changes it by $4/3$. Thus (M2), (M3) and (M6) hold. Both variables are utility parents and $Y$ is hidden, giving (M5) for every graph. By (M1) all rows lie in $[1/4,3/4]$; by (M4) an arrow requires its two child rows to differ by at least $1/4$.

For the true graph put $p=P(X=1)$, $r=P(Y=1)$, independently. Use $1/4<p<3/10$ throughout. The two regions and their inclusion-minimal sets for full identification are:

| Range of $r$ | Minimal sets |
|---|---|
| $1/4<r<1/3$ | $\lbrace Y\rbrace$ |
| $1/3<r<3/8$ | $\lbrace Y\rbrace$ and $\lbrace X\rbrace$ |

In the calculations divide the scores by $4/3$. The empty-mask score is $E[Y-t_X]$. The score at visible $X=x$ is $E[\mathbf 1_{X=x}(Y-t_x)]$. Optimality forces action 1 for a positive score, 0 for a negative score, and permits either at zero. Two models can share optimal policies exactly when there are no opposite strict signs at any allowed mixture, mask and visible value.

## 2. The segment test

Suppose the true scores on two profiles are $a>0>b$ and a rival has $c,d$. Sharing a policy throughout their segment forces $c\ge0\ge d$ and

```math
ad=bc. \tag{1}
```

Indeed use nonnegative mixture weights proportional to $(-b-d,a+c)$. The two unnormalized scores are $bc-ad$ and $ad-bc$, so both must vanish. This also handles a rival indifferent on the whole segment.

## 3. Intervening on the observed variable

In the upper rectangle, hard-setting $X$ to 0 and 1 and leaving it alone give the empty-mask scores

```math
A=r-1/3>0,\qquad B=r-5/9<0,\qquad C=r-T(p)<0.
```

The last sign follows from $T(p)>7/18>3/8$. Test the pairs $(A,B)$ and $(A,C)$ against the rival.

**Empty graph or $Y\to X$.** Write $s$ for the rival root probability of $Y$ and $q$ for its natural marginal probability of $X$. The three scores are $s-1/3,s-5/9,s-T(q)$, since the score is additive in $X,Y$. Equation (1) on the first pair forces $s=r$ (the endpoint difference is the fixed $2/9$). Now the second pair forces $q=p$. An empty graph is thus recovered. In a reverse graph let $a,b$ be the probabilities of $X=1$ given $Y=0,1$. By the margins,

```math
q=(1-r)a+rb\ \ge\ 1/4+\min(r,1-r)/4>1/3,
```

contrary to $p<3/10$.

**$X\to Y$.** Let $a,b$ be the two probabilities of $Y=1$. By (1) the hard scores are $a-1/3=sA$, $b-5/9=sB$ for some $s\ge0$. From $b\ge1/4$ and $r<3/8$,

```math
s\le\frac{5/9-1/4}{5/9-r}<22/13<2.
```

Thus $|b-a|=(2/9)|1-s|\le2/9<1/4$, excluding this graph as well. Two segments with the empty mask identify the entire model.

In the lower rectangle, the action that always plays zero is optimal for all $X$ interventions, flips included, under either mask. Both conditional scores are negative. The same is true for every independent model in that rectangle and for the rival $X\to Y$ with the same $p$ and child probabilities $13/50,27/50$: these lie below $1/3,5/9$ respectively, and their difference $7/25$ exceeds $1/4$. Intervening on $X$ changes the weights of the slices but leaves those conditional probabilities fixed. Thus the indicator of $X\to Y$ and both root probabilities change their identification status between the rectangles.

**Masking alone.** In both rectangles $r-T(p)<0$. The signs in the two visible slices are those of $r-1/3$ and $r-5/9$. Varying $p$ inside its interval preserves every sign. Masking alone fails to identify the model even where interventions on the observed variable succeed.

## 4. Intervening on the hidden variable

Hard-setting $Y$ to 1 and 0 gives visible $X=1$ scores $p(1-t_1)$ and $-p t_1$. Under a rival $Y\to X$ these are $b(1-t_1)$ and $-a t_1$. Equation (1) gives $a=b$, violating the edge margin.

For either other graph, hard interventions on $Y$ leave the distribution of $X$ unchanged. The empty-mask scores are $1-T(p),-T(p)$, identifying $p$ by (1). Now use the visible mask. On each slice $X=x$ the two hard scores are known, have opposite signs, and equal the rival's scores. Mixing the natural task with the hard endpoint of opposite sign identifies its natural score by (1). The slice probabilities are positive, so both conditional probabilities of $Y=1$ equal $r$. An arrow is impossible. This proves the asserted list of minimal sets, since enlarging the intervention set preserves identification.

**Quantifiers.** Each rectangle has positive Lebesgue measure in the true graph's table parameters. The obstruction also persists if utilities vary. To see this, take an interior point in each rectangle. Edged rivals form compact sets of tables, and compatibility is closed: for each fixed query the product of the two scores must be nonnegative. The exclusions of edged rivals therefore persist in a neighborhood by compactness. For independent rivals the two hard $X$ scores are affine functions of $r$ with nonzero coefficient determinant, and their natural score is their $p$-weighted average. These facts still identify $r,p$ after small utility changes in the upper rectangle. Likewise, for hard $Y$ scores the two empty-mask affine functions of $p$ have nonzero coefficient determinant, and the visible slice tests still recover the conditional rows. Strict signs in the masking and lower-rectangle arguments persist. All utility margins are strict, and one may shift both action payoffs at each state by the same amount to put them in the interior of $[0,1]$.

## 5. A finite replacement for a graph-only rule

For a fixed $W$, mask and visible value, enumerate the $4^{|W|}$ pure profiles. Let $v,w$ be the two vectors of scores. The following tests decide compatibility on the entire simplex:

1. If $v=0$, impose no constraint.
2. If $v\ge0$ and is nonzero, require $w\ge0$. For $v\le0$ and nonzero require $w\le0$.
3. If $v$ has both signs, require $w=s v$ for some $s\ge0$.

In case 2, any negative rival coordinate at a true zero gives a strict conflict after mixing in a sufficiently small amount of a positive true coordinate. In case 3 apply (1) between every positive and negative coordinate. All ratios agree. At a zero coordinate any nonzero rival score is ruled out by mixing in a small amount of an opposite true sign. Sufficiency follows by linearity in each case.

The scores are polynomials in the table entries and utility. For each rival DAG impose its margins and these tests for every mask and visible value. Add the condition that the requested functional differs; for full recovery use the disjunction of a different graph and a changed entry on the same graph. Eliminate the rival parameters and the nonnegative scalars by real quantifier elimination. The resulting semialgebraic set is exactly the failure set, including ties. For comparisons of individual rows across graphs one can index a mechanism by a full assignment to the other variables, repeating the row along nonparents.

Running these finite tests over subsets $W$ and deleting successful sets containing a smaller successful one returns all minimal sets on each sign region of the output polynomials. The two rectangles show why those regions cannot in general be replaced by a single answer attached to the graph.
