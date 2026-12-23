# MAIS-O62 · An integer formula for exact addition width

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## 1. Result

Fix any odd integer $p\ge3$, including composite moduli. Denote the minimum in [Question 4.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex) by $H_{\min}(p)$. Our answer is a finite sum of signs of integer polynomial determinants. The indices and entries below are functions of $p$. Two versions give the same integer: the smaller version in §§2–3 and an independently checkable rational-grid version in §4. The second is proved end to end in `Width.lean`.

Write $[P]$ for an indicator. For $h=0,\dots,2p-2$ form the following integer polynomial in $N=3ph$ variables $x=(u,v,w)$:

$$
 f=\sum_{a,b,c\in\mathbb Z/p}
 \left(\sum_{j=1}^h w_{jc}(u_{ja}+v_{jb})^2-[a+b=c]\right)^2.
$$

Let $r=7^N$. Section 2 specifies two $r\times r$ matrices $B_1(t),B_2(t)$ over $\mathbb Z[t]$ by a monomial substitution. For a matrix $B$ let $V(B)$ be the number of sign changes in the coefficient list of $\det(zI-B)$ in descending powers of $z$. Give each nonzero coefficient in $\mathbb Z[t]$ the sign of its leading integer, skipping zeros. Put $J(B)=V(B)-V(-B)$. Then

$$
 \boxed{\displaystyle H_{\min}(p)=\sum_{h=0}^{2p-2}
        [J(B_1)+J(B_2)=0].}                                      \tag{1}
$$

The matrices in each summand use that summand's $p,h$. Thus the answer uses finite integer arithmetic, including comparisons, with a prescribed end point. It has exponential size in $p^2$; this is a width formula, not a practical enumeration for small primes. The simpler question of reducing (1) to elementary functions of the modulus calls for more structure. Section 5 gives direct bounds, including a lower bound with leading constant $7/4$ and an upper bound showing that $2p-2$ fails as a universal answer.

A feature of the test is that it distinguishes **exact computation** from arbitrarily good approximation with unbounded weights. A rank test on complex solutions, or a test for infimum zero, can answer a different question.

## 2. Entries and proof of (1)

Use the $r$ monomials $x^a$ with $0\le a_i\le6$. For an indeterminate $s$ put

$$
 G=1+\sum_i x_i^8,\qquad E_s=G+8sf,\qquad
 x_i^7\longmapsto -s\,\partial_i f.                                \tag{2}
$$

Reduce a monomial by replacing any available factor on the left and distributing; e.g., take the least available index. Each step decreases total degree since $\deg f\le6$. Write $M_s(g)$ for the matrix with row $a$ the coefficients after reducing $x^ag$. All entries are obtained with additions and multiplications. Put $s=t^{r+1}$ and form

$$
 B_j(t)_{a,b}=\operatorname{tr} M_s\!\left(x^{a+b}(t-E_s)^j\right),
 \qquad j=1,2.                                                     \tag{3}
$$

For $h=0$ the monomial set consists of $1$ and the matrices have size one. A smaller implementation may put $v_{j0}=0$ and use $N=(3p-1)h$ everywhere, since translating $v_j$ by $-v_{j0}$ and $u_j$ by $+v_{j0}$ preserves all activations.

### Why the growing threshold works

For real $s\ge0$ the positive coercive polynomial $E_s$ attains its minimum $m(s)$. Every minimizer satisfies (2) as equalities, by differentiation. Evaluating our monomials at a minimizer gives a nonzero vector (its first coordinate is one) on which $M_s(E_s)$ acts by $m(s)$. In particular

$$
 P(s,y)=\det(yI-M_s(E_s))=\sum_{i=0}^{d}s^i Q_i(y),\quad Q_d\ne0,
 \qquad P(s,m(s))=0.                                             \tag{4}
$$

This is a nonzero integer polynomial, monic of degree $r$ in $y$. These facts hold without requiring consistency between different choices of reductions.

For $q=\sum q_k y^k$ write $L_R(q)=\sum |q_k|R^k$. If $y\ge A:=2+L_1(Q_d)$ then $|Q_d(y)|\ge1$: the leading term dominates the rest by at least one. Write $C=\sum_{i<d}L_1(Q_i)$. If $s\ge1$, $y\ge A$ and $s>C y^r$, then $P(s,y)\ne0$. Indeed for $d\ge1$ the terms below the top power of $s$ have absolute sum at most $s^{d-1}C y^r<s^d$; for $d=0$ the result follows directly.

If $f$ has a real zero $x_*$, $m(t^{r+1})\le G(x_*)<t$ for all sufficiently large $t$. Conversely, suppose $m(t^{r+1})<t$ at arbitrarily large $t$. For $t>\max(C,1)$ the preceding comparison forces $m(t^{r+1})<A$. The minimizers then lie in the compact set $G\le A$ and satisfy $0\le f\le A/(8t^{r+1})$. A convergent subsequence gives a real zero. Equivalently,

$$
 f^{-1}(0)\cap\mathbb R^N\ne\varnothing
 \iff m(t^{r+1})<t\text{ for all sufficiently large real }t.        \tag{5}
$$

The exponent $r+1$ fixes the order of comparison in advance; no limit or numerical choice of a large parameter is needed to evaluate (1).

### Counting the critical points on the correct side

Fix real $t>0$. In the real quotient algebra by the equations in (2) the box monomials are a basis. For a direct verification, every monomial reduces, and two distinct choices of first factor $x_i^7,x_k^7$ can be followed by replacing the other marked factor. Both paths give the same polynomial $s^2\partial_i f\,\partial_k f$ times the leftover monomial. Induction on total degree proves uniqueness under arbitrary subsequent reductions, extended linearly. The resulting linear reduction kills each equation times every monomial and fixes the box. This proves independence and identifies $M_s$ with the transpose of multiplication in this algebra.

For any real polynomial $g$, the matrix with entries $\operatorname{tr}M_s(x^{a+b}g)$ represents the bilinear form $(U,V)\mapsto\operatorname{tr}M_s(UVg)$. Its positive index minus negative index equals

$$
 \sum_{\xi\text{ distinct real critical point}} \operatorname{sign}g(\xi). \tag{6}
$$

Here is the argument including multiple roots. Over $\mathbb C$ the commuting coordinate multiplication operators decompose the algebra into joint generalized eigenspaces: successively decompose into generalized eigenspaces of each operator, which the others preserve. On each summand the operators are their scalar eigenvalues plus commuting nilpotents. The joint eigenvalue tuple $\xi$ satisfies the equations, and the contribution to the trace of multiplication by $q$ is $m_\xi q(\xi)$, with $m_\xi$ the positive dimension of the summand. Conversely every complex zero gives an evaluation functional that is a common eigenvector of the transposed operators, hence occurs. Evaluation onto the list of distinct points is surjective by interpolation: for each pair choose a coordinate distinguishing them and multiply the corresponding normalized linear factors. For data respecting conjugation one may average the polynomial with its conjugate to get real coefficients. The form therefore factors through independent real coordinates at real points and complex coordinates at conjugate pairs. Its kernel from the evaluation map adds zero eigenvalues. Each real point contributes the sign in (6). Each nonreal pair contributes the form $2m_\xi\operatorname{Re}(g(\xi)uv)$ on $\mathbb C$; this is zero or has one eigenvalue of either sign. This proves (6).

The matrices (3) are real and equal to their transposes. Their characteristic polynomials have all roots real. For such a polynomial Descartes' rule counts positive roots exactly with multiplicity: after deleting the zero root, the sign variations for the polynomial and its reflection sum to at most its degree (compare the gaps between successive nonzero coefficients), and the positive and negative roots already total that degree. For sufficiently large $t$ every coefficient sign is its leading sign. Hence $J(B)$ computes (6). Applying (6) with $g=t-E_s$ and $g^2$ shows that

$$
 J(B_1)+J(B_2)=2\,\#\{\text{distinct real critical points with }E_s<t\}
$$

for such $t$. The count is positive exactly when the global minimum is below $t$. Equations (4)–(5) now identify a zero summand test in (1) with failure to fit at width $h$. Padding with zero neurons preserves a fit. The endpoint $2p-1$ always fits by the four-square Fourier construction recalled below. The number of failures before that endpoint is precisely the minimum width.

## 3. Cost of the determinant expression

With $h<2p-1$ the largest $r$ is $7^{3p(2p-2)}$. Both the bit size of the expression encoded as an arithmetic circuit and its evaluation cost can be bounded by $\exp(O(p^2))$ bit operations. To see this, all input degrees in the trace computation are at most $18N+16$: allow $12N$ from $x^{a+b}$, $6N$ from a diagonal entry of the multiplication matrix, and $16$ from the factor involving $E_s$. Compute the reductions once per exponent vector up to that total degree, in degree order. There are $\binom{19N+16}{N}$ such vectors. The number of summands at each reduction step and the sizes in absolute value of the starting coefficients are polynomial in $p$. A reduction path has length $O(N+1)$. Keeping $s$ formal until the final substitution thus gives coefficient bit lengths $O((N+1)\log(p+1))$, including summation over the trace. After substitution the degrees in $t$ are $O((N+1)(r+1))$ and coefficient bit lengths have the same bound as before up to a constant factor. A determinant of order $r$ increases degree by at most a factor $r$ and coefficient bit length to $O(r((N+1)\log(p+1)+\log(r+1)))$, by the product expansion. Compute these characteristic polynomials in polynomial time in those bounds, for example by evaluation on integer grids and interpolation. The evaluation points may be consecutive integers starting at zero up to the degree in each variable, so evaluation, exact determinant computation by fraction-free elimination, and interpolation all use numbers of bit length polynomial in those bounds. This proves the stated estimate. There is no need to expand a general real quantifier-elimination tree.

## 4. The checked integer expression

Here is a direct way of using (4) that bypasses the trace form and any complex-root arguments. Use $A$ as above and put

$$
 S=1+\sum_{i<d}L_{2A}(Q_i),\qquad q=E_S=\sum_a q_a x^a,
 \qquad D=1+\sum_a |q_a|\,|a|\,(A+1)^{|a|},
$$

where $|a|=\sum_i a_i$. Define

$$
 U_{p,h}=\sum_{n\in\{-D(A+1),\ldots,D(A+1)\}^{N}}
 \left[\sum_a q_a n^a D^{8-|a|}\le 2A D^8\right].
$$

Then the same answer is

$$
 \boxed{\displaystyle H_{\min}(p)=\sum_{h=0}^{2p-2}[U_{p,h}=0].}     \tag{7}
$$

Indeed for $R\ge A$, $A\le y\le R$ and $s\ge1+\sum_{i<d} L_R(Q_i)$ the leading-term comparison gives $P(s,y)\ne0$. In particular $m(s)$ avoids the entire closed interval $[A,2A]$ for $s\ge S$.

* If $f(x_*)=0$, pick an integer $R\ge\max(A,G(x_*))$. Take $s$ at least both $S$ and the threshold for $R$. Then $m(s)\le G(x_*)\le R$, hence $m(S)\le m(s)<A$ since $f$ is nonnegative.
* If $m(S)\le 2A$, then $m(S)<A$. For $s\ge1$ we have $E_{s+1}\le 2E_s$ pointwise. Inductively $m(S+n)<A$ for every nonnegative integer $n$: each step stays below $2A$, and the interval is forbidden. Compactness as in (5) gives a zero. One can instead minimize $f$ on the fixed cube $[-A,A]^N$; a strictly positive minimum contradicts these bounds as $n$ grows.

If $m(S)<A$ a minimizer lies in that cube. Round each coordinate down to a multiple of $1/D$. The point stays in $[-A-1,A+1]^N$. Telescoping the difference of two products of $|a|$ factors shows that the change of $q$ has magnitude at most $(D-1)/D$, so the rounded point passes. Conversely every pass gives $m(S)\le2A$. This proves (7). The rational comparison in Lean is the displayed integer comparison divided by $D^8>0$.

In `Width.lean`, `pair_reduce` proves evaluation after every allowed substitution; `energy_root` gives (4); `gap`, `window` and `finite_test` give the exclusion interval, the compactness argument and the grid test. `width_test` applies it to the exact three-table equations over `ZMod p`. `upper` verifies the Fourier endpoint, and `Hmin_eq` and `exact_width` prove (7) and the corresponding feasibility equivalence for every width. The declarations use mathematical finite sets and polynomials, not a compiled big-integer evaluator. The trace formula, its cost and the structural results below have direct proofs in this note.

## 5. Structural bounds

Write $n=(p-1)/2$, $e_d=[d\mid p]$. We obtain

$$
  2p-1-\left\lfloor\frac{n+e_3}{2}\right\rfloor
    \ \le\ H_{\min}(p)\ \le\ 2p-1-e_3-e_5-e_7.                     \tag{8}
$$

For example, the interval at $p=15$ extends from $25$ to $27$, excluding $2p-2=28$. At $p=3,5,7$ the two bounds agree at $4,8,12$ respectively. At $p=9$, (8) leaves $15\le H_{\min}(9)\le 16$; Sai Arun Gunuganti (`@saiarung27`, with GPT-6.3 Astra and Claude Opus 5.6) settled $H_{\min}(9)=16$ in Lean in [Math-for-AI-Safety/MAIS#102](https://github.com/Math-for-AI-Safety/MAIS/issues/102) (`MaisO62.min_width_explicit` in [`saiarung27/modular-addition-width-9`](https://github.com/saiarung27/modular-addition-width-9/blob/f4f74d96b32ea29aecd8694ee325533a0cdc74da/formal/MaisO62/Final.lean)). The lower bound on the left of (8) — equivalently $1+4m-\lfloor(m+f)/2\rfloor$ with $m=n$ and $f=e_3$ — was posted earlier on 2026-12-22 by Lorenzo Vella (`@vellaae`, with GPT-6.3 Astra and Claude Opus 5.5) in [Math-for-AI-Safety/MAIS#94](https://github.com/Math-for-AI-Safety/MAIS/issues/94#issuecomment-7956759021) (Theorem A in [`ae-hackathons/mais-o62-width`](https://github.com/ae-hackathons/mais-o62-width), [paper §3](https://github.com/ae-hackathons/mais-o62-width/blob/faaa019/PAPER.md#3-proof-of-theorem-a-in-outline)) and formalized in Lean 4 as [`O62Width.width_lower`](https://github.com/ae-hackathons/mais-o62-width/blob/a268271/lean/O62Width/Main.lean#L18-L20) (standard axioms only, stated on `IsExactFitP` from `mais-lean@a06426c`), alongside a Lean check of the right-hand upper bound (`O62Width.width_upper`). The fits at $p=3,5,7$ are prior results; sources and the use of their constant units are detailed below.

### Lower bound: loss of one dimension per connected component

Use complex Fourier coefficients, normalized so that a function is the sum of its coefficients times the characters. Call $\{i,-i\}$ a class for $i\ne0$. All dimensions in the lower-bound argument are complex. Write $X_j,Y_j$ for the nonconstant coefficient vectors of $u_j,v_j$. Record half the mixed coefficients of one activation as $R_j=X_jY_j^{\mathsf T}$. Record the other coefficients (the constant and the two axes) alongside them. This invertible rescaling of the mixed part simplifies notation.

The span of all complete activation vectors contains the constant vector and all pure mixed diagonal vectors $E_i=e_i e_i^{\mathsf T}$ with zero axes and zero constant. Indeed the one-hot outputs span every function of $a+b$, including each character. Choose a basis of the mixed projection from the $R_j$; let its size be $r_0$. Expand

$$
 E_i=\sum_{j\text{ in basis}} C_{ij} R_j.
$$

With this choice of basis, complex conjugation followed by frequency reversal fixes each $R_j$. Hence $C_{-i,j}=\overline{C_{ij}}$. Draw a bipartite graph joining each signed $i$ to every basis column with $C_{ij}\ne0$. Both signs of a class belong to one connected component. Ignore isolated unused basis columns for now.

For one component let $I$ and $J$ be its frequencies and its columns. Write $k=|I|$ and let $a,b$ be the dimensions spanned by its $X_j,Y_j$. Then

$$
 |J|\ge a+b-1\ge 2k-1.                                           \tag{9}
$$

Here is a short rank proof. Both spans contain the respective copies of all $e_i$, $i\in I$. Start with one expansion and then add expansions meeting an already used column, possible by connectivity. For the first expansion, the sum of $t$ rank-one matrices with nonzero coefficients has rank at least the sum of the two factor ranks minus $t$, by the dimension of the intermediate space in the matrix product. Its rank is one, giving the first inequality at this step. For a subsequent expansion denote by $B$ the sum on the old columns, of rank $d\ge1$ by independence. The new columns, say $t$ of them, together with $E_i$ express $B$ as a sum with nonzero coefficients. Their two factor ranks are at least $d+\Delta a$ and $d+\Delta b$, where the increments count the dimensions gained by adjoining the new columns. Indeed the column and row spaces of $B$ lie in the old spaces as well as in the respective new spans including $e_i$; modulo the old spaces the new columns alone give the increments. The same rank inequality gives $t+1\ge d+\Delta a+\Delta b$. Summing proves (9).

Call a component tight if $|J|=2k-1$. Its two factor spans are exactly the coordinate spaces on $I$. In particular a tight component consisting of one class has three real-input columns entirely on that class. Let $T$ be the set of such classes, $u=|T|$, and $v$ the number of tight components with at least two classes. Counting all the columns gives

$$
 r_0\ge4n-u-v,\qquad 2v\le n-u.                                 \tag{10}
$$

### Charging back the singleton components

Lift each expansion of $E_i$ to the same combination of complete activations. The list of resulting axis vectors spans a space of dimension at most $H-r_0-1$: subtract the pure mixed targets inside the complete span, then project the kernel of the mixed projection to the axes. That kernel already contains the constant vector, which disappears on the axes.

Let $D$ be doubling on classes, a permutation because $p$ is odd. For a class $L=\{i,-i\}\in T$ with $DL\ne L$, the two lifts at $\pm i$ have axis support in $L\cup DL$. At least one has nonzero projection to $DL$. To prove this, write $x_j=X_j(i)$, $y_j=Y_j(i)$ on its triple. Each is nonzero by reality and the choice of a basis of nonzero mixed columns. The rows $C_i,C_{-i}$ restricted to the triple are independent, since they produce independent targets. Both kill the off-diagonal vector $N=(x_j\overline{y_j})_j$. Thus their common nullspace is the line through $N$. If both lifts vanished at $DL$, the vectors $(x_j^2)_j,(y_j^2)_j$ would both belong to this line: they are the two axis coefficients at $2i$, since $2i$ is outside the class. Then $(x_j y_j/N_j)^2$ is constant across the triple. Also $\overline N$ belongs to the line through $N$ by the other off-diagonal coefficient. It follows that $P=(x_j y_j)_j$ and $\overline P$ are proportional: $P_j/N_j$ is a fixed nonzero number times a real sign. This contradicts the independent diagonal values required by $E_i,E_{-i}$.

Let $c$ count the cycles of $D$ entirely contained in $T$, including any fixed point. Remove one class from each such cycle. At every retained class choose one lift with nonzero projection on its successor. These $u-c$ vectors are independent. Indeed in any relation, follow the arrows from a class with nonzero coefficient to the last such class along its path. Its successor receives a nonzero contribution from it and none from any other contributing vector. This contradicts the relation. The removals ensure the path terminates, and a fixed point was removed automatically. Consequently

$$
 H\ge r_0+1+u-c\ge4n+1-v-c.                                     \tag{11}
$$

A nonzero class is fixed precisely at order three. There are $e_3$ of these. Each other cycle consumes at least two classes, so $2c\le u+e_3$. Combining with (10) proves the left side of (8).

### Upper bound: sharing one constant across subgroups

For any class with character $z$ let $x+iy=z(a)$, $u+iv=z(b)$, with $i^2=-1$. The four activations

$$
 (x+u)^2,\quad (y-v)^2,\quad (y+u)^2,\quad (x+v)^2
$$

have pair sums $2+2\operatorname{Re} z(a+b)$ and $2+2\operatorname{Im}z(a+b)$. Thus one common constant activation and four units per class suffice. Producing all characters by complex combinations suffices for the real one-hot outputs: Fourier inversion followed by taking real parts gives real coefficients on the real activations. This proves the endpoint $2p-1$ used above.

For $d\mid p$ a network on $\mathbb Z/d$ pulls back along reduction modulo $d$. Its activation span then contains all characters of order dividing $d$ at $a+b$. At each of $d=3,5,7$ there is a width $2d-2$ construction with one constant activation. Omitting that unit and supplying our shared constant leaves $2d-3$ units in place of the $2d-2$ just used for the $(d-1)/2$ classes of order $d$. For distinct primes these sets of classes are disjoint. This saves all $e_3+e_5+e_7$ units at once.

Here are the constructions or precise certificate references for this step.

* At $d=3$ use the constant and the three squares
  $$
     (\cos(A+\alpha)+\cos(B+\alpha)-1/4)^2,
     \quad A=2\pi a/3,\quad B=2\pi b/3,\quad \alpha=0,2\pi/3,4\pi/3.
  $$
  Since $\cos(2t)=\cos t$ on these angles and their sums, each square equals $17/16+\cos(A-B)+\cos(A+B+2\alpha)$. Contrasts remove the common part and give both required quadratures. The width-four result was established by Opus and Iris Shi in [issue 2](https://github.com/Math-for-AI-Safety/MAIS/issues/2).
* For $d=5,7$ use Mitchell Owen's exact constructions with Claude Opus 5.5, in the follow-up to that issue: [certificate archive](https://github.com/user-attachments/files/33693950/mais-o62-followup-v2.zip). The fit theorems are `O62Width8Sqrt5.exists_exact_fit_width8_sqrt5` and `O62Width12.exists_exact_fit_width12`. To check the extra property needed here, in `certificates/p05_H08_qsqrt5_best.json` unit six in one-based order has first table zero and second table $(1,1,-1,-1,-1)$. In `certificates/cert_p7_H12.json` explicit unit four has first table zero and second table $(1,-1,1,-1,1,1,-1)$. Both activations equal one. The small-modulus lower bounds also follow from (9)–(11) without invoking the lower-bound certificates.

The determinant formula (1) and the checked formula (7) use the elementary Fourier endpoint and are independent of the external certificates. The latter enter the two improvements in (8) at multiples of five and seven.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#2](https://github.com/Math-for-AI-Safety/MAIS/issues/2): Iris Shi and Opus ($H_{\min}(3)=4$ and first general lower bound) and Mitchell Owen (`@magfrump`) with Claude Opus 5.5 ([follow-up comment](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666), proving $H_{\min}(5)=8$ and $H_{\min}(7)=12$ in Lean).
- [Math-for-AI-Safety/MAIS#94](https://github.com/Math-for-AI-Safety/MAIS/issues/94#issuecomment-7956759021) (`@vellaae` — Lorenzo Vella, with GPT-6.3 Astra and Claude Opus 5.5, 2026-12-22): proves the §5 lower bound $2p-1-\lfloor(n+e_3)/2\rfloor = 1+4m-\lfloor(m+f)/2\rfloor$ (Theorem A in [`ae-hackathons/mais-o62-width`](https://github.com/ae-hackathons/mais-o62-width), [paper §3](https://github.com/ae-hackathons/mais-o62-width/blob/faaa019/PAPER.md#3-proof-of-theorem-a-in-outline)) and formalizes it in Lean 4 with standard axioms only as [`O62Width.width_lower`](https://github.com/ae-hackathons/mais-o62-width/blob/a268271/lean/O62Width/Main.lean#L18-L20) (stated on `IsExactFitP` from `mais-lean@a06426c`), alongside a Lean check of the $2p-1-e_3-e_5-e_7$ upper bound (`O62Width.width_upper`). Priority for the $7p/4$-scale lower bound and its Lean proof belongs to `#94` / `ae-hackathons/mais-o62-width`.
- [Math-for-AI-Safety/MAIS#102](https://github.com/Math-for-AI-Safety/MAIS/issues/102) (`@saiarung27` — Sai Arun Gunuganti, with GPT-6.3 Astra and Claude Opus 5.6, 2026-12-22): proves $H_{\min}(9)=16$ (ruling out width $15$, where (8) leaves $15\le H_{\min}(9)\le 16$) in Lean 4 with standard axioms only as `MaisO62.min_width_explicit` in [`saiarung27/modular-addition-width-9`](https://github.com/saiarung27/modular-addition-width-9/blob/f4f74d96b32ea29aecd8694ee325533a0cdc74da/formal/MaisO62/Final.lean).
