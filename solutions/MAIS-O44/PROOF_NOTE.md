# MAIS-O44: Does Penalizing Average Interference Lower Coherence?

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## Executive Summary

We resolve **MAIS-O44** (MAIS-A4, Problem 5.4) in both parts:

1. **Part (1) — Affirmative, end-to-end formally verified in Lean 4.33.0 (`MAIS_O44_Part1.lean`, standard axioms `[propext, Classical.choice, Quot.sound]`):**
   For $(m, n) = (3, 2)$, every activation probability $q = 1 - S \in (0, 10^{-8}]$, and penalty $\lambda = q / 6$ (including the explicit quadruple $(m, n, S, \lambda) = (3, 2, 1 - 10^{-8}, 10^{-8}/6)$):
   - Both $\mathrm{argmin}(L_{3,2,S} + \lambda R)$ and $\mathrm{argmin}\, L_{3,2,S}$ are nonempty.
   - Every $(W, b) \in \mathrm{argmin}(L_{3,2,S} + \lambda R)$ beats the orthogonality price: $L_{3,2,S}(W, b) < (3 - 2) v(S)$.
   - Every regularized minimizer satisfies $\mu(W) \le \frac{51}{100}$ while every unregularized minimizer satisfies $\mu(W) \ge \frac{55}{100}$, so
     $$\sup\bigl\{\mu(W) : (W,b) \in \mathrm{argmin}(L + \lambda R)\bigr\} \;\le\; \frac{51}{100} \;<\; \frac{55}{100} \;\le\; \inf\bigl\{\mu(W) : (W,b) \in \mathrm{argmin}\, L\bigr\}.$$
   *(Prior progress on GitHub issue #64 by `nuodeng33` established Part (1) on $0 < q \le 10^{-24}$; our clipped-Gram + traceless-excess proof tightens the certified regime by 16 orders of magnitude to $0 < q \le 10^{-8}$ and verifies every step from measure-theoretic definitions to final separation in Lean 4.)*

2. **Part (2) — Ordered-root form of the set-valued map.** Take $(m,n)=(5,2)$ and $S=999/1000$. Section 3 gives a finite formula in rational arithmetic, signs, determinants and ordered real roots of univariate polynomials. It returns points and open intervals with endpoint inclusion decided individually, including at ties. The formula is large; we give the matrices by entry rules rather than expanding their characteristic polynomials. Three consequences useful without expanding any large determinant are:
   - Every minimizer stores all five features for $0<\lambda/q\le .079$, so $\mu\ge(1+\sqrt5)/4$.
   - There is a single last transition $T$, with $.33256958156<T/q<.333082357$. Below $T$ all coherences are at least $1/2$; at $T$, zero and a coherence at least $1/2$ coexist; above $T$ the image is $\{0\}$.
   - No family of candidate dictionaries is prescribed. In particular these results do not identify the image with a conjectural list of five constant branches.

Section 4 lists the formal results and exact arithmetic checks used alongside the proof.

---

## 1. Model Setup and Notation

Let $m > n \ge 2$ and $S \in (0, 1)$, with activation probability $q := 1 - S \in (0, 1)$. Data $x \in \mathbb{R}^m$ has i.i.d. coordinates, each equal to $0$ with probability $S$ and $\mathrm{Unif}[0, 1]$ with probability $q$. Given $W \in \mathbb{R}^{n \times m}$ (columns $W_1, \dots, W_m \in \mathbb{R}^n$) and $b \in \mathbb{R}^m$, the network is $f_{W,b}(x) = \mathrm{ReLU}(W^\top W x + b)$, with Gram matrix $G_{ij} = \langle W_i, W_j \rangle$, squared column norms $a_i = \|W_i\|_2^2 = G_{ii}$, and:
$$L_{m,n,S}(W, b) = \mathbb{E}\|x - f_{W,b}(x)\|_2^2, \qquad R(W) = \sum_{i \ne j} G_{ij}^2, \qquad F_\lambda(W, b) = L_{m,n,S}(W, b) + \lambda R(W).$$
The coherence is $\mu(W) = \max_{i \ne j,\; W_i \ne 0,\; W_j \ne 0} \frac{|\langle W_i, W_j \rangle|}{\|W_i\|_2 \|W_j\|_2}$ (and $0$ if at most one column is nonzero). A dropped feature ($W_i = 0$) achieves minimum coordinate loss $v(S) = \mathrm{Var}(x_i) = \frac{(1-S)(1+3S)}{12} = \frac{q}{3} - \frac{q^2}{4}$ at optimal bias $b_i = \mathbb{E}[x_i] = q/2$; thus storing $n$ mutually orthogonal unit features and dropping $m - n$ achieves task loss $(m - n) v(S)$ with $R = 0$ and $\mu = 0$.

Define the 1D diagonal and cross error integrals:
$$D(a, b) := \int_0^1 (u - \mathrm{ReLU}(a u + b))^2\, du, \qquad C(g, b) := \int_0^1 \mathrm{ReLU}(g u + b)^2\, du.$$
For $a > 0$, $b = -a t$ with $t \in [0, 1]$:
$$D(a, -a t) = \frac{1}{3} - \frac{a}{3}(1 - t)^2(2 + t) + \frac{a^2}{3}(1 - t)^3.$$
For $a \ge 1$ and arbitrary $b \in \mathbb{R}$, completing the cubic factorization yields the universal floor (`diagInt_ge_of_ge_one`):
$$D(a, b) \;\ge\; \frac{(a - 1)^2}{3(a + 1)^2}.$$
For $g > 0$, $b \le 0$ with $g + b \ge 0$, $C(g, b) = \frac{(g + b)^3}{3 g}$.

---

## 2. Proof of Part (1): Strict Coherence Separation for $(m, n) = (3, 2)$

All results in this section are formally verified end-to-end in `MAIS_O44_Part1.lean` (`MAIS_O44_part1`, `MAIS_O44_part1_explicit`).

### 2.1 Existence of Global Minimizers (`exists_global_min_three`)
For $m = 3$, $S \in [9/10, 1)$, and $\lambda \ge 0$, every $(W, b)$ in the sublevel set $\{F_\lambda \le q / 4\}$ satisfies $S^2 q D(a_i, b_i) \le q / 4$, hence $D(a_i, b_i) \le \frac{1}{4 S^2} < \frac{1}{3}$. By the universal floor $D(a_i, b_i) \ge \frac{(a_i - 1)^2}{3(a_i + 1)^2}$ for $a_i \ge 1$, every column norm is bounded by an explicit constant ($a_i \le 99$). From the 0-active term $S^3 \mathrm{ReLU}(b_i)^2 \le q / 4$ we obtain $b_i \le \sqrt{q / (4 S^3)}$, and for $b_i < 0$ the cutoff bound prevents $b_i < -a_i$ (which would force $D = 1/3$). Thus if a sublevel witness is given, continuity on the resulting compact box yields a global minimum. Below we supply `W_tri` for $\lambda=q/6$ and `W_ao3` for $\lambda=0$ at the activation probabilities of Part (1).

### 2.2 Regularized Upper Bound at $\lambda = q / 6$ (`reg_min_bounds_three_two`)
**Trial dictionary.** Let $W_{\mathrm{tri}} \in \mathbb{R}^{2 \times 3}$ be the equilateral triangle of squared norm $4/5$ and pairwise inner products $-2/5$, with $b = 0$. Then $R(W_{\mathrm{tri}}) = 24/25$, $D(4/5, 0) = 1/75$, all 1-active cross terms vanish, and every multi-active coordinate error is bounded pointwise by $x_i^2$. Summing the 8 support subsets gives (`objective_W_tri_le`):
$$F_{q/6}(W_{\mathrm{tri}}, 0) \;\le\; \frac{q}{5} + 2 q^2 \;<\; \frac{q}{3} - \frac{q^2}{4} = v(S) \qquad (0 < q \le 10^{-8}).$$
This immediately proves $L(W, b) \le F_{q/6}(W, b) < v(S)$ for every regularized minimizer.

**Clipped-Gram reduction and traceless-excess bound.** Given any $(W, b) \in \mathrm{argmin}\, F_{q/6}$, define the clipped dictionary $\widetilde W_i := c_i W_i$ where $c_i = 1$ if $a_i \le 1$ and $c_i = 1 / \sqrt{a_i}$ if $a_i > 1$. Positive column scaling preserves coherence identically ($\mu(\widetilde W) = \mu(W)$), sets $\tilde a_i = \min(a_i, 1) \in [0, 1]$, and decreases interference ($R(\widetilde W) \le R(W)$). From the 0-active and 1-active diagonal terms, each coordinate satisfies (`clipped_zero_diag_bound`):
$$S^3 \mathrm{ReLU}(b_i)^2 + S^2 q D(a_i, b_i) \;\ge\; q\!\left(\frac{1}{3} - q\right)(1 - \tilde a_i)^2.$$
Let $\widetilde M = \sum_{i=1}^3 \widetilde W_i \widetilde W_i^\top$, $\tilde A = \mathrm{tr}(\widetilde M) = \sum \tilde a_i$, and $\widetilde E = \widetilde M - \frac{\tilde A}{2} I_2$ be the traceless Gram excess. By the exact $2 \times 2$ frame identity (`frame_identity_three_two`), $R(\widetilde W) = \frac{\tilde A^2}{2} - \sum \tilde a_i^2 + \|\widetilde E\|_F^2$. Combining with $F_{q/6}(W, b) \le q/5 + 2 q^2$ and dividing by $q$ yields the exact sum-of-squares bound:
$$\frac{5}{36}\!\left(\tilde A - \frac{12}{5}\right)^2 + \frac{1}{6}\sum_{i=1}^3 \!\left(\tilde a_i - \frac{\tilde A}{3}\right)^2 + \frac{1}{6}\|\widetilde E\|_F^2 \;\le\; 5 q.$$
For $q \le 10^{-8}$, this forces $\tilde a_i \in [0.799, 0.801]$ for every $i$ and $\|\widetilde E\|_F^2 \le 30 q$. For any permutation $(i, j, k)$ of $\{0, 1, 2\}$, expanding $\|\widetilde W_i \widetilde W_i^\top + \widetilde W_j \widetilde W_j^\top\|_F^2 = \|\frac{\tilde A}{2} I_2 + \widetilde E - \widetilde W_k \widetilde W_k^\top\|_F^2$ gives the exact identity (`pair_gram_sq_identity_three_two`):
$$2 \langle \widetilde W_i, \widetilde W_j \rangle^2 = \frac{\tilde a_k^2 - (\tilde a_i - \tilde a_j)^2}{2} - 2 \widetilde W_k^\top \widetilde E \widetilde W_k + \|\widetilde E\|_F^2.$$
Applying the polynomial Cauchy–Schwarz inequality $(\widetilde W_k^\top \widetilde E \widetilde W_k)^2 \le \frac{1}{2}\|\widetilde E\|_F^2 \tilde a_k^2$ and AM–GM gives $2 \langle \widetilde W_i, \widetilde W_j \rangle^2 \le \frac{51}{100}\tilde a_k^2 + 51 \|\widetilde E\|_F^2$, whence $\frac{|\langle \widetilde W_i, \widetilde W_j \rangle|}{\sqrt{\tilde a_i \tilde a_j}} \le \frac{51}{100}$. Therefore $\mu(W) = \mu(\widetilde W) \le \frac{51}{100}$.

### 2.3 Unregularized Lower Bound at $\lambda = 0$ (`unreg_min_coherence_ge`)
**Trial dictionary.** Taking $W_{\mathrm{ao3}} = (e_1, -e_1, e_2)$ and $b = 0$ gives zero error on coordinate $2$ and exact error $q^2 / 6$ on each of coordinates $0, 1$ via the 2-active integral $\int_0^1 \int_0^1 (u - \mathrm{ReLU}(u - \gamma v))^2\,du\,dv = \gamma^2(\frac{1}{3} - \frac{\gamma}{6})$ at $\gamma = 1$, hence $L_{3,2,S}(W_{\mathrm{ao3}}, 0) = q^2 / 3$ (`toyLoss_W_ao3`).

**Parameter localization and Welch contradiction.** For any $(W, b) \in \mathrm{argmin}\, L_{3,2,S}$ with $q \le 10^{-8}$, comparing against $q^2 / 3$ on the 0-active and 1-active terms forces:
$$|a_i - 1| \le 5 \times 10^{-4}, \qquad |b_i| \le 4 \times 10^{-3}, \qquad G_{ij} \le 8 \times 10^{-3} \;\; (i \ne j).$$
Suppose for contradiction that $\mu(W) < \frac{55}{100}$. For every ordered pair $i \ne j$ with $G_{ij} < 0$, let $\gamma = -G_{ij} \in (0, 0.56]$; using 1-Lipschitzness of $\mathrm{ReLU}$ with $\delta = |a_i - 1| + |b_i| \le 4.5 \times 10^{-3}$ gives (`pair_integral_lower`):
$$\int_0^1 \int_0^1 (u - \mathrm{ReLU}(a_i u + G_{ij} v + b_i))^2\,du\,dv \;\ge\; \gamma^2\!\left(\frac{1}{3} - \frac{\gamma}{6}\right) - \delta \gamma \;\ge\; \frac{235}{1000}\, c_{ij}^2 - \frac{26}{10000},$$
where $c_{ij} = \frac{|G_{ij}|}{\sqrt{a_i a_j}}$. The same lower bound holds trivially when $G_{ij} \ge 0$ since $c_{ij}^2 \le 10^{-4}$. Summing over all 6 ordered pairs $i \ne j$ and applying the Welch bound $\sum_{i \ne j} c_{ij}^2 \ge \frac{3}{2}$ (`welch_bound_three_two`) yields
$$L_{3,2,S}(W, b) \;\ge\; S q^2 \left(\frac{235}{1000} \cdot \frac{3}{2} - \frac{156}{10000}\right) = 0.3369\, S q^2 \;>\; \frac{q^2}{3},$$
a contradiction. Thus $\mu(W) \ge \frac{55}{100} > \frac{51}{100}$. $\square$

---

## 3. The map for five features in two dimensions

Fix $q=1/1000$, $S=1-q$, $v=q/3-q^2/4$. All decimal constants used as bounds are rationals. Here is our answer in **ordered-root form**. It uses two finite lists of signed polynomial tests $A(\lambda,y)$ and $B(\lambda,y,u)$ defined by the same matrix prescription in §§3.2–3.3. The letters $y,u$ are scalar indeterminates. No dictionary, bias, extremum or choice of stationary branch occurs in the evaluation rule.

For a Boolean sign expression $D(t)$, write $Z(D;[a,b])$ for the sorted distinct list consisting of $a,b$ and the roots in $[a,b]$ of the product of all its **nonzero** test polynomials in $t$. Specialize the other arguments first. A zero polynomial supplies sign zero everywhere and contributes no factor. An empty product is one. For such a list $z_0<\cdots<z_k$ put
$$
\mathcal U(D;z)=
\bigcup_{j:D(z_j)}\{z_j\}\ \cup\!
\bigcup_{j<k:D((z_j+z_{j+1})/2)}(z_j,z_{j+1}).
$$
Define the following numbers by reading finite lists, with “first” in increasing order:

* $T$ is the first entry passing $\neg A_{<}(t,3v)$ in $Z(\neg A_{<}(t,3v);[0,v])$. Here $A_{<}$ uses a strict improvement in place of the score equality.
* $Y$ is the first entry passing $A(\lambda,y)$ in $Z(A(\lambda,y);[0,3v])$.
* Put $D(u)=B(\lambda,Y,u)$ and $z=Z(D;[1/2,1])$.

Then the requested function is
$$
\boxed{\quad
\lambda\longmapsto
\begin{cases}
\mathcal U(D;z),&0<\lambda<T,\\
\{0\}\cup\mathcal U(D;z),&\lambda=T,\\
\{0\},&\lambda>T.
\end{cases}\quad} \tag{1}
$$
The two occurrences of $\mathcal U$ are nonempty. For $\lambda/q\le .079$ one may replace $1/2$ in $z$ by $(1+\sqrt5)/4$. For evaluation one can also skip $T$ entirely: on $[0,1]$, $\mathcal U(D;Z(D;[0,1]))$ gives the same answer for **every** $\lambda>0$.

The root rule is a representation of the whole map rather than a short phase diagram. In particular a sign test at a multiple root is made at the root, never inferred from either neighboring interval. We first prove existence, then specify all entries of the sign expressions and prove (1), including the last jump.

### 3.1 Attainment at every positive penalty

The dictionary with two orthogonal unit columns, three zero columns and biases $0,0,q/2,q/2,q/2$ gives $3v$. Fix any $\ell>0$. For $\lambda\ge\ell$ we can project every competitor of score $\le3v$ into a single compact box without raising the score. Indeed $R\le3v/\ell$. Suppose $a_i>1$, and replace $W_i$ by $W_i/\sqrt{a_i}$. Write $h_j=G_{ij}/\sqrt{a_i}$ for $j\ne i$, so $\sum h_j^2\le 3v/(\ell a_i)$. Set the new bias of $i$ to $-(q/2)\sum h_j$. The new coordinate loss is at most $v\sum h_j^2$ by independence and the Lipschitz property. The old one is at least
$$q\frac{(a_i-1)^2}{3(a_i+1)^2},$$
by conditioning on all other coordinates and using §1 for every offset.

For output $j\ne i$, freeze the old input $x_i$ at a value for which its conditional loss is at most its old average $L_j$. Such a value exists by continuity and averaging; choose it separately for each output and absorb the constant into that bias. Now add the new term $h_j(x_i-q/2)$ by another bias adjustment. Its error norm in $L^2$ increases from at most $\sqrt{L_j}$ to at most $\sqrt{L_j}+\sqrt v|h_j|$. By Cauchy–Schwarz, the total increase over these four outputs is bounded by $2\sqrt{3}v\|h\|+v\|h\|^2$. Interference decreases weakly. In particular for
$$a_i>\max(10,30000v/\ell)$$
we have $\|h\|<.01$ and $2v\|h\|^2+2\sqrt3v\|h\|<.04v<q(9/11)^2/3$. The replacement strictly improves the score. Repeat at most five times. Finally $S^5(b_i)_+^2\le3v$ and a bias below $-\sum_j|G_{ij}|$ can be raised to this bound with output still identically zero. Thus the box suffices by continuity and compactness. In particular if the infimum equals $3v$, the displayed trial already attains it; otherwise take a sequence below $3v$. This argument also gives bounded representatives for minima along any sequence $\lambda\ge\ell$.

### 3.2 Input polynomials for the two sign expressions

Use 15 polynomial variables $X$: the ten entries of $W$ followed by five biases. In the instructions below the variables are **formal**; §3.3 replaces them by matrices. All coefficients are rational polynomials in the displayed scalar arguments. Form the 15 entries $G_{ij}$ for $i\le j$ by dot products and reflect across the diagonal. Enumerate the three signs of each, recording an equality $f=0$ for sign zero and a strict inequality $g>0$ for each of the other signs, negating for a negative sign. Use the zero labels to omit vanishing slopes in the following formulas. Also enumerate, for each $i$ and $J\subseteq\{1,\ldots,5\}$, the two choices for
$$s_{iJ}= b_i+\sum_{j\in J}G_{ij}:\qquad s_{iJ}\ge0\ \text{or}\ -s_{iJ}\ge0.$$
Record these weak inequalities, using $s_{iJ}$ or zero respectively for $(s_{iJ})_+$. Either choice is correct at equality. These are all the positive parts needed.

For a list $c$ of slopes after deleting its zero entries, $d=|c|$, set
$$M_p(b;c)=\frac{p!}{(p+d)!\prod_jc_j}\sum_{J\subseteq[d]}(-1)^{d-|J|}\left(b+\sum_{j\in J}c_j\right)_+^{p+d}.$$
This equals the cube integral of $(b+c\cdot x)_+^p$ by successive integration, for either sign of each retained slope. Empty lists are allowed. To integrate $x_i$ times the rectified output when $i$ is active, use
$$N(b;a,c)=\begin{cases}
[M_2(b+a;c)-M_2(b;(a,c))]/(2a),&a\ne0,\\
M_1(b;c)/2,&a=0.
\end{cases}$$
The first line follows by parts in $x_i$, the second by independence. Thus arbitrarily small nonzero coefficients use the first line.

For each of the 32 subsets $I$ of active coordinates, let $c_i=(G_{ij}:j\in I\setminus\{i\})$. Form
$$
P=\lambda R+\sum_I q^{|I|}S^{5-|I|}\sum_{i=1}^5\left[M_2(b_i;(G_{ij}:j\in I))+
\mathbf1_{i\in I}\left(\tfrac13-2N(b_i;a_i,c_i)\right)\right]. \tag{2}
$$
On this sign choice $P$ equals the exact objective. Let $H$ be the product of the squares of the nonzero-labeled upper triangular Gram entries. It is positive on the choice. Multiplication by $H$ clears every denominator in (2) up to rational constants: each slope occurs once in a row and the diagonal can occur once more from $N$. Use $H(y-P)=0$ for $A$ and $B$, or $H(y-P)>0$ for $A_{<}$.

For $B$ append the weak tests $u\ge0$, $1-u\ge0$. List all $i<j$ with both diagonal labels positive and put $d_{ij}=u^2a_i a_j-G_{ij}^2$. Append $d_{ij}\ge0$ for every listed pair, and $\prod d_{ij}=0$ if the list is nonempty, or $u=0$ otherwise. These polynomial tests express the maximum exactly even with dropped features. This finishes each list of constraints, called a face. Inconsistent choices will contribute zero. The maximum degree in $X$ of a test is at most 64: $\deg H\le60$, each numerator in $M_p$ adds at most $2p$ after accounting for its denominator, the interference has degree four, and the product in the coherence test has degree at most 40.

### 3.3 Matrix entries and sign rule

Here is an explicit elimination of **all 15** formal variables at once. The size bound is for specifying a finite expression, not a practical recommendation for expanding it.

Use two auxiliary indeterminates $\delta,e$. Replace every strict test $g>0$ in a face by $g-\delta\ge0$. Denote all resulting weak left sides by $g_j$ and the equality left sides by $f_i$. For every subset $K$ of the weak indices form
$$P_K=\sum_i f_i^2+\sum_{j\in K}g_j^2,\qquad Q_K=P_K+e\sum_{i=1}^{15}X_i^{130}.$$
Use the basis $\mathcal B=\{X^\beta:0\le\beta_i<129\}$. For a polynomial $p$, column $b$ of $M(p)$ is the coefficient vector of $pb$ in that basis after repeatedly replacing
$$X_i^{129}\ \longleftarrow\ -(130e)^{-1}\partial_iP_K. \tag{3}$$
Use the first eligible index in the first reducible monomial in graded lexicographic order. This reduces total degree. The resulting matrices have order $129^{15}$; a smaller even exponent strictly larger than $\deg_X P_K$ also works with the corresponding changes to (3) and the basis. These are multiplication matrices in the quotient by the gradient of $Q_K$: the leading monomials are pairwise coprime in graded order, so the gradient equations are a Gröbner basis by the product criterion. Equivalently, on an overlap $X_i^{129}X_j^{129}$ either first replacement can be followed by replacing the other original factor, giving the same product of right sides. Termination and this overlap check give unique reduction.

For each $p$ below, build the trace matrix and polynomial
$$C(p)_{b,c}=\operatorname{tr} M(pbc),\qquad D_p(t)=\det(tI-C(p)).$$
For any coefficient, read the sign of the first nonzero coefficient in **increasing exponent of $e$, then increasing exponent of $\delta$**. Negative powers of $e$ are allowed. If all vanish read zero. All the underlying coefficient tests are polynomials in the external arguments $\lambda,y,u$ (or the arguments present). Use all of these, including coefficients skipped at a particular specialization, in $Z$. Write $V$ for sign variations in descending $t$ powers after deleting zeros and define
$$\sigma(p)=V(D_p(t))-V(D_p(-t)).$$
These conventions implement sufficiently small positive $\delta$, then sufficiently small positive $e$ depending on $\delta$, by finitely many coefficient signs. No limiting or numerical sign oracle is needed.

Take the following product in **formal sign symbols** $[p]$:
$$
\frac{[w]^2+[w]}2
\prod_{j\in K}\frac{[g_j]^2-[g_j]}2
\prod_{j\notin K}\left(1+\frac{[g_j]-[g_j]^2}2\right),\qquad w=e-\delta Q_K. \tag{4}
$$
Expand linearly, replacing each monomial $\prod[p_i]^{a_i}$ by $\sigma(\prod p_i^{a_i})$ and the empty monomial by $\sigma(1)$. The output of the sign expression is true if at least one face and $K$ gives a positive sum. This completes the definitions of $A,A_{<},B$ by arithmetic, determinants and signs. In particular they contain no quantified real variables.

**Why it works.** Fix sufficiently small positive auxiliary parameters for the moment. In the finite real quotient in (3), the form on two elements $b,c$ given by the trace of multiplication by $pbc$ has signature equal to the sum of $\operatorname{sgn} p$ at the distinct real gradient roots. Here is the argument including singular roots. Over the complex numbers decompose the algebra into its local factors at its finitely many points, by the Chinese remainder theorem for the powers of the distinct maximal ideals (the radical of a finite-dimensional algebra is nilpotent). In each factor multiplication is evaluation times the identity plus a nilpotent, so its trace is the local dimension times evaluation. The form therefore factors through evaluation, which is onto the product of residue fields. A real point contributes one sign with a positive multiplicity factor. A conjugate pair contributes a positive multiple of $\operatorname{Re}(pbc)$ on a complex line viewed over the reals, with one positive and one negative direction when $p\ne0$ and zero otherwise. Directions killed by evaluation have zero form. This proves the signature assertion. Since $C(p)$ is real and equal to its transpose, its characteristic roots are all real. Descartes' rule is exact in this case: after removing factors of $t$, the two variation counts sum to at most the degree (check successive nonzero exponents), and the positive and negative root counts already sum to that degree. Hence $\sigma$ computes the signature. Multiplicativity of signs now shows that (4) counts real roots with $Q_K<e/\delta$, $g_j<0$ on $K$ and $g_j\ge0$ elsewhere. All counts are eventually constant in the indicated parameter order because there are finitely many Laurent coefficients.

To see why counting these roots tests the original face, consider the globally continuously differentiable function
$$Q(X)=\sum_i f_i^2+\sum_j\min(g_j,0)^2+e\sum_i X_i^{130}.$$
It is coercive for $e>0$. Its gradient at a minimum agrees with that of $Q_K$ for the actual negative set $K$, including when some $g_j=0$. If $X^*$ satisfies the original face, choose $\delta$ small enough that all strict margins exceed $\delta$ and $\delta\sum_i(X_i^*)^{130}<1$. Then $Q(X^*)<e/\delta$ for every $e>0$, and a global minimum supplies a counted root. Conversely, if the sign rule passes, fix a sufficiently small positive $\delta$ and take $e\downarrow0$ through positive values. Counted roots satisfy $\sum_i X_i^{130}<1/\delta$. Along a convergent subsequence all squared violations tend to zero. The limiting point satisfies all equalities, weak inequalities and original strict inequalities, the last with margin at least $\delta$. This excludes spurious open-boundary and infinity witnesses.

It follows that $A(\lambda,y)$ tests attainability of score $y$, $A_{<}(\lambda,y)$ tests existence of a strictly smaller score, and $B(\lambda,y,u)$ tests simultaneous attainment of the score and coherence. These equivalences cover independent changes of every column and bias. By §3.1 there is a least score in $[0,3v]$. It must be in the indicated list $Z$: the signs are constant between consecutive entries, so an interior point of such an interval cannot be the first attainable score. The same sign constancy proves the rule $\mathcal U$ at this score. Unlike projection of a closure, this evaluation retains the precise value of coherence when a column vanishes.

### 3.4 The last transition is an attained tie

We give quantitative bounds and prove the two assertions about $T$ needed in (1). Put $\widetilde W_i=W_i/\max(1,\|W_i\|)$, $\tilde a_i=\min(a_i,1)$, $\widetilde M=\sum_i\widetilde W_i\widetilde W_i^\top$, and write $\widetilde G,\widetilde R$ for the corresponding Gram entries and interference.

**A strict cross-term estimate.** Let $L_i$ be the task loss of output $i$. For each $j\ne i$ we have
$$L_i-v(1-\tilde a_i)^2\ \ge\ \frac{q^2}{256}\widetilde G_{ij}^2. \tag{5}$$
For $0\le a=a_i\le1$, set $m=(1-a)q/2$ and condition on the offset $z=b_i+\sum_{k\ne i}G_{ik}x_k$. At $z\ge0$ the conditional excess over $v(1-a)^2$ is $(z-m)^2$. At $z=-t<0$ it is at least
$$m^2+\tfrac q2((1-a)h+h^2),\qquad h=\min(t,a/2).$$
Indeed, relative to zero offset the residual increases by $\min(t,ax_i)$; use $x_i\in[1/2,1]$ and nonnegative increments elsewhere. In both cases the excess is at least $\frac q8\min((z-m)^2,a)$: if $t\le a/2$ use $(t+m)^2\le2(t^2+m^2)$, and otherwise $(1-a)h+h^2\ge a/4$. On the uniform component of $x_j$, with the other offsets fixed, at least half the interval has $|z-m|\ge|G_{ij}|/4$ by the affine slope. Since $\widetilde G_{ij}^2\le\min(G_{ij}^2,a)$, this proves (5). For $a>1$ the baseline is zero. Take $x_i$ on its uniform component in $[1/2,1]$. Again at least half the uniform $x_j$ interval has $|(a-1)x_i+z|\ge |G_{ij}|/4$. When the preactivation is nonpositive the error magnitude is at least $1/2$, and otherwise it is the displayed absolute value. This gives $q^2\widetilde G_{ij}^2/64$, using $\widetilde G_{ij}^2\le1$.

Average (5) over the four $j$ and sum over $i$. The identity $\sum_i(1-\tilde a_i)^2+\widetilde R=3+\|\widetilde M-I\|_F^2$ follows by expanding the trace square. Thus **for every penalty**
$$F_\lambda\ge3v+v\|\widetilde M-I\|_F^2+ (\lambda-v+q^2/1024)\widetilde R+\lambda(R-\widetilde R). \tag{6}$$
In particular the orthogonal trial minimizes at $v-q^2/1024$. At $\lambda=v$ and above every optimizer has $R=0$, since clipping uses strictly positive factors. Dropping the $q^2$ improvement and using $v(R-\widetilde R)\ge0$ gives the all-penalty bound with $(\lambda-v)R$ verified in Lean.

**Strict improvement and the location of $T$.** Every competitor with $R=0$ has score at least $3v$. For $R>0$ it beats that price exactly when $\lambda<(3v-L)/R$. Thus the positive penalties admitting strict improvement form the interval $(0,T)$ where $T$ is the supremum of the set containing zero and all these ratios. Independently of whether the supremum is attained, the orthogonal trial minimizes at $T$. Strict improvement holds even at $\lambda=0$: for a quantitative bound use the following rational columns and biases, the decimals being exact:
$$W=((.139547715,0),(-.990277116,0),(0,1),0,0),\quad b=(.00049031049,.00000974801,0,q/2,q/2).$$
Substitution in (2), by rational arithmetic as in `witnesses()`, gives
$$ .33256958156 < (3v-L)/(qR) < .33256958158.$$
Together with (6) this yields
$$.33256958156<T/q\le v/q-q/1024<.333082357.$$
The strict-improvement predicate therefore changes from true to false at $T$, where it is false. The sign rule for $T$ in (1) follows. For $\lambda>T$, any positive $R$ makes the score strictly larger than $3v$. Coherence zero is equivalent to $R=0$.

**Why a positive-interference optimizer coexists at $T$.** Take penalties increasing to $T$ from below and minimizers in the common box of §3.1, discarding finitely many terms so $\lambda>.9v$. A convergent subsequence limits to a minimizer at $T$ by continuity and comparison against each fixed competitor. Suppose its interference is zero. Then there are at most two nonzero columns and at least three drops, each costing at least $v$. Equality requires exactly two stored columns, with zero coordinate loss, hence orthogonal unit columns with biases zero (use the continuous component). The others have biases $q/2$.

Relabel the two stored indices $1,2$. In a neighborhood of this limit their frame dominates $.9I$. All three remaining preactivations are strictly positive on the whole cube by uniform continuity. Write $C=\sum_{i=3}^5\sum_{j=1}^2G_{ij}^2\ge .9\sum_{i=3}^5 a_i$. Independence gives $L_i\ge v((1-a_i)^2+\sum_{j\ne i}G_{ij}^2)$ for $i\ge3$. Hence throughout the neighborhood
$$F_\lambda-3v\ge (v+2\lambda)C-2v\sum_{i=3}^5a_i\ge0\qquad (\lambda>.9v).$$
This contradicts strict improvement along the subsequence. The limit therefore has $R>0$, proving coexistence. This step matters: approaching a dropped column with a positive bias could make an infimum equal to the dropped price even above the tie.

Any positive-interference optimizer with score at most $3v$ has at least three nonzero columns, since otherwise the dropped features and penalty alone exceed $3v$. For $k\ge3$ nonzero columns, sort their directions modulo $\pi$. Some consecutive gap, including the wrap, is at most $\pi/k$, so $\mu\ge\cos(\pi/k)\ge1/2$. This completes the justification of (1).

### 3.5 A whole interval with five stored features

If a column vanishes, relabel it last. The baseline in (5) and `sq4_optimal_le_four` with $\alpha=\lambda/(3v)$ imply, for $0\le\lambda\le v$,
$$F_\lambda\ge v\sum_i(1-\tilde a_i)^2+\lambda R\ge v+\frac{4v\lambda}{v+\lambda}.$$
For clarity, if $s=\sum_i\tilde a_i$, then $\widetilde R\ge s^2/2-\sum_i\tilde a_i^2$ and $\sum_i\tilde a_i^2\ge s^2/4$. This gives $5v-2vs+(v+\lambda)s^2/4$ and the displayed bound by completing the square.

Take the five columns
$$10^{-5}\big((81731,0),(25256,77731),(-66122,48040),(-66122,-48040),(25256,-77731)\big)$$
and all biases $-.0138$. The lower bound minus the trial score, divided by $q$, is greater than $.00916$ at zero and $.000202$ at $.079q$, by (2) with rational arithmetic. This difference is concave in $\lambda$, so it is positive throughout. All five columns of every optimizer are nonzero there, giving $\mu\ge\cos(\pi/5)$. The comparison uses one trial, with no assertion of its optimality.

## 4. Verification scope

* `MAIS_O44_Part1.lean` proves Part (1) from the model definitions, including attainment for both objectives.
* `MAIS_O44_Part2.lean` proves the frame estimate without a penalty restriction (`objective2_ge_frame_five_two`), orthogonal optimality and coherence zero for $\lambda>v$ (`strong_reg_ortho2_coherence_zero`), the ratio criterion for the orthogonal trial (`ortho2_min_iff_threshold`), and the conversion of a least attained score into the entire image (`coherence_image_at_least_score`). The latter lemma takes a least score as input, supplied by §§3.1–3.3. Other frame and scalar comparisons in the file have their stated hypotheses. The matrix formula, compactness argument, sharpened cross-term estimate and proof of coexistence are given here in prose.
* `verify_o44.py` evaluates the rational comparisons over all 32 supports, checks special cases of the integration formulas, and implements the trace transform for small polynomial faces, including the 32-support orthogonal trial with one free bias. It uses exact arithmetic. The full matrix sizes in §3.3 make direct expansion very expensive. The proof of (1) uses entry formulas and identities, without numerical sweeps or an expansion of those matrices.
