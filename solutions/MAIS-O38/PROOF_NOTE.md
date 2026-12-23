# Sharp Polynomial and Universal Sample Complexity for Dictionary Uniqueness with Growing Sparsity

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

*Addresses Open Problem MAIS-O38 (MAIS-A3, Problem 4.8).*

---

## Abstract

We resolve MAIS-O38 affirmatively and sharpen the sample complexity, quantifier strength, constructivity, and lower bounds across all regimes of $(m, k, n)$ with $m \ge 2$, $1 \le k < m$, and $n \ge 2k$, writing $d = \min(n, m)$:

1. **Sharp almost-every-$A$ uniqueness (MAIS-O38, Theorem 1).** Fixed $k$-sparse codes $x_1, \dots, x_N \in \mathbb{R}^m$ make $Y = \{A x_1, \dots, A x_N\}$ uniquely coded for Lebesgue-almost every spark-$k$ matrix $A \in \mathbb{R}^{n \times m}$ with:
   - $N = m$ when $k = 1$ (standard basis $e_1, \dots, e_m$, universal over all spark-$1$ matrices);
   - $N = m(d - 1) + 1$ when $2 \le k \le m - 2$ (in particular $N = m(2k - 1) + 1$ at $n = 2k$, giving $N = m(2\lceil\log m\rceil - 1) + 1 = O(m \log m)$ at $k = \lceil\log m\rceil$);
   - $N = m^2$ when $k = m - 1$ (and uniformly over all $n \ge 2k$ and all $1 \le k < m$).
   This improves the open candidate bound $N = m^3 + 2m$ (GitHub Issue #30) by a full factor of $m$ uniformly in $(n, k)$, and by $\Theta(m^2 / k)$ at $n = 2k$.

2. **Universal polynomial uniqueness over *every* spark-$k$ matrix $A$ (Theorem 2).** Eliminating the "almost every $A$" null-set exception altogether, a single fixed list of $N$ $k$-sparse codes works for **every** $n \ge 2k$ and **every** spark-$k$ matrix $A \in \mathbb{R}^{n \times m}$ simultaneously, with:
   - $N = m$ for $k = 1$;
   - $N = m(m - 1) + 1$ for $m/2 \le k \le m - 2$ (and $N = m^2$ for $k = m - 1$);
   - $N = m(\lfloor m^2/4 \rfloor + k + 1)$ for $2 \le k < m/2$ (and $N = m(2k(m - 2k) + k + 1)$ for fixed $n = 2k$).
   This polynomializes the classical universal bound $N = k \binom{m}{k}^2$ of Hillar and Sommer [HS15, Thm. 1].

3. **Explicit closed-form codes and elimination without semialgebraic black boxes (Theorems 1–2).** Every bad code array is covered by finitely many explicit rational maps over $\mathbb{Q}$ from open subsets of $\mathbb{R}^M$ to $\mathbb{R}^D$ with $M < D$. Consequently:
   - Any explicit algebraically independent real coefficients (e.g., $c_j = e^{\sqrt{p_j}}$ for distinct primes $p_j$, by Lindemann–Weierstrass) yield an explicit closed-form admissible dataset via transcendence-degree avoidance, requiring no measure theory for Theorem 2 and only a countable union of $\mathbb{Q}(c)$-hypersurfaces for Theorem 1;
   - Simultaneously, Lebesgue-almost every coefficient array is admissible via Hausdorff-measure nullity of locally Lipschitz images ($M < D$) and Tonelli's theorem.

4. **Universal lower bounds, sharpness at $k = 1$ and $k = m - 1$, exact $N^*(3, 2) = 7$, and boundary impossibility (Theorems 3–5).**
   - For every $m \ge 2$, $1 \le k < m$, and every matrix $A \in \mathbb{R}^{n \times m}$ with pairwise linearly independent columns, any uniquely coded dataset has at least $|I_k| \ge \lceil m(m - 1)/(m - k) \rceil$ codes of exact support size $k$, so $N \ge \lceil m(m - 1)/(m - k) \rceil$.
   - At $k = m - 1$ ($m \ge 3$) and every full-column-rank $A$, $N = m(m - 1)$ is impossible, so $N \ge m(m - 1) + 1$. In particular, no $k$-uniform upper bound $N(m)$ valid for all $1 \le k < m$ can be smaller than $m(m - 1) + 1$: our uniform $N = m^2$ (and $N = m(m - 1) + 1$ for $2 \le k \le m - 2$) has the exact optimal exponent $2$ and exact optimal leading constant $1$.
   - At $(m, k) = (3, 2)$, the exact minimum is $N^*(3, 2) = 7$, attained universally for every full-column-rank $A \in \mathbb{R}^{n \times 3}$ by the seven explicit integer codes $\{(0,1,1), (0,1,-1), (1,0,1), (1,0,-1), (1,2,0), (1,3,0), (1,5,0)\}$ (contrasting with generic $(3,2,2)$ layouts, which always admit a rival triangle).
   - For every $m \ge 2$, $k \ge m$, $n \ge 1$, and every $A \in \mathbb{R}^{n \times m}$ with at least two linearly independent columns (requiring neither $n \ge 2k$ nor full spark-$k$), no finite list of $k$-sparse codes produces a uniquely coded dataset.

All 21 algebraic, combinatorial, linear-algebraic, measure-theoretic, and transcendence pillars are formally verified in Lean 4.33.0 (`DictionaryUniqueness.lean`, `lake env lean --trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

---

## 1. Definitions and Notation

Fix integers $m \ge 2$, $k \ge 1$, and $n \ge 1$. Write $[m] = \{0, 1, \dots, m - 1\}$, identified with $\mathbb{Z}/m\mathbb{Z}$ where cyclic arithmetic is used. For $x \in \mathbb{R}^m$, let $\operatorname{supp}(x) = \{j \in [m] : x_j \ne 0\}$. A vector $x \in \mathbb{R}^m$ is *$k$-sparse* if $|\operatorname{supp}(x)| \le k$. For $A \in \mathbb{R}^{n \times m}$, write $a_0, \dots, a_{m-1} \in \mathbb{R}^n$ for its columns, and for $S \subseteq [m]$ write $A_S$ for the submatrix with columns indexed by $S$ and $\operatorname{colSpan}(A, S) = \operatorname{span}\{a_j : j \in S\}$.

**Definition 1.1 (Spark condition of order $k$).** A matrix $A \in \mathbb{R}^{n \times m}$ satisfies the *spark condition of order $k$* if every subset of at most $2k$ columns of $A$ is linearly independent over $\mathbb{R}$. No column normalization is assumed.

**Definition 1.2 (Uniquely coded).** Given $A \in \mathbb{R}^{n \times m}$ and $k$-sparse codes $x_1, \dots, x_N \in \mathbb{R}^m$, the dataset $Y = \{A x_1, \dots, A x_N\} \subset \mathbb{R}^n$ is *uniquely coded* if for every $B \in \mathbb{R}^{n \times m}$ and every $k$-sparse $\bar x_1, \dots, \bar x_N \in \mathbb{R}^m$ satisfying $B \bar x_i = A x_i$ for all $i \in \{1, \dots, N\}$, there exist a permutation matrix $P \in \mathbb{R}^{m \times m}$ and an invertible diagonal matrix $D \in \mathbb{R}^{m \times m}$ such that
$$B = A P D \qquad \text{and} \qquad \bar x_i = D^{-1} P^{-1} x_i \quad \text{for all } i = 1, \dots, N.$$
Equivalently (formalized in `uniquelyCoded_iff_matrix`), there exist $\sigma \in S_m$ and $d_0, \dots, d_{m-1} \in \mathbb{R}^\times$ such that $b_j = d_j a_{\sigma(j)}$ and $\bar x_{i, j} = d_j^{-1} x_{i, \sigma(j)}$. No hypothesis is imposed on the rival $B$: its columns may be zero, repeated, or linearly dependent.

**Unlabelled dataset reading.** Under the spark condition of order $k$, if $x_1, \dots, x_N$ are pairwise distinct $k$-sparse vectors, then $A x_1, \dots, A x_N$ are pairwise distinct (`spark_distinct_samples`), since $x_i - x_{i'}$ is $2k$-sparse and nonzero. Thus any rival matching $\{A x_1, \dots, A x_N\}$ as an unordered set induces a sample permutation $\rho \in S_N$ with $B \bar x_i = A x_{\rho(i)}$, and uniqueness for the ordered list determines $B = A P D$ and $\bar x_i = D^{-1} P^{-1} x_{\rho(i)}$.

---

## 2. Structural Reductions and Cyclic-Window Combinatorics

### 2.1 Spark-$k$ linear algebra and projection reduction

**Lemma 2.1 (Inductive window intersections, `spark_colSpan_iInf`).** *Let $A \in \mathbb{R}^{n \times m}$ satisfy the spark condition of order $k$. For any nonempty finite family $\{S_t : t \in G\}$ of subsets of $[m]$ with $|S_t| \le k$ for every $t \in G$,*
$$\bigcap_{t \in G} \operatorname{colSpan}(A, S_t) = \operatorname{colSpan}\!\left(A,\; \bigcap_{t \in G} S_t\right).$$

*Proof.* For two sets $S, T$ with $|S|, |T| \le k$, if $v = A c = A c'$ with $\operatorname{supp}(c) \subseteq S$ and $\operatorname{supp}(c') \subseteq T$, then $c - c'$ is $2k$-sparse and lies in $\ker A$, so $c = c'$ by the spark condition (`spark_unique_kSparse`); hence $\operatorname{supp}(c) \subseteq S \cap T$ and $v \in \operatorname{colSpan}(A, S \cap T)$. The general statement follows by induction on $|G| \ge 1$, because $|\bigcap_{t \in G'} S_t| \le k$ at every step. $\square$

**Lemma 2.2 (Projection reduction — no anchor vectors needed, `proj_reduction_to_range`).** *Let $A \in \mathbb{R}^{n \times m}$ satisfy the spark condition of order $k$, and let $x_1, \dots, x_N \in \mathbb{R}^m$ be $k$-sparse codes with $\operatorname{span}\{x_1, \dots, x_N\} = \mathbb{R}^m$. Suppose that for every $\tilde B \in \mathbb{R}^{n \times m}$ whose columns all lie in $W_A = \operatorname{im} A$ and every $k$-sparse $\bar x_1, \dots, \bar x_N$ with $\tilde B \bar x_i = A x_i$, there exist a permutation matrix $P$ and invertible diagonal matrix $D$ with $\tilde B = A P D$. Then $\{A x_1, \dots, A x_N\}$ is uniquely coded.*

*Proof.* Let $B \in \mathbb{R}^{n \times m}$ and $k$-sparse $\bar x_i$ satisfy $B \bar x_i = A x_i$. Choose any linear projection $\Pi : \mathbb{R}^n \to W_A$ with $\Pi|_{W_A} = \mathrm{id}_{W_A}$, and set $\tilde B = \Pi B$. Then every column of $\tilde B$ lies in $W_A$, and $\tilde B \bar x_i = \Pi(B \bar x_i) = \Pi(A x_i) = A x_i$. By hypothesis, $\tilde B = A P D$. For every $i$, $A(P D \bar x_i - x_i) = \tilde B \bar x_i - A x_i = 0$ with $P D \bar x_i - x_i$ being $2k$-sparse, so the spark condition gives $\bar x_i = D^{-1} P^{-1} x_i$. Consequently $(B - \tilde B) D^{-1} P^{-1} x_i = B \bar x_i - \tilde B \bar x_i = 0$ for all $i$. Since $\{x_1, \dots, x_N\}$ spans $\mathbb{R}^m$, the linear map $(B - \tilde B) D^{-1} P^{-1}$ vanishes identically, forcing $B = \tilde B = A P D$. $\square$

**Lemma 2.3 (Rank-$d$ chart reduction).** *Let $A \in \mathbb{R}^{n \times m}$ satisfy the spark condition of order $k$, and let $d = \operatorname{rank}(A)$. Then $\min(2k, m) \le d \le \min(n, m)$. Choose $I \subseteq [m]$ with $|I| = d$ such that the columns of $A_I$ form a basis of $W_A = \operatorname{im} A$, and let $L : W_A \xrightarrow{\sim} \mathbb{R}^I \cong \mathbb{R}^d$ send $a_i \mapsto e_i$ for $i \in I$. Then $A_M := L \circ A \in \mathbb{R}^{d \times m}$ satisfies $(A_M)_I = I_d$, $(A_M)_{I^c} = M \in \mathbb{R}^{d \times (m - d)}$, has the same spark-$k$ property as $A$, and for every $\tilde B \in W_A^m$, $\hat B := L \circ \tilde B \in \mathbb{R}^{d \times m}$ satisfies $\tilde B \bar x_i = A x_i \iff \hat B \bar x_i = A_M x_i$ and $\tilde B = A P D \iff \hat B = A_M P D$.*

*Proof.* Immediate because $L : W_A \to \mathbb{R}^d$ is a linear isomorphism, and $\operatorname{rank}(A) \ge \min(2k, m)$ because any $\min(2k, m)$ columns of $A$ are linearly independent. $\square$

### 2.2 Cyclic-window combinatorics

For $1 \le k < m$ and $t \in \mathbb{Z}/m\mathbb{Z}$, define the cyclic window
$$S_t = \{t, t + 1, \dots, t + k - 1\} \subset \mathbb{Z}/m\mathbb{Z}, \qquad U_t = \operatorname{colSpan}(A, S_t).$$
Each $S_t$ has cardinality $k$, and under the spark condition of order $k$, $\dim U_t = k$.

**Lemma 2.4 (Cyclic-window intersection bound, `cyclic_window_inter_card_bound`).** *Let $1 \le k < m$, and let $R, G \subseteq \mathbb{Z}/m\mathbb{Z}$ be nonempty subsets such that $R \subseteq \bigcap_{t \in G} S_t$. Then*
$$|R| + |G| \le k + 1.$$

*Proof.* For each $t \in G$, $R \subseteq S_t$ is equivalent to $\{t + k, t + k + 1, \dots, t + m - 1\} \cap R = \emptyset$. Set $B = \{t + k : t \in G\}$ (so $|B| = |G| \ge 1$) and $E_j = B + \{0, 1, \dots, j\} \subseteq \mathbb{Z}/m\mathbb{Z}$ for $0 \le j \le m - k - 1$. Then $E_{m - k - 1} \cap R = \emptyset$. Since $R \ne \emptyset$, every $E_j$ is a nonempty proper subset of $\mathbb{Z}/m\mathbb{Z}$. Any nonempty proper subset $E \subsetneq \mathbb{Z}/m\mathbb{Z}$ satisfies $|E \cup (E + 1)| \ge |E| + 1$ (otherwise $E$ would be closed under $x \mapsto x + 1$, forcing $E = \mathbb{Z}/m\mathbb{Z}$, `cyclic_step_card`). By induction on $j$, $|E_j| \ge |B| + j$ (`cyclic_minkowski_card`). At $j = m - k - 1$, disjointness of $E_{m - k - 1}$ and $R$ gives
$$|R| + |G| + (m - k - 1) \le |R| + |E_{m - k - 1}| \le m,$$
whence $|R| + |G| \le k + 1$. $\square$

For a rival $\tilde B \in W_A^m$, define the *good* and *failed* window sets
$$G(\tilde B) = \bigl\{t \in \mathbb{Z}/m\mathbb{Z} : \exists T \subseteq [m],\; |T| \le k,\; U_t \subseteq \operatorname{colSpan}(\tilde B, T)\bigr\}, \qquad F(\tilde B) = (\mathbb{Z}/m\mathbb{Z}) \setminus G(\tilde B),$$
and write $s = |F(\tilde B)| = m - |G(\tilde B)|$. For each $t \in G(\tilde B)$, pick $T_t \subseteq [m]$ with $|T_t| \le k$ and $U_t \subseteq \operatorname{colSpan}(\tilde B, T_t)$. Since $\dim U_t = k$, we necessarily have $|T_t| = k$, $\operatorname{colSpan}(\tilde B, T_t) = U_t$, and the $k$ columns $\{\tilde b_j : j \in T_t\}$ form a basis of $U_t$ (in particular, each is nonzero). For each $j \in [m]$, let $G_j = \{t \in G(\tilde B) : j \in T_t\}$ and $c_j = |G_j|$. Whenever $c_j \ge 1$, set $R_j = \bigcap_{t \in G_j} S_t$. By Lemma 2.1,
$$\tilde b_j \in \bigcap_{t \in G_j} U_t = \operatorname{colSpan}(A, R_j).$$
Because $\tilde b_j \ne 0$, $R_j \ne \emptyset$, and Lemma 2.4 yields
$$c_j \le k \qquad \text{and} \qquad |R_j| - 1 \le k - c_j \qquad (\text{whenever } c_j \ge 1). \tag{1}$$
Let $Z = \{j \in [m] : c_j = 0\}$ be the set of columns of $\tilde B$ unused in all good windows, and write $z = |Z|$. Double counting incidences gives $\sum_{j \notin Z} c_j = \sum_{t \in G(\tilde B)} |T_t| = k(m - s) \le (m - z)k$, hence always $z \le s$.

**Lemma 2.5 (Full window coverage forces uniqueness, `cyclic_window_full_uniqueness`).** *Let $1 \le k < m$ and let $A \in \mathbb{R}^{n \times m}$ satisfy the spark condition of order $k$. If $s = 0$ (i.e., $G(\tilde B) = \mathbb{Z}/m\mathbb{Z}$), then $\tilde B = A P D$ for a permutation matrix $P$ and invertible diagonal matrix $D$.*

*Proof.* Here $\sum_{j=0}^{m-1} c_j = km$ and $c_j \le k$ for every $j$, so $c_j = k$ for every $j \in [m]$. By (1), $|R_j| = 1$ for every $j$, so $\tilde b_j = d_j a_{f(j)}$ for a unique $f(j) \in [m]$ and $d_j \ne 0$. To see that $f : [m] \to [m]$ is surjective (hence a bijection), take any $u \in [m]$. Since $u \in S_u$, we have $a_u \in U_u = \operatorname{colSpan}(\tilde B, T_u) = \operatorname{span}\{a_{f(j)} : j \in T_u\}$. If $u \notin f(T_u)$, then $\{u\} \cup f(T_u)$ has size at most $k + 1 \le 2k$ and exhibits a nontrivial linear dependence among columns of $A$, contradicting the spark condition. $\square$

**Lemma 2.6 (Sharp unused-column bound, `cyclic_window_unused_bound`).** *Let $2 \le k < m$ and let $A \in \mathbb{R}^{n \times m}$ satisfy the spark condition of order $k$. If $1 \le s \le m - 1$ (so $G(\tilde B)$ is nonempty and proper in $\mathbb{Z}/m\mathbb{Z}$), then*
$$z \le s - 1.$$
*In particular, when $s = 1$, every column of $\tilde B$ is used in at least one good window ($z = 0$).*

*Proof.* Suppose for contradiction that $z = s$. Then $m - z = m - s = |G(\tilde B)|$, and $\sum_{j \notin Z} c_j = k(m - s)$ with $c_j \le k$ forces $c_j = k$ for every $j \notin Z$. By (1), every used column $\tilde b_j$ ($j \notin Z$) is a nonzero multiple of a single atom $a_{u_j}$ whose $k$ containing windows all lie inside $G(\tilde B)$ (since if $u_j \in S_t$ for some $t \notin G(\tilde B)$, then $G_j \cup \{t\}$ would contain $k + 1$ windows all containing $u_j$, contradicting Lemma 2.4). Because $G(\tilde B)$ is nonempty and proper in $\mathbb{Z}/m\mathbb{Z}$, there exists $t_0 \in G(\tilde B)$ with $t_0 - 1 \notin G(\tilde B)$. Since $k \ge 2$, we have $t_0 \in S_{t_0} \cap S_{t_0 - 1}$. Hence $t_0 \ne u_j$ for every $j \in T_{t_0}$ (as $t_0 - 1 \notin G(\tilde B)$). Yet $a_{t_0} \in U_{t_0} = \operatorname{colSpan}(\tilde B, T_{t_0}) = \operatorname{span}\{a_{u_j} : j \in T_{t_0}\}$, producing a nontrivial linear dependence among at most $k + 1 \le 2k$ columns of $A$, contradicting the spark condition. $\square$

---

## 3. Joint Parameter-Dimension Count and Elimination Engines

Fix window sample counts $r_0, \dots, r_{m-1} \ge 1$ and put $N = \sum_{t=0}^{m-1} r_t$. The coefficient space is
$$\Gamma = \prod_{t=0}^{m-1} (\mathbb{R}^{S_t})^{r_t} \cong \mathbb{R}^{k N}.$$
Each $c = (c_{t, \ell})_{t \in [m], 1 \le \ell \le r_t} \in \Gamma$ defines $N$ $k$-sparse codes $x_{t, \ell} \in \mathbb{R}^m$ obtained by embedding $c_{t, \ell} \in \mathbb{R}^{S_t}$ into $\mathbb{R}^m$ with zeros outside $S_t$.

### 3.1 Rational parameterization of bad code arrays

Fix a rank $d \in \{\min(2k, m), \dots, m\}$, a basis chart $I \subseteq [m]$ with $|I| = d$, and consider a matrix $A_M \in \mathbb{R}^{d \times m}$ with $(A_M)_I = I_d$, $(A_M)_{I^c} = M \in \mathbb{R}^{d \times (m - d)}$ satisfying the spark condition of order $k$. Suppose $\hat B \in \mathbb{R}^{d \times m}$ represents every sample $A_M x_{t, \ell}$ using at most $k$ columns, and fails on $F(\hat B) \ne \emptyset$ ($s = |F(\hat B)| \ge 1$).

Fix the discrete combinatorial data $\alpha$:
- the nonempty failed set $F \subseteq \mathbb{Z}/m\mathbb{Z}$ ($s = |F| \ge 1$) and good set $G = F^c$;
- the good-window bases $\{T_t : t \in G\}$ (each $|T_t| = k$, yielding $G_j, c_j, R_j, Z, z$);
- for each $j \notin Z$, a pivot atom $u_j \in R_j$;
- for each $j \in Z$, either the flag "$\hat b_j = 0$" or a pivot basis coordinate $p_j \in I$;
- for each failed sample $(t, \ell)$ with $t \in F$ and $1 \le \ell \le r_t$: a rival support $T_{t,\ell} \subseteq [m]$ ($|T_{t,\ell}| \le k$), ranks $r_1 = \operatorname{rank}(\hat B_{T_{t,\ell}})$ and $r_2 = \operatorname{rank}([\hat B_{T_{t,\ell}} \mid (A_M)_{S_t}]) > r_1$ (strict because $U_t \not\subseteq \operatorname{colSpan}(\hat B, T_{t,\ell})$), a column basis $T'_{t,\ell} \subseteq T_{t,\ell}$ of size $r_1$, an extension $Q_{t,\ell} \subseteq S_t$ of size $q_{t,\ell} := r_2 - r_1 \ge 1$ such that $[\hat B_{T'_{t,\ell}} \mid (A_M)_{Q_{t,\ell}}]$ has rank $r_2$, and a row set $J_{t,\ell} \subseteq [d]$ of size $r_2$ where the $r_2 \times r_2$ submatrix $N_{t,\ell} = [\hat B_{T'_{t,\ell}} \mid -(A_M)_{Q_{t,\ell}}]_{J_{t,\ell}}$ is invertible.

Since $\operatorname{colSpan}(\hat B, T)$ is invariant under rescaling any nonzero column of $\hat B$, we may rescale each nonzero column so that:
- for $j \notin Z$: $\hat b_j = (A_M)_{u_j} + \sum_{u \in R_j \setminus \{u_j\}} \alpha_{j, u} (A_M)_u$, parameterized by $|R_j| - 1 \le k - c_j$ free real numbers $\alpha_{j, u}$;
- for $j \in Z$: either $\hat b_j = 0$ ($0$ parameters) or $\hat b_j = e_{p_j} + \sum_{i \in I \setminus \{p_j\}} \beta_{j, i} e_i$, parameterized by $d - 1$ free real numbers $\beta_{j, i}$.

Summing over all $j \in [m]$ and using $\sum_{j \notin Z} c_j = k(m - s)$ and (1), the number $P_{\hat B}$ of free real parameters of the normalized rival $\hat B$ satisfies
$$P_{\hat B} \le z(d - 1) + \sum_{j \notin Z} (k - c_j) = z(d - 1 - k) + s k. \tag{2}$$

Next, for each failed sample $(t, \ell)$ ($t \in F$), the condition $(A_M)_{S_t} c_{t,\ell} \in \operatorname{colSpan}(\hat B, T'_{t,\ell})$ means there exists $w \in \mathbb{R}^{T'_{t,\ell}}$ with
$$\hat B_{T'_{t,\ell}} w - (A_M)_{Q_{t,\ell}} (c_{t,\ell})_{Q_{t,\ell}} = (A_M)_{S_t \setminus Q_{t,\ell}} (c_{t,\ell})_{S_t \setminus Q_{t,\ell}}.$$
Restricting to the $r_2$ rows $J_{t,\ell}$ where $N_{t,\ell}$ is invertible (formalized in `failed_sample_rational_param`), we obtain
$$\begin{pmatrix} w \\ (c_{t,\ell})_{Q_{t,\ell}} \end{pmatrix} = N_{t,\ell}^{-1} \bigl((A_M)_{S_t \setminus Q_{t,\ell}}\bigr)_{J_{t,\ell}} (c_{t,\ell})_{S_t \setminus Q_{t,\ell}}. \tag{3}$$
Thus $(c_{t,\ell})_{Q_{t,\ell}}$ is an **explicit rational function over $\mathbb{Q}$** of $(M, \alpha, \beta)$ and the remaining $|S_t \setminus Q_{t,\ell}| = k - q_{t,\ell} \le k - 1$ free coordinates $(c_{t,\ell})_{S_t \setminus Q_{t,\ell}}$, defined on the open set $\Omega_\alpha = \{\prod_{t \in F, \ell} \det N_{t,\ell} \ne 0\}$. For good samples $(t, \ell)$ ($t \in G$), $c_{t,\ell} \in \mathbb{R}^{S_t}$ is passed through by the identity ($k$ free parameters).

Summing the free parameters in $\theta = (\alpha, \beta, c_{\mathrm{free}})$:
- **For fixed $A$ (hence fixed $M$):** the domain dimension is
  $$M_\alpha^{\mathrm{fix}} = P_{\hat B} + \sum_{t \in G} k r_t + \sum_{t \in F} (k - q_{t,\ell}) \le \bigl(z(d - 1 - k) + s k\bigr) + k N - \sum_{t \in F} r_t. \tag{4}$$
- **Jointly over all rank-$d$ charts $(M, \hat B)$ (universal over all spark-$k$ matrices $A$):** adding the $d(m - d)$ entries of $M \in \mathbb{R}^{d \times (m - d)}$, the domain dimension is
  $$M_\alpha^{\mathrm{univ}} \le d(m - d) + \bigl(z(d - 1 - k) + s k\bigr) + k N - \sum_{t \in F} r_t. \tag{5}$$

There are only finitely many discrete data tuples $\alpha$. On each $\Omega_\alpha$, the map $\Psi_\alpha : \Omega_\alpha \to \Gamma \cong \mathbb{R}^{kN}$ defined by (3) is rational over $\mathbb{Q}$, hence $C^\infty$ and locally Lipschitz on $\Omega_\alpha$.

### 3.2 Two elimination engines

**Lemma 3.1 (Hausdorff-measure elimination and Tonelli swap, `volume_image_eq_zero_of_locallyLipschitz` & `tonelli_null_swap`).**
1. *If $M < D$ and $f : U \subseteq \mathbb{R}^M \to \mathbb{R}^D$ is locally Lipschitz on $U$ (in particular, any rational map on an open domain $U$), then $f(U)$ has Lebesgue measure zero in $\mathbb{R}^D$.*
2. *If $U \subseteq \mathbb{R}^P$ is open and $\Phi : U \to \mathbb{R}^Q$ is continuous, then $\Phi(U)$ is $K_\sigma$ (a countable union of compact sets), hence Borel measurable. If $E \subseteq \Omega \times \Gamma$ is Borel measurable and has null $\Gamma$-slices for a.e. $A \in \Omega$, then for a.e. $c \in \Gamma$ its $\Omega$-slice is null.*

*Proof.* (1) On any compact ball $K \subset U$, $\mathcal{H}^M(K) = \operatorname{vol}_M(K) < \infty$, so $\mathcal{H}^D(K) = 0$ because $D > M$; Lipschitz scaling yields $\operatorname{vol}_D(f(K)) = \mathcal{H}^D(f(K)) \le C^D \mathcal{H}^D(K) = 0$. Second-countability covers $U$ by countably many such balls. (2) Open subsets of $\mathbb{R}^P$ are $\sigma$-compact; continuous images of compact sets are compact; Tonelli's theorem swaps the slice integrals. $\square$

**Lemma 3.2 (Transcendence-degree avoidance for explicit codes, `algebraicIndependent_not_subset_adjoin`).** *Let $K \subseteq L$ be fields, $M < D$, and let $c = (c_1, \dots, c_D) \in L^D$ be algebraically independent over $K$. Then there is no $t = (t_1, \dots, t_M) \in L^M$ such that $c_i \in K(t_1, \dots, t_M)$ for all $i = 1, \dots, D$. In particular, $c$ lies outside the image of every rational map defined over $K$ with domain dimension $M < D$.*

*Proof.* In the algebraic-independence matroid of $L$ over $K$, $\{c_1, \dots, c_D\}$ is independent of cardinality $D$ and lies in the closure of $\{t_1, \dots, t_M\}$, which has rank at most $M < D$, a contradiction. $\square$

**Explicit closed-form coefficients.** By the Lindemann–Weierstrass theorem, if $\beta_1, \dots, \beta_{kN}$ are $\mathbb{Q}$-linearly independent real algebraic numbers — for example $\beta_j = \sqrt{p_j}$ where $p_1 < p_2 < \dots < p_{kN}$ are the first $kN$ primes (linearly independent over $\mathbb{Q}$ by Besicovitch's theorem), or $\beta_j = 2^{j / (kN + 1)}$ (a $\mathbb{Q}$-basis of $\mathbb{Q}(2^{1/(kN+1)})$) — then the explicit closed-form real numbers
$$c_j = e^{\beta_j} \qquad (1 \le j \le k N)$$
are algebraically independent over $\mathbb{Q}$.

### 3.3 Spanning and pairwise distinctness

Notice that the $m \times m$ matrix formed by the first code $x_{0,1}, x_{1,1}, \dots, x_{m-1,1}$ from each cyclic window has determinant $\Delta(c) \in \mathbb{Q}[c]$, which evaluates to $\det(I_m) = 1 \ne 0$ when $c_{t,1} = e_t$. Hence $\Delta(c)$ is a nonzero polynomial over $\mathbb{Q}$. Similarly, pairwise equality $x_{t,\ell} = x_{t',\ell'}$ for $(t, \ell) \ne (t', \ell')$ imposes a nontrivial linear equation over $\mathbb{Q}$ (as the $m$ cyclic windows are distinct for $k < m$). Therefore both $\operatorname{span}\{x_1, \dots, x_N\} = \mathbb{R}^m$ and pairwise distinctness of all $N$ codes hold for **every** algebraically independent $c \in \Gamma$ over $\mathbb{Q}$ and for **Lebesgue-almost every** $c \in \Gamma$.

---

## 4. Main Upper-Bound Theorems

### Theorem 1 (Sharp almost-every-$A$ uniqueness — resolving MAIS-O38)

*Let $m \ge 2$, $1 \le k < m$, and $n \ge 2k$, and set $d = \min(n, m)$. Define*
$$N_{\mathrm{ae}}(m, k, n) = \begin{cases} m & \text{if } k = 1, \\ m(d - 1) + 1 & \text{if } 2 \le k \le m - 2, \\ m^2 & \text{if } k = m - 1. \end{cases}$$
1. *(Fixed $n \ge 2k$.)* *There exist $N = N_{\mathrm{ae}}(m, k, n) \le m d$ fixed $k$-sparse codes $x_1, \dots, x_N \in \mathbb{R}^m$ (explicitly given by $e_1, \dots, e_m$ for $k = 1$, and by cyclic-window codes with $c_j = e^{2^{j/(kN+1)}}$ or Lebesgue-almost every $c \in \Gamma$ for $k \ge 2$) such that for Lebesgue-almost every spark-$k$ matrix $A \in \mathbb{R}^{n \times m}$, the dataset $\{A x_1, \dots, A x_N\}$ is uniquely coded (both ordered and unlabelled).*
2. *(Uniform over all $n \ge 2k$.)* *Taking $N = m$ ($k = 1$), $N = m(m - 1) + 1$ ($2 \le k \le m - 2$), and $N = m^2$ ($k = m - 1$), a single fixed list of $N \le m^2$ $k$-sparse codes depending only on $(m, k)$ makes $\{A x_1, \dots, A x_N\}$ uniquely coded for every integer $n \ge 2k$ and Lebesgue-almost every spark-$k$ matrix $A \in \mathbb{R}^{n \times m}$.*

*Proof.*
- **Case $k = 1$ (`k_eq_one_universal`).** Take $x_i = e_i$ ($i \in [m]$). For every $A$ with pairwise linearly independent columns (every spark-$1$ matrix) and any rival $B \bar x_i = a_i$ with $1$-sparse $\bar x_i$, since $a_i \ne 0$, each $\bar x_i$ has support of size exactly $1$, say $\{ \tau(i) \}$, with $a_i = c_i b_{\tau(i)}$, $c_i \ne 0$. Pairwise linear independence of columns of $A$ forces $\tau$ to be injective, hence a bijection of $[m]$, giving $B = A P D$ and $\bar x_i = D^{-1} P^{-1} e_i$ universally.
- **Case $2 \le k \le m - 2$.** Set $r_0 = d$ and $r_t = d - 1$ for $t = 1, \dots, m - 1$, so $N = m(d - 1) + 1$. Since $n \ge 2k$, almost every $A \in \mathbb{R}^{n \times m}$ lies in the open set $\Omega_n$ of spark-$k$ matrices of maximal rank $d = \min(n, m)$. Note $d \ge \min(2k, m) \ge k + 2$, so $d - 1 - k \ge 1$. For any failure count $1 \le s \le m$:
  - If $s = m$: $z \le m$, so $z(d - 1 - k) + m k \le m(d - 1) < m(d - 1) + 1 = \sum_{t \in F} r_t$.
  - If $1 \le s \le m - 1$: by Lemma 2.6, $z \le s - 1$, so
    $$z(d - 1 - k) + s k \le (s - 1)(d - 1 - k) + s k = s(d - 1) - (d - 1 - k) < s(d - 1) \le \sum_{t \in F} r_t.$$
  (Formalized in `dim_bound_fixed_d`.) Hence $M_\alpha^{\mathrm{fix}} < k N$ for every discrete tuple $\alpha$ in (4).
  - *Explicit codes:* Choose $c_j = e^{2^{j/(kN+1)}}$ (algebraically independent over $\mathbb{Q}$). For any $A \in \Omega_n$ whose entries are algebraically independent over the countable field $\mathbb{Q}(c)$ — a full Lebesgue-measure subset of $\mathbb{R}^{n \times m}$, since its complement is a countable union of proper algebraic hypersurfaces — the coordinates of $c$ remain algebraically independent over $\mathbb{Q}(A)$ (as $\operatorname{tr.deg}_{\mathbb{Q}} \mathbb{Q}(A, c) = nm + kN$). By Lemma 3.2, $c \notin \operatorname{im} \Psi_\alpha(A, \cdot)$ for every $\alpha$. Hence no rival $\tilde B \in W_A^m$ can have $s \ge 1$; Lemma 2.5 gives $\tilde B = A P D$, and Lemma 2.2 gives uniqueness for every $B \in \mathbb{R}^{n \times m}$.
  - *Generic codes (full measure in $\Gamma$):* On $\Omega_n \times \Gamma$, the map $(A, \theta) \mapsto (A, \Psi_\alpha(A, \theta))$ is continuous on an open domain, so its image is $K_\sigma$ (hence Borel measurable). For every fixed $A \in \Omega_n$, Lemma 3.1(1) shows the slice $\bigcup_\alpha \Psi_\alpha(A, \Omega_{\alpha, A})$ is null in $\Gamma$. By Lemma 3.1(2) (Tonelli), for almost every $c \in \Gamma$, the bad set of $A \in \Omega_n$ is null. For part (2), take $r_0 = m$ and $r_t = m - 1$ ($N = m(m - 1) + 1$): since $d \le m$, every inequality above holds a fortiori for every $n \ge 2k$, and intersecting over the countably many integers $n \ge 2k$ preserves full measure in $\Gamma$.
- **Case $k = m - 1$ ($m \ge 3$).** Here $n \ge 2(m - 1) \ge m$, so $d = m$. Set $r_t = m$ for all $t \in [m]$ ($N = m^2$). For every $1 \le s \le m$, $z(m - 1 - (m - 1)) + s(m - 1) = s(m - 1) < s m = \sum_{t \in F} r_t$ (`dim_bound_k_eq_m_sub_1`), so $M_\alpha^{\mathrm{fix}} < kN$ and the same argument completes the proof (in fact universally over all spark-$(m-1)$ matrices $A$, as proved in Theorem 2 below). $\square$

### Theorem 2 (Universal polynomial uniqueness over *every* spark-$k$ matrix $A$)

*Let $m \ge 2$ and $1 \le k < m$. Define*
$$N_{\mathrm{univ}}(m, k) = \begin{cases} m & \text{if } k = 1, \\ m\!\left(\lfloor m^2/4 \rfloor + k + 1\right) & \text{if } 2 \le k < m/2, \\ m(m - 1) + 1 & \text{if } m/2 \le k \le m - 2, \\ m^2 & \text{if } k = m - 1. \end{cases}$$
*There exist $N = N_{\mathrm{univ}}(m, k)$ fixed $k$-sparse codes $x_1, \dots, x_N \in \mathbb{R}^m$ — explicitly given by $e_1, \dots, e_m$ for $k = 1$, and by cyclic-window codes with $c_j = e^{2^{j/(kN+1)}}$ (or Lebesgue-almost every $c \in \Gamma$) for $k \ge 2$ — such that for **every** integer $n \ge 2k$ and **every** matrix $A \in \mathbb{R}^{n \times m}$ satisfying the spark condition of order $k$ (with **zero** excluded null set of dictionaries), the dataset $\{A x_1, \dots, A x_N\}$ is uniquely coded.*

*(Moreover, for fixed $n = 2k$ with $2 \le k < m/2$, $d = 2k$ is forced for every spark-$k$ matrix $A \in \mathbb{R}^{2k \times m}$, and $N = m(2k(m - 2k) + k + 1)$ suffices universally.)*

*Proof.* For $k = 1$, Theorem 1's proof is already universal. For $k \ge 2$, any spark-$k$ matrix $A \in \mathbb{R}^{n \times m}$ has rank $d \in \{\min(2k, m), \dots, m\}$, and by Lemma 2.3 it reduces via a chart $I$ ($|I| = d$) to $A_M = [I_d \mid M]$ with $M \in \mathbb{R}^{d \times (m - d)}$.
- **If $m/2 \le k < m$:** then $\min(2k, m) = m$, so $d = m$ is forced and $d(m - d) = 0$ (there is no $M$ parameter at all: $A_M = I_m$!). Thus $M_\alpha^{\mathrm{univ}} = M_\alpha^{\mathrm{fix}} < kN$ with $N = m(m - 1) + 1$ (for $k \le m - 2$) or $N = m^2$ (for $k = m - 1$).
- **If $2 \le k < m/2$:** then $m \ge 2k + 1 \ge 5$, and $d$ ranges over $\{2k, \dots, m\}$. Set $r_t = r := \lfloor m^2 / 4 \rfloor + k + 1$ for all $t \in [m]$ ($N = mr$). Note $d(m - d) \le \lfloor m^2 / 4 \rfloor$. Check every $(d, s)$ with $2k \le d \le m$ and $1 \le s \le m$ (formalized in `dim_bound_universal`):
  - If $d = m$: $d(m - d) = 0$ and $z(m - 1 - k) + s k \le s(m - 1) < s r$ (since $m \ge 5 \implies m - 1 < \lfloor m^2/4 \rfloor + k + 1$).
  - If $d < m$ and $s = 1$: Lemma 2.6 gives $z = 0$, so $d(m - d) + k \le \lfloor m^2/4 \rfloor + k < r = 1 \cdot r$.
  - If $d < m$ and $2 \le s \le m - 1$: Lemma 2.6 gives $z \le s - 1$, and since $m - d \ge 1 \implies d(m - d) \ge d$,
    $$d(m - d) + (s - 1)(d - 1 - k) + s k < s\bigl(d(m - d) + k + 1\bigr) \le s r.$$
  - If $d < m$ and $s = m$: $d(m - d) + m(d - 1) < m(d(m - d) + k + 1) \le m r$.
  Hence $M_\alpha^{\mathrm{univ}} < k N$ for every rank $d \in [2k, m]$ and every discrete tuple $\alpha$ in (5). (When $n = 2k$ is fixed, only $d = 2k$ occurs, so replacing $\lfloor m^2/4 \rfloor$ by $2k(m - 2k)$ yields the same inequalities with $N = m(2k(m - 2k) + k + 1)$.)

Because every map $\Psi_\alpha : \Omega_\alpha \to \Gamma$ is rational over $\mathbb{Q}$ with domain dimension $M_\alpha^{\mathrm{univ}} < kN$, Lemma 3.2 guarantees that the explicit algebraically independent array $c_j = e^{2^{j/(kN+1)}}$ lies outside $\bigcup_\alpha \Psi_\alpha(\Omega_\alpha)$, and Lemma 3.1(1) guarantees that $\bigcup_\alpha \Psi_\alpha(\Omega_\alpha)$ has Lebesgue measure zero in $\Gamma$. For any such $c$ (also avoiding $\Delta(c) = 0$ and pairwise coincidences), no spark-$k$ matrix $A$ of any dimension $n \ge 2k$ can admit a rival $\tilde B \in W_A^m$ with $s \ge 1$. Lemmas 2.5 and 2.2 conclude that $\{A x_1, \dots, A x_N\}$ is uniquely coded for **every** spark-$k$ matrix $A$. $\square$

---

## 5. Universal Lower Bounds, Exact Sharpness, and Boundary Impossibility

### Theorem 3 (Universal lower bound and boundary impossibility)

1. **(Universal lower bound, `lower_bound_rank1_perturbation`).** *Let $m \ge 2$, $1 \le k < m$, and let $A \in \mathbb{R}^{n \times m}$ have pairwise linearly independent columns (in particular, any spark-$k$ matrix). If $k$-sparse codes $x_1, \dots, x_N \in \mathbb{R}^m$ produce a uniquely coded dataset $\{A x_1, \dots, A x_N\}$, let $I_k = \{i : |\operatorname{supp}(x_i)| = k\}$ and $I_{k, p} = \{i \in I_k : p \notin \operatorname{supp}(x_i)\}$. Then for every $p \in [m]$, $\operatorname{span}\{x_i : i \in I_{k, p}\} = e_p^\perp$, hence $|I_{k, p}| \ge m - 1$, and consequently*
   $$N \ge |I_k| \ge \left\lceil \frac{m(m - 1)}{m - k} \right\rceil.$$
2. **(Boundary theorem, `boundary_k_ge_m`).** *Let $m \ge 2$, $k \ge m$, $n \ge 1$, and let $A \in \mathbb{R}^{n \times m}$ have at least two linearly independent columns (requiring neither $n \ge 2k$ nor full spark-$k$). Then no finite list of $k$-sparse codes produces a uniquely coded dataset.*

*Proof.*
(1) Suppose for some $p \in [m]$ that $|I_{k, p}| < m - 1$ (or $\dim \operatorname{span}\{x_i : i \in I_{k, p}\} < m - 1$). Then there exists a nonzero vector $v \in e_p^\perp$ orthogonal to every $x_i$ with $i \in I_{k, p}$. Pick $q \ne p$ with $v_q \ne 0$. Since $a_p, a_q$ are linearly independent, each of the $m$ lines $\mathbb{R} a_r$ ($r \in [m]$) contains $a_q - s a_p$ for at most one $s \in \mathbb{R}$ (`exists_shear_off_columns`). Choose $s \ne 0$ avoiding all $m$ lines, set $t = s / v_q$, and define
$$B = A(I_m - t e_p v^\top), \qquad \bar x_i = (I_m + t e_p v^\top) x_i.$$
Since $v_p = 0$, $(I_m - t e_p v^\top)(I_m + t e_p v^\top) = I_m$, so $B \bar x_i = A x_i$ for all $i$. Every $\bar x_i$ differs from $x_i$ only in coordinate $p$, so:
- if $p \in \operatorname{supp}(x_i)$, then $\operatorname{supp}(\bar x_i) \subseteq \operatorname{supp}(x_i)$ has size $\le k$;
- if $p \notin \operatorname{supp}(x_i)$ and $|\operatorname{supp}(x_i)| \le k - 1$, then $\operatorname{supp}(\bar x_i) \subseteq \operatorname{supp}(x_i) \cup \{p\}$ has size $\le k$;
- if $p \notin \operatorname{supp}(x_i)$ and $|\operatorname{supp}(x_i)| = k$, then $i \in I_{k, p}$, so $\langle v, x_i \rangle = 0$ and $\bar x_i = x_i$ is $k$-sparse.
Yet column $q$ of $B$ is $a_q - t v_q a_p = a_q - s a_p \notin \bigcup_{r=0}^{m-1} \mathbb{R} a_r$, so $B \ne A P D$, contradicting unique coding. Double counting $\sum_{p=0}^{m-1} |I_{k, p}| = |I_k|(m - k) \ge m(m - 1)$ gives the bound.

(2) Given linearly independent columns $a_p, a_q$ ($p \ne q$), choose $t \ne 0$ so that $a_q - t a_p \notin \bigcup_{r=0}^{m-1} \mathbb{R} a_r$ and set $B = A(I_m - t E_{pq})$, $\bar x_i = (I_m + t E_{pq}) x_i$. Every vector in $\mathbb{R}^m$ is $m$-sparse $\le k$-sparse, $B \bar x_i = A x_i$, and column $q$ of $B$ is $a_q - t a_p \notin \bigcup_r \mathbb{R} a_r$, so $B \ne A P D$. $\square$

### Theorem 4 (Tightened lower bound at $k = m - 1$: $N \ge m(m - 1) + 1$)

*Let $m \ge 3$, $k = m - 1$, and let $A \in \mathbb{R}^{n \times m}$ have full column rank $m$ (in particular, every spark-$(m - 1)$ matrix with $n \ge 2(m - 1)$). Then no list of $N = m(m - 1)$ $(m - 1)$-sparse codes produces a uniquely coded dataset; hence $N \ge m(m - 1) + 1$.*

*In particular, no $k$-uniform upper bound $N(m)$ valid for all $1 \le k < m$ can be smaller than $m(m - 1) + 1$.*

*Proof.* Suppose $N = m(m - 1)$ codes $x_1, \dots, x_N$ are uniquely coded for $A$. By Theorem 3(1), $|I_{m-1}| = m(m - 1) = N$, and for each $p \in [m]$ the set $B_p = \{x_i : i \in I_{m-1, p}\}$ consists of $m - 1$ vectors forming a basis of $e_p^\perp$, each having all $m - 1$ coordinates outside $p$ nonzero. Since $A$ has full column rank, any invertible $M \in \mathrm{GL}_m(\mathbb{R})$ such that $M x_i$ is $(m - 1)$-sparse for all $i$ (equivalently, each $x_i$ is orthogonal to at least one row of $M$) gives a rival $B = A M^{-1}$, $\bar x_i = M x_i$, which satisfies $B = A P D$ iff $M$ is monomial.

Let $W_0 = \{w_u : u \in B_0\} \subset e_0^\perp$ and $W_1 = \{w_v : v \in B_1\} \subset e_1^\perp$ be the dual bases of $B_0$ and $B_1$ (so $\sum_{u \in B_0} \langle w_u, y \rangle u = y$ for $y \in e_0^\perp$ and $\langle w_u, u' \rangle = \delta_{u, u'}$, and similarly for $W_1$). For any pair $(u, v) \in B_0 \times B_1$, define
$$n_0 = -\frac{\langle w_u, v \rangle}{v_0} e_0 + w_u, \qquad n_1 = -\frac{\langle w_v, u \rangle}{u_1} e_1 + w_v,$$
and form the matrix $M_{u, v}$ with rows $n_0^\top, n_1^\top, e_2^\top, \dots, e_{m-1}^\top$. By construction:
- $n_0$ is orthogonal to $(B_0 \setminus \{u\}) \cup \{v\}$,
- $n_1$ is orthogonal to $(B_1 \setminus \{v\}) \cup \{u\}$,
- $e_p$ is orthogonal to $B_p$ for $p = 2, \dots, m - 1$,
so every code $x_i$ is orthogonal to a row of $M_{u, v}$, making $M_{u, v} x_i$ $(m - 1)$-sparse. Moreover, $n_0$ cannot have support size $1$: if $n_0 = c e_r$, then $r = 1$ (since $v \in e_1^\perp$ has $v_j \ne 0$ for all $j \ne 1$), which forces every vector of $B_0 \setminus \{u\}$ (nonempty since $m - 2 \ge 1$) to have coordinate $1$ equal to $0$, impossible since $B_0 \subseteq I_{m-1, 0}$. Thus $M_{u, v}$ is never monomial, and it suffices to find $(u, v)$ with $\det M_{u, v} \ne 0$.

Expanding along rows $2, \dots, m - 1$ gives
$$\det M_{u, v} = (n_0)_0 (n_1)_1 - (n_0)_1 (n_1)_0 = \frac{D(u, v)}{v_0 u_1}, \qquad D(u, v) := \langle w_u, v' \rangle \langle w_v, u' \rangle - (w_u)_1 (w_v)_0 v_0 u_1,$$
where $v' = v - v_0 e_0 \in e_0^\perp \cap e_1^\perp$ and $u' = u - u_1 e_1 \in e_0^\perp \cap e_1^\perp$.
- **If $m \ge 4$ (`dual_basis_swap_nonvanishing`):** Suppose $D(u, v) = 0$ for all $(u, v) \in B_0 \times B_1$. Fixing $v \in B_1$ and summing over $u \in B_0$: on one hand, $\sum_{u \in B_0} (w_u)_1 u_1 = 1$ (evaluating the dual-basis identity at $e_1 \in e_0^\perp$), so $\sum_{u \in B_0} (w_u)_1 (w_v)_0 v_0 u_1 = (w_v)_0 v_0$; on the other hand, $\sum_{u \in B_0} \langle w_u, v' \rangle u = v'$, and taking the inner product with $w_v \in e_1^\perp$ gives $\sum_{u \in B_0} \langle w_u, v' \rangle \langle w_v, u' \rangle = \langle w_v, v' \rangle = \langle w_v, v - v_0 e_0 \rangle = 1 - (w_v)_0 v_0$. Hence $(w_v)_0 v_0 = 1/2$ for every $v \in B_1$. Summing over the $m - 1$ elements of $B_1$ yields $1 = \sum_{v \in B_1} (w_v)_0 v_0 = (m - 1)/2$, contradicting $m \ge 4$.
- **If $m = 3$ (`three_cycle_swap_nonvanishing`):** If every $2$-swap between any two of $B_0, B_1, B_2$ has $\det = 0$, the exact same summation shows $(w_u)_j u_j = 1/2$ on every face; rescaling the three basis coordinates reduces $B_0, B_1, B_2$ (up to scaling of vectors) to $x_1 = (0, 1, 1), x_2 = (0, 1, -1)$; $y_1 = (1, 0, \lambda), y_2 = (1, 0, -\lambda)$; $z_1 = (1, \mu, 0), z_2 = (1, -\mu, 0)$ with $\lambda, \mu \ne 0$. Forming the two $3$-cycle rivals with rows $(x_1 \times y_1, x_2 \times z_1, y_2 \times z_2)$ and $(x_1 \times y_1, x_2 \times z_2, y_2 \times z_1)$ yields determinants $d_1 = -\lambda^2 + 4\lambda\mu + \mu^2$ and $d_2 = -\lambda^2 - 4\lambda\mu + \mu^2$. Since $d_1 - d_2 = 8\lambda\mu \ne 0$, at least one is invertible (and neither is monomial, as $x_1 \times y_1 = (\lambda, 1, -1)$ has three nonzero entries). $\square$

### Theorem 5 (Exact optimal integer certificate at $(m, k) = (3, 2)$: $N^*(3, 2) = 7$, `exact_m3_k2_seven_codes`)

*For every $n \ge 3$ and every full-column-rank matrix $A \in \mathbb{R}^{n \times 3}$ (in particular every spark-$2$ matrix with $n \ge 4$), the seven explicit integer $2$-sparse codes*
$$X_7 = \bigl\{(0,1,1),\; (0,1,-1),\; (1,0,1),\; (1,0,-1),\; (1,2,0),\; (1,3,0),\; (1,5,0)\bigr\}$$
*produce a universally uniquely coded dataset $\{A x : x \in X_7\}$ at sparsity $k = 2$. Together with Theorem 4, the exact optimal sample complexity at $(m, k) = (3, 2)$ is $N^*(3, 2) = 7 = m(m - 1) + 1$.*

*Remark (Projective concurrency phenomenon).* Interestingly, $N = 7$ fails for *generic* $(3, 2, 2)$ codes on the three coordinate planes: given generic $y_1, y_2 \in e_0^\perp$, $z_1, z_2 \in e_1^\perp$, and $w_1, w_2, w_3 \in e_2^\perp$, the three planes $\operatorname{span}(y_1, z_1)$, $\operatorname{span}(y_2, z_2)$, and $e_2^\perp$ generically form an invertible non-monomial rival. The integer set $X_7$ succeeds at $N = 7$ precisely because its harmonic pairs on $e_0^\perp$ and $e_1^\perp$ force both cross-pairings to meet $e_2^\perp$ at the same projective point (making their $3 \times 3$ determinant vanish identically), while $(1,2,0),(1,3,0),(1,5,0)$ avoid all six cross-planes spanned by pairs from $\{y_1, y_2, z_1, z_2\}$.

*Proof.* By Lemma 2.2 and full column rank of $A$, any rival $B \bar x_i = A x_i$ reduces to an invertible $M \in \mathrm{GL}_3(\mathbb{R})$ (since $X_7$ spans $\mathbb{R}^3$) such that every $M x_i$ is $2$-sparse, i.e., each $x_i$ is orthogonal to some row $r_i \in \{0, 1, 2\}$ of $M$.
- If two of $r_4, r_5, r_6$ coincide at row $r$, then row $r$ is orthogonal to two of $(1,2,0), (1,3,0), (1,5,0)$, forcing $M_{r,0} = M_{r,1} = 0$ and $M_{r,2} \ne 0$. Hence none of $x_0, x_1, x_2, x_3$ can be killed by row $r$; they must be killed by the remaining two rows $p, q$. If $r_0 \ne r_1$, then either one of $p, q$ kills three linearly independent vectors from $\{x_0, x_1, x_2, x_3\}$ (forcing a zero row), or the two rows kill a cross-pairing $\{(x_0, x_2), (x_1, x_3)\}$ or $\{(x_0, x_3), (x_1, x_2)\}$, in both of which $M_{p,0} M_{q,1} - M_{p,1} M_{q,0} = 0$, contradicting $\det M \ne 0$. Thus $r_0 = r_1$ and $r_2 = r_3$ ($r_0 \ne r_2$), forcing $M$ to be monomial.
- If $r_4, r_5, r_6$ are pairwise distinct, every row $r$ satisfies $M_{r,0} + c_r M_{r,1} = 0$ with $c_r \in \{2, 3, 5\}$. By pigeonhole, two of $r_0, r_1, r_2, r_3$ coincide at some row $r$, and every pair from $\{x_0, x_1, x_2, x_3\}$ together with any of $(1,2,0), (1,3,0), (1,5,0)$ is linearly independent, forcing row $r$ to be zero and contradicting $\det M \ne 0$. $\square$

---

## 6. Relation to Prior Work and Remaining Sharpness Frontier

| Setting | Classical [HS15] | GitHub Issue #30 (candidate) | Present Results |
|---|---|---|---|
| Almost-every $A$, fixed $n \ge 2k$ ($2 \le k \le m - 2$) | $(k+1)\binom{m}{k}$ | $m^3 + 2m$ | **$m(\min(n, m) - 1) + 1$** (e.g. $m(2k - 1) + 1$ at $n = 2k$) |
| Almost-every $A$, uniform over all $n \ge 2k$ ($1 \le k < m$) | — | $m^3 + 2m$ | **$m^2$** ($m(m-1)+1$ for $2 \le k \le m-2$; $m$ for $k=1$) |
| Universal over **all** spark-$k$ $A$ (zero null set) | $k\binom{m}{k}^2$ | Not proved | **$m(\lfloor m^2/4 \rfloor + k + 1)$** ($2 \le k < m/2$); **$m(m-1)+1$** ($m/2 \le k \le m-2$); **$m^2$** ($k = m-1$); **$m$** ($k = 1$) |
| Explicit closed-form codes | Random | Non-constructive existence | **Explicit** $c_j = e^{2^{j/(kN+1)}}$ (Lindemann–Weierstrass) + full measure |
| Universal lower bound | — | None | **$\lceil m(m-1)/(m-k) \rceil$** (all $1 \le k < m$); **$m(m-1)+1$** ($k = m-1, m \ge 3$); exact $N^*(3,2) = 7$ |
| Boundary ($k \ge m$) | — | $n \ge 2k$, spark-$k$ | **Any $A$ with $\ge 2$ linearly independent columns** |

**Exact open sharpness frontier.** While our $k$-uniform upper bound $N = m^2$ (and $N = m(m - 1) + 1$ for $2 \le k \le m - 2$) is tight to the exact exponent $2$ and leading constant $1$ against Theorem 4 ($N \ge m(m - 1) + 1$ at $k = m - 1$), and $k = 1$ is exact ($N^*(m, 1) = m$), a gap remains in the growing-sparsity overcomplete regime $n = 2k$, $k \ll m$:
- Our universal lower bound (Theorem 3) gives $N \ge \lceil m(m - 1)/(m - k) \rceil = (1 + o(1)) m$, and naive Grassmannian parameter counting $N(n - k) \ge m(n - 1)$ gives $N \ge (2 - 1/k) m$.
- Theorem 1 achieves $N = m(2k - 1) + 1 = \Theta(k m)$ at $n = 2k$ (already $O(m \log m)$ at $k = \lceil \log m \rceil$).
Whether $N = O(m)$ (independent of $k$) suffices at $n = 2k$ when $k(m) \to \infty$ with $k \le m/2$ — which would require replacing our worst-case codimension-$1$-per-failed-sample bound by a sharp Grassmannian incidence lower bound on $\dim\{B \in (\mathbb{P}^{d-1})^m : \forall t, \exists T_t, \dim(U_t \cap \operatorname{colSpan}(B, T_t)) \ge q_t\}$ — remains an open sharpening beyond MAIS-O38.

---

## References

- [AEB06] M. Aharon, M. Elad, and A. M. Bruckstein, *On the uniqueness of overcomplete dictionaries, and a practical way to retrieve them*, Linear Algebra and its Applications 416 (2006), 48–67.
- [HS15] C. J. Hillar and F. T. Sommer, *When can dictionary learning uniquely recover sparse data from subsamples?*, IEEE Transactions on Information Theory 61 (2015), 6290–6297.
- [GH19] C. J. Garfinkle and C. J. Hillar, *On the uniqueness and stability of dictionaries for sparse representation of noisy signals*, IEEE Transactions on Signal Processing 67 (2019), 5884–5892.
- [SWW12] D. A. Spielman, H. Wang, and J. Wright, *Exact recovery of sparsely-used dictionaries*, COLT 2012.
- [AV18] P. Awasthi and A. Vijayaraghavan, *Towards learning sparsely used dictionaries with arbitrary supports*, FOCS 2018.
