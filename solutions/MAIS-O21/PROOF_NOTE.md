# MAIS-O21: rounding proof lengths defeats exact agreement

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Result.** The counterexample alternative of [Problem 8.1](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O21.md) holds for exact agreement at a translated budget. Two presentations of PA simulate one another with at most quadratic growth in written length. For every sentence translation accompanied by a polynomial proof simulation, **every** map of budgets fails to give exact agreement, even on standard inputs.

What can a change of proof-file format do? Round every file length up to one of

```math
R,\quad R^2,\quad R^4,\quad R^8,\quad R^{16},\quad\ldots
```

for a fixed integer $R\ge 2$. The next length is the square of the previous one. Polynomial simulation allows this. Exact agreement would have to fit all the source's changes of answer into the gaps between those lengths.

## The quantifiers

Write $B_S(P,k)$ for existence of an $S$-proof of sentence $P$ with at most $k$ written symbols. The agreement tested here is

```math
B_S(P,k)\quad\Longleftrightarrow\quad B_T(f(P),q(k))\qquad\text{for every }P,k. \tag{1}
```

The sentence translation is fixed independently of the budget; the translated budget is common to the sentences. Neither map needs to be injective or monotone. This is the standard-input consequence of exact internal agreement with the source predicate. A pair of implications that inflate the budget *in the direction of each implication* is a different requirement. The example satisfies those implications.

## Many changes of answer in the source

Take $S$ to be the agenda's binary-numeral PA with abbreviations, or its conservative extension by a record for the equality theorem $t=t$ with a closed binary numeral $t$ written out. The record can be replaced by a fixed proof of reflexivity instantiated at $t$, with length linear in the numeral length. Let $b\ge 2$ be the size of the resulting file alphabet. Each file has one conclusion, even if its abbreviations expand enormously.

For $k\ge 1$, there are fewer than $b^{k+1}$ files of length at most $k$. Yet one can choose more than $b^{k+1}$ distinct equalities of the displayed form with proofs of length at most $Rk$, for a single integer $R\ge 2$. Indeed, take numerals starting in 1 followed by $d(k+1)$ bits, with $2^d>b$. The proof length bound follows from the fixed linear cost. Choose $R$ this large once and for all.

By counting, for each $i\ge 0$ some sentence $P_i$ satisfies

```math
B_S(P_i,R^{i+1})\quad\text{and}\quad \neg B_S(P_i,R^i). \tag{2}
```

This argument counts files, never expanded lines.

## The target checker

Use the same formulas, the same inference rules, and a fresh padding symbol. Accept a file in $T$ if its length is $L_j=R^{2^j}$ for some $j\ge0$ and stripping its trailing padding gives an $S$-proof. Zero padding is allowed. This is a primitive recursive checker. The conclusion is that of the stripped file. In particular PA, binary numerals and the abbreviation rule are preserved, as required by the efficiency definition in [A1, §2](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/agendas/A1/MAIS-A1.tex#L83-L105).

Stripping is linear. Padding a file of length $k$ to the first permissible length takes at most $R+k^2$ output symbols: either the first length suffices or the preceding length is less than $k$. Both translations run in polynomial time and preserve the conclusion literally. PA can prove the two simulations by the same finite-string operations and induction on successive lengths. On standard inputs,

```math
B_T(A,t)\quad\Longleftrightarrow\quad
\exists j\;[L_j\le t\ \land\ B_S(A,L_j)]. \tag{3}
```

## Agreement forces too many levels

First suppose $q$ is polynomially bounded and (1) holds. For each $i$ let $j_i$ be the **least** target level at which $f(P_i)$ has a proof. By (1) and (2),

```math
q(R^i)< L_{j_i}\le q(R^{i+1}).
```

Thus $j_{i+1}>j_i$, whence $j_i\ge i$ and

```math
R^{2^i}\le q(R^{i+1}).
```

A bound $q(k)\le c k^d$ for positive $k$ gives $2^i\le \log_R c+d(i+1)$, impossible for large $i$.

Now allow **any** $q$. If the proof translation for $f$ costs at most a polynomial $p(k)$, replace $q(k)$ by $\min(q(k),p(k))$. Every yes answer survives by simulation and (1); every no answer survives by monotonicity in the target budget. This reduces to the contradiction just proved.

A failed instance involves two standard finite proof searches. With the ordinary file predicates PA verifies their opposite outcomes by finite computation, including the negative test by enumeration. Consistency therefore rules out even an arbitrarily long PA proof of that instance of agreement. The same conclusion holds when the source test is represented by a translation faithful on these closed tests.

## What still transfers

The two systems in this example can transport the unbounded reflection argument. For this particular padding rule PA proves $\forall y\,(\mathrm{Prov}_S(y)\leftrightarrow\mathrm{Prov}_T(y))$ by stripping and padding. To transfer a proof of $\Box_S P\to P$, specialize this fixed lemma at the very quotation already present in the proof and compose implications. With the agenda's string abbreviations the occurrence of the quotation and of $P$ can be reused with polynomial cost in the written proof size: a substring of an expanded straight-line expression is represented by the two boundary paths and intervening whole subexpressions, retaining the old definitions. There are at most as many levels as definitions, each with at most the file length in symbols. Append the resulting records before applying the target padding rule. The same construction works in the other direction.

Hence a reflection proof of length $k$ transfers in polynomial length $q_0(k)$, with $P$ unchanged. Applying the target's defining bound and translating its conclusion proof back costs at most $p_0(F_T(q_0(k),n))$ for a polynomial $p_0$; the reverse direction works likewise. The example distinguishes exact agreement of bounded tests from the weaker comparison of the two functions $F$.
