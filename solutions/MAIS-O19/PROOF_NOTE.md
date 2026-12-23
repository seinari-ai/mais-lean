# Two exponents suffice for polynomially bounded Gödel–Löb logic

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Problem.** [MAIS-O19](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O19.md), [Agenda A1, Conjecture 5.3](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/agendas/A1/MAIS-A1.tex#L463).

**Answer: yes.** Take a positive integer $d$ such that the certified polynomial expansion bound is eventually at most $m^d$ provably in $S$; one plus its degree works. Give every negative box exponent $1$ and every positive box exponent

$$t=d(d+2)+2.$$

This schedule works simultaneously for all GL theorems. A size estimate on the diagonal lemma is unnecessary. We use A1's uniform free-variable versions of the derivability conditions throughout. As usual, take implication and falsity as Boolean primitives, or use the ordinary polarity rules for negation, conjunction and disjunction. Expand abbreviations such as biconditionals before numbering occurrences. Boxes preserve polarity; the antecedent of an implication reverses it.

The difficulty with induction on a modal proof is that two translations of the cut formula at modus ponens can face the wrong way. Instead, close a finite set of box facts under three rules. One internal Löb step handles an entire closure at once.

## 1. Arithmetic bookkeeping

Write $S\vdash_* P$ for $S\vdash\forall k>K\,P(k)$ for some standard $K$, and write $B_iP$ for the assertion that $P(\bar k)$ has an $S$-proof of at most $k^i$ symbols. All exponents below are fixed positive integers. We need the following operations:

* **Enlarge.** $B_iP\to B_jP$ for $i\le j$.
* **Notice.** $B_iP\to B_{di}B_iP$.
* **Combine.** If $S\vdash_* (P_1\land\dots\land P_r)\to Z$, then $S\vdash_* (B_iP_1\land\dots\land B_iP_r)\to B_{i+1}Z$, also for $r=0$.

All displayed implications are tail theorems. Enlarge is monotonicity; Notice is uniform bounded inner necessitation followed by the certified bound. For Combine, curry the fixed implication, specialize its guarded universal theorem, discharge the fixed threshold guard, and apply implication distribution $r$ times. The cost is $r k^i+O(\operatorname{polylog}(k+2))\le k^{i+1}$ eventually. Here $r$, the realization, and the universal proof are fixed before $k$ varies. The specialization bound is A1's quantifier distribution. For clarity, the guard $\bar k>\bar K$ has uniformly short proofs in binary arithmetic: strip the last fixed $b$ digits with $2^b>K$, prove the remaining positive prefix at least one by induction down its binary construction, then append the $b$ digits. This uses linearly many fixed arithmetic steps in the digit count, each with at most polynomially many symbols in that count. The proof construction and length bound are verified by digit induction in PA. This explains why a tail theorem, rather than an unguarded theorem, suffices for Combine. No external comparison of arbitrary budget terms is needed.

Here is the precise internal step used below. Set $x=d+2$, $a=dx+1$, so $t=a+1$. For every fixed one-parameter formula $D$,

$$ S\vdash_* B_{d+1}(B_aD\to D)\to B_a D. \tag{1} $$

Indeed, take a parametric fixed point $Y\leftrightarrow (B_xY\to D)$. In the ordinary diagonal construction one puts the code of the self-substituted formula into the primitive recursive operation substituting the numeral for $k$; thus the box is on the instance $Y(\bar k)$. From $B_xY$, Notice gives $B_{dx}B_xY$ and Enlarge gives $B_{dx}Y$. Combine using the forward fixed-point implication gives $B_aD$. Consequently $(B_aD\to D)\to Y$ holds on a tail by the reverse fixed-point implication. Combine at exponent $d+1$ gives $B_{d+1}(B_aD\to D)\to B_xY$, proving (1).

## 2. A Boolean closure lemma

A **theory of box contents** here means a set $T$ of ordinary modal formulas satisfying these rules:

1. $\mathrm{GL}\vdash P$ implies $P\in T$.
2. $P\to Q\in T$ and $P\in T$ imply $Q\in T$.
3. $\Box P\to P\in T$ implies $P\in T$.

Let $[P]_{v,T}$ evaluate the Boolean shell of $P$ with propositional valuation $v$ and with $[\Box Q]_{v,T}$ equal to the assertion $Q\in T$. Every GL theorem is true under this evaluation: the distribution axiom is rule 2, the Löb axiom is rule 3, necessitation uses rule 1, and the Boolean steps are ordinary truth tables.

Crucially,

$$T_v=\{P\in T:[P]_{v,T}\}\quad\text{also satisfies rules 1–3.}$$

For rule 1 use the preceding soundness observation, and for rule 2 use Boolean modus ponens. For rule 3, if $\Box P\to P\in T_v$, rule 3 in $T$ first gives $P\in T$. Now $[\Box P]_{v,T}$ is true, so $[P]_{v,T}$ is true as well.

Write $F(G)$ for the intersection of all such theories containing $G$. It is itself such a theory (the family includes the set of all formulas). For $G\subseteq H$ we obtain

$$\bigl(\forall Q\in G,\ [Q]_{v,F(H)}\bigr)\quad\Longrightarrow\quad
  \forall P\in F(G),\ [P]_{v,F(H)}. \tag{2}$$

Indeed $F(H)_v$ then contains $G$. This argument needs neither modal completeness nor a decision procedure for $F$.

## 3. The simultaneous argument

Fix a GL theorem $R$ and a realization of its atoms by arithmetic formulas in $k$. Let $U$ be the finite set of all contents of boxes occurring in $R$, including nested ones. Every box in any $P\in U$ therefore has its content in $U$.

Write $P^+,P^-$ for the translations starting at positive and negative polarity. Both use the given atoms and preserve falsity. For implication, $(P\to Q)^\pm=P^\mp\to Q^\pm$. For boxes put

$$(\Box P)^-=B_1P^-=:s_P,\qquad (\Box P)^+=B_tP^+=:w_P.$$

Here $s$ and $w$ name the strong and weak box assertions. For any $T$ and any Boolean valuation of the arithmetic formulas, take $v$ from the realized atoms. If $s_Q\Rightarrow Q\in T\Rightarrow w_Q$ for all box contents of $P$, then

$$P^-\ \Longrightarrow\ [P]_{v,T}\ \Longrightarrow\ P^+. \tag{3}$$

This is structural induction; implication uses the two directions in reverse order for its antecedent. The interpretation of $[P]$ is a finite Boolean expression in realized atoms and fixed truth values for boxes.

We claim, for each $G\subseteq U$,

$$ S\vdash_* \left(\bigwedge_{Q\in G}s_Q\right)\to
       \bigwedge_{P\in U\cap F(G)} w_P. \tag{4}$$

Induct downwards by inclusion, assuming (4) for all strict supersets in $U$. Put

$$D=\bigwedge_{P\in U\cap F(G)}P^+.$$

We first establish the tail implication

$$\left(\bigwedge_{Q\in G}(Q^-\land s_Q)\right)\to (B_aD\to D). \tag{5}$$

Assume its antecedent and $B_aD$. Split into the finitely many cases for $H=\{Q\in U:s_Q\}$, so $H\supseteq G$. In each case $w_P$ holds for every $P\in U\cap F(H)$:

* For $H\supsetneq G$, this follows from (4) for $H$.
* For $H=G$, project the conjunction $D$ from $B_aD$ by Combine, using $t=a+1$.

Thus (3) applies with $T=F(H)$ to every $P\in U$: true $s_Q$ puts $Q$ in $H\subseteq F(H)$, and the other direction was just verified. The premises $Q^-$ give $[Q]_{v,F(H)}$ for all $Q\in G$. By (2), $[P]_{v,F(H)}$ holds for every $P\in F(G)$. For $P\in U\cap F(G)$, (3) gives $P^+$. This proves (5). All these Boolean case splits give actual tail proofs: take the maximum of finitely many previous thresholds, then use a propositional tautology with the indicated arithmetic substitutions. Membership in the finitely many sets $U\cap F(H)$ indexes the proof externally; $S$ need not decide membership.

Now assume the antecedent of (4). For each $Q\in G$, Enlarge gives $B_dQ^-$ and Notice gives $B_ds_Q$. Apply Combine to (5) at exponent $d$, obtaining $B_{d+1}(B_aD\to D)$. By (1) we have $B_aD$; projecting its conjuncts gives (4). This also covers the empty conjunction and the initial induction case $G=U$.

Finally split on $G=\{Q\in U:s_Q\}$. By (4), (3) applies to $R$ with $T=F(G)$. The Boolean closure lemma gives $[R]_{v,F(G)}$ because $\mathrm{GL}\vdash R$. Hence $S\vdash_* R^+$, as required. The exponents were chosen before either the theorem or its realization.

## Verification and scope

[`TwoBudgets.lean`](TwoBudgets.lean) proves the Hilbert-logic argument and the arithmetic reduction, including (1) and (4), for an abstract calculus with the displayed operations. To interpret its `sat`, take the sentences in a language with a fresh constant $k$ and the complete consistent extensions of $S+\{k>\bar n:n\in\mathbb N\}$. Truth in all these extensions is exactly tail provability by the deduction theorem, finite use of axioms and the Lindenbaum lemma. The box operation acts on syntax, not on equivalence classes of sentences. The arithmetic justification of `glue`, `notice` and `fixed` is in §1; the Lean file takes those as interface fields. It does not formalize an arithmetic proof checker. The standard source for the length bookkeeping is A. Critch, [*A parametric, resource-bounded generalization of Löb's theorem, and a robust cooperation criterion for open-source game theory*](https://arxiv.org/abs/1602.04184), with the internal certificate conventions of A1.
