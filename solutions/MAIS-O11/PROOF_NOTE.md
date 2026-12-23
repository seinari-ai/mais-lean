# A reflection axiom with a self-checking admission rule

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**[MAIS-O11](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O11.md), part 1.** There is an efficient proof system $S$ in the language of arithmetic and a sequence $P_i$ such that

$$\ell_S(\Box_S P_i\to P_i)=O(\log(i+2)),\qquad
\ell_S(P_i)>(i+1)^2,\qquad |P_i|=O(\log(i+2)).$$

The reflection lengths tend to infinity. The construction uses the latitude in part 1 to choose the recursively axiomatized extension and its proof checker. Its advantage concerns file length; the checker does a large finite search.

**Part 2.** In the fixed binary PA calculus the answer is polynomial: $F_{\mathsf{PA}_{\rm bin}}(k,n)\le C(k+n)^c$ for fixed $C,c$. The [proof of part 2](POLYNOMIAL.md) certifies a compressed file at its explicit conclusion, then specializes a uniform arithmetic form of Löb’s theorem. This argument uses the default checker from [MAIS-O10](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/open-problems/MAIS-O10.md). The extra axiom rule below belongs to part 1.

## 1. The two proof systems

Start with an ordinary sound Hilbert presentation of PA with binary numerals and charged, acyclic abbreviations over a finite alphabet. Use the same grammar for two extensions. In each, permit one further record, a special axiom with a written binary index $i$ and the formula $H_i$. Check that the formula is the required instance. The **full** calculus $T$ accepts all such axioms. The **active** calculus $S$ accepts the record at $i$ when the following finite check succeeds:

$$G(i):\quad\text{there is no }T\text{-proof of }P_i\text{ of length at most }L(i)=(i+1)^2.$$

Choose $P_i$ and $H_i$ so that $P_i$ expresses $G(i)$, and

$$H_i\quad\text{is literally}\quad (\exists m\,\mathrm{Bew}_S(m,\overline{\#P_i}))\to P_i.$$

In particular the box in the **full** calculus's extra axioms also names the **active** checker. The full checker tests syntax, without performing $G$. Each file has the same length with either checker.

Here are explicit details of simultaneous self-reference. For a number $u$ coding a pair of formula templates, let $p_u(i)$ be the result of plugging $\bar u,\bar i$ into the first template. Let $b_u(m,y)$ be the second template with its first argument fixed to $\bar u$ and the other two slots left free. Fix harmless default templates for invalid codes, and a capture-free convention for the designated variables. Construct strings

$$h_u(i)=(\exists m\,b_u(m,\overline{\#p_u(i)}))\to p_u(i).$$

All of this is manipulation of syntax. Define $T_u$ by accepting the extra records with these strings, define $G_u(i)$ by scanning finite files for a $T_u$-proof of $p_u(i)$ within $L(i)$, and define $S_u$ by checking each special record against $G_u$. In this order the operations are primitive recursive. In particular, none invokes an evaluator for the arithmetic assertions in the records.

Now let $P(u,i)$ represent the test $G_u(i)$ and let $B(u,m,y)$ be a $\Delta_1$ formula representing the test that $m$ is an $S_u$ proof with conclusion code $y$. Use the standard computation-graph representations of the specified algorithms, retaining the index argument syntactically. Take $e$ to be the code of the pair $(P,B)$. Set $P_i=p_e(i)$, $H_i=h_e(i)$, $T=T_e$, $S=S_e$, $\mathrm{Bew}_S=B(\bar e,\cdot,\cdot)$. This gives both requirements with the actual checker and ordinary numeral quotation. No fixed point of a numerical length function is involved.

## 2. Why every check succeeds

1. **$S$ is sound in the standard natural numbers.** Every extra axiom it accepts has a true consequent $P_i$ by the check, hence is true irrespective of its antecedent. Apply ordinary logical soundness.
2. **$T$ is sound.** For every $i$, if the antecedent of $H_i$ is true, a genuine $S$-proof of $P_i$ exists. By step 1 its conclusion is true. Thus all $H_i$ are true, including those whose checks have not been considered.
3. **All $G(i)$ hold.** A $T$-proof of $P_i$ of length at most $L(i)$ would falsify $P_i$ by its definition, contradicting step 2.

Consequently the active and full calculi accept exactly the same standard files. In particular $S$ has no proof of $P_i$ within $L(i)$. Each $P_i$ nevertheless has a PA proof: the finite test succeeds, and PA verifies each true closed instance of its primitive recursive computation. The argument never asks PA to verify that the test succeeds for all $i$ at once.

## 3. Costs and conventions

The templates, $e$ and the number of slots are constant. Thus $P_i$ has length $O(\log(i+2))$; so does its binary quotation, using a fixed-base string numbering. The record for $H_i$ also has this length. By step 3 the record is a valid one-line $S$-proof. The $H_i$ are syntactically distinct, and there are finitely many files of any bounded length, so their minimum proof lengths tend to infinity, even with macros. For any fixed toll $C_1$, after discarding a finite prefix we get

$$\ell_S(P_i)>2\ell_S(H_i)+C_1(|P_i|+1).$$

This is the required gap with $\delta=1$. Any fixed elementary cutoff growing faster than $\log(i+2)$ can replace $L$ in the same construction, giving a system for that cutoff.

For precision, take as files Hilbert blocks with abbreviation names local to each block, closed under two further block constructors. A tagged pair of blocks concludes by modus ponens on their outputs. A tagged block followed by a delimited binary digit string specializes its universally quantified output at the indicated numeral. These are derived rules of the Hilbert calculus. The tags and delimiters have fixed cost. Thus gluing costs a constant, and specialization adds the number of binary digits plus a constant. Both constructions are verified in PA by unfolding the checker, and apply to either calculus. A propositional weakening block and a pair constructor give the stated $C_1$ toll. The test $G$ is per *axiom*, never a restriction on what a derived conclusion may be.

This gives consistency by §2, recursive axiomatization, a primitive recursive checker, binary numerals and charged abbreviations, as required by [Agenda A1 §2](https://github.com/Math-for-AI-Safety/MAIS/blob/390bb03af86d1b26ccda3a64042b1c93ab2d367c/agendas/A1/MAIS-A1.tex#L95). The proof lengths count written symbols.

Even elementary representability can be maintained: with the indexed record written literally, a file of length $m$ names indices below $2^{m+1}$. Expanding acyclic string definitions costs at most exponential in a polynomial in file length. Checking a full-calculus file is elementary by direct expansion and syntax checks (truth tables also have an elementary bound). Enumerating full-calculus files through $L(i)$ adds a fixed number of exponentials. PA can verify these bounds by induction. To internalize an accepted file one can write the bounded computation trace, verify each transition by numeral calculation, then introduce the existential witness. The number of configurations, their bit lengths, and the cost of these elementary digit computations have fixed-height exponential bounds. The same digit-by-digit construction is verified by PA induction on the trace, if a coarse represented expansion bound is desired. The proof-length gap does not assume a polynomial expansion bound.

## Formal verification

[`GatedReflection.lean`](GatedReflection.lean) proves the two-stage soundness argument, that every gate opens, the lower bound for an arbitrary cutoff, divergence and the strict factor-two inequality. The inputs are logical soundness conditional on the extra axioms, monotonicity in allowed axioms, the two semantic equations constructed in §1, and the elementary file and finite-check facts in §3. The syntax coding and the PA instance of those inputs are proved here on paper.
