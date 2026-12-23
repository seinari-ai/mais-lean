# Bounded Payor: closing the finite prefix and comparing literal agents

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[MAIS-O20](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O20.md) · [A1, Problem 5.4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A1/MAIS-A1.tex#L486)

**Results.** The proposed internal certificates suffice. For the usual binary numerals, even $f+2\lambda\le_S^*g$ suffices. The proof uses unguarded quantifier distribution twice. The second application works because every *individual* missing instance of the intermediate implication has a proof, obtainable by finite search.

Equal budgets fail the positive-margin test. For the agent comparison we give one common proof-term presentation of PA, including its file grammar. In that presentation literal PB cooperates for every $k\ge53$, whereas literal FairBot defects for every $k<80$. Thus the **least** eventual thresholds satisfy
$$\boxed{\hat k^*_{\rm P}\le53<80\le\hat k^*.}$$
The last inequality includes the value $\infty$ allowed in O20. This comparison depends on the encoding. The proof of the first result works across systems; the numbers and ordering in the second concern the presentation below, distinct from A1's default Hilbert files. We use the exact search targets and budget $k$ at both occurrences. The key extra information in the agent calculation is the **actual cost of weakening an input file**, rather than the generic upper bound obtained by attaching an entire proof of a tautology.

## 1. Two internal comparisons

Write $L(k)=\lfloor\log_2 k\rfloor$ with $L(0)=0$, $D_n=C_S+2n+L$, $q=\Box_f p\to p$. A term under a box always denotes the instance obtained by numeral substitution. Use the graph presentations throughout, including in inequalities. Suppose we have proofs with thresholds $T(n),K(n)$ of
$$D_n+f+c_S\le_S^*g,\qquad D_n\le_S^*g\tag{1}$$
for each standard $n$. The first family implies the second by nonnegativity. One can instead supply just the two members used below, in order. Given the premise $S\vdash\forall k\,(\Box_g q\to p)$, the following algorithm returns a cutoff and a proof.

1. Let $t$ be the symbol count of a proof of $\forall k\,(p\to q)$ by weakening and generalization. Unguarded distribution gives $\forall k\,\Box_{D_t}(p\to q)$. Implication distribution yields $\Box_f p\to\Box_{D_t+f+c_S}q$.
2. Use the first proof in (1) at $t$, monotonicity by inclusion of witnesses, and the premise. This proves $\forall k>T(t)\ q(k)$.
3. **Fill the prefix.** For each standard $i\le T(t)$ compute $f(i)$, with the verifying computation in $S$. Enumerate all files of length at most that value for $p(\bar i)$. A hit is a proof of $p(\bar i)$, which weakens to $q(\bar i)$. On a miss, $S$ proves $\neg\Box_{f(\bar i)}p(\bar i)$ by checking those finitely many files and using the finite coding bound. This too gives $q(\bar i)$. The disjunction $k\le\overline{T(t)}\to\bigvee_{i\le T(t)}k=\bar i$ and equality substitution now give an **unguarded** proof of $\forall k\ q(k)$. Let $N$ be the length of this completed file.
4. Distribution gives $\forall k\,\Box_{D_N}q$. Apply the second proof in (1) at $N$ and the premise to get $S\vdash\forall k>K(N)\ p(k)$. Return **$\hat k=K(N)$**. An inclusive bound is $K(N)+1$. The first threshold is already covered by step 3.

This is effective: to make all choices canonical take the first proof in length-lexicographic order for any indicated provable formula, or enumerate threshold/proof pairs in increasing combined code when certificates are given existentially. Counting the whole proof in step 3 pays for every comparison, guard introduction, substitution and case split. Finite checking can be enormously expensive. It avoids both a tail-distribution assumption and a circular length estimate. The finite check uses the standard arithmetized file checker of A1 §2, with its provable coding bound, as in A1's finite-check argument. It uses neither reflection for arbitrary proofs nor soundness of $S$.

**Test pair.** If $L\le a\lambda$ internally and $A\le\lambda$ provably beyond $J(A)$ for each constant $A$, take $b=a+1$. A certificate of $f+b\lambda\le g$ beyond $U$ gives both comparisons with
$$T(n)=K(n)=\max\{U,J(C_S+2n+c_S)\}.$$
In ordinary binary notation $a=1$ and $J(A)=2^A$ work. For the grouped binary digits below $a=8$, $J(A)=2^{8A}$ work. More generally, with A1's provably monotone length function and distinct canonical numerals, the $k+1$ strings through $k$ all have length below $\lambda(k)$, so $k+1\le |\Sigma|^{\lambda(k)}$ for alphabet size at least two. This finite counting proof in PA gives $a=\lceil\log_2 |\Sigma|\rceil$ and $J(A)=2^{aA}$. Where numeral conventions are abstract, (1) states the comparisons directly, without inferring a lower bound from the upper length estimate. The proposed family supplies the required $b$; its additional $b\lambda\le_S^* g$ follows by dropping $f$.

`Arithmetic.payor` and `Arithmetic.test_pair` formalize these deductions. `all n`, `tail t n` refer to actual length bounds; `restrict`, `mp`, `chain` and `fill` each produce a newly quantified length. `atNum` means provability at one numeral. `inspect` and `fill` are the two elementary arithmetic operations justified in step 3. `leOn` denotes provability on a tail, with no inference from external truth. The type of labels is distinct from the type of standard-value functions. `Numerals.start` and `finish` express the two elementary comparisons with $f+b\lambda$ just derived.

## 2. Why the concrete file format matters

At $f=g=k$, joining a proof of $c$ to a proof of $c\to(\Box_k c\to c)$ would require the generic bound $k+D_t+c_S\le k$. A particular proof transformation can cost less. Here is the precise sufficient condition: if the checker admits a verifiable transformation of **any** proof file for $c$ into one for $q=\Box_k c\to c$ of at most the same length, existential elimination gives $\Box_k c\to\Box_k q$. Inspection of two identical searchers gives $\Box_k q\to c$. Together these prove $q$. Exhibit the resulting proof file and check that *its own* price fits $k$. These are two different calculations: preserving the witness budget, then pricing the conditional. Neither requires converting an unknown proof of $c$ into a proof of **its provability**.

A general version also follows from §1: if the nonincreasing transform is verified in $S$ above a threshold $t_0$, use it with the joint inspection implication there to get $\forall k>t_0\ q(k)$. Fill the prefix as in §1 and measure the whole universal proof, say $N'$. Then $\Box_{D_{N'}}q$ holds internally. For $k\ge\max(4,2C_S+4N')$ we have $2L(k)\le k$ and hence $D_{N'}(k)\le k$. This gives an inclusive cooperation bound $\max(t_0+1,4,2C_S+4N')$ using the actual specialization files. In the concrete case below it is much cheaper to exhibit each instance directly.

We implement this condition using a generic file layout with redundant annotations on some conclusions. An outer file has an annotation; a nested proof term can omit it because the checker infers the intermediate type. Weakening spends the space released by this omission. The format is chosen to exhibit a strict comparison in one system, as asked in O20. It makes no prediction of the ordering in other file formats.

### 2.1 Text, programs and arithmetic

Take a finite alphabet with 256 digit symbols, a terminator, and disjoint constructor tags. One symbol costs one unit. `n` is the canonical big-endian sequence of eight-bit digits, one zero digit for zero, followed by the terminator. Put $d(n)=1+\lfloor L(n)/8\rfloor$. Use base-alphabet coding with initial sentinel digit 1 outside the written text. The following is prefix notation; spaces and metavariables are for display.

```text
s,t   := P | F | U n
A,B   := R s n t j | & A B | > A B | Bx n A | kernel formula
u     := X | Lf u | W A u
r     := H A bits | T n r | Q n r | Lf r | W A r | M r r | I n A B u
```

`Bx`, `Lf` each denote **one** tag. `bits` is a terminated sequence of bit symbols. Use `P`, `F` for opcodes and `Bx` for the box; metavariables are disjoint from tags. Give each kernel formula its own text (below); no automatic conversion between different spellings. `R s n t j` says that program $(s,n)$ outputs one on input $(t,j)$. `&` and `>` are conjunction and implication. `Bx n A` denotes the bounded existential for a **complete** file with conclusion the exact text `A`. The field `A` is quoted, with its code computed by the arithmetic elaborator. For an open occurrence, the code is computed by substituting numerals into the displayed template, never by replacing a code computation with a different search string.

`U e` simulates a register machine numbered $e$ on the parameter and the opponent's source code. For definiteness use registers initially zero except for these two inputs, instructions increment-and-jump, zero-test-or-decrement-and-jump and halt-bit, with lists and tuples coded by $2^a(2b+1)$ for cons and 0 for nil; malformed instructions get stuck. Its output assertion is existence of a finite accepting trace. In the other two programs the interpreter copies the stored complete source into a self register and reads the input register. This implements the usual quine by passing the source as data. With $a=$ `R s n t j` and $b=$ `R t j s n`, enumerate all files of length at most $n$ and return one precisely on a match:

* `F` seeks $b$.
* `P` sets $c=$ `& a b` and seeks `> Bx n c c`.

These instructions work on every opponent. Their output assertions elaborate to the corresponding bounded existentials, since this is exactly what the terminating loops compute. They never call the opponent. In self-play take $n=j=k$ and both sources identical. The target is literally $q(k)=>(\mathrm{Bx}\ k\ c(k),c(k))$ for `P`, with the displayed punctuation omitted, and $a(k)$ for `F`. In particular `P` uses the joint sentence twice, not a single cooperation atom.

### 2.2 Complete files and checking equations

Let $w(A)$ be the largest number of digits of a numeral anywhere in the surface text (zero for an empty set). Compute an annotation size $h$ by recursion:

| Conclusion | $h$ |
|---|---:|
| `R` | 0 |
| `&` or kernel formula | $14+5w(A)$ for the whole formula $A$ |
| `> A B` | $\max(0,h(B)-h(A))$ |
| `Bx n A` | $h(A)$ |

A complete file consists of a raw term $r$ followed by the first $h(A)$ symbols of the infinite periodic repetition of $r$, where $A$ is its inferred conclusion. Check the suffix literally and reject trailing symbols. The length is **$|r|+h(A)$**. Subterms in the prefix grammar are raw. This artificial redundancy is part of the encoding for *all* formulas, independent of which programs are named. The annotation equation for implication ensures that MP costs at most one extra symbol. In particular none of the prices count an arbitrarily long field as one character.

The checker determines a raw term's conclusion bottom-up. Reject on any failed child or condition.

* `H A bits` checks an ordinary PA proof of the elaboration of $A$. This is the general kernel escape; its specified text takes at least 80 symbols, as detailed below.
* `T n r` specializes a universally quantified conclusion at the numeral for $n$. `Q n r` requires $|r|+h(A)\le n$ for the child's conclusion $A$ and returns `Bx n A`.
* `Lf r` projects the left conjunct; `W B r` takes a conclusion $A$ to `> B A`; `M r s` takes `> A B` and `A` to $B$.
* `I n X₀ Y u` is an abbreviation for a first-order implication proof by existential elimination. Check the one-variable proof expression $u$ with input type $X₀$. The variable `X` starts at type $X₀$, raw length increase $i=0$. `Lf` and `W` act as above and add 1 and $1+|B|$ respectively. Let $Z$ be the resulting type. Check
  $$i+h(Z)\le h(X₀).\tag{2}$$
  Check that $Y$ reads the existential `Bx n Z`: it may be that exact box, a search output assertion with that exact bound and target, or a conjunction of two such readings, recursively. Return `> Bx n X₀ Y`. The last test compares syntax using the two instructions in §2.1. It neither runs the proof search nor asks for the truth of an arbitrary formula.

**Expansion of `I`.** Assume the bounded existential on $X₀$ and eliminate its witness, splitting off the checked suffix. Apply the indicated raw constructors to the raw part. By the checker equations and induction on the finite script, the result proves $Z$ and its raw length increases by exactly $i$. Append its required suffix. Inequality (2) proves the total length is at most $n$. Introduce this explicit witness in the existential for $Z$. For each output leaf use the defining equation of the search loop, and pair the results at conjunction nodes. Discharge the assumption. This explains the entire instruction by ordinary arithmetic of strings, weakening, conjunction and first-order logic. It is a compressed derivation of a particular implication-distribution calculation. It postulates no modal scheme: specifically no quotation of a variable proof, diagonal sentence, reflection, or inference from a successful check to the truth of an arbitrary checked conclusion. `File.realize` and `File.certified_map` give the length-preserving witness argument in Lean. The length charged for the abbreviation includes its tag, **all three parameters** and its full script.

### 2.3 Arithmetic implementation and efficiency

Here are details to specify a PA realization, including the general escape. Use ordinary closed first-order PA texts with zero, successor, addition, multiplication, equality, negation, implication, universal quantification and binary numerals, the latter expanded by iterating $x\mapsto 2x+b$ from zero. In the surface syntax allow the constructors of §2.1 under binders with variables in numeral positions. A kernel root is a formula constructor other than `R`, `&`, `>`, `Bx`, including the universal binder. In closed files require closed well-formed fields; a free variable in a bound template is local to that template. Use distinct one-symbol prefix tags, named variables with terminated numeral indices, and fixed constructor arities. In particular `>` and `&` have the same surface tags wherever used. Numeral substitution does not evaluate composite terms. Width after specialization is bounded by the maximum of the old width and $d(n)$. The coding of $\mathrm{Bx}$ under a binder uses the substitution function on text (ordinary capture-free substitution, with replacement inside a quoted template precisely at its free parameter positions); the assertion for `R` uses the same operation on the target template. Thus universal instantiation gives the intended closed specialization, using the elementary equations for substitution in PA. For raw arithmetic inside the kernel, expand the displayed abbreviations to first-order PA.

For `H` use an ASCII Hilbert proof, eight bit symbols per byte, LF after each record, single spaces between fields. Use parenthesized prefix syntax for the expanded formulas, variables `v` followed by a terminated binary index, terms `0`, `(S t)`, `(+ t t)`, `(* t t)`, formulas `(= t t)`, `(~ A)`, `(> A B)`, `(@ v A)`. Take records `axiom A`, `mp i j A`, `gen i v A`, and `let i A` with zero-based earlier references, terminated binary indices and fresh formula names `$i` expanded in order, including nested uses. Use the classical Hilbert schemata K, S, contraposition, universal instantiation with free-for check, universal distribution with the variable absent from the antecedent, equality reflexivity and substitution, the universal closures of the successor axioms and recursion equations for addition and multiplication, and induction for every formula. Verify the final expanded formula against the arithmetic elaboration. Even a first definition requires its tag, fields and at least `(= 0 0)` as formula, so every valid `H` exceeds 80 symbols. These definitions provide nested abbreviations; the term constructors are additional compressed proofs. The format includes fresh names for arbitrary text fragments in kernel proofs using `def i bits` with terminated bit fields and expansion before parsing, requiring the first record to be a formula record or a `let`. Here a fragment is written as a bit string of ASCII bytes, and `#i` in later fields splices its expansion; indices are terminated, expansion is in declaration order, and the first `let` or formula cannot use an undeclared name. This also preserves the length bound.

**Bootstrapping the checker.** No oracle for its own correctness is needed. Implement a preliminary primitive recursive relation $C(e,x,y)$ as above, with program parameter $e$: when elaboration needs the checker on arguments $a,b$, copy the formula with code $e$ applied to $(\bar e,a,b)$, renaming bound variables. For an invalid formula code copy a fixed false formula. This is a text operation. The `H` comparison uses that elaboration; all other branches check the indicated syntax and arithmetic. Parsing, iterated expansion and checking finite strings are primitive recursive (structural steps bounded by text length, with expansions by primitive recursion). Take $e$ to be the code of the three-input graph of this preliminary checker. Then $V(x,y)=C(e,x,y)$ uses its own program text as data, just like the self register. For the graph translation use equations for initial functions, existentially bound intermediate values for composition and a finite sequence of successive values for primitive recursion. PA proves existence, uniqueness and the recursion equations by induction. This is the usual program-level self-application in implementing a verifier; it constructs no Löb sentence in the cooperation argument. In particular, interpreting an output or box inserts a predicate on a **code**, without recursively elaborating the quoted sentence.

Induction on checking trees now shows that accepted files elaborate to PA theorems. For `Q` check the particular child and its length by closed computation and introduce its file as witness. For `I` use the preceding derivation with the PA-provable parsing equations. The remaining constructors are the corresponding logical rules. Conversely `H` encodes any PA derivation. Thus under consistency of PA this is an efficient presentation, with the same checker for both searches. It also satisfies the quantitative conventions:

* **Implication distribution** costs $c_S=1$ because $h(B)\le h(A)+h(A\to B)$ (`File.distribute`). This construction strips and restores suffixes inside the proof predicate.
* **Unguarded distribution** costs at most $10+2N+L(k)$. The raw `T` costs $d(k)+2$ over its child. If the old width is $w$, the child has annotation $14+5w$ and the new one is at most $14+5\max(w,d(k))$. The bound follows from $8(d(k)-1)\le L(k)$ (`File.qd_price`, `File.specialize`). These integer inequalities and constructor equations hold uniformly in PA.
* **Expansion** can use $E(m)=2m+3$. `Q` preserves the annotation length and adds $d(m)+2\le m+3$ raw characters (`File.quote_cost`). The same syntactic transformation on a variable witness establishes the uniform expansion convention, with the same linear majorant $E^\sharp=E$. This checks membership of the system in A1's class. Neither `Q` nor that uniform expansion proof is used in the PB file.

## 3. The literal proof and the least thresholds

Write $a=$ `R P k P k`, $c=$ `& a a`, $b=$ `Bx k c`, $q=$ `> b c`, $d=d(k)$. With every displayed field expanded, use the following complete file:

```text
I k c c W b X
```

The search target for each of the two leaves of $c$ is exactly $q$. Under the existential assumption of the `I` constructor, `W b X` turns a raw proof of $c$ into a raw proof of $q$. This uses the ordinary weakening rule. The entire comparison in (2) is
$$|a|=5+2d,\quad |c|=11+4d,\quad |b|=13+5d,\quad h(c)=h(b)=14+5d,\quad h(q)=0,$$
$$i+h(q)=1+|b|+0=14+5d=h(c).$$
The checker therefore derives $q$ and both readings, at the **same** bound $k$. The proof of this implication itself has price
$$1+(d+1)+2(11+4d)+(1+13+5d+1)+0=39+14d.$$
This includes the full inspection proof in this format: the repeated fields $c,c$, the bound, the witness expression and the instruction checking both leaves. There is no assumed affine inspection cost or measure of an unknown domination proof. The test (2) is a decidable side condition of the proof constructor, checked from its counted fields, just as one checks equality of the middle formulas in MP. There is no additional proof file for a quantified comparison on a tail.

For $53\le k<256$ the price is 53. For $L=L(k)\ge8$ it is at most $53+2L\le2^L\le k$, by induction starting at 8. Thus a file sought by each actual enumerator exists for every $k\ge53$ (`File.literal_file`, `fits`, `pb`). This directly proves the external cooperation conclusion without extracting an unpriced proof of a guarded theorem.

**FairBot lower bound.** Color a sentence false if it is an `R` for two `F` sources at identical parameters, and true for every other `R`. Color kernel roots false, read `&` and `>` by their truth tables, and give every `Bx n A` the color of $A$. This is a syntactic invariant, independent of arithmetic truth. Every raw proof of length below 80 has a true conclusion:

* `H` is too long. `T` requires a shorter proof of a universal, which has color false.
* `Q`, `Lf`, `W`, `M` preserve the invariant. A script started on a true input also ends true, by induction.
* For `I`, assume the antecedent has color true. Then the input and hence script output $Z$ are true. A reading of a true $Z$ is true: the sole false kind of output leaf would be `R F n F n`, whose target is itself and hence false. Direct boxes and conjunctions preserve the assertion.

This proves `File.short_ok`. In particular there is no file of length at most 79 for `R F 79 F 79`. FairBot defects at 79, so **every** inclusive eventual threshold is at least 80. `File.comparison_all` takes the minimum for PB and bounds every candidate for FairBot, which proves the stated strict comparison even if the latter set is empty. It is unnecessary to use a Löb proof for either inequality.

## 4. Comparison and verification scope

| Route | Hypothesis or input | Price determining the cutoff |
|---|---|---|
| A1 bounded Löb | $\Box_f p\to p$ on a tail | $g+h+d_S\le_S^*f$, $E\circ g\le_S^*h$, $A+\lambda\le_S^*g$ for every standard $A$; include all premise and comparison thresholds |
| Parametric Payor | $\Box_g(\Box_f p\to p)\to p$ | (1) at $t,N$; strict cutoff $K(N)$, including the finite prefix in $N$ |
| Literal PB here | Joint search, equal budgets | Nonincreasing file transformation; actual conditional $39+14d(k)$; inclusive cutoff 53 |
| FairBot here | Opponent search | Short-file exclusion; inclusive minimum at least 80 |

In an additive-shift Löb estimate, any use of $E$ at $M+L(k)$ must keep the full argument over the whole tail. The independent Lean `Comparison` lemmas retain the linear, polynomial and rational-envelope inequalities, including the counterexample to substituting $E(M)$. They bound numerical expressions under the stated hypotheses, **not arithmetic proof lengths**. The literal calculation above has no shift $M$, no diagonalization cost, no tail rule and no appeal to these estimates. The two-world modal obstruction to inferring cooperation from a coarse upper cost bound alone is compatible with the construction: such a bound forgets the removable annotation. No conclusion about exact bounded-consistency prices against other opponents enters the comparison.

**What is mechanized.** `File.Checked` formalizes the inference trees with raw symbol counts. It quantifies over the kernel proof test `H` and specialization test `T`; the inequalities hold for every choice, including those specified in §2. `kernel` stores an opaque code, size and width for the other syntax. By the prefix grammar each parsed file gives such a tree, and each tree with genuine base and substitution data serializes by concatenating the indicated fields, then the single suffix. The lower bound even allows arbitrary successes for the two tests subject to the grammar and base length. `File.wins` expresses existence of an enumerated file, equivalent to the terminating finite search. The PA implementation, elaboration, and correspondence with finite enumeration are paper arguments. The Python replay independently writes and parses the complete literal witness on 1,214 budgets including digit transitions; the Lean induction covers all budgets.

**Auxiliary checks.** The script also checks 2,163 guard proofs in an order-extended Hilbert presentation, using the nine explicitly listed binary-order laws as additional axioms (`D` doubles, `E` doubles and adds one). They are elementary PA consequences by monotonicity and discreteness. These records include every definition, instantiation, reference and generalization. The sweep for $k_1=100$, $k=2^{7+j}$ checks all $0\le j\le2000$; the largest measured excess over numeral length plus one is 11,885 at 319, with values 11,173 at 500 and 8,060 at 2,000. The Lean `BinaryGuard` estimates concern a numerical expression with specified step costs. The 11 propositional examples in Python are incremental templates with open hypotheses where marked. Neither the order laws, sample lengths nor template prices are used as closed PA proofs in §§1–3.

**Sources.** A. Critch, [A parametric, resource-bounded generalization of Löb's theorem](https://arxiv.org/abs/1602.04184), 2019; A. Critch, [Modal fixpoint cooperation without Löb's theorem](https://www.lesswrong.com/posts/2WpPRrqrFQa6n2x3W/), 2023, crediting James Payor; Barász et al., [Robust cooperation in the Prisoner's Dilemma](https://arxiv.org/abs/1401.5577), 2014.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#54](https://github.com/Math-for-AI-Safety/MAIS/issues/54) (`@magfrump`, 2026-12-07): MAIS-O20: Progress including complete answer to lemma half (progress).
