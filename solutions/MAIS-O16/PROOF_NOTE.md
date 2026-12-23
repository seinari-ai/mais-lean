# A proof-term encoding of PA: uniform expansion and the FairBot threshold

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[MAIS-O16](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O16.md) asks for **one** standard system and encoding. We use classical first-order Peano arithmetic with primitive recursive definitions, natural-deduction proof terms and checking by computation. We specify the proof language below; the numbers depend strongly on it. The kernel theory is ordinary PA. In particular, there is no axiom of reflection, cooperation, or bounded Löb. The compact file format is our choice, not the default Hilbert file format of A1.

**Result.** A 20-symbol proof verifies uniform inner necessitation with $E(m)=2m+2$. A four-line Hilbert proof certifies the standing comparison with the canonical term $2m+2$. A 33-symbol proof of a conditional gives an actual self-play proof of $68+\operatorname{bitlen}(k)$ symbols whenever that number is at most $k$. In particular
$$\boxed{\hat k^*=75}.$$
Every file for self-play at 74 needs at least 75 symbols. Both statements use the **same verifier, alphabet and program language**. Section 6 explains the scope of the mechanization.

## 1. Physical grammar

Use case-sensitive ASCII characters, one symbol each. Concatenation is literal, with no whitespace. A natural `n` is its big-endian binary expansion without leading zeroes followed by `.`; zero is `.`. Write $d(n)=\operatorname{bitlen}(n)+1$ for this length, with $\operatorname{bitlen}(0)=0$. A field `bits` is any bit string followed by `.`. Brackets below are metanotation; each alternative has fixed arity. Syntax categories disambiguate reused tags.

```text
register   i | s                                input, self
op         U n | S register register             universal, search
price      n n n                                 a,b,c
bound      n n                                   u,v
expr       y | R op op | B bound expr
schema     price expr
ref        * | D schema
sentence   F bits | L ref schema | R op n op n | B n sentence | > sentence sentence
witness    x | Q witness | A witness witness
file       H bits sentence | T file n | I ref schema witness | Q file n | A file file n | M file file
```

Use the characters' 7-bit ASCII values in base 128, with an initial sentinel digit 1 for Gödel numbering. Reject trailing bytes, malformed fields and malformed constructor trees. This gives a unique parse by induction, and numeral quotations of codes have linear length. The initial digit belongs to the numbering, not the written file. An `F` field stands for a raw closed formula in the kernel language. For total decoding one may map a malformed raw bit field to $0=1$; use this convention throughout. Distinct spellings of the same assertion are distinct search targets. `>` is implication. `B m Y` is the assertion
$$\exists x\, [V(x,\#Y)\land L(x)\le m],$$
where $V(x,y)$ means that the checker on the file coded by $x$ returns the sentence coded by $y$, and $L$ counts file characters. Use numerals in closed formulas. The nested `Y` field quotes the **text**, so its length is charged once; substitution of its code numeral happens at elaboration. File constructors, like ordinary proof terms, can infer a conclusion. In particular `Q` carries the entire proof it quotes, while `A` carries both subproofs. An abbreviation in the kernel proof may refer to earlier definitions; none of the proof-term prices depend on treating an unbounded name as a symbol.

**Programs.** Source is a pair `(op,n)`. `U e` uses a standard universal register machine with index $e$, with parameter and opponent source as inputs. For definiteness take instructions increment-and-jump, zero-test-or-decrement-and-jump, and halt with one-bit output, on unbounded natural registers initially zero except for the first two inputs. Encode lists and tuples by iterating $\langle a,b\rangle=2^a(2b+1)$ with empty list zero; use instruction tuples $(0,r,j),(1,r,j_0,j_1),(2,b)$, zero-origin indices and a stuck state on invalid instructions. The assertion `R p k q j` says source $(p,k)$ outputs one on $(q,j)$; for `U` it is existence of a finite accepting trace. `S a b` is a bounded search instruction: take the designated subject and argument from the two source registers `s,i`. Search the files of length at most the program parameter for a proof of `R subject argument`, with both complete sources inserted. Return one on success and zero otherwise. Thus its output assertion is definitionally the corresponding bounded existential. This instruction abbreviates a terminating loop over a finite alphabet using the verifier below. It neither calls its opponent nor evaluates a truth predicate. The self register supplies the fixed-point implementation (equivalently the interpreter copies the source it was handed). The program
$$f=\texttt{Sis},\qquad \mathrm{FB}_k=(f,k)$$
therefore plays exactly FairBot against **every** source. Choosing the `S` instruction is part of the programming language; no compiled interpreter size enters the proof budget. In particular `R f k f k` asserts that a proof of that exact text exists within $k$.

## 2. Laws and the checker

For a price $p=(a,b,c)$ set $p(l,k)=al+bd(k)+c$; a bound $h=(u,v)$ denotes $h(k)=uk+v$. Use canonical arithmetic graphs throughout. For a schema $t$ let $D(t)$ denote the code of the **finite text** `L D t t`. A reference `*` accepts every sentence code; `D t` tests equality to $D(t)$. In particular, constructing $D(t)$ copies the string for $t$ twice; it never expands a formula recursively.

Given a sentence code $y$ and number $k$, instantiate an expression by replacing `y` by its value, `R p q` by `R p k q k`, and `B h e` by `B h(k)` followed by the instance of $e$. Denote the resulting **code** by $[e]_{y,k}$. The law `L r (p e)` abbreviates the following closed arithmetic formula:
$$\forall x,y,k\quad (V(x,y)\land r(y)\land p(L(x),k)\le k)\ \to\ G_e(y,k). \tag{1}$$
For `B h a`, $G_e$ is the bounded existential with target $[a]_{y,k}$ and bound $h(k)$. For `R p q`, it is the output assertion for the two parameter-$k$ sources, using the fixed semantics above. For the bare root `y` put $G_y=\bot$. This last convention avoids any truth predicate; a proof of (1) with that consequent permits any conclusion by explosion. When `y` occurs under `B`, it is simply a number. In particular no uniform truth predicate is used for arbitrary PA formulas.

**Closed checking equations.** `check` returns a sentence or failure. Every subfile must check. At `H bits Y`, verify the kernel derivation in `bits` against the arithmetic elaboration of the explicitly present `Y`. At `T u k`, require a universal `F` result and return its syntactic instance at the numeral for $k$, as specified below. At `M u v`, the respective results must be `> Y Z` and `Y`; return `Z`. At `Q x m`, require $L(x)\le m$ and return `B m Y` where `Y` is the result for `x`. At `A u v k`, require results `L r (p e)` and `Y`, test $r(\#Y)$ and $p(L(v),k)\le k$, then return the instance $[e]_{\#Y,k}$. At `I r t w`, perform the open check below and return `L r t`. All tests are syntactic or arithmetic. Every recursion on files descends to a proper subtree. In particular, the checker never asks the search instruction to decide any output assertion.

**The base calculus, including its encoding.** Use PA in the language of zero, successor, addition, multiplication and equality, with the classical Hilbert axiom schemata K, S, contraposition $(\neg b\to\neg a)\to(a\to b)$, universal instantiation with free-for check, universal distribution over implication when the variable is absent from the antecedent, equality reflexivity and substitution, and the universal closures of the usual PA axioms (successor nonzero and injective, recursion for addition and multiplication, and induction for each formula). Use MP and universal generalization. Translate conjunction, existential and other logical notation in the usual way via implication, negation and universal quantification. The proof-term introductions and eliminations above and below elaborate into this calculus. For primitive recursive definitions use their PA-definable graphs as explained next.

Use UTF-8 bytes rendered as eight bits per byte for the kernel text in `H`, with most significant bit first. The grammar for raw formulas uses parenthesized prefix syntax `0`, `v` followed by a terminated binary index, `(S t)`, `(+ t t)`, `(* t t)`, `(= t t)`, `(~ a)`, `(> a b)`, `(@ v a)` with exactly the spaces shown (`v` in the binder stands for a full variable). `F` uses the same bit encoding. Kernel records are `axiom a`, `mp i j a`, or `gen i v a`, each followed by LF. MP takes the antecedent index first. Generalization writes the full variable name. References are terminated binary indices of earlier records, starting at zero. A proof begins with an axiom record (a theorem has no open assumptions). After the initial axiom a definition record `let i a` may abbreviate a formula or term by `$i` in later expressions; use fresh terminated binary indices and literal expansion, in order, before checking. The final expanded formula must be the elaboration requested. The last record is a deduction with its outermost connective written explicitly. Therefore `bits` begins with an encoding of `axiom (`, a root character and a space, and ends in `)` and LF. These eleven bytes already cost **88 bit symbols**, independent of the intervening payload. This is a structural fact about the spelling of records. No minimum proof budget is tested.

**Numerals, open formulas and specialization.** Use the term $0$ for zero; to append a bit to a numeral $t$, form $2\cdot t$ or $S(2\cdot t)$ with $2=SS0$. Thus even raw numeral terms have logarithmic size. Arithmetic texts can be written as raw formulas. In addition the surface language has distinct syntax for implication, boxes, laws and runs: an implication constructed with `>` is a different string from a raw formula with the same elaboration. This is important when forming codes. The same distinction applies to the following universal binder.

For a raw closed formula with outermost `@`, `T` performs the indicated substitution and returns a raw `F` formula. To spell universal closure of a surface template, also allow in `F` the byte `!`, a binary variable name, then a template. In a template use the same prefix grammar for sentences, allowing raw arithmetic formulas with free variables in `F`, and in place of a numeric **argument** of `R` or the **bound** of `B` either a closed numeral or a variable name (initial `v` distinguishes it). This convention also allows nested `!` binders in `F`; opcodes, law schemata and references are constant. A well-formed outer sentence has no free variables. For this `!` universal, `T` replaces free occurrences by the corresponding closed numerals, re-encoding the resulting fields, and returns the resulting surface sentence. Failed well-formedness checks make `T` fail. Decode a malformed `F` as the fixed falsehood as above. The tests on nested fields descend to shorter strings. The interpretation of `!` is ordinary universal quantification: in the scope of a box the target denotes the **code of the instance**, built by the same numerical substitution function, just as in (1). Hence (by induction on the template, evaluating that code function at a numeral in the box case) the elaboration of the result is PA-provably equivalent to the arithmetic instance. An arbitrary arithmetic budget expression can always be written via its graph in raw PA. For a variable over an actual parameter value the numeric slots above allow the usual free-variable notation for the associated boxes and runs directly.

### 2.1. Eliminating a possible circularity

Here is a precise way of fixing the arithmetic elaborator and $V$ together. Fix, once, the standard constructive primitive-recursion-to-PA graph translation: zero, successor and projections by equations; composition by existentially binding the intermediate values; primitive recursion by a finite sequence of successive values, starting at the base value and satisfying the step equation through the requested index. One can use Gödel's $\beta(a,b,i)=a\bmod(1+(i+1)b)$ for such a sequence. PA proves the existence of an extension with any prescribed next entry: choose $b$ divisible by all positive indices up to the new length and larger than all entries, and apply the finite Chinese remainder construction to the pairwise coprime moduli. Induction gives existence and uniqueness of the **output**, and the recurrence equations. Use the same translation throughout, renaming bound variables to fresh indices in traversal order. Any fixed implementation of these conventions gives the result below; all the budget statements are uniform over these choices.

For a number $z$, read it as the code of a ternary arithmetic formula $G$ with designated free variables. Define a preliminary checker $C(z,x,y)$ by the preceding syntax and the open check in §3, with one instruction for elaborating: at each occurrence of the symbol $V(a,b)$ in the arithmetic **translation**, insert the formula $G(\bar z,a,b)$, renaming bound variables to avoid capture. For an invalid $z$ insert a fixed false formula instead. In particular the `H` branch compares the last kernel formula with an actual string. It **copies** $G$; it never calls the relation defined by $G$. The other branches manipulate surface text and numbers. All elaborations of `R` with `S` use a single bounded existential with a target code, without recursively interpreting that target.

$C$ is primitive recursive. Prefix parsing, substitution, construction of instance codes and the table of earlier records are bounded string recursions. Abbreviation expansion is a fold over earlier strings, with primitive recursive concatenation and copying. The Hilbert schema tests use syntactic matching, including the free-for tests. Compute `check` by the list of nodes in postorder, retaining previously inferred outputs; even when outputs grow, each update is primitive recursive. There is no proof search inside these recursions. On codes of invalid files or targets return false. Let $G$ now be the PA graph formula for this very primitive recursive test returning one and let $g$ be its code. Fix
$$V(x,y):=G(\bar g,x,y),\qquad \text{verifier}=C(g,\cdot,\cdot).$$
This two-stage definition gives literally the interpretation the `H` branch uses. It also gives PA proofs of the verifier's defining equations on constructor codes, including the implication from a successful check to well-formedness and uniqueness of its result. For example, concatenate a `Q` tag, a well-formed file and the terminated numeral. Prefix parsing strips the tag and consumes exactly the file by structural induction, then consumes the numeral. The postorder update therefore uses that file's result and the size test. The `A` equation follows by the same parsing induction twice. All such parsing and postorder inductions are inductions on string length or the number of nodes in arithmetic. The arithmetic functions used in codes are total, with fixed defaults on invalid inputs. This construction uses representability with provable recursion equations, rather than a fixed point asserted solely to agree on standard inputs.

## 3. What the open proofs check

Fix a reference $r$ and a guard $p$ in an `I` file. Work under the antecedent of (1). For a witness $w$ let $W$ be the actual file formed by replacing `x` by the given file and putting the numeral for $k$ at each `A` and `Q` node. Let $P_w$ be its price triple. Start at $(1,0,0)$, add $(0,1,1)$ at each `Q`, and at `A` add the two child prices and $(0,1,1)$. Thus
$$L(W)=P_w(L(x),k)$$
by concatenation. Write $P\sqsubseteq P'$ for the three coefficient comparisons. Composition $P\circ P'$ substitutes the second price into the **file-length** argument of the first; $h\circ P$ substitutes it into a linear bound.

Infer an expression for the result of checking $W$, as follows. Failure anywhere rejects the file.

* `x` returns `y`.
* `Q w` requires $P_w\sqsubseteq p$ and returns `B id e`, where $e$ is the inferred child result and $\mathrm{id}=(1,0)$.
* `A u v` requires both inferred expressions to be `y`, $r$ to be `D t`, and $p_t\circ P_v\sqsubseteq p$, with $p_t$ the guard of $t$. It returns the body of $t$.

The goal of the `I` file must unfold to a bounded proof existential. For `B h e` the pair of bound and target is $(h,e)$. For `R (S a b) q` it is $(\mathrm{id},\texttt{R subject argument})$ with the two opcodes read from the specified registers. Other goals fail. Require the inferred expression to equal this target literally. For the final size test accept either
$$P_w\sqsubseteq h\circ p,$$
or, for $h=(u,v)$ with $u\ge1,v\ge2$,
$$P_w\sqsubseteq (u-1,v-2)\circ p+(0,1,1).$$
This ends the definition of the verifier. Both comparisons are arithmetic proofs by coefficient comparison. Indeed $p(L(x),k)\le k$ is a hypothesis; and $d(k)\le k+1$ follows by strong induction using $\operatorname{bitlen}(0)=0$ and $\operatorname{bitlen}(k)=1+\operatorname{bitlen}(\lfloor k/2\rfloor)$ for $k>0$. The second test reserves $k+2$ for $d(k)+1$. All terms here are fixed graph presentations and the deductions are PA deductions for arbitrary $x,y,k$.

**Elaboration lemma.** Every accepted file proves the PA elaboration of its conclusion. Conversely a PA proof of that elaboration can be put in `H` form, adding an unused initial equality axiom or expanding abbreviations if needed.

*Proof.* Induct externally on the checking tree. `H`, `M` and `T` use a Hilbert proof, MP and universal instantiation respectively. For `Q`, PA verifies the closed computation of $V$ for its child and the length inequality, then introduces the child code as existential witness. For `A`, use the first child's proof of (1) at the second child's file code, its result code and the written $k$. The premises are closed primitive recursive computations, hence have PA proofs by the recursion equations. The conclusion is the instance after evaluating the code functions; for a bare `y` body use explosion.

For `I`, take arbitrary $x,y,k$ satisfying the written antecedent of (1). **Inside PA** the inference rules above give $V(\#W,[e]_{y,k})$ for each inferred expression $e$. Here $\#W$ denotes the primitive recursive function of $x,k$ constructing the filled file, not a constant. To see the derivation, unfold one constructor equation per witness node. The variable case is the hypothesis. For `Q` the price comparison supplies its size test. For `A` both child results have code $y=D(t)$ by the reference hypothesis. This is exactly the law text required for the first operand, and the second therefore satisfies its reference check. The guard follows from $p_t\circ P_v\sqsubseteq p$ and the price identity. Thus the **syntactic checker** for that composed file succeeds. This reasoning uses no assertion about the truth of a formula proved by $x$. The final comparison proves the bound, so existential introduction with $\#W$, discharge and generalization give (1). All inductions on the fixed symbolic proof can equivalently be unrolled into finite PA deductions. This proves the lemma. ∎

Consequently the proof system is a presentation of PA with definitions, consistent under the usual assumption of consistency of PA. The compression comes from proof terms whose computations elaborate to ordinary deductions. The proof predicate is primitive recursive and the grammar supports binary numerals and nested abbreviations. These are the efficient-system conventions of A1. The encoding, including the proof-by-computation fragment, matters to the numerical answer.

## 4. The standing certificate

We give both the uniform proof that the chosen function works and the comparison required in A1. The latter alone would say nothing about expansion.

**Uniform proof.** Set $E(m)=2m+2$. The following 20 characters form a complete file:

```text
I*1...B10.10.B1..yQx
```

Its guard is $(1,0,0)$, its reference unrestricted and its goal `B (2,2) B (1,0) y`. For `Qx` the variable has price $(1,0,0)$, so quotation is permitted and gives the target `B (1,0) y`. Its price $(1,1,1)$ meets the second comparison with equality. Consequently the program checks a proof of
$$\forall x,y,m\quad V(x,y)\land L(x)\le m\ \Longrightarrow\ \exists z\;[V(z,\mathrm{box}(m,y))\land L(z)\le 2m+2],$$
where $\mathrm{box}(m,y)$ builds the code of `B m Y` from $y=\#Y$. Vacuous reference and zero coefficients have been simplified. The antecedent can be existentially quantified over $x$, giving uniform bounded inner necessitation. This holds also for formula families by substituting their **instance codes** for $y$. Externally, given an actual proof $x$ within $m$, `Q x m` is accepted and has length $1+L(x)+d(m)\le 2m+2$. These arguments cover all sentences and all budgets, including $m=0$ and files with nested definitions.

**Canonical comparison.** Take the represented expansion function just proved and the budget term $E^\sharp(m)=2m+2$ with the identical arithmetic graph. PA proves totality, uniqueness and monotonicity by the ordinary laws of addition and multiplication. For complete syntax, put $t=SS0\cdot v_0+SS0$, and write $a\le b$ as $\neg(\exists v_1, a+Sv_1=b)\to a=b$ with $v_1$ fresh. This is the usual order by the zero/successor cases of a difference; use $\exists z\,P=\neg\forall z\,\neg P$. The four actual Hilbert records, with formulas shown in mathematical notation, are:

1. $t=t$ by equality reflexivity.
2. $(t=t)\to(t\le t)$ by K, since the consequent expands to $\neg(\exists v_1,t+Sv_1=t)\to t=t$.
3. $t\le t$ by MP on records numbered 0 and 1.
4. $\forall v_0\;(t\le t)$ by generalization on record 2.

`PAbinChecker.lean` constructs these full formulas and records, checks them, proves the graph interpretation and counts the entire `H` file including the `F` target: 6,820 characters. The comparison is reflexive because §4 proved that the **chosen** function, rather than a minimization over proofs, is an expansion function. A1 explicitly permits this choice.

**Other bookkeeping.** For any two surface sentences the `M` constructor proves implication distribution with overhead 1: concatenate the two proofs after `M`. PA verifies its equation for arbitrary input proof codes and bounds, hence obtains the uniform formula by existential elimination and introduction. For quantifier distribution take a proof $u$ of a universal sentence of length $N$ or less. Surface universals use the raw `@` or template `!` syntax above; `L` is a closed defined predicate, not a binder in this grammar. Given $k$, `T u k` has length $L(u)+1+d(k)$ and returns the instance. PA proves this from the constructor equation for all $k$ at once, either from a variable proof code satisfying the check or using the closed computation for $u$. Thus the bound is $N+2+\operatorname{bitlen}(k)$, in particular within $2N+3+\lfloor\log_2\max(1,k)\rfloor$. The proof of a universal is charged before any specialization. Monotonicity of boxes is the PA derivation which retains the witness and uses transitivity on its length inequality, with the **inequality itself** as premise.

The canonical identity budget is internally regular as well. For either encoding of numerals above choose a fixed integer $C$ with $\lambda(k)\le C(1+\operatorname{bitlen}(k))$ by counting the constant-sized step per bit. For fixed $b\ge1$, the target $E(2\lambda(k))+b\lambda(k)$ is at most $D(1+n)$ for $D=(4+b)C+2$ and $n=\operatorname{bitlen}(k)$. PA proves $2^{n-1}\ge D(1+n)$ for $n\ge 4D+4$: at $n=4D+4$ use $2^{n-1}\ge\binom{n-1}{2}\ge D(n+1)$, then double. Since $2^{n-1}\le k$ for $k>0$, this supplies an arithmetic modulus. The following direct construction gives a much more precise bound for our program.

## 5. Exact threshold

### 5.1. Every budget from 75 on

Let $p=(2,1,1)$, $t=(p,\texttt{R Sis Sis})$, and $r=\texttt{D }t$. Write $J$ for the following file:

```text
ID10.1.1.RSisSis10.1.1.RSisSisAxx
```

Here `I` introduces (1) with this $r,t$; there is no special instruction for self-play in the proof checker. Both occurrences of `x` return `y`. The reference supplies $y=D(t)$ and $p\circ(1,0,0)=p$. Thus `Axx` returns `R Sis Sis`. It is exactly the target when the two registers contain the same search source. The price of `Axx` is $(2,1,1)$, meeting the first size comparison with equality at the identity bound. This proves the conditional **without** using a proof of itself: the formal variable $x$ in (1) is universally quantified. The price field has length 7 and the open run expression length 7, so $L(J)=1+(1+14)+14+3=33$.

Now form the closed file `A J J k` by literal concatenation with the terminated binary numeral. The result of checking each copy of $J$ is precisely the law coded by $D(t)$. The reference test succeeds. The guard and the length of the file are the same number:
$$2\cdot33+d(k)+1=68+\operatorname{bitlen}(k).$$
If this is at most $k$, the file checks and its conclusion is **literally** `R Sis k Sis k`. At 75 the length equals 75. Thereafter $\operatorname{bitlen}(k+1)\le\operatorname{bitlen}(k)+1$ by binary arithmetic, so the inequality persists. This supplies an actual file found by FairBot's finite search at every $k\ge75$. The verification works by checking the two proper subterms once each. It does not entail a recursive call to FairBot or a soundness axiom for PA.

### 5.2. Defection at 74

Here is a lower bound on **all** potential proofs, not an estimate based on the preceding construction. Every subfile of a file of length below 75 is also that short. The `H` encoding already has 88 bits in fixed fields, so none can occur. By induction no short successful check returns a raw formula or implication, and every law it returns comes from an `I` file. Indeed `T` and `M` would require a raw universal and an implication, respectively; `Q` gives a box; and `A` uses a law whose body passed the open check and hence is either a run or a box. In particular an `A` using a bare variable as its body cannot occur. This also proves the inductive assertions for every proper subtree.

Suppose that an `I` file has a law with body `R Sis Sis`. Its witness must infer `R Sis Sis`, as this is the query. The variable infers `y` and quotation infers a box, so the witness starts with `A`. Each operand uses at least one occurrence of `x` by the witness grammar. Thus the witness has at least three symbols and its price dominates $(2,1,1)$ coefficientwise. The bound for this goal is the identity, excluding the second comparison. Its guard must therefore dominate $(2,1,1)$ and the written schema has length at least $7+7=14$. The inference rule further requires a reference `D t'` where $t'$ also has body `R Sis Sis`.

A proof of `R Sis 74 Sis 74` below 75 would now have to be `A u v 74`. Its left premise is an `I` as in the previous paragraph, and its right must return **the precise law** `L D t' t'`. Thus the right premise is another `I` of the same kind, and the schema $t'$ too costs at least 14 symbols. Both premises cost at least $1+(1+14)+14+3=33$; the whole file costs at least $1+33+33+8=75$, a contradiction. Consequently the two copies defect at 74. Together with §5.1 this proves the certified interval $[75,75]$ for the specified system. No monotonicity of FairBot's output is assumed.

## 6. Verification scope

* `ExpansionAndPBL.lean` implements the proof terms, symbolic price and checking procedures, the exact character encoder and its length theorem, and FairBot's search predicate. It proves the open witness construction, the two literal certificates, expansion, specialization, the checked self-play files, the short-file exclusion and the threshold theorem. Its two parameters are the base Hilbert validation function and universal substitution on raw fields. The threshold theorem quantifies over **all** such functions, even unsound ones. The physical prefix and suffix of kernel records are part of the typed encoding. There is no premise asserting a proof of a tail, a correct implementation of FairBot by some other program, or a defecting budget.
* `PAbinChecker.lean` verifies the particular four-line comparison in the required Hilbert fragment and its file length. `verify_pabin.py` reproduces the physical records, parses and checks the symbolic certificates and exercises accepted and rejected files. The finite tests complement the proofs for unbounded $k$.
* The general PA elaboration and its primitive recursiveness, unique parsing, the PA meaning of the arithmetic shorthand, and the program-language interpretation are mathematical arguments in §§1–4. Lean does not compile proof terms to a Hilbert derivation or mechanize the universal register machine. The exact threshold is for this proof-term encoding of PA. Changing to a format with different inference rules or a mandatory expanded conclusion changes the proof-length problem.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#23](https://github.com/Math-for-AI-Safety/MAIS/issues/23) (`@jackringel`, 2026-08-21): MAIS-O16 / MAIS-A1 Problem 4.8: preliminary empirical code (progress).
- [Math-for-AI-Safety/MAIS#56](https://github.com/Math-for-AI-Safety/MAIS/issues/56) (`@ColombanD`, 2026-12-08): MAIS-O16: the expansion bound and a finite threshold, machine-checked in a neighbouring system (progress).
