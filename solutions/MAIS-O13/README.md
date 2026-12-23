# MAIS-O13: Provable Comparisons Between Exp-Log Terms in Arithmetic

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Overview

This bundle resolves **MAIS-O13** (Conjecture 4.1 of MAIS-A1) at full strength across all positive binary-numeral cost regimes, with Lean 4.33.0 proofs of the reductions and abstract enumeration argument (`--trust=0`, zero `sorry`, zero warnings, standard axioms only) and an independent numerical/symbolic verification suite.

### Headline Results

1. **Canonical Equal-Cost Disproof (Theorem 1):** For $\lambda(n) = \lfloor\log_2 n\rfloor + c$ ($a = 1$, arbitrary $c \ge 0$ and $\lambda(0)$), $m$-variable Diophantine non-solvability reduces to eventual comparison $t_1 \le^* t_2$ at exponential height $h_{\exp} \le 1$ and $\lambda$-depth $d_\lambda \le m$, refuting Conjecture 4.1 for every consistent r.e. extension of $\mathsf{PA}$.
2. **General Uniform-Cost Disproof (Theorem 2):** For **every** $a \ge 1, c \ge 0$ and arbitrary $\lambda(0)$, Diophantine non-solvability reduces to $t_1 \le^* t_2$ at $h_{\exp} \le 1$ and depth $d_\lambda \le m + 2$, via a Galois-free companion-matrix $a$-th power norm, modular schedule, single-variable geometric $p$-adic integrality guard, monic pure-power nonvanishing, and exact linear power-of-2 guard.
3. **Strict Asymptotic Dominance Amplification (Theorem 3):** A height-2 lift amplifies height-1 eventual comparison into $\Pi_1^0$-hardness of strict asymptotic dominance $t_1 \prec t_2$.
4. **Unequal-Cost Enderton Constructors (Theorem 4):** For **every** $a \ge 1, \Delta = b - a \ge 1, c_0 \ge 0$, $\lambda(n) = a\lfloor\log_2 n\rfloor + \Delta s_2(n) + c_0$ fails monotonicity and exponential-free $\mathcal{B}_0$ ($h_{\exp} = 0$) comparison is already $\Pi_1^0$-hard at $d_\lambda \le m + 2$, using a $2^e$-aligned $v_2$-extractor ($s = 2^e - (c_0 \bmod 2^e)$), binary-splitting preimages, and geometric $p$-adic integrality.
5. **Equal-Cost $\mathcal{B}_0$ Barriers (Theorem 5):** Exact unconditional proofs of the $\sqrt{2}$ binary zero-run bijection, the Ridout dyadic approximation inequality ($d \ge 3$), and the mod-16 Ramanujan–Nagell offset elimination ($\lambda(k^2+7) > \lambda(k^2) \iff k \in \{1,2,3,5,11,181\}$ modulo RN).
6. **Positive Repair — Collision-Free Semiring $\mathcal{B}_{\mathrm{CF}}$ & Envelope Calculus (Theorem 6):** Computable total decision procedure `decideCF` with sound and complete trichotomy uniformly for all $a \ge 1, c \ge 0$, covering iterated logarithms, quasi-polynomials $2^{\lambda^{[d]}(k)^r}$ ($r \ge 2$), $2^{k^p \lambda(k)^q}$, and arbitrary base-2 towers, together with a sound envelope calculus for terms with $2^{\lambda(k)}$ collisions.
7. **Fixed-Signature Realization (Proposition 4.6):** Balanced AST padding in $\{0, S, +, \cdot\}$ achieves exact uniform cost $a = 8, c = 2$ without extending the language of $\mathsf{PA}$.

## Files in This Bundle

- `PROOF_NOTE.md` — Complete mathematical proof note covering Theorems 1–6, Proposition 4.6, comparison to prior partial work, and the exact remaining open boundary (equal-cost $\mathcal{B}_0$ decidability).
- `ExpLogComparisons.lean` — Lean 4.33.0 (Mathlib) proofs of the listed reductions and supporting lemmas, verified with `lake env lean --trust=0` (zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `verify_o13.py` — Independent Python 3 numerical and symbolic test suite exercising all constructions, schedules, companion norms, $p$-adic guards, $2^e$-aligned preimages, Diophantine barriers, $\mathcal{B}_{\mathrm{CF}}$ ordering, and $\{0, S, +, \cdot\}$ uniform numerals.

## Reproducing Verification

```bash
# Lean 4.33.0 verification (run inside any Mathlib 4.33.0 project environment):
lake env lean --trust=0 ExpLogComparisons.lean

# Independent numerical and symbolic checks:
python3 verify_o13.py
```

## Key Verified Lean Declarations

- `MAIS_O13.evalN_elimComp`, `MAIS_O13.conjecture41_refuted_of_reduction`
- `MAIS_O13.a1_reduction_iff`, `MAIS_O13.buildPairA1_expHeight`, `MAIS_O13.buildPairA1_lamDepth`
- `MAIS_O13.compNorm_eval_pow_dvd`, `MAIS_O13.compNorm_complex_prod`, `MAIS_O13.normMv_complex_prod`
- `MAIS_O13.modSchedule_step`, `MAIS_O13.single_var_padic_integrality`, `MAIS_O13.monic_pure_power_nonvanishing`
- `MAIS_O13.general_a_reduction_iff`, `MAIS_O13.buildPairGeneral_expHeight`, `MAIS_O13.buildPairGeneral_lamDepth`
- `MAIS_O13.strict_dom_amplification`, `MAIS_O13.strictDomLift_expHeight`
- `MAIS_O13.unequal_not_monotone`, `MAIS_O13.v2_extractor_not_pow2`, `MAIS_O13.v2_extractor_pow2`
- `MAIS_O13.binary_splitting_exponents`, `MAIS_O13.unequal_preimage_step`, `MAIS_O13.unequal_height0_reduction_iff`
- `MAIS_O13.buildPairUnequal_expHeight`, `MAIS_O13.buildPairUnequal_lamDepth`
- `MAIS_O13.sqrt2_zero_run_bijection`, `MAIS_O13.ridout_dyadic_approx`, `MAIS_O13.ramanujan_nagell_offsets_1_to_6`, `MAIS_O13.ramanujan_nagell_implies_threshold`
- `MAIS_O13.CFAtom.superpoly_dom`, `MAIS_O13.CFMon.dom`, `MAIS_O13.decideCF_sound`, `MAIS_O13.exp2_lamUniform_le`, `MAIS_O13.exp2_lamUniform_gt`, `MAIS_O13.envelope_transfer`
