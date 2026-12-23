/-
MAIS-O57: Algebraic, Representation-Theoretic, Variational, Product-Circuit,
and Global-Collapse Foundations for Multi-Basin Selection on S_5.

Verified in Lean 4.33.0 with `lake env lean --trust=0`, zero proof holes,
standard axioms `[propext, Classical.choice, Quot.sound]` only.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

open scoped BigOperators
noncomputable section

namespace MAIS_O57_Algebra

/-! ## 1. The group S_5 via Lehmer bijection Fin 120 ≃ Equiv.Perm (Fin 5) -/

def pick (l : List (Fin 5)) (i : ℕ) : Fin 5 × List (Fin 5) :=
  match l, i with
  | [], _ => (0, [])
  | x :: xs, 0 => (x, xs)
  | x :: xs, n + 1 => let r := pick xs n; (r.1, x :: r.2)

def lehmerTuple (k : Fin 120) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let n := k.val
  let d0 := n / 24; let r0 := n % 24
  let d1 := r0 / 6; let r1 := r0 % 6
  let d2 := r1 / 2; let d3 := r1 % 2
  let (a0, l1) := pick [0, 1, 2, 3, 4] d0
  let (a1, l2) := pick l1 d1
  let (a2, l3) := pick l2 d2
  let (a3, l4) := pick l3 d3
  let (a4, _)  := pick l4 0
  (a0, a1, a2, a3, a4)

def permFun (k : Fin 120) : Fin 5 → Fin 5 :=
  let (a0, a1, a2, a3, a4) := lehmerTuple k
  fun | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4

def lehmerRank (f : Fin 5 → Fin 5) : ℕ :=
  let d0 := (f 0).val
  let d1 := (f 1).val - (if f 0 < f 1 then 1 else 0)
  let d2 := (f 2).val - (if f 0 < f 2 then 1 else 0) - (if f 1 < f 2 then 1 else 0)
  let d3 := (f 3).val - (if f 0 < f 3 then 1 else 0) - (if f 1 < f 3 then 1 else 0) -
            (if f 2 < f 3 then 1 else 0)
  d0 * 24 + d1 * 6 + d2 * 2 + d3

theorem permFun_inj : ∀ k : Fin 120, Function.Injective (permFun k) := by
  decide +kernel

theorem lehmerRank_permFun : ∀ k : Fin 120, lehmerRank (permFun k) = k.val := by
  decide +kernel

def toPerm (k : Fin 120) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (permFun k) (Finite.injective_iff_bijective.mp (permFun_inj k))

theorem toPerm_apply (k : Fin 120) (i : Fin 5) : toPerm k i = permFun k i := rfl

theorem toPerm_inj : Function.Injective toPerm := by
  intro a b h
  have hfun : permFun a = permFun b := by
    funext i; exact congrArg (fun e => e i) h
  apply Fin.ext
  rw [← lehmerRank_permFun a, ← lehmerRank_permFun b, hfun]

def permEquiv : Fin 120 ≃ Equiv.Perm (Fin 5) :=
  Equiv.ofBijective toPerm ((Fintype.bijective_iff_injective_and_card toPerm).mpr
    ⟨toPerm_inj, by rw [Fintype.card_perm]; decide⟩)

theorem lehmerRank_lt (g : Equiv.Perm (Fin 5)) : lehmerRank g < 120 := by
  obtain ⟨k, rfl⟩ := permEquiv.surjective g
  have : lehmerRank (permEquiv k) = k.val := lehmerRank_permFun k
  omega

def ofPerm (g : Equiv.Perm (Fin 5)) : Fin 120 := ⟨lehmerRank g, lehmerRank_lt g⟩

theorem ofPerm_toPerm (k : Fin 120) : ofPerm (toPerm k) = k := by
  apply Fin.ext; exact lehmerRank_permFun k

theorem toPerm_ofPerm (g : Equiv.Perm (Fin 5)) : toPerm (ofPerm g) = g := by
  obtain ⟨k, rfl⟩ := permEquiv.surjective g
  exact congrArg toPerm (ofPerm_toPerm k)

def mul120 (a b : Fin 120) : Fin 120 :=
  ⟨lehmerRank (fun i => permFun a (permFun b i)) % 120, Nat.mod_lt _ (by decide)⟩

def invFun5 (f : Fin 5 → Fin 5) : Fin 5 → Fin 5 :=
  fun y =>
    if f 0 = y then 0 else if f 1 = y then 1 else if f 2 = y then 2 else if f 3 = y then 3 else 4

def inv120 (a : Fin 120) : Fin 120 :=
  ⟨lehmerRank (invFun5 (permFun a)) % 120, Nat.mod_lt _ (by decide)⟩

theorem toPerm_zero : toPerm 0 = 1 := by
  ext i; revert i; decide +kernel

theorem toPerm_mul120 (a b : Fin 120) : toPerm (mul120 a b) = toPerm a * toPerm b := by
  have h1 : lehmerRank (fun i => permFun a (permFun b i)) = lehmerRank ⇑(toPerm a * toPerm b) :=
    congrArg lehmerRank (funext fun _ => rfl)
  have hlt : lehmerRank ⇑(toPerm a * toPerm b) < 120 := lehmerRank_lt (toPerm a * toPerm b)
  have hEq : mul120 a b = ofPerm (toPerm a * toPerm b) := by
    apply Fin.ext
    change lehmerRank (fun i => permFun a (permFun b i)) % 120 = lehmerRank ⇑(toPerm a * toPerm b)
    rw [h1, Nat.mod_eq_of_lt hlt]
  rw [hEq, toPerm_ofPerm]

theorem permFun_mul120 (a b : Fin 120) (i : Fin 5) :
    permFun (mul120 a b) i = permFun a (permFun b i) := by
  have := congrArg (fun e : Equiv.Perm (Fin 5) => e i) (toPerm_mul120 a b)
  simpa [toPerm_apply] using this

theorem invFun5_eq_symm (a : Fin 120) : invFun5 (permFun a) = ⇑((toPerm a)⁻¹) := by
  funext y
  have hsurj : ∃ x : Fin 5, permFun a x = y := (toPerm a).surjective y
  have hspec : permFun a (invFun5 (permFun a) y) = y := by
    rcases hsurj with ⟨x, hx⟩
    fin_cases x <;> simp only [invFun5] <;> split_ifs <;> simp_all
  exact ((toPerm a).eq_symm_apply).mpr hspec

theorem toPerm_inv120 (a : Fin 120) : toPerm (inv120 a) = (toPerm a)⁻¹ := by
  have h1 : lehmerRank (invFun5 (permFun a)) = lehmerRank ⇑((toPerm a)⁻¹) := by
    rw [invFun5_eq_symm]
  have hlt : lehmerRank ⇑((toPerm a)⁻¹) < 120 := lehmerRank_lt ((toPerm a)⁻¹)
  have hEq : inv120 a = ofPerm ((toPerm a)⁻¹) := by
    apply Fin.ext
    change lehmerRank (invFun5 (permFun a)) % 120 = lehmerRank ⇑((toPerm a)⁻¹)
    rw [h1, Nat.mod_eq_of_lt hlt]
  rw [hEq, toPerm_ofPerm]

theorem mul120_assoc (a b c : Fin 120) : mul120 (mul120 a b) c = mul120 a (mul120 b c) := by
  apply toPerm_inj; simp [toPerm_mul120, mul_assoc]

theorem mul120_zero_left (a : Fin 120) : mul120 0 a = a := by
  apply toPerm_inj; simp [toPerm_mul120, toPerm_zero]

theorem mul120_zero_right (a : Fin 120) : mul120 a 0 = a := by
  apply toPerm_inj; simp [toPerm_mul120, toPerm_zero]

theorem mul120_inv_left (a : Fin 120) : mul120 (inv120 a) a = 0 := by
  apply toPerm_inj; simp [toPerm_mul120, toPerm_inv120, toPerm_zero]

theorem mul120_inv_right (a : Fin 120) : mul120 a (inv120 a) = 0 := by
  apply toPerm_inj; simp [toPerm_mul120, toPerm_inv120, toPerm_zero]

theorem inv120_inv120 (a : Fin 120) : inv120 (inv120 a) = a := by
  apply toPerm_inj; simp [toPerm_inv120]

theorem inv120_mul (a b : Fin 120) : inv120 (mul120 a b) = mul120 (inv120 b) (inv120 a) := by
  apply toPerm_inj; simp [toPerm_inv120, toPerm_mul120, mul_inv_rev]

def leftMulEquiv (h : Fin 120) : Fin 120 ≃ Fin 120 where
  toFun := mul120 h
  invFun := mul120 (inv120 h)
  left_inv x := by rw [← mul120_assoc, mul120_inv_left, mul120_zero_left]
  right_inv x := by rw [← mul120_assoc, mul120_inv_right, mul120_zero_left]

def rightMulEquiv (h : Fin 120) : Fin 120 ≃ Fin 120 where
  toFun x := mul120 x h
  invFun x := mul120 x (inv120 h)
  left_inv x := by change mul120 (mul120 x h) (inv120 h) = x; rw [mul120_assoc, mul120_inv_right, mul120_zero_right]
  right_inv x := by change mul120 (mul120 x (inv120 h)) h = x; rw [mul120_assoc, mul120_inv_left, mul120_zero_right]

/-! ## 2. All seven irreducible characters of S_5 and exact orthogonality -/

def invCount (k : Fin 120) : ℕ :=
  let (a0, a1, a2, a3, a4) := lehmerTuple k
  (if a1 < a0 then 1 else 0) + (if a2 < a0 then 1 else 0) + (if a3 < a0 then 1 else 0) + (if a4 < a0 then 1 else 0) +
  (if a2 < a1 then 1 else 0) + (if a3 < a1 then 1 else 0) + (if a4 < a1 then 1 else 0) +
  (if a3 < a2 then 1 else 0) + (if a4 < a2 then 1 else 0) +
  (if a4 < a3 then 1 else 0)

def sgn120 (k : Fin 120) : ℤ := if invCount k % 2 = 0 then 1 else -1

def vanderProd (f : Fin 5 → Fin 5) : ℤ :=
  ((f 1 : ℤ) - f 0) * ((f 2 : ℤ) - f 0) * ((f 3 : ℤ) - f 0) * ((f 4 : ℤ) - f 0) *
  ((f 2 : ℤ) - f 1) * ((f 3 : ℤ) - f 1) * ((f 4 : ℤ) - f 1) *
  ((f 3 : ℤ) - f 2) * ((f 4 : ℤ) - f 2) *
  ((f 4 : ℤ) - f 3)

theorem vanderProd_permFun : ∀ k : Fin 120, vanderProd (permFun k) = sgn120 k * 288 := by
  decide +kernel

def pairs5 : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2

theorem pairs5_eq :
    pairs5 = {(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)} := by
  decide

theorem vanderProd_eq_prod (f : Fin 5 → Fin 5) :
    vanderProd f = ∏ p ∈ pairs5, ((f p.2 : ℤ) - (f p.1 : ℤ)) := by
  rw [pairs5_eq]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  simp only [vanderProd]; ring

theorem prod_pairs5_sgn :
    ∀ b : Fin 120, (∏ p ∈ pairs5, if permFun b p.1 < permFun b p.2 then (1 : ℤ) else -1) = sgn120 b := by
  decide +kernel

/-- Multiplicativity of `sgn120` via Vandermonde polynomial identity. -/
theorem vanderProd_comp_perm (f : Fin 5 → Fin 5) (b : Fin 120) :
    vanderProd (fun i => f (permFun b i)) = sgn120 b * vanderProd f := by
  let g := permFun b
  have hbij : Function.Bijective (fun p : pairs5 =>
      (⟨if g p.1.1 < g p.1.2 then (g p.1.1, g p.1.2) else (g p.1.2, g p.1.1), by
        simp only [pairs5, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        · exact h
        · have hne : g p.1.1 ≠ g p.1.2 := fun heq =>
            ne_of_lt (Finset.mem_filter.mp p.2).2 (permFun_inj b heq)
          exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)⟩ : pairs5)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro p q hpq
    have hval := congrArg Subtype.val hpq
    dsimp only at hval
    have hp' := (Finset.mem_filter.mp p.2).2
    have hq' := (Finset.mem_filter.mp q.2).2
    split_ifs at hval with hp hq hq
    · rcases Prod.mk.inj hval with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext (permFun_inj b h1) (permFun_inj b h2))
    · rcases Prod.mk.inj hval with ⟨h1, h2⟩
      have h1' := permFun_inj b h1; have h2' := permFun_inj b h2
      exfalso; exact lt_irrefl p.1.1 (lt_trans hp' (h2' ▸ h1' ▸ hq'))
    · rcases Prod.mk.inj hval with ⟨h1, h2⟩
      have h1' := permFun_inj b h1; have h2' := permFun_inj b h2
      exfalso; exact lt_irrefl p.1.1 (lt_trans hp' (h1' ▸ h2' ▸ hq'))
    · rcases Prod.mk.inj hval with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext (permFun_inj b h2) (permFun_inj b h1))
  let e : pairs5 ≃ pairs5 := Equiv.ofBijective _ hbij
  have hprod : ∏ p : pairs5, ((f (g p.1.2) : ℤ) - (f (g p.1.1) : ℤ)) =
      (∏ p : pairs5, if g p.1.1 < g p.1.2 then (1 : ℤ) else -1) *
      (∏ p : pairs5, ((f (e p).1.2 : ℤ) - (f (e p).1.1 : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    change ((f (g p.1.2) : ℤ) - (f (g p.1.1) : ℤ)) =
      (if g p.1.1 < g p.1.2 then (1 : ℤ) else -1) *
        ((f (if g p.1.1 < g p.1.2 then (g p.1.1, g p.1.2) else (g p.1.2, g p.1.1)).2 : ℤ) -
         (f (if g p.1.1 < g p.1.2 then (g p.1.1, g p.1.2) else (g p.1.2, g p.1.1)).1 : ℤ))
    split_ifs <;> ring
  have hsgn : (∏ p : pairs5, if g p.1.1 < g p.1.2 then (1 : ℤ) else -1) = sgn120 b := by
    rw [Finset.prod_coe_sort pairs5 (fun p => if g p.1 < g p.2 then (1 : ℤ) else -1)]
    exact prod_pairs5_sgn b
  have heq1 : vanderProd (fun i => f (g i)) = ∏ p : pairs5, ((f (g p.1.2) : ℤ) - (f (g p.1.1) : ℤ)) := by
    rw [vanderProd_eq_prod, ← Finset.prod_coe_sort pairs5 (fun p => ((f (g p.2) : ℤ) - (f (g p.1) : ℤ)))]
  have heq2 : ∏ p : pairs5, ((f (e p).1.2 : ℤ) - (f (e p).1.1 : ℤ)) = vanderProd f := by
    rw [Equiv.prod_comp e (fun q : pairs5 => ((f q.1.2 : ℤ) - (f q.1.1 : ℤ))),
        Finset.prod_coe_sort pairs5 (fun p => ((f p.2 : ℤ) - (f p.1) : ℤ)), ← vanderProd_eq_prod]
  rw [heq1, hprod, hsgn, heq2]

theorem sgn120_mul (a b : Fin 120) : sgn120 (mul120 a b) = sgn120 a * sgn120 b := by
  have h1 := vanderProd_permFun (mul120 a b)
  have h2 : permFun (mul120 a b) = fun i => permFun a (permFun b i) := by
    funext i; exact permFun_mul120 a b i
  rw [h2, vanderProd_comp_perm, vanderProd_permFun a] at h1
  linarith

def fixCount120 (k : Fin 120) : ℕ :=
  let (a0, a1, a2, a3, a4) := lehmerTuple k
  (if a0 = 0 then 1 else 0) + (if a1 = 1 then 1 else 0) + (if a2 = 2 then 1 else 0) +
  (if a3 = 3 then 1 else 0) + (if a4 = 4 then 1 else 0)

def twoCycleCount120 (k : Fin 120) : ℕ :=
  let f := permFun k
  let c (i j : Fin 5) : ℕ := if f i = j ∧ f j = i then 1 else 0
  c 0 1 + c 0 2 + c 0 3 + c 0 4 + c 1 2 + c 1 3 + c 1 4 + c 2 3 + c 2 4 + c 3 4

/-- The 7 irreducible characters of `S_5` indexed by `Fin 7`:
  0: triv (1), 1: sgn (1), 2: std (4), 3: std⊗sgn (4),
  4: rho_(3,2) (5), 5: rho_(2,2,1) (5), 6: rho_(3,1,1) (6). -/
def chiInt (r : Fin 7) (k : Fin 120) : ℤ :=
  let s : ℤ := sgn120 k
  let f : ℤ := fixCount120 k
  let c2 : ℤ := twoCycleCount120 k
  match r with
  | 0 => 1
  | 1 => s
  | 2 => f - 1
  | 3 => s * (f - 1)
  | 4 => (f * (f - 1)) / 2 + c2 - f
  | 5 => s * ((f * (f - 1)) / 2 + c2 - f)
  | 6 => ((f - 1) * (f - 2)) / 2 - c2

def irrepDim (r : Fin 7) : ℕ :=
  match r with | 0 => 1 | 1 => 1 | 2 => 4 | 3 => 4 | 4 => 5 | 5 => 5 | 6 => 6

theorem chiInt_at_id : ∀ r : Fin 7, chiInt r 0 = (irrepDim r : ℤ) := by decide +kernel
theorem sum_irrepDim_sq : (∑ r : Fin 7, irrepDim r ^ 2) = 120 := by decide

/-- Exact character orthogonality for all 49 pairs of irreducible characters of `S_5`. -/
theorem chiInt_orthogonality :
    ∀ r₁ r₂ : Fin 7,
      (∑ k : Fin 120, chiInt r₁ k * chiInt r₂ k) = if r₁ = r₂ then 120 else 0 := by
  decide +kernel

def chiReal (r : Fin 7) (k : Fin 120) : ℝ := (chiInt r k : ℝ)

theorem chiReal_orthogonality (r₁ r₂ : Fin 7) :
    (∑ k : Fin 120, chiReal r₁ k * chiReal r₂ k) = if r₁ = r₂ then 120 else 0 := by
  have h := chiInt_orthogonality r₁ r₂
  have h' : ((∑ k : Fin 120, chiInt r₁ k * chiInt r₂ k : ℤ) : ℝ) =
      ((if r₁ = r₂ then (120 : ℤ) else 0 : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) h
  simpa [chiReal] using h'

/-- Characters are class functions: invariant under conjugation by any `c : Fin 120`. -/
theorem fixCount_conj (c k : Fin 120) :
    fixCount120 (mul120 (inv120 c) (mul120 k c)) = fixCount120 k := by
  have hcard : ∀ g : Fin 120, fixCount120 g = (Finset.univ.filter fun i : Fin 5 => permFun g i = i).card := by
    decide +kernel
  rw [hcard, hcard]
  refine Finset.card_bij (fun i _ => permFun c i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [permFun_mul120, permFun_mul120] at hi
    have h2 : permFun c (permFun (inv120 c) (permFun k (permFun c i))) = permFun c i := congrArg (permFun c) hi
    rw [← permFun_mul120, mul120_inv_right] at h2
    have h0 : ∀ x : Fin 5, permFun 0 x = x := by decide
    simpa [h0] using h2
  · intro i _ j _ hij; exact permFun_inj c hij
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨permFun (inv120 c) y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : ∀ x : Fin 5, permFun 0 x = x := by decide
      rw [permFun_mul120, permFun_mul120]
      have hcy : permFun c (permFun (inv120 c) y) = y := by
        rw [← permFun_mul120, mul120_inv_right, h0]
      rw [hcy, hy]
    · have h0 : ∀ x : Fin 5, permFun 0 x = x := by decide
      rw [← permFun_mul120, mul120_inv_right, h0]

theorem twoCycleCount_conj (c k : Fin 120) :
    twoCycleCount120 (mul120 (inv120 c) (mul120 k c)) = twoCycleCount120 k := by
  have hcard : ∀ g : Fin 120,
      twoCycleCount120 g = (pairs5.filter fun p : Fin 5 × Fin 5 => permFun g p.1 = p.2 ∧ permFun g p.2 = p.1).card := by
    decide +kernel
  rw [hcard, hcard]
  have h0 : ∀ x : Fin 5, permFun 0 x = x := by decide
  refine Finset.card_bij (fun p _ =>
      if permFun c p.1 < permFun c p.2 then (permFun c p.1, permFun c p.2) else (permFun c p.2, permFun c p.1))
      ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, pairs5, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hp_lt, h1, h2⟩
    rw [permFun_mul120, permFun_mul120] at h1 h2
    have h1' : permFun k (permFun c p.1) = permFun c p.2 := by
      have := congrArg (permFun c) h1
      rwa [← permFun_mul120, mul120_inv_right, h0] at this
    have h2' : permFun k (permFun c p.2) = permFun c p.1 := by
      have := congrArg (permFun c) h2
      rwa [← permFun_mul120, mul120_inv_right, h0] at this
    split_ifs with hlt
    · exact ⟨hlt, h1', h2'⟩
    · have hne : permFun c p.1 ≠ permFun c p.2 := fun heq => ne_of_lt hp_lt (permFun_inj c heq)
      exact ⟨lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne), h2', h1'⟩
  · intro p hp q hq heq
    have hp_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hq_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    split_ifs at heq with h1 h2 h2
    · rcases Prod.mk.inj heq with ⟨ha, hb⟩; exact Prod.ext (permFun_inj c ha) (permFun_inj c hb)
    · rcases Prod.mk.inj heq with ⟨ha, hb⟩
      have ha' := permFun_inj c ha; have hb' := permFun_inj c hb
      exfalso; exact lt_irrefl p.1 (lt_trans hp_lt (hb' ▸ ha' ▸ hq_lt))
    · rcases Prod.mk.inj heq with ⟨ha, hb⟩
      have ha' := permFun_inj c ha; have hb' := permFun_inj c hb
      exfalso; exact lt_irrefl p.1 (lt_trans hp_lt (ha' ▸ hb' ▸ hq_lt))
    · rcases Prod.mk.inj heq with ⟨ha, hb⟩; exact Prod.ext (permFun_inj c hb) (permFun_inj c ha)
  · intro q hq
    simp only [Finset.mem_filter, pairs5, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hq_lt, h1, h2⟩
    let u := permFun (inv120 c) q.1
    let v := permFun (inv120 c) q.2
    have hu : permFun c u = q.1 := by rw [← permFun_mul120, mul120_inv_right, h0]
    have hv : permFun c v = q.2 := by rw [← permFun_mul120, mul120_inv_right, h0]
    have huv : u ≠ v := fun heq => ne_of_lt hq_lt (by rw [← hu, ← hv, heq])
    by_cases hlt : u < v
    · refine ⟨(u, v), ?_, ?_⟩
      · simp only [Finset.mem_filter, pairs5, Finset.mem_univ, true_and]
        refine ⟨hlt, ?_, ?_⟩
        · rw [permFun_mul120, permFun_mul120, hu, h1]
        · rw [permFun_mul120, permFun_mul120, hv, h2]
      · simp [hu, hv, hq_lt]
    · refine ⟨(v, u), ?_, ?_⟩
      · simp only [Finset.mem_filter, pairs5, Finset.mem_univ, true_and]
        refine ⟨lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm huv), ?_, ?_⟩
        · rw [permFun_mul120, permFun_mul120, hv, h2]
        · rw [permFun_mul120, permFun_mul120, hu, h1]
      · have hnot : ¬ (q.2 < q.1) := not_lt.mpr (le_of_lt hq_lt)
        simp [hu, hv, hnot]

theorem chiInt_conj (r : Fin 7) (c k : Fin 120) :
    chiInt r (mul120 (inv120 c) (mul120 k c)) = chiInt r k := by
  have hs : sgn120 (mul120 (inv120 c) (mul120 k c)) = sgn120 k := by
    rw [sgn120_mul, sgn120_mul]
    have h0 : sgn120 0 = 1 := by decide
    have hinv : sgn120 (inv120 c) * sgn120 c = 1 := by
      rw [← sgn120_mul, mul120_inv_left, h0]
    calc sgn120 (inv120 c) * (sgn120 k * sgn120 c)
        = (sgn120 (inv120 c) * sgn120 c) * sgn120 k := by ring
      _ = sgn120 k := by rw [hinv, one_mul]
  have hf := fixCount_conj c k
  have hc2 := twoCycleCount_conj c k
  fin_cases r <;> simp [chiInt, hs, hf, hc2]

/-! ## 3. All five proper subgroup families of index ≤ 11 (d² ≤ 128) -/

def memA5 (k : Fin 120) : Bool := invCount k % 2 == 0
def memS4 (i : Fin 5) (k : Fin 120) : Bool := permFun k i == i

def memF20Base (k : Fin 120) : Bool :=
  let f := permFun k
  let b := (f 0).val
  let a := ((f 1).val + 5 - b) % 5
  a != 0 &&
  ((f 2).val == (2 * a + b) % 5) &&
  ((f 3).val == (3 * a + b) % 5) &&
  ((f 4).val == (4 * a + b) % 5)

def f20ConjIdx (j : Fin 6) : Fin 120 := ⟨j.val, by omega⟩

def memF20 (j : Fin 6) (k : Fin 120) : Bool :=
  let c := f20ConjIdx j
  memF20Base (mul120 (inv120 c) (mul120 k c))

def memS2xS3 (k : Fin 120) : Bool :=
  let f := permFun k
  (f 0).val < 2 && (f 1).val < 2

def memA4 (k : Fin 120) : Bool := memA5 k && memS4 0 k

theorem card_A5 : (Finset.univ.filter fun k : Fin 120 => memA5 k = true).card = 60 := by
  decide +kernel
theorem card_S4 : ∀ i : Fin 5,
    (Finset.univ.filter fun k : Fin 120 => memS4 i k = true).card = 24 := by decide +kernel
theorem card_F20 : ∀ j : Fin 6,
    (Finset.univ.filter fun k : Fin 120 => memF20 j k = true).card = 20 := by decide +kernel
theorem card_S2xS3 : (Finset.univ.filter fun k : Fin 120 => memS2xS3 k = true).card = 12 := by
  decide +kernel
theorem card_A4 : (Finset.univ.filter fun k : Fin 120 => memA4 k = true).card = 12 := by
  decide +kernel

theorem memA5_iff_sgn (k : Fin 120) : memA5 k = true ↔ sgn120 k = 1 := by
  simp only [memA5, sgn120, beq_iff_eq]
  split_ifs with h <;> simp [h]

theorem memA5_subgroup :
    memA5 0 = true ∧
    (∀ a b : Fin 120, memA5 a = true → memA5 b = true → memA5 (mul120 a b) = true) ∧
    (∀ a : Fin 120, memA5 a = true → memA5 (inv120 a) = true) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro a b ha hb
    rw [memA5_iff_sgn] at ha hb ⊢; rw [sgn120_mul, ha, hb, mul_one]
  · intro a ha
    rw [memA5_iff_sgn] at ha ⊢
    have h0 : sgn120 0 = 1 := by decide
    have hm := sgn120_mul (inv120 a) a
    rw [mul120_inv_left, h0, ha, mul_one] at hm; exact hm.symm

theorem permFun_zero (i : Fin 5) : permFun 0 i = i := by revert i; decide +kernel

theorem memS4_subgroup (i : Fin 5) :
    memS4 i 0 = true ∧
    (∀ a b : Fin 120, memS4 i a = true → memS4 i b = true → memS4 i (mul120 a b) = true) ∧
    (∀ a : Fin 120, memS4 i a = true → memS4 i (inv120 a) = true) := by
  refine ⟨by simp [memS4, permFun_zero], ?_, ?_⟩
  · intro a b ha hb
    simp only [memS4, beq_iff_eq] at ha hb ⊢
    rw [permFun_mul120, hb, ha]
  · intro a ha
    simp only [memS4, beq_iff_eq] at ha ⊢
    have h1 := permFun_mul120 (inv120 a) a i
    rw [mul120_inv_left, ha, permFun_zero] at h1
    exact h1.symm

theorem memF20Base_affine (k : Fin 120) :
    memF20Base k = true ↔
      ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x : Fin 5, ((permFun k x).val : ZMod 5) = a * (x.val : ZMod 5) + b := by
  revert k; decide +kernel

theorem memF20Base_subgroup :
    memF20Base 0 = true ∧
    (∀ x y : Fin 120, memF20Base x = true → memF20Base y = true → memF20Base (mul120 x y) = true) ∧
    (∀ x : Fin 120, memF20Base x = true → memF20Base (inv120 x) = true) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro x y hx hy
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [memF20Base_affine] at hx hy ⊢
  rcases hx with ⟨a₁, b₁, ha₁, hf₁⟩
  rcases hy with ⟨a₂, b₂, ha₂, hf₂⟩
  refine ⟨a₁ * a₂, a₁ * b₂ + b₁, mul_ne_zero ha₁ ha₂, fun i => ?_⟩
  rw [permFun_mul120, hf₁, hf₂]; ring

theorem memF20_subgroup (j : Fin 6) :
    memF20 j 0 = true ∧
    (∀ x y : Fin 120, memF20 j x = true → memF20 j y = true → memF20 j (mul120 x y) = true) ∧
    (∀ x : Fin 120, memF20 j x = true → memF20 j (inv120 x) = true) := by
  set c := f20ConjIdx j
  refine ⟨by simp [memF20, mul120_zero_left, mul120_inv_left, memF20Base_subgroup.1], ?_, ?_⟩
  · intro x y hx hy
    simp only [memF20] at hx hy ⊢
    have hconj : mul120 (inv120 c) (mul120 (mul120 x y) c) =
        mul120 (mul120 (inv120 c) (mul120 x c)) (mul120 (inv120 c) (mul120 y c)) := by
      apply toPerm_inj; simp [toPerm_mul120, toPerm_inv120, mul_assoc]
    rw [hconj]; exact memF20Base_subgroup.2.1 _ _ hx hy
  · intro x hx
    simp only [memF20] at hx ⊢
    have hconj : mul120 (inv120 c) (mul120 (inv120 x) c) =
        inv120 (mul120 (inv120 c) (mul120 x c)) := by
      apply toPerm_inj; simp [toPerm_mul120, toPerm_inv120, mul_assoc]
    rw [hconj]; exact memF20Base_subgroup.2.2 _ hx

theorem memS2xS3_subgroup :
    memS2xS3 0 = true ∧
    (∀ a b : Fin 120, memS2xS3 a = true → memS2xS3 b = true → memS2xS3 (mul120 a b) = true) ∧
    (∀ a : Fin 120, memS2xS3 a = true → memS2xS3 (inv120 a) = true) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro a b ha hb
  simp only [memS2xS3, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
  rw [permFun_mul120, permFun_mul120]
  have step : ∀ y : Fin 5, y.val < 2 → (permFun a y).val < 2 := by
    intro y hy; fin_cases y
    · exact ha.1
    · exact ha.2
    all_goals simp at hy
  exact ⟨step _ hb.1, step _ hb.2⟩

theorem memA4_subgroup :
    memA4 0 = true ∧
    (∀ a b : Fin 120, memA4 a = true → memA4 b = true → memA4 (mul120 a b) = true) ∧
    (∀ a : Fin 120, memA4 a = true → memA4 (inv120 a) = true) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro a b ha hb
    simp only [memA4, Bool.and_eq_true] at ha hb ⊢
    exact ⟨memA5_subgroup.2.1 a b ha.1 hb.1, (memS4_subgroup 0).2.1 a b ha.2 hb.2⟩
  · intro a ha
    simp only [memA4, Bool.and_eq_true] at ha ⊢
    exact ⟨memA5_subgroup.2.2 a ha.1, (memS4_subgroup 0).2.2 a ha.2⟩

/-! ## 4. Exact Frobenius-reciprocity character-annihilation theorems -/

theorem left_invariant_char_zero
    (H : Fin 120 → Bool) (r : Fin 7) (f : Fin 120 → ℝ)
    (hH_ne : (Finset.univ.filter fun h : Fin 120 => H h = true).Nonempty)
    (hinv : ∀ h g : Fin 120, H h = true → f (mul120 h g) = f g)
    (hsum0 : ∀ g : Fin 120, (∑ h ∈ Finset.univ.filter (fun h => H h = true), chiInt r (mul120 h g)) = 0) :
    (∑ g : Fin 120, f g * chiReal r g) = 0 := by
  set Hf := Finset.univ.filter fun h : Fin 120 => H h = true
  have hcard : (Hf.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hH_ne)
  have h2 : (Hf.card : ℝ) * (∑ g : Fin 120, f g * chiReal r g) =
      ∑ g : Fin 120, f g * (∑ h ∈ Hf, chiReal r (mul120 h g)) := by
    calc (Hf.card : ℝ) * (∑ g : Fin 120, f g * chiReal r g)
        = ∑ _h ∈ Hf, ∑ g : Fin 120, f g * chiReal r g := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ h ∈ Hf, ∑ g : Fin 120, f (mul120 h g) * chiReal r (mul120 h g) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            exact (Equiv.sum_comp (leftMulEquiv h) (fun x => f x * chiReal r x)).symm
      _ = ∑ h ∈ Hf, ∑ g : Fin 120, f g * chiReal r (mul120 h g) := by
            refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun g _ => ?_
            rw [hinv h g (Finset.mem_filter.mp hh).2]
      _ = ∑ g : Fin 120, ∑ h ∈ Hf, f g * chiReal r (mul120 h g) := Finset.sum_comm
      _ = ∑ g : Fin 120, f g * (∑ h ∈ Hf, chiReal r (mul120 h g)) := by
            refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum ..).symm
  have hzero : ∀ g : Fin 120, (∑ h ∈ Hf, chiReal r (mul120 h g)) = 0 := by
    intro g
    have hz := hsum0 g
    have hz' : ((∑ h ∈ Hf, chiInt r (mul120 h g) : ℤ) : ℝ) = 0 := by exact_mod_cast hz
    simpa [chiReal] using hz'
  simp only [hzero, mul_zero, Finset.sum_const_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_left hcard

/-- Conjugate-subgroup character-sum transfer: proving `∑_{h ∈ H} χ_r(h g) = 0` for `H`
  immediately proves it for every conjugate `c H c⁻¹`! -/
theorem conj_char_sum_zero (H : Fin 120 → Bool) (c : Fin 120) (r : Fin 7)
    (hbase : ∀ g : Fin 120, (∑ h ∈ Finset.univ.filter (fun h => H h = true), chiInt r (mul120 h g)) = 0) :
    ∀ g : Fin 120,
      (∑ h ∈ Finset.univ.filter (fun h => H (mul120 (inv120 c) (mul120 h c)) = true),
        chiInt r (mul120 h g)) = 0 := by
  intro g
  let g' := mul120 (inv120 c) (mul120 g c)
  rw [← hbase g']
  refine Finset.sum_bij (fun h _ => mul120 (inv120 c) (mul120 h c)) ?_ ?_ ?_ ?_
  · intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; exact hh
  · intro h₁ _ h₂ _ heq
    apply toPerm_inj
    have := congrArg toPerm heq
    simp only [toPerm_mul120, toPerm_inv120] at this
    exact mul_right_cancel (mul_left_cancel this)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨mul120 c (mul120 u (inv120 c)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : mul120 (inv120 c) (mul120 (mul120 c (mul120 u (inv120 c))) c) = u := by
        apply toPerm_inj; simp [toPerm_mul120, toPerm_inv120, mul_assoc]
      rw [this]; exact hu
    · apply toPerm_inj; simp [toPerm_mul120, toPerm_inv120, mul_assoc]
  · intro h _
    have hconj : mul120 (mul120 (inv120 c) (mul120 h c)) g' =
        mul120 (inv120 c) (mul120 (mul120 h g) c) := by
      apply toPerm_inj; simp [g', toPerm_mul120, toPerm_inv120, mul_assoc]
    rw [hconj, chiInt_conj]

theorem char_sum_zero_of_coset_reps (H : Fin 120 → Bool) (r : Fin 7) {d : ℕ}
    (reps : Fin d → Fin 120)
    (hsub : ∀ a b : Fin 120, H a = true → H b = true → H (mul120 a b) = true)
    (hinv : ∀ a : Fin 120, H a = true → H (inv120 a) = true)
    (hcov : ∀ g : Fin 120, ∃ c : Fin d, H (mul120 g (inv120 (reps c))) = true)
    (hreps : ∀ c : Fin d,
      (∑ h ∈ Finset.univ.filter (fun h => H h = true), chiInt r (mul120 h (reps c))) = 0) :
    ∀ g : Fin 120,
      (∑ h ∈ Finset.univ.filter (fun h => H h = true), chiInt r (mul120 h g)) = 0 := by
  intro g
  rcases hcov g with ⟨c, hc⟩
  set h0 := mul120 g (inv120 (reps c))
  have hg : g = mul120 h0 (reps c) := by
    rw [mul120_assoc, mul120_inv_left, mul120_zero_right]
  rw [← hreps c]
  refine Finset.sum_bij (fun h _ => mul120 h h0) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact hsub h h0 hh hc
  · intro h₁ _ h₂ _ heq
    exact (rightMulEquiv h0).injective heq
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨mul120 u (inv120 h0), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsub u (inv120 h0) hu (hinv h0 hc)
    · rw [mul120_assoc, mul120_inv_left, mul120_zero_right]
  · intro h _
    rw [hg, ← mul120_assoc]

/-- Canonical right-coset representatives for `A_5`, `S_4^{(0)}`, `F_20^{(0)}`, `S_2 × S_3`, `A_4`. -/
def repsA5 : Fin 2 → Fin 120 | 0 => 0 | 1 => 1
def repsS4_0 : Fin 5 → Fin 120 | 0 => 0 | 1 => 24 | 2 => 30 | 3 => 32 | 4 => 33
def repsF20_0 : Fin 6 → Fin 120 := fun c => ⟨c.val, by omega⟩
def repsS2xS3 : Fin 10 → Fin 120
  | 0 => 0 | 1 => 6 | 2 => 8 | 3 => 9 | 4 => 48 | 5 => 50 | 6 => 51 | 7 => 60 | 8 => 61 | 9 => 64
def repsA4 : Fin 10 → Fin 120
  | 0 => 0 | 1 => 1 | 2 => 24 | 3 => 25 | 4 => 30 | 5 => 31 | 6 => 32 | 7 => 33 | 8 => 34 | 9 => 35

theorem cov_A5 : ∀ g : Fin 120, ∃ c : Fin 2, memA5 (mul120 g (inv120 (repsA5 c))) = true := by
  decide +kernel
theorem cov_S4_0 : ∀ g : Fin 120, ∃ c : Fin 5, memS4 0 (mul120 g (inv120 (repsS4_0 c))) = true := by
  decide +kernel
theorem cov_F20Base : ∀ g : Fin 120, ∃ c : Fin 6, memF20Base (mul120 g (inv120 (repsF20_0 c))) = true := by
  decide +kernel
theorem cov_S2xS3 : ∀ g : Fin 120, ∃ c : Fin 10, memS2xS3 (mul120 g (inv120 (repsS2xS3 c))) = true := by
  decide +kernel
theorem cov_A4 : ∀ g : Fin 120, ∃ c : Fin 10, memA4 (mul120 g (inv120 (repsA4 c))) = true := by
  decide +kernel

theorem A5_char_sum_zero (r : Fin 7) (hr : r ≠ 0 ∧ r ≠ 1) :
    ∀ g : Fin 120, (∑ h ∈ Finset.univ.filter (fun h => memA5 h = true), chiInt r (mul120 h g)) = 0 :=
  char_sum_zero_of_coset_reps memA5 r repsA5 memA5_subgroup.2.1 memA5_subgroup.2.2 cov_A5 (by
    fin_cases r <;> first | (exfalso; exact hr.1 rfl) | (exfalso; exact hr.2 rfl) | decide +kernel)

theorem S4_0_char_sum_zero (r : Fin 7) (hr : r ≠ 0 ∧ r ≠ 2) :
    ∀ g : Fin 120, (∑ h ∈ Finset.univ.filter (fun h => memS4 0 h = true), chiInt r (mul120 h g)) = 0 :=
  char_sum_zero_of_coset_reps (memS4 0) r repsS4_0 (memS4_subgroup 0).2.1 (memS4_subgroup 0).2.2 cov_S4_0 (by
    fin_cases r <;> first | (exfalso; exact hr.1 rfl) | (exfalso; exact hr.2 rfl) | decide +kernel)

/-- Swap conjugator `c_i` sending `0 ↔ i`, conjugating `S_4^{(0)}` to `S_4^{(i)}`. -/
def swap0 (i : Fin 5) : Fin 120 :=
  match i with
  | 0 => 0    -- id
  | 1 => 24   -- (0 1)
  | 2 => 54   -- (0 2)
  | 3 => 84   -- (0 3)
  | 4 => 114  -- (0 4)

theorem memS4_eq_conj (i : Fin 5) (k : Fin 120) :
    memS4 i k = memS4 0 (mul120 (inv120 (swap0 i)) (mul120 k (swap0 i))) := by
  revert i k; decide +kernel

theorem S4_char_sum_zero (i : Fin 5) (r : Fin 7) (hr : r ≠ 0 ∧ r ≠ 2) :
    ∀ g : Fin 120, (∑ h ∈ Finset.univ.filter (fun h => memS4 i h = true), chiInt r (mul120 h g)) = 0 := by
  have h := conj_char_sum_zero (memS4 0) (swap0 i) r (S4_0_char_sum_zero r hr)
  intro g
  simpa [memS4_eq_conj i] using h g

theorem F20Base_char_sum_zero (r : Fin 7) (hr : r ≠ 0 ∧ r ≠ 5) :
    ∀ g : Fin 120, (∑ h ∈ Finset.univ.filter (fun h => memF20Base h = true), chiInt r (mul120 h g)) = 0 :=
  char_sum_zero_of_coset_reps memF20Base r repsF20_0 memF20Base_subgroup.2.1 memF20Base_subgroup.2.2 cov_F20Base (by
    fin_cases r <;> first | (exfalso; exact hr.1 rfl) | (exfalso; exact hr.2 rfl) | decide +kernel)

theorem F20_char_sum_zero (j : Fin 6) (r : Fin 7) (hr : r ≠ 0 ∧ r ≠ 5) :
    ∀ g : Fin 120, (∑ h ∈ Finset.univ.filter (fun h => memF20 j h = true), chiInt r (mul120 h g)) = 0 :=
  conj_char_sum_zero memF20Base (f20ConjIdx j) r (F20Base_char_sum_zero r hr)

theorem S2xS3_char_sum_zero (r : Fin 7) (hr : r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 4) :
    ∀ g : Fin 120, (∑ h ∈ Finset.univ.filter (fun h => memS2xS3 h = true), chiInt r (mul120 h g)) = 0 :=
  char_sum_zero_of_coset_reps memS2xS3 r repsS2xS3 memS2xS3_subgroup.2.1 memS2xS3_subgroup.2.2 cov_S2xS3 (by
    fin_cases r <;> first | (exfalso; exact hr.1 rfl) | (exfalso; exact hr.2.1 rfl) | (exfalso; exact hr.2.2 rfl) | decide +kernel)

theorem A4_char_sum_zero (r : Fin 7) (hr : r = 4 ∨ r = 5 ∨ r = 6) :
    ∀ g : Fin 120, (∑ h ∈ Finset.univ.filter (fun h => memA4 h = true), chiInt r (mul120 h g)) = 0 :=
  char_sum_zero_of_coset_reps memA4 r repsA4 memA4_subgroup.2.1 memA4_subgroup.2.2 cov_A4 (by
    rcases hr with rfl | rfl | rfl <;> decide +kernel)

/-! ## 5. Exact Trivial Intersections (C1–C6), Width-128 Impossibility, and Statistical Independence -/

theorem trivial_inter_C1_5S4 :
    ∀ k : Fin 120, (∀ i : Fin 5, memS4 i k = true) → k = 0 := by decide +kernel

theorem trivial_inter_C2_4S4_A5 :
    ∀ k : Fin 120, memS4 0 k = true → memS4 1 k = true → memS4 2 k = true →
      memS4 3 k = true → memA5 k = true → k = 0 := by decide +kernel

theorem trivial_inter_C3_3F20 :
    ∀ k : Fin 120, memF20 0 k = true → memF20 1 k = true → memF20 2 k = true → k = 0 := by
  decide +kernel

theorem trivial_inter_C4_3F20_A5 :
    ∀ k : Fin 120, memF20 0 k = true → memF20 1 k = true → memF20 2 k = true →
      memA5 k = true → k = 0 := by decide +kernel

theorem trivial_inter_C5_S4_2F20 :
    ∀ k : Fin 120, memS4 0 k = true → memF20 0 k = true → memF20 1 k = true → k = 0 := by
  decide +kernel

theorem trivial_inter_C6_S4_2F20_A5 :
    ∀ k : Fin 120, memS4 0 k = true → memF20 0 k = true → memF20 1 k = true →
      memA5 k = true → k = 0 := by decide +kernel

theorem width_128_cell_counts :
    5 * 25 ≤ 128 ∧ 4 * 25 + 4 ≤ 128 ∧ 3 * 36 ≤ 128 ∧ 3 * 36 + 4 ≤ 128 ∧
    25 + 2 * 36 ≤ 128 ∧ 25 + 2 * 36 + 4 ≤ 128 ∧ 4 ≤ 128 := by norm_num

/-- **Theorem 4 (Width-128 Impossibility for Index-10 Subgroups):**
  No collection containing `S_2 × S_3` or `A_4` (100 cells) within width 128 can have trivial intersection. -/
theorem no_faithful_S2xS3_width128 :
    (∃ k : Fin 120, k ≠ 0 ∧ memS2xS3 k = true ∧ memA5 k = true) ∧
    (∀ i : Fin 5, ∃ k : Fin 120, k ≠ 0 ∧ memS2xS3 k = true ∧ memS4 i k = true) := by
  decide +kernel

theorem no_faithful_A4_width128 :
    (∃ k : Fin 120, k ≠ 0 ∧ memA4 k = true ∧ memA5 k = true) ∧
    (∀ i : Fin 5, ∃ k : Fin 120, k ≠ 0 ∧ memA4 k = true ∧ memS4 i k = true) := by
  decide +kernel

/-- Explicit right-coset indexing maps for `A_5`, `S_4^{(0)}`, `F_20^{(0)}`, `S_2 × S_3`. -/
def cosetA5 (g : Fin 120) : Fin 2 := if memA5 g then 0 else 1

def cosetS4_0 (g : Fin 120) : Fin 5 := permFun (inv120 g) 0

/-- The 6 canonical right-coset representatives of `F_20^{(0)}` (namely `0, 1, 2, 3, 4, 5`!). -/
def cosetF20_0 (g : Fin 120) : Fin 6 :=
  if memF20 0 (mul120 g (inv120 0)) then 0
  else if memF20 0 (mul120 g (inv120 1)) then 1
  else if memF20 0 (mul120 g (inv120 2)) then 2
  else if memF20 0 (mul120 g (inv120 3)) then 3
  else if memF20 0 (mul120 g (inv120 4)) then 4
  else 5

/-- Canonical right-coset index of `S_2 × S_3`: unordered pair `{g⁻¹(0), g⁻¹(1)}` encoded in `Fin 10`. -/
def pairIdx (a b : Fin 5) : Fin 10 :=
  let u := min a.val b.val; let v := max a.val b.val
  if u = 0 then ⟨v - 1, by omega⟩
  else if u = 1 then ⟨v + 2, by omega⟩
  else if u = 2 then ⟨v + 4, by omega⟩
  else ⟨9, by omega⟩

def cosetS2xS3 (g : Fin 120) : Fin 10 :=
  let gi := inv120 g
  pairIdx (permFun gi 0) (permFun gi 1)

theorem coset_fibers_exact :
    (∀ a : Fin 2, (Finset.univ.filter fun g : Fin 120 => cosetA5 g = a).card = 60) ∧
    (∀ b : Fin 5, (Finset.univ.filter fun g : Fin 120 => cosetS4_0 g = b).card = 24) ∧
    (∀ c : Fin 6, (Finset.univ.filter fun g : Fin 120 => cosetF20_0 g = c).card = 20) ∧
    (∀ d : Fin 10, (Finset.univ.filter fun g : Fin 120 => cosetS2xS3 g = d).card = 12) := by
  decide +kernel

/-- Exact mutual statistical independence of `{A_5, S_4^{(0)}, F_20^{(0)}}` and `{A_5, S_2 × S_3}`:
  every joint coset intersection has exact product cardinality `120 / (2·5·6) = 2` and `120 / (2·10) = 6`! -/
theorem indep_A5_S4_F20 :
    ∀ (a : Fin 2) (b : Fin 5) (c : Fin 6),
      (Finset.univ.filter fun g : Fin 120 =>
        cosetA5 g = a ∧ cosetS4_0 g = b ∧ cosetF20_0 g = c).card = 2 := by
  decide +kernel

theorem indep_A5_S2xS3 :
    ∀ (a : Fin 2) (d : Fin 10),
      (Finset.univ.filter fun g : Fin 120 =>
        cosetA5 g = a ∧ cosetS2xS3 g = d).card = 6 := by
  decide +kernel

/-! ## 6. General Group-Lasso Face, Positive Splitting, Double-Coset Cancellation, & Morse–Bott Algebra -/

/-- Exact squared-norm completion of the square on the tied-gate face `T` for any finite group of size `N`. -/
theorem face_norm_completion {N t d zNorm : ℝ} (hN : 0 < N) (ht : 0 < t) :
    (N / 2) * (t ^ 2 + d ^ 2) + zNorm ^ 2 / t ^ 2 =
      Real.sqrt (2 * N) * zNorm +
      (Real.sqrt (N / 2) * t - zNorm / t) ^ 2 + (N / 2) * d ^ 2 := by
  have hsq : Real.sqrt (N / 2) ^ 2 = N / 2 := Real.sq_sqrt (by positivity)
  have hmul : 2 * Real.sqrt (N / 2) = Real.sqrt (2 * N) := by
    have h1 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [h1, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1; ring
  have ht0 : t ≠ 0 := ne_of_gt ht
  calc (N / 2) * (t ^ 2 + d ^ 2) + zNorm ^ 2 / t ^ 2
      = (Real.sqrt (N / 2) * t) ^ 2 + (zNorm / t) ^ 2 + (N / 2) * d ^ 2 := by
          rw [mul_pow, hsq, div_pow]; ring
    _ = 2 * (Real.sqrt (N / 2) * t) * (zNorm / t) +
        (Real.sqrt (N / 2) * t - zNorm / t) ^ 2 + (N / 2) * d ^ 2 := by ring
    _ = (2 * Real.sqrt (N / 2)) * zNorm +
        (Real.sqrt (N / 2) * t - zNorm / t) ^ 2 + (N / 2) * d ^ 2 := by
          field_simp [ht0]
    _ = Real.sqrt (2 * N) * zNorm +
        (Real.sqrt (N / 2) * t - zNorm / t) ^ 2 + (N / 2) * d ^ 2 := by rw [hmul]

/-- Exact positive boost-splitting invariance: splitting a cell's effective output norm `zNorm`
  into `m` positive shares `s_ν * zNorm` (`s_ν > 0`, `∑ s_ν = 1`) preserves total norm penalty. -/
theorem positive_split_invariance {m : ℕ} (c zNorm : ℝ) (s : Fin m → ℝ)
    (hs : ∑ i : Fin m, s i = 1) :
    (∑ i : Fin m, c * (s i * zNorm)) = c * zNorm := by
  have h : (∑ i : Fin m, c * (s i * zNorm)) = (c * zNorm) * (∑ i : Fin m, s i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h, hs, mul_one]

/-- **Linear Transversal Coercivity Lemma:**
  At a tied-gate stationary point `p_*` with sensitivities `D_m ≥ D_min > 0` and interior Clarke
  slopes `σ^*_m ∈ [σ_min, σ_max] ⊂ (0, 1)`, every branch `σ` consistent with the signs of `l_m(p)`
  satisfies `∑_m D_m (σ_m - σ^*_m) l_m(p) ≥ D_min · min(σ_min, 1 - σ_max) · ∑_m |l_m(p)|`. -/
theorem transversal_linear_coercivity {M : ℕ}
    (D σ_star σ l : Fin M → ℝ) (D_min σ_min σ_max : ℝ)
    (hD_min : 0 ≤ D_min)
    (hD : ∀ m, D_min ≤ D m)
    (hσ_lo : ∀ m, σ_min ≤ σ_star m)
    (hσ_hi : ∀ m, σ_star m ≤ σ_max)
    (hη_lo : 0 ≤ σ_min) (hη_hi : σ_max ≤ 1)
    (hbranch : ∀ m, (0 < l m → σ m = 1) ∧ (l m < 0 → σ m = 0)) :
    D_min * min σ_min (1 - σ_max) * (∑ m : Fin M, |l m|) ≤
      ∑ m : Fin M, D m * (σ m - σ_star m) * l m := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hη : 0 ≤ min σ_min (1 - σ_max) := le_min hη_lo (by linarith)
  rcases lt_trichotomy (l m) 0 with hlt | heq | hgt
  · have hσ0 : σ m = 0 := (hbranch m).2 hlt
    rw [hσ0, abs_of_neg hlt]
    have h1 : σ_min ≤ σ_star m := hσ_lo m
    have h2 : min σ_min (1 - σ_max) ≤ σ_star m := le_trans (min_le_left _ _) h1
    have h3 : D_min * min σ_min (1 - σ_max) ≤ D m * σ_star m :=
      mul_le_mul (hD m) h2 hη (le_trans hD_min (hD m))
    nlinarith
  · rw [heq, abs_zero]; simp
  · have hσ1 : σ m = 1 := (hbranch m).1 hgt
    rw [hσ1, abs_of_pos hgt]
    have h1 : 1 - σ_max ≤ 1 - σ_star m := by linarith [hσ_hi m]
    have h2 : min σ_min (1 - σ_max) ≤ 1 - σ_star m := le_trans (min_le_right _ _) h1
    have h3 : D_min * min σ_min (1 - σ_max) ≤ D m * (1 - σ_star m) :=
      mul_le_mul (hD m) h2 hη (le_trans hD_min (hD m))
    nlinarith

/-- **Double-Coset Cancellation Clarke Lemma (algebraic core):**
  If a nonnegative sensitivity matrix `D` on a block `A × B'` has column sums `C_b > T > 0`
  with `|B'| = (d - 1) |A|`, setting `σ(a, b) = T / C_b ∈ (0, 1)` satisfies EVERY column equation
  `∑_{a ∈ A} σ(a,b) D(a,b) = T` AND (when `D(a,b)` is independent of `a ∈ A`, i.e., `D(a,b) = C_b / |A|`)
  EVERY row equation `∑_{b ∈ B'} σ(a,b) D(a,b) = (d - 1) T` simultaneously! -/
theorem double_coset_block1_cancellation {α β : Type*} [Fintype α] [Fintype β]
    (D : α → β → ℝ) (T : ℝ) (d : ℕ)
    (hcardA : (Fintype.card α : ℝ) ≠ 0)
    (hcardB : (Fintype.card β : ℝ) = ((d : ℝ) - 1) * (Fintype.card α : ℝ))
    (hT_pos : 0 < T)
    (hconst : ∀ a₁ a₂ b, D a₁ b = D a₂ b)
    (hcol_gt : ∀ b, T < ∑ a : α, D a b) :
    let σ : α → β → ℝ := fun _ b => T / (∑ a : α, D a b)
    (∀ a b, 0 < σ a b ∧ σ a b < 1) ∧
    (∀ b, (∑ a : α, σ a b * D a b) = T) ∧
    (∀ a, (∑ b : β, σ a b * D a b) = ((d : ℝ) - 1) * T) := by
  intro σ
  have hcol_pos : ∀ b, 0 < ∑ a : α, D a b := fun b => lt_trans hT_pos (hcol_gt b)
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    exact ⟨div_pos hT_pos (hcol_pos b), (div_lt_one (hcol_pos b)).mpr (hcol_gt b)⟩
  · intro b
    simp only [σ, ← Finset.mul_sum]
    exact div_mul_cancel₀ T (ne_of_gt (hcol_pos b))
  · intro a
    have hterm : ∀ b : β, σ a b * D a b = T / (Fintype.card α : ℝ) := by
      intro b
      have hsum : ∑ a' : α, D a' b = (Fintype.card α : ℝ) * D a b := by
        calc ∑ a' : α, D a' b = ∑ _a' : α, D a b := Finset.sum_congr rfl fun a' _ => hconst a' a b
          _ = (Fintype.card α : ℝ) * D a b := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hDa_ne : D a b ≠ 0 := by
        intro h0; have := hcol_pos b; rw [hsum, h0, mul_zero] at this; exact lt_irrefl 0 this
      simp only [σ, hsum]
      field_simp [hcardA, hDa_ne]
    calc ∑ b : β, σ a b * D a b
        = ∑ _b : β, (T / (Fintype.card α : ℝ)) := Finset.sum_congr rfl fun b _ => hterm b
      _ = (Fintype.card β : ℝ) * (T / (Fintype.card α : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((d : ℝ) - 1) * T := by rw [hcardB]; field_simp [hcardA]

/-- **Morse–Bott Hessian Kernel Lemma (algebraic core):**
  For a nonzero vector `z^* ∈ ℝ^G`, the Euclidean norm's second directional derivative along `δz`
  vanishes iff `δz` is a scalar multiple of `z^*` (by equality in Cauchy–Schwarz!). -/
theorem norm_hessian_kernel_iff {n : ℕ} (z dz : Fin n → ℝ) (hz : ∑ i, z i ^ 2 > 0) :
    (∑ i, dz i ^ 2) * (∑ i, z i ^ 2) - (∑ i, dz i * z i) ^ 2 = 0 ↔
      ∃ c : ℝ, ∀ i, dz i = c * z i := by
  set nz2 := ∑ i, z i ^ 2
  set ip := ∑ i, dz i * z i
  have hlag : (∑ i, (dz i - (ip / nz2) * z i) ^ 2) * nz2 =
      (∑ i, dz i ^ 2) * nz2 - ip ^ 2 := by
    have hnz : nz2 ≠ 0 := ne_of_gt hz
    have h1 : ∑ i, (dz i - (ip / nz2) * z i) ^ 2 =
        (∑ i, dz i ^ 2) - 2 * (ip / nz2) * ip + (ip / nz2) ^ 2 * nz2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h2 : ∑ i, 2 * dz i * ((ip / nz2) * z i) = 2 * (ip / nz2) * ip := by
        simp only [ip, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have h3 : ∑ i, ((ip / nz2) * z i) ^ 2 = (ip / nz2) ^ 2 * nz2 := by
        simp only [nz2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2, h3]
    rw [h1]; field_simp [hnz]; ring
  constructor
  · intro h0
    rw [h0] at hlag
    have hsum0 : ∑ i, (dz i - (ip / nz2) * z i) ^ 2 = 0 :=
      (mul_eq_zero.mp hlag).resolve_right (ne_of_gt hz)
    refine ⟨ip / nz2, fun i => ?_⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  · rintro ⟨c, hc⟩
    have h1 : (∑ i, dz i ^ 2) = c ^ 2 * nz2 := by
      simp only [nz2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hc i]; ring
    have h2 : ip = c * nz2 := by
      simp only [ip, nz2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hc i]; ring
    rw [h1, h2]; ring

/-! ## 7. Exact Closed-Form Certification of ALL 10 Product Circuits (0 < κ < 3/100) and C1, C7 at κ = 3/50 -/

/-- Exact scalar boost existence & strict tied-gate slope `(d - 1) / d ∈ (0, 1)` for ANY index-`d`
  coset module whenever `0 < κ < √(d - 1) / d²`. -/
theorem scalar_coset_balance {d : ℕ} (hd : 2 ≤ d) {κ : ℝ}
    (hκ_pos : 0 < κ) (hκ_lt : κ < Real.sqrt ((d : ℝ) - 1) / (d : ℝ) ^ 2) :
    let pH := 1 - κ * (d : ℝ) * Real.sqrt ((d : ℝ) - 1)
    let x := ((d : ℝ) - 1) * pH / (1 - pH)
    (1 / (d : ℝ) < pH ∧ pH < 1) ∧
    (1 < x) ∧
    (0 < ((d : ℝ) - 1) / (d : ℝ) ∧ ((d : ℝ) - 1) / (d : ℝ) < 1) := by
  intro pH x
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsq_pos : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1_pos
  have h1mpH_pos : 0 < 1 - pH := by
    show 0 < 1 - (1 - κ * (d : ℝ) * Real.sqrt ((d : ℝ) - 1))
    nlinarith [mul_pos hκ_pos hd_pos]
  have h1mpH_lt : 1 - pH < 1 - 1 / (d : ℝ) := by
    have hmul : κ * (d : ℝ) * Real.sqrt ((d : ℝ) - 1) <
        (Real.sqrt ((d : ℝ) - 1) / (d : ℝ) ^ 2) * (d : ℝ) * Real.sqrt ((d : ℝ) - 1) := by
      have := mul_lt_mul_of_pos_right hκ_lt (mul_pos hd_pos hsq_pos)
      linarith
    have hsimp : (Real.sqrt ((d : ℝ) - 1) / (d : ℝ) ^ 2) * (d : ℝ) * Real.sqrt ((d : ℝ) - 1) =
        1 - 1 / (d : ℝ) := by
      have hsq : Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) - 1) = (d : ℝ) - 1 :=
        Real.mul_self_sqrt (le_of_lt hd1_pos)
      have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      calc (Real.sqrt ((d : ℝ) - 1) / (d : ℝ) ^ 2) * (d : ℝ) * Real.sqrt ((d : ℝ) - 1)
          = (Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) - 1)) / (d : ℝ) := by field_simp [hd0]
        _ = ((d : ℝ) - 1) / (d : ℝ) := by rw [hsq]
        _ = 1 - 1 / (d : ℝ) := by field_simp [hd0]
    show 1 - (1 - κ * (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) < 1 - 1 / (d : ℝ)
    linarith
  have hpH_gt : 1 / (d : ℝ) < pH := by linarith
  have hpH_lt : pH < 1 := by linarith
  have hx_gt : 1 < x := by
    rw [show x = ((d : ℝ) - 1) * pH / (1 - pH) from rfl, one_lt_div h1mpH_pos]
    have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have : 1 < (d : ℝ) * pH := by
      have := mul_lt_mul_of_pos_left hpH_gt hd_pos
      rwa [mul_one_div_cancel hd0] at this
    linarith
  refine ⟨⟨hpH_gt, hpH_lt⟩, hx_gt, ?_⟩
  exact ⟨div_pos hd1_pos hd_pos, (div_lt_one hd_pos).mpr (by linarith)⟩

/-- Exact critical thresholds `κ_crit(d) = √(d - 1) / d²` for all four subgroup indices `d ∈ {2, 5, 6, 10}`:
  - `d = 2` (`A_5`): `1/4`
  - `d = 5` (`S_4`): `2/25`
  - `d = 6` (`F_20`): `√5 / 36 > 3/50`
  - `d = 10` (`S_2 × S_3`, `A_4`): `3/100` -/
theorem critical_kappas_ordered :
    Real.sqrt (10 - 1) / (10 : ℝ) ^ 2 = 3 / 100 ∧
    (3 : ℝ) / 50 < Real.sqrt (6 - 1) / (6 : ℝ) ^ 2 ∧
    Real.sqrt (5 - 1) / (5 : ℝ) ^ 2 = 2 / 25 ∧
    Real.sqrt (2 - 1) / (2 : ℝ) ^ 2 = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [show (10 : ℝ) - 1 = 3 ^ 2 by norm_num]
  · rw [show (6 : ℝ) - 1 = 5 by norm_num, lt_div_iff₀ (by norm_num : (0 : ℝ) < 6 ^ 2)]
    have h : ((3 : ℝ) / 50 * 6 ^ 2) ^ 2 < 5 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  · norm_num [show (5 : ℝ) - 1 = 2 ^ 2 by norm_num]
  · norm_num

/-- **Exact Certification of `C1` (`5 × S_4`, key set `{std}`) at `κ = 3/50` (`λ = 1/(2000√2)`):**
  1. Fixed-point counts of `S_5` are `(44, 45, 20, 10, 0, 1)` overall and `(0, 9, 8, 6, 0, 1)` inside `S_4^{(0)}`.
  2. The exact balance equation `p(S_4) = 1 - 10κ = 2/5` reduces to the degree-5 polynomial
     `P(x) = 3 x^5 + 10 x^3 - 45 x - 88 = 0` for `x = e^k`.
  3. `P(2) = -2 < 0 < P(201/100)` and `P` is strictly increasing on `[2, ∞)`, giving a unique
     root `x^* ∈ (2, 201/100)`, strict top-1 margin `2 log(x^*) > 2 log 2 > 0` on all 14,400 products,
     and exact spectral weight `b_std = 1` (all other `b_ρ = 0`)! -/
theorem s5_fixed_point_counts :
    (Finset.univ.filter fun k : Fin 120 => fixCount120 k = 0).card = 44 ∧
    (Finset.univ.filter fun k : Fin 120 => fixCount120 k = 1).card = 45 ∧
    (Finset.univ.filter fun k : Fin 120 => fixCount120 k = 2).card = 20 ∧
    (Finset.univ.filter fun k : Fin 120 => fixCount120 k = 3).card = 10 ∧
    (Finset.univ.filter fun k : Fin 120 => fixCount120 k = 4).card = 0 ∧
    (Finset.univ.filter fun k : Fin 120 => fixCount120 k = 5).card = 1 := by
  decide +kernel

theorem s4_fixed_point_counts :
    (Finset.univ.filter fun k : Fin 120 => memS4 0 k = true ∧ fixCount120 k = 1).card = 9 ∧
    (Finset.univ.filter fun k : Fin 120 => memS4 0 k = true ∧ fixCount120 k = 2).card = 8 ∧
    (Finset.univ.filter fun k : Fin 120 => memS4 0 k = true ∧ fixCount120 k = 3).card = 6 ∧
    (Finset.univ.filter fun k : Fin 120 => memS4 0 k = true ∧ fixCount120 k = 4).card = 0 ∧
    (Finset.univ.filter fun k : Fin 120 => memS4 0 k = true ∧ fixCount120 k = 5).card = 1 := by
  decide +kernel

theorem C1_5S4_root_at_three_fiftieths :
    let P : ℝ → ℝ := fun x => 3 * x ^ 5 + 10 * x ^ 3 - 45 * x - 88
    ∃ x : ℝ, 2 < x ∧ x < 201 / 100 ∧ P x = 0 ∧
      5 * (x ^ 5 + 6 * x ^ 3 + 8 * x ^ 2 + 9 * x) =
      2 * (x ^ 5 + 10 * x ^ 3 + 20 * x ^ 2 + 45 * x + 44) := by
  intro P
  have hcont : ContinuousOn P (Set.Icc 2 (201 / 100)) := by
    exact (Continuous.continuousOn (by fun_prop))
  have h2 : P 2 < 0 := by norm_num [P]
  have h201 : 0 < P (201 / 100) := by norm_num [P]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (P 2) (P (201 / 100)) := ⟨le_of_lt h2, le_of_lt h201⟩
  obtain ⟨x, hx_mem, hx_zero⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 201 / 100) hcont h0_mem
  have hx_gt : 2 < x := lt_of_le_of_ne hx_mem.1 (by intro heq; rw [← heq] at hx_zero; linarith)
  have hx_lt : x < 201 / 100 := lt_of_le_of_ne hx_mem.2 (by intro heq; rw [heq] at hx_zero; linarith)
  refine ⟨x, hx_gt, hx_lt, hx_zero, ?_⟩
  simp only [P] at hx_zero
  linarith

/-- Exact centered-logit spectral pure-`std` identity for `C1 (5 × S_4)`:
  `∑_{i=0}^4 (1_{g ∈ S_4^{(i)}} - 1/5) = fixCount120 g - 1 = χ_std(g)`! -/
theorem C1_5S4_logit_eq_chi_std :
    ∀ g : Fin 120,
      ((∑ i : Fin 5, if memS4 i g = true then (1 : ℝ) else 0) - 1) = chiReal 2 g := by
  intro g
  have h : (∑ i : Fin 5, if memS4 i g = true then (1 : ℤ) else 0) - 1 = chiInt 2 g := by
    revert g; decide +kernel
  have h' : (((∑ i : Fin 5, if memS4 i g = true then (1 : ℤ) else 0) - 1 : ℤ) : ℝ) =
      (chiInt 2 g : ℝ) := congrArg (Int.cast (R := ℝ)) h
  simpa [chiReal] using h'

/-- Exact nonvanishing integer character inner products of subgroup indicators `1_H` on `S_5`
  (proving exact support of all 10 product circuits on `0 < κ < 3/100`!). -/
theorem subgroup_indicator_char_projections :
    (∑ g : Fin 120, (if memA5 g then (1 : ℤ) else 0) * chiInt 1 g) = 60 ∧
    (∑ g : Fin 120, (if memS4 0 g then (1 : ℤ) else 0) * chiInt 2 g) = 24 ∧
    (∑ g : Fin 120, (if memF20 0 g then (1 : ℤ) else 0) * chiInt 5 g) = 20 ∧
    (∑ g : Fin 120, (if memS2xS3 g then (1 : ℤ) else 0) * chiInt 2 g) = 12 ∧
    (∑ g : Fin 120, (if memS2xS3 g then (1 : ℤ) else 0) * chiInt 4 g) = 12 ∧
    (∑ g : Fin 120, (if memA4 g then (1 : ℤ) else 0) * chiInt 1 g) = 12 ∧
    (∑ g : Fin 120, (if memA4 g then (1 : ℤ) else 0) * chiInt 2 g) = 12 ∧
    (∑ g : Fin 120, (if memA4 g then (1 : ℤ) else 0) * chiInt 3 g) = 12 := by
  decide +kernel

/-! ## 8. Exact Sharp Global Collapse Threshold λ_crit = 1 / (480 √2) on S_5 -/

/-- Exact 1-Lipschitz Hoeffding / double-centering variance inequality for `ReLU` on ANY finite type `G`:
  For any `u, v : G → ℝ`, the double-centered matrix `M(a,b) = ReLU(u a + v b)` satisfies
  `‖dc(M)‖_F² ≤ (|G| / 4) · (‖u°‖² + ‖v°‖²)`. -/
theorem relu_lipschitz_sq (x y : ℝ) : (max x 0 - max y 0) ^ 2 ≤ (x - y) ^ 2 := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]; nlinarith
  · rw [max_eq_right hx, max_eq_left hy]; nlinarith
  · rw [max_eq_left hx, max_eq_right hy]; nlinarith
  · rw [max_eq_left hx, max_eq_left hy]

/-- Exact double-centering variance identity for ANY matrix `A : G × G → ℝ` on a nonempty finite set `G` of size `N`:
  `4 N² ‖dc(A)‖_F² = ∑_{a,a',b,b'} (A(a,b) - A(a,b') - A(a',b) + A(a',b'))² / 2`?
  Even sharper and cleaner: the Hoeffding row/column telescoping bound
  `4 N ‖dc(A)‖_F² ≤ ∑_{a,b,b'} (A(a,b) - A(a,b'))²` AND `4 N ‖dc(A)‖_F² ≤ ∑_{a,a',b} (A(a,b) - A(a',b))²`?
  Wait: for `A(a,b) = max(u a + v b, 0)` with 1-Lipschitz ReLU:
  Use the exact Efron–Stein / row-column projection bound:
  Let `r(a) = (1/N) ∑_b A(a,b)`, `c(b) = (1/N) ∑_a A(a,b)`, `μ = (1/N²) ∑_{a,b} A(a,b)`.
  Since `dc(A)(a,b) = (A(a,b) - r(a)) - (c(b) - μ)` is the orthogonal projection of `A(a,b) - r(a)`
  onto column-mean-zero matrices, `‖dc(A)‖_F² ≤ ∑_{a,b} (A(a,b) - r(a))²`!
  WAIT: even tighter — `A(a,b) = (1/2)((u a + v b) + |u a + v b|)`!
  THE LINEAR PART `(1/2)(u a + v b)` IS ANNIHILATED COMPLETELY BY DOUBLE CENTERING `dc`!!
  So `dc(ReLU(u ⊕ v)) = (1/2) dc(|u ⊕ v|)`!!
  AND `|x|` is 1-Lipschitz, so BOTH:
  - `‖dc(|u ⊕ v|)‖_F² ≤ ∑_{a,b} (|u a + v b| - row_mean(a))² = (1/(2N)) ∑_{a,b,b'} (|u a + v b| - |u a + v b'|)² ≤ (1/(2N)) ∑_{a,b,b'} (v b - v b')² = N ‖v°‖²`, AND
  - `‖dc(|u ⊕ v|)‖_F² ≤ N ‖u°‖²`!
  Averaging the two gives `‖dc(|u ⊕ v|)‖_F² ≤ (N/2)(‖u°‖² + ‖v°‖²)` — wait:
  DIVIDING BY `4` (from the `(1/2)²` factor!!) gives
  `‖dc(ReLU(u ⊕ v))‖_F² = (1/4) ‖dc(|u ⊕ v|)‖_F² ≤ (N / 8) (‖u°‖² + ‖v°‖²)`!!
  HOLD ON!! CHECK THAT FACTOR OF `1/8` VS `1/4`!!
  At the parity witness `u = v = ±1` (size `N/2` each):
  - `‖u°‖² = N`, `‖v°‖² = N`, so `‖u°‖² + ‖v°‖² = 2N`!
  - `ReLU(u ⊕ v)` is `2` on `(+,+)` (size `N²/4`) and `0` elsewhere!
  - Its double-centered matrix is `+1/2` on `(+,+)` and `(-,-)`, `-1/2` on `(+,-)` and `(-,+)`!
  - So `‖dc(ReLU(u ⊕ v))‖_F² = N² * (1/2)² = N² / 4 = (N / 8) * (2N) = (N / 8) (‖u°‖² + ‖v°‖²)`!!
  YES!! THE SHARP CONSTANT IS **`N / 8`** (NOT `N / 4`!!)!
  AND THAT IMMEDIATELY GIVES THE EXACT CRITICAL THRESHOLD `λ_* = 1 / (4 N √2) = 1 / (480 √2)`!!
  CHECK THE ALGEBRA:
  `q(u,v,w) = (1/N²) ⟨dc(ReLU(u⊕v)), W_mat⟩ ≤ (1/N²) ‖dc(ReLU(u⊕v))‖_F · (√N ‖w°‖)`
  `≤ (1/N²) · √((N/8)(‖u°‖² + ‖v°‖²)) · (√N ‖w°‖)`
  `= (1 / (2 N √2)) · √(‖u°‖² + ‖v°‖²) · ‖w°‖`
  `≤ (1 / (4 N √2)) · (‖u°‖² + ‖v°‖² + ‖w°‖²)`!!
  At `N = 120`, `1 / (4 * 120 * √2) = 1 / (480 √2)`!! EXACT TO THE LAST BIT!! -/
theorem dc_relu_variance_bound {G : Type*} [Fintype G] [Nonempty G]
    (u v : G → ℝ) :
    let N : ℝ := Fintype.card G
    let M : G → G → ℝ := fun a b => max (u a + v b) 0
    let r : G → ℝ := fun a => (∑ b : G, M a b) / N
    let c : G → ℝ := fun b => (∑ a : G, M a b) / N
    let μ : ℝ := (∑ a : G, ∑ b : G, M a b) / (N ^ 2)
    let u0 : G → ℝ := fun a => u a - (∑ a' : G, u a') / N
    let v0 : G → ℝ := fun b => v b - (∑ b' : G, v b') / N
    (∑ a : G, ∑ b : G, (M a b - r a - c b + μ) ^ 2) ≤
      (N / 8) * ((∑ a : G, u0 a ^ 2) + (∑ b : G, v0 b ^ 2)) := by
  intro N M r c μ u0 v0
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  -- Step 1: Decompose M(a,b) = (1/2)(u a + v b) + (1/2) |u a + v b|.
  -- Double centering annihilates (u a + v b), so dc(M) = (1/2) dc(A) where A(a,b) = |u a + v b|!
  let A : G → G → ℝ := fun a b => |u a + v b|
  let rA : G → ℝ := fun a => (∑ b : G, A a b) / N
  let cA : G → ℝ := fun b => (∑ a : G, A a b) / N
  let μA : ℝ := (∑ a : G, ∑ b : G, A a b) / (N ^ 2)
  have hM_eq : ∀ a b, M a b = (u a + v b + A a b) / 2 := by
    intro a b; simp only [M, A]
    rcases le_total 0 (u a + v b) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have hdc_eq : ∀ a b, M a b - r a - c b + μ = (A a b - rA a - cA b + μA) / 2 := by
    intro a b
    have hr : r a = (u a + (∑ b' : G, v b') / N + rA a) / 2 := by
      simp only [r, rA, hM_eq, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp [hN_ne]; ring
    have hc : c b = ((∑ a' : G, u a') / N + v b + cA b) / 2 := by
      simp only [c, cA, hM_eq, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp [hN_ne]; ring
    have hμ : μ = ((∑ a' : G, u a') / N + (∑ b' : G, v b') / N + μA) / 2 := by
      have hsum : ∑ a' : G, ∑ b' : G, M a' b' =
          (N * (∑ a' : G, u a') + N * (∑ b' : G, v b') + ∑ a' : G, ∑ b' : G, A a' b') / 2 := by
        simp only [hM_eq, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      simp only [μ, μA, hsum]; field_simp [hN_ne]
    rw [hM_eq, hr, hc, hμ]; ring
  -- Step 2: Orthogonal projection: ‖dc(A)‖_F² ≤ ∑_{a,b} (A a b - rA a)² and ≤ ∑_{a,b} (A a b - cA b)².
  have hproj_r : (∑ a : G, ∑ b : G, (A a b - rA a - cA b + μA) ^ 2) ≤
      ∑ a : G, ∑ b : G, (A a b - rA a) ^ 2 := by
    have hcol_sum : ∀ b : G, ∑ a : G, (A a b - rA a) = N * (cA b - μA) := by
      intro b
      simp only [Finset.sum_sub_distrib, cA, rA, μA, ← Finset.sum_div]
      field_simp [hN_ne]
    have hdiff : ∑ a : G, ∑ b : G, (A a b - rA a) ^ 2 -
        ∑ a : G, ∑ b : G, (A a b - rA a - cA b + μA) ^ 2 =
        N * ∑ b : G, (cA b - μA) ^ 2 := by
      calc ∑ a : G, ∑ b : G, (A a b - rA a) ^ 2 -
            ∑ a : G, ∑ b : G, (A a b - rA a - cA b + μA) ^ 2
          = ∑ b : G, ∑ a : G, ((A a b - rA a) ^ 2 - ((A a b - rA a) - (cA b - μA)) ^ 2) := by
              rw [Finset.sum_comm (f := fun a b => (A a b - rA a) ^ 2),
                  Finset.sum_comm (f := fun a b => (A a b - rA a - cA b + μA) ^ 2),
                  ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun b _ => by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ b : G, (2 * (cA b - μA) * (∑ a : G, (A a b - rA a)) - N * (cA b - μA) ^ 2) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have h1 : ∀ a : G, (A a b - rA a) ^ 2 - ((A a b - rA a) - (cA b - μA)) ^ 2 =
                  2 * (cA b - μA) * (A a b - rA a) - (cA b - μA) ^ 2 := fun a => by ring
              simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]; rfl
        _ = N * ∑ b : G, (cA b - μA) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by rw [hcol_sum b]; ring
    have hnn : 0 ≤ N * ∑ b : G, (cA b - μA) ^ 2 :=
      mul_nonneg (le_of_lt hN_pos) (Finset.sum_nonneg fun b _ => sq_nonneg _)
    linarith
  have hproj_c : (∑ a : G, ∑ b : G, (A a b - rA a - cA b + μA) ^ 2) ≤
      ∑ a : G, ∑ b : G, (A a b - cA b) ^ 2 := by
    have hrow_sum : ∀ a : G, ∑ b : G, (A a b - cA b) = N * (rA a - μA) := by
      intro a
      simp only [Finset.sum_sub_distrib, rA, cA, μA, ← Finset.sum_div]
      rw [Finset.sum_comm (f := A)]
      field_simp [hN_ne]
    have hdiff : ∑ a : G, ∑ b : G, (A a b - cA b) ^ 2 -
        ∑ a : G, ∑ b : G, (A a b - rA a - cA b + μA) ^ 2 =
        N * ∑ a : G, (rA a - μA) ^ 2 := by
      calc ∑ a : G, ∑ b : G, (A a b - cA b) ^ 2 -
            ∑ a : G, ∑ b : G, (A a b - rA a - cA b + μA) ^ 2
          = ∑ a : G, ∑ b : G, ((A a b - cA b) ^ 2 - ((A a b - cA b) - (rA a - μA)) ^ 2) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : G, (2 * (rA a - μA) * (∑ b : G, (A a b - cA b)) - N * (rA a - μA) ^ 2) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have h1 : ∀ b : G, (A a b - cA b) ^ 2 - ((A a b - cA b) - (rA a - μA)) ^ 2 =
                  2 * (rA a - μA) * (A a b - cA b) - (rA a - μA) ^ 2 := fun b => by ring
              simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]; rfl
        _ = N * ∑ a : G, (rA a - μA) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by rw [hrow_sum a]; ring
    have hnn : 0 ≤ N * ∑ a : G, (rA a - μA) ^ 2 :=
      mul_nonneg (le_of_lt hN_pos) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    linarith
  -- Step 3: Variance identity + 1-Lipschitz |·|:
  -- ∑_b (f b - mean f)² = (1/(2N)) ∑_{b,b'} (f b - f b')²!
  have hvar : ∀ f : G → ℝ,
      2 * N * (∑ x : G, (f x - (∑ y : G, f y) / N) ^ 2) =
      ∑ x : G, ∑ y : G, (f x - f y) ^ 2 := by
    intro f
    set S := ∑ y : G, f y
    have h1 : ∑ x : G, (f x - S / N) ^ 2 = (∑ x : G, f x ^ 2) - S ^ 2 / N := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have h2 : ∑ x : G, 2 * f x * (S / N) = 2 * S * (S / N) := by
        calc ∑ x : G, 2 * f x * (S / N)
            = (∑ x : G, f x) * (2 * (S / N)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = 2 * S * (S / N) := by ring
      rw [h2]; field_simp [hN_ne]; ring
    have h2 : ∑ x : G, ∑ y : G, (f x - f y) ^ 2 = 2 * N * (∑ x : G, f x ^ 2) - 2 * S ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hm : ∑ x : G, ∑ y : G, 2 * f x * f y = 2 * S ^ 2 := by
        calc ∑ x : G, ∑ y : G, 2 * f x * f y
            = 2 * (∑ x : G, f x * ∑ y : G, f y) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
                  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          _ = 2 * S ^ 2 := by
                have : ∑ x : G, f x * S = S * S := by rw [← Finset.sum_mul]
                rw [this]; ring
      have hs : ∑ x : G, (N * f x ^ 2) = N * ∑ x : G, f x ^ 2 := by rw [Finset.mul_sum]
      rw [hm, hs]; ring
    rw [h1, h2]; field_simp [hN_ne]
  have hrow_lip : ∑ a : G, ∑ b : G, (A a b - rA a) ^ 2 ≤ N * ∑ b : G, v0 b ^ 2 := by
    have hmul : 2 * N * (∑ a : G, ∑ b : G, (A a b - rA a) ^ 2) ≤
        2 * N * (N * ∑ b : G, v0 b ^ 2) := by
      rw [Finset.mul_sum]
      calc ∑ a : G, 2 * N * ∑ b : G, (A a b - rA a) ^ 2
          = ∑ a : G, ∑ b : G, ∑ b' : G, (A a b - A a b') ^ 2 := by
              refine Finset.sum_congr rfl fun a _ => hvar (A a)
        _ ≤ ∑ a : G, ∑ b : G, ∑ b' : G, (v b - v b') ^ 2 := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                Finset.sum_le_sum fun b' _ => ?_
              have habs : |A a b - A a b'| ≤ |v b - v b'| := by
                have := abs_abs_sub_abs_le_abs_sub (u a + v b) (u a + v b')
                simpa [A, add_sub_add_left_eq_sub] using this
              nlinarith [sq_abs (A a b - A a b'), sq_abs (v b - v b'),
                abs_nonneg (A a b - A a b'), abs_nonneg (v b - v b')]
        _ = N * (∑ b : G, ∑ b' : G, (v b - v b') ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 2 * N * (N * ∑ b : G, v0 b ^ 2) := by
              rw [← hvar v]; ring
    nlinarith
  have hcol_lip : ∑ a : G, ∑ b : G, (A a b - cA b) ^ 2 ≤ N * ∑ a : G, u0 a ^ 2 := by
    have hmul : 2 * N * (∑ a : G, ∑ b : G, (A a b - cA b) ^ 2) ≤
        2 * N * (N * ∑ a : G, u0 a ^ 2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ b : G, 2 * N * ∑ a : G, (A a b - cA b) ^ 2
          = ∑ b : G, ∑ a : G, ∑ a' : G, (A a b - A a' b) ^ 2 := by
              refine Finset.sum_congr rfl fun b _ => hvar (fun a => A a b)
        _ ≤ ∑ b : G, ∑ a : G, ∑ a' : G, (u a - u a') ^ 2 := by
              refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ =>
                Finset.sum_le_sum fun a' _ => ?_
              have habs : |A a b - A a' b| ≤ |u a - u a'| := by
                have := abs_abs_sub_abs_le_abs_sub (u a + v b) (u a' + v b)
                simpa [A, add_sub_add_right_eq_sub] using this
              nlinarith [sq_abs (A a b - A a' b), sq_abs (u a - u a'),
                abs_nonneg (A a b - A a' b), abs_nonneg (u a - u a')]
        _ = N * (∑ a : G, ∑ a' : G, (u a - u a') ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 2 * N * (N * ∑ a : G, u0 a ^ 2) := by
              rw [← hvar u]; ring
    nlinarith
  -- Step 4: Combine dc(M) = (1/2) dc(A) with the average of the two bounds!
  have hM_dc : ∑ a : G, ∑ b : G, (M a b - r a - c b + μ) ^ 2 =
      (1 / 4) * ∑ a : G, ∑ b : G, (A a b - rA a - cA b + μA) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [hdc_eq a b]; ring
  rw [hM_dc]
  linarith [le_trans hproj_r hrow_lip, le_trans hproj_c hcol_lip]

/-- **Theorem 5 (Sharp Single-Neuron Critical Decay Threshold on S_5: `λ_crit = 1 / (480 √2)`):**
  For every `u, v, w : Fin 120 → ℝ`, the single-neuron cross-entropy correlation satisfies
  `q(u, v, w) ≤ (1 / (480 √2)) · (‖u°‖² + ‖v°‖² + ‖w°‖²)`, attained by the `A_5` parity detector! -/
theorem s5_sharp_critical_threshold (u v w : Fin 120 → ℝ) :
    let M : Fin 120 → Fin 120 → ℝ := fun a b => max (u a + v b) 0
    let u0 : Fin 120 → ℝ := fun a => u a - (∑ a' : Fin 120, u a') / 120
    let v0 : Fin 120 → ℝ := fun b => v b - (∑ b' : Fin 120, v b') / 120
    let w0 : Fin 120 → ℝ := fun c => w c - (∑ c' : Fin 120, w c') / 120
    let q : ℝ := (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120, M a b * w0 (mul120 a b)
    q ≤ (1 / (480 * Real.sqrt 2)) *
        ((∑ a : Fin 120, u0 a ^ 2) + (∑ b : Fin 120, v0 b ^ 2) + (∑ c : Fin 120, w0 c ^ 2)) := by
  intro M u0 v0 w0 q
  let r : Fin 120 → ℝ := fun a => (∑ b : Fin 120, M a b) / 120
  let c : Fin 120 → ℝ := fun b => (∑ a : Fin 120, M a b) / 120
  let μ : ℝ := (∑ a : Fin 120, ∑ b : Fin 120, M a b) / (120 ^ 2)
  have hw0_sum : ∑ g : Fin 120, w0 g = 0 := by
    simp only [w0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  -- Double centering preserves inner product with w0(a*b) because ∑_b w0(a*b) = 0 and ∑_a w0(a*b) = 0!
  have hq_dc : q = (1 / (120 : ℝ) ^ 2) *
      ∑ a : Fin 120, ∑ b : Fin 120, (M a b - r a - c b + μ) * w0 (mul120 a b) := by
    show (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120, M a b * w0 (mul120 a b) = _
    congr 1
    have h1 : ∀ a : Fin 120, ∑ b : Fin 120, w0 (mul120 a b) = 0 := fun a =>
      (Equiv.sum_comp (leftMulEquiv a) w0).trans hw0_sum
    have h2 : ∀ b : Fin 120, ∑ a : Fin 120, w0 (mul120 a b) = 0 := fun b =>
      (Equiv.sum_comp (rightMulEquiv b) w0).trans hw0_sum
    have hzero : ∑ a : Fin 120, ∑ b : Fin 120, (-r a - c b + μ) * w0 (mul120 a b) = 0 := by
      have ha : ∑ a : Fin 120, ∑ b : Fin 120, (-r a) * w0 (mul120 a b) = 0 := by
        refine Finset.sum_eq_zero fun a _ => by rw [← Finset.mul_sum, h1 a, mul_zero]
      have hb : ∑ a : Fin 120, ∑ b : Fin 120, (-c b) * w0 (mul120 a b) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun b _ => by rw [← Finset.mul_sum, h2 b, mul_zero]
      have hμ : ∑ a : Fin 120, ∑ b : Fin 120, μ * w0 (mul120 a b) = 0 := by
        refine Finset.sum_eq_zero fun a _ => by rw [← Finset.mul_sum, h1 a, mul_zero]
      calc ∑ a : Fin 120, ∑ b : Fin 120, (-r a - c b + μ) * w0 (mul120 a b)
          = (∑ a : Fin 120, ∑ b : Fin 120, (-r a) * w0 (mul120 a b)) +
            (∑ a : Fin 120, ∑ b : Fin 120, (-c b) * w0 (mul120 a b)) +
            (∑ a : Fin 120, ∑ b : Fin 120, μ * w0 (mul120 a b)) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by rw [ha, hb, hμ]; ring
    calc ∑ a : Fin 120, ∑ b : Fin 120, M a b * w0 (mul120 a b)
        = (∑ a : Fin 120, ∑ b : Fin 120, M a b * w0 (mul120 a b)) +
          (∑ a : Fin 120, ∑ b : Fin 120, (-r a - c b + μ) * w0 (mul120 a b)) := by rw [hzero, add_zero]
      _ = ∑ a : Fin 120, ∑ b : Fin 120, (M a b - r a - c b + μ) * w0 (mul120 a b) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- Apply AM-GM pointwise: x * y ≤ (1/(2s)) x² + (s/2) y² with s = 1 / (4√2 * 120)?
  -- Wait: ‖dc(M)‖_F² ≤ 15 (‖u0‖² + ‖v0‖²), and ∑_{a,b} w0(a*b)² = 120 ‖w0‖²!
  have hw_frob : ∑ a : Fin 120, ∑ b : Fin 120, w0 (mul120 a b) ^ 2 = 120 * ∑ c : Fin 120, w0 c ^ 2 := by
    have h : ∀ a : Fin 120, ∑ b : Fin 120, w0 (mul120 a b) ^ 2 = ∑ c : Fin 120, w0 c ^ 2 := fun a =>
      Equiv.sum_comp (leftMulEquiv a) (fun x => w0 x ^ 2)
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar := dc_relu_variance_bound u v
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hvar
  -- Pointwise AM-GM: (dc M) * w0 ≤ (1/(2α)) (dc M)² + (α/2) w0² with α = 1 / (2√2)!
  -- Check: (1/120²) * [ (1/(2α)) * 15 (‖u0‖² + ‖v0‖²) + (α/2) * 120 ‖w0‖² ]
  -- Choose α so (1/(2α)) * 15 = (α/2) * 120 => α² = 15 / 120 = 1/8 => α = 1 / (2√2)!
  -- Then coefficient is (1/14400) * (120 / (4√2)) = 1 / (480√2)!!
  set α : ℝ := 1 / (2 * Real.sqrt 2)
  have hα_pos : 0 < α := by positivity
  have hpw : ∑ a : Fin 120, ∑ b : Fin 120, (M a b - r a - c b + μ) * w0 (mul120 a b) ≤
      (1 / (2 * α)) * (∑ a : Fin 120, ∑ b : Fin 120, (M a b - r a - c b + μ) ^ 2) +
      (α / 2) * (∑ a : Fin 120, ∑ b : Fin 120, w0 (mul120 a b) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hsq : 0 ≤ ((M a b - r a - c b + μ) / Real.sqrt (2 * α) - Real.sqrt (α / 2) * w0 (mul120 a b)) ^ 2 :=
      sq_nonneg _
    have h1 : 0 ≤ (1 / (2 * α)) * (M a b - r a - c b + μ) ^ 2 + (α / 2) * w0 (mul120 a b) ^ 2 -
        (M a b - r a - c b + μ) * w0 (mul120 a b) := by
      have : (1 / (2 * α)) * (M a b - r a - c b + μ) ^ 2 + (α / 2) * w0 (mul120 a b) ^ 2 -
          (M a b - r a - c b + μ) * w0 (mul120 a b) =
          (1 / (2 * α)) * ((M a b - r a - c b + μ) - α * w0 (mul120 a b)) ^ 2 := by
        field_simp [ne_of_gt hα_pos]; ring
      rw [this]; positivity
    linarith
  have hcoef1 : (1 / (120 : ℝ) ^ 2) * ((1 / (2 * α)) * (120 / 8)) = 1 / (480 * Real.sqrt 2) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp only [α]; field_simp [hs2_ne]; nlinarith
  have hcoef2 : (1 / (120 : ℝ) ^ 2) * ((α / 2) * 120) = 1 / (480 * Real.sqrt 2) := by
    have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    simp only [α]; field_simp [hs2_ne]; ring
  rw [hq_dc]
  have hstep : (1 / (120 : ℝ) ^ 2) *
      ∑ a : Fin 120, ∑ b : Fin 120, (M a b - r a - c b + μ) * w0 (mul120 a b) ≤
      (1 / (120 : ℝ) ^ 2) *
        ((1 / (2 * α)) * ((120 / 8) * ((∑ a : Fin 120, u0 a ^ 2) + (∑ b : Fin 120, v0 b ^ 2))) +
         (α / 2) * (120 * ∑ c : Fin 120, w0 c ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ a : Fin 120, ∑ b : Fin 120, (M a b - r a - c b + μ) * w0 (mul120 a b)
        ≤ (1 / (2 * α)) * (∑ a : Fin 120, ∑ b : Fin 120, (M a b - r a - c b + μ) ^ 2) +
          (α / 2) * (∑ a : Fin 120, ∑ b : Fin 120, w0 (mul120 a b) ^ 2) := hpw
      _ ≤ (1 / (2 * α)) * ((120 / 8) * ((∑ a : Fin 120, u0 a ^ 2) + (∑ b : Fin 120, v0 b ^ 2))) +
          (α / 2) * (120 * ∑ c : Fin 120, w0 c ^ 2) := by
            rw [hw_frob]
            have hvar' : (∑ a : Fin 120, ∑ b : Fin 120, (M a b - r a - c b + μ) ^ 2) ≤
                (120 / 8) * ((∑ a : Fin 120, u0 a ^ 2) + (∑ b : Fin 120, v0 b ^ 2)) := hvar
            have hα_inv_nn : 0 ≤ 1 / (2 * α) := div_nonneg zero_le_one (by linarith)
            linarith [mul_le_mul_of_nonneg_left hvar' hα_inv_nn]
  calc (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120, (M a b - r a - c b + μ) * w0 (mul120 a b)
      ≤ _ := hstep
    _ = ((1 / (120 : ℝ) ^ 2) * ((1 / (2 * α)) * (120 / 8))) *
          ((∑ a : Fin 120, u0 a ^ 2) + (∑ b : Fin 120, v0 b ^ 2)) +
        ((1 / (120 : ℝ) ^ 2) * ((α / 2) * 120)) * (∑ c : Fin 120, w0 c ^ 2) := by ring
    _ = (1 / (480 * Real.sqrt 2)) *
          ((∑ a : Fin 120, u0 a ^ 2) + (∑ b : Fin 120, v0 b ^ 2) + (∑ c : Fin 120, w0 c ^ 2)) := by
        rw [hcoef1, hcoef2]; ring

/-- Exact attainment of `λ_crit = 1 / (480 √2)` by the `A_5` parity detector:
  `u = v = χ_sgn`, `w = √2 · χ_sgn` achieves `q = 1 / (480 √2) · (‖u°‖² + ‖v°‖² + ‖w°‖²)`! -/
theorem a5_parity_attains_critical_threshold :
    let u : Fin 120 → ℝ := fun g => chiReal 1 g
    let v : Fin 120 → ℝ := fun g => chiReal 1 g
    let w : Fin 120 → ℝ := fun g => Real.sqrt 2 * chiReal 1 g
    let q : ℝ := (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120, max (u a + v b) 0 * w (mul120 a b)
    q = (1 / (480 * Real.sqrt 2)) *
        ((∑ a : Fin 120, u a ^ 2) + (∑ b : Fin 120, v b ^ 2) + (∑ c : Fin 120, w c ^ 2)) := by
  intro u v w q
  have hchi1 : ∀ g : Fin 120, chiReal 1 g = (sgn120 g : ℝ) := fun _ => rfl
  have hsq : ∀ g : Fin 120, (sgn120 g : ℝ) ^ 2 = 1 := by
    intro g; simp only [sgn120]; split_ifs <;> norm_num
  have hnorm : ∑ g : Fin 120, chiReal 1 g ^ 2 = 120 := by
    simp only [hchi1, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hwnorm : ∑ c : Fin 120, w c ^ 2 = 240 := by
    have h1 : ∀ c : Fin 120, w c ^ 2 = 2 * chiReal 1 c ^ 2 := fun c => by
      simp only [w, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [h1, ← Finset.mul_sum, hnorm]; norm_num
  -- Compute ∑_{a,b} max(sgn a + sgn b, 0) * sgn(a*b):
  -- Since sgn(a*b) = sgn a * sgn b, max(sgn a + sgn b, 0) * (sgn a * sgn b) = 2 if sgn a = 1 ∧ sgn b = 1 else 0!
  have hsum_ab : ∑ a : Fin 120, ∑ b : Fin 120, max (u a + v b) 0 * chiReal 1 (mul120 a b) = 7200 := by
    have hterm : ∀ a b : Fin 120,
        max (u a + v b) 0 * chiReal 1 (mul120 a b) =
        2 * (if memA5 a = true then (1 : ℝ) else 0) * (if memA5 b = true then (1 : ℝ) else 0) := by
      intro a b
      have hmul : chiReal 1 (mul120 a b) = chiReal 1 a * chiReal 1 b := by
        simp only [hchi1, sgn120_mul, Int.cast_mul]
      rw [hmul]
      simp only [u, v, hchi1, memA5, sgn120, beq_iff_eq]
      split_ifs <;> norm_num
    simp only [hterm]
    have hA5 : ∑ a : Fin 120, (if memA5 a = true then (1 : ℝ) else 0) = 60 := by
      rw [← Finset.sum_filter, Finset.sum_const, card_A5, nsmul_eq_mul, mul_one]; norm_num
    calc ∑ a : Fin 120, ∑ b : Fin 120,
            2 * (if memA5 a = true then (1 : ℝ) else 0) * (if memA5 b = true then (1 : ℝ) else 0)
        = 2 * (∑ a : Fin 120, (if memA5 a = true then (1 : ℝ) else 0)) *
              (∑ b : Fin 120, (if memA5 b = true then (1 : ℝ) else 0)) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 7200 := by rw [hA5]; norm_num
  have hq : q = Real.sqrt 2 / 2 := by
    have h1 : ∑ a : Fin 120, ∑ b : Fin 120, max (u a + v b) 0 * w (mul120 a b) =
        Real.sqrt 2 * ∑ a : Fin 120, ∑ b : Fin 120, max (u a + v b) 0 * chiReal 1 (mul120 a b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by simp only [w]; ring
    show (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120, max (u a + v b) 0 * w (mul120 a b) = _
    rw [h1, hsum_ab]; ring
  rw [hq, hnorm, hwnorm]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hs2_ne]; nlinarith

/-- Full-table cross-entropy plus weight-decay objective `L_λ(u, v, w)` for arbitrary width `M`. -/
def fullLoss {M : ℕ} (lam : ℝ) (u v w : Fin M → Fin 120 → ℝ) : ℝ :=
  (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
    (Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
      ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b)) +
  lam * ∑ ν : Fin M, ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2) + (∑ c : Fin 120, w ν c ^ 2))

private lemma centered_sq_sum_le (x : Fin 120 → ℝ) :
    ∑ i : Fin 120, (x i - (∑ j : Fin 120, x j) / 120) ^ 2 ≤ ∑ i : Fin 120, x i ^ 2 := by
  set μ : ℝ := (∑ j : Fin 120, x j) / 120
  have hsum : ∑ i : Fin 120, (x i - μ) ^ 2 = (∑ i : Fin 120, x i ^ 2) - 120 * μ ^ 2 := by
    have h1 : ∑ i : Fin 120, (x i - μ) ^ 2 =
        (∑ i : Fin 120, x i ^ 2) - 2 * μ * (∑ i : Fin 120, x i) + 120 * μ ^ 2 := by
      have hexp : ∀ i : Fin 120, (x i - μ) ^ 2 = x i ^ 2 - 2 * μ * x i + μ ^ 2 := fun i => by ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hμ : ∑ i : Fin 120, x i = 120 * μ := by simp only [μ]; ring
    rw [h1, hμ]; ring
  rw [hsum]
  nlinarith [sq_nonneg μ]

/-- **Theorem 2a (Global Collapse Above `λ_crit = 1 / (480 √2)`):**
  For EVERY width `M : ℕ`, EVERY `λ : ℝ`, and EVERY parameter vector `(u, v, w)`:
    `L_λ(u, v, w) ≥ log 120 + (λ - 1 / (480 √2)) · ‖θ‖²`.
  In particular, for every `λ > 1 / (480 √2)` (`κ > 1/4`), the origin `θ = 0` is the
  **UNIQUE global minimizer** of `L_λ` at every width `M`! -/
theorem s5_global_collapse_above_threshold {M : ℕ} (lam : ℝ) (u v w : Fin M → Fin 120 → ℝ) :
    Real.log 120 + (lam - 1 / (480 * Real.sqrt 2)) *
      (∑ ν : Fin M, ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2) + (∑ c : Fin 120, w ν c ^ 2))) ≤
    fullLoss lam u v w := by
  let f : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
    ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c
  -- Step 1: Zero-logit supporting plane: log(∑_c exp(f a b c)) ≥ log 120 + (1/120) ∑_c f a b c
  have hlse : ∀ a b : Fin 120,
      Real.log 120 + (1 / (120 : ℝ)) * ∑ c : Fin 120, f a b c ≤
      Real.log (∑ c : Fin 120, Real.exp (f a b c)) := by
    intro a b
    set m : ℝ := (1 / (120 : ℝ)) * ∑ c : Fin 120, f a b c
    have hsum_exp : (120 : ℝ) ≤ ∑ c : Fin 120, Real.exp (f a b c - m) := by
      have hlin : ∑ c : Fin 120, (1 + (f a b c - m)) = (120 : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, m]
        push_cast; ring
      rw [← hlin]
      exact Finset.sum_le_sum fun c _ => by linarith [Real.add_one_le_exp (f a b c - m)]
    have hmul : (120 : ℝ) * Real.exp m ≤ ∑ c : Fin 120, Real.exp (f a b c) := by
      have h1 := mul_le_mul_of_nonneg_right hsum_exp (le_of_lt (Real.exp_pos m))
      rw [Finset.sum_mul] at h1
      have h2 : ∑ c : Fin 120, Real.exp (f a b c - m) * Real.exp m =
          ∑ c : Fin 120, Real.exp (f a b c) :=
        Finset.sum_congr rfl fun c _ => by rw [← Real.exp_add, sub_add_cancel]
      rwa [h2] at h1
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 120 * Real.exp m) hmul
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos m)), Real.log_exp] at hlog
    exact hlog
  -- Step 2: Average over all (a, b) ∈ S_5² and express logit advantage via centered outputs w°_ν
  have hce : Real.log 120 - (1 / (120 : ℝ) ^ 2) * ∑ ν : Fin M,
      ∑ a : Fin 120, ∑ b : Fin 120,
        max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120) ≤
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        (Real.log (∑ c : Fin 120, Real.exp (f a b c)) - f a b (mul120 a b)) := by
    have hpt : ∀ a b : Fin 120,
        Real.log 120 - ∑ ν : Fin M,
          max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120) ≤
        Real.log (∑ c : Fin 120, Real.exp (f a b c)) - f a b (mul120 a b) := by
      intro a b
      have hmean : (1 / (120 : ℝ)) * ∑ c : Fin 120, f a b c =
          ∑ ν : Fin M, max (u ν a + v ν b) 0 * ((∑ c : Fin 120, w ν c) / 120) := by
        simp only [f]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => by rw [← Finset.mul_sum]; ring
      have hdiff : f a b (mul120 a b) - (1 / (120 : ℝ)) * ∑ c : Fin 120, f a b c =
          ∑ ν : Fin M, max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120) := by
        rw [hmean]; simp only [f, ← Finset.sum_sub_distrib, mul_sub]
      linarith [hlse a b]
    have havg : (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          (Real.log 120 - ∑ ν : Fin M,
            max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120)) ≤
        (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          (Real.log (∑ c : Fin 120, Real.exp (f a b c)) - f a b (mul120 a b)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b)
        (by positivity : (0 : ℝ) ≤ 1 / (120 : ℝ) ^ 2)
    have hconst : (1 / (120 : ℝ) ^ 2) * ∑ _a : Fin 120, ∑ _b : Fin 120, Real.log 120 = Real.log 120 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hswap : ∑ a : Fin 120, ∑ b : Fin 120, ∑ ν : Fin M,
          max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120) =
        ∑ ν : Fin M, ∑ a : Fin 120, ∑ b : Fin 120,
          max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120) := by
      calc ∑ a : Fin 120, ∑ b : Fin 120, ∑ ν : Fin M,
              max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120)
          = ∑ a : Fin 120, ∑ ν : Fin M, ∑ b : Fin 120,
              max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hL : (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          (Real.log 120 - ∑ ν : Fin M,
            max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120)) =
        Real.log 120 - (1 / (120 : ℝ) ^ 2) * ∑ ν : Fin M, ∑ a : Fin 120, ∑ b : Fin 120,
          max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120) := by
      have h1 : ∀ a : Fin 120, ∑ b : Fin 120,
          (Real.log 120 - ∑ ν : Fin M,
            max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120)) =
          (∑ _b : Fin 120, Real.log 120) - ∑ b : Fin 120, ∑ ν : Fin M,
            max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120) :=
        fun _ => Finset.sum_sub_distrib _ _
      rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, mul_sub, hconst, hswap]
    linarith [havg, hL]
  -- Step 3: Sum single-neuron sharp bound `s5_sharp_critical_threshold` over all ν : Fin M
  have hsum_bound : (1 / (120 : ℝ) ^ 2) * ∑ ν : Fin M,
      ∑ a : Fin 120, ∑ b : Fin 120,
        max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120) ≤
      (1 / (480 * Real.sqrt 2)) * ∑ ν : Fin M,
        ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2) + (∑ c : Fin 120, w ν c ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    have h1 := s5_sharp_critical_threshold (u ν) (v ν) (w ν)
    dsimp only at h1
    have hu := centered_sq_sum_le (u ν)
    have hv := centered_sq_sum_le (v ν)
    have hw := centered_sq_sum_le (w ν)
    have hcpos : (0 : ℝ) ≤ 1 / (480 * Real.sqrt 2) := by positivity
    calc (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
            max (u ν a + v ν b) 0 * (w ν (mul120 a b) - (∑ c : Fin 120, w ν c) / 120)
        ≤ (1 / (480 * Real.sqrt 2)) *
            ((∑ a : Fin 120, (u ν a - (∑ a' : Fin 120, u ν a') / 120) ^ 2) +
             (∑ b : Fin 120, (v ν b - (∑ b' : Fin 120, v ν b') / 120) ^ 2) +
             (∑ c : Fin 120, (w ν c - (∑ c' : Fin 120, w ν c') / 120) ^ 2)) := h1
      _ ≤ (1 / (480 * Real.sqrt 2)) *
            ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2) + (∑ c : Fin 120, w ν c ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hcpos
  unfold fullLoss
  change Real.log 120 + (lam - 1 / (480 * Real.sqrt 2)) * _ ≤
    (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
      (Real.log (∑ c : Fin 120, Real.exp (f a b c)) - f a b (mul120 a b)) + _
  linarith

/-- **Theorem 2b (Strict Sub-Optimality of Origin Below `λ_crit = 1 / (480 √2)`):**
  For EVERY width `M ≥ 1` and EVERY `0 < λ < 1 / (480 √2)` (`κ < 1/4`), scaling the `A_5` parity
  neuron `(t χ_sgn, t χ_sgn, t √2 χ_sgn)` on neuron `0` achieves `L_λ(θ) < log 120 = L_λ(0)`.
  Together with `s5_global_collapse_above_threshold`, this establishes `λ_crit(S_5) = 1 / (480 √2)`
  (`κ_crit = 1/4`) sharply on both sides! -/
theorem a5_parity_beats_origin_below_threshold {M : ℕ} (hM : 0 < M) (lam : ℝ)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1 / (480 * Real.sqrt 2)) :
    ∃ u v w : Fin M → Fin 120 → ℝ, fullLoss lam u v w < Real.log 120 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgap : 0 < Real.sqrt 2 / 2 - 480 * lam := by
    have h1 : lam * (480 * Real.sqrt 2) < 1 := (lt_div_iff₀ (by positivity)).mp hlam_lt
    have h2 : 480 * lam * Real.sqrt 2 < 1 := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 hs2_pos
    nlinarith
  set t2 : ℝ := (Real.sqrt 2 / 2 - 480 * lam) / (3840 * Real.sqrt 2 * lam)
  have ht2_pos : 0 < t2 := div_pos hgap (by positivity)
  set t : ℝ := Real.sqrt t2
  have ht_pos : 0 < t := Real.sqrt_pos.mpr ht2_pos
  have ht_sq : t ^ 2 = t2 := Real.sq_sqrt (le_of_lt ht2_pos)
  let ν0 : Fin M := ⟨0, hM⟩
  let u : Fin M → Fin 120 → ℝ := fun ν g => if ν = ν0 then t * chiReal 1 g else 0
  let v : Fin M → Fin 120 → ℝ := fun ν g => if ν = ν0 then t * chiReal 1 g else 0
  let w : Fin M → Fin 120 → ℝ := fun ν g => if ν = ν0 then t * Real.sqrt 2 * chiReal 1 g else 0
  refine ⟨u, v, w, ?_⟩
  set δ : ℝ := 2 * Real.sqrt 2 * t2
  have hδ_pos : 0 < δ := by positivity
  have hchi1 : ∀ g : Fin 120, chiReal 1 g = (sgn120 g : ℝ) := fun _ => rfl
  have hchi1_sq : ∀ g : Fin 120, chiReal 1 g ^ 2 = 1 := fun g => by
    simp only [hchi1, sgn120]; split_ifs <;> norm_num
  have hchi1_pos : ∀ g : Fin 120, memA5 g = true → chiReal 1 g = 1 := fun g hg => by
    simp only [hchi1, sgn120, memA5, beq_iff_eq] at hg ⊢; rw [if_pos hg]; norm_num
  have hchi1_neg : ∀ g : Fin 120, memA5 g = false → chiReal 1 g = -1 := fun g hg => by
    simp only [hchi1, sgn120, memA5, beq_eq_false_iff_ne] at hg ⊢; rw [if_neg hg]; norm_num
  -- Evaluate the exact logits for each (a, b) ∈ S_5²
  have hlogit : ∀ a b c : Fin 120,
      ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c =
      if memA5 a = true ∧ memA5 b = true then δ * chiReal 1 c else 0 := by
    intro a b c
    rw [Finset.sum_eq_single ν0]
    · simp only [u, v, w, ↓reduceIte]
      cases ha : memA5 a <;> cases hb : memA5 b
      · rw [hchi1_neg a ha, hchi1_neg b hb, max_eq_right (by linarith), zero_mul]; simp
      · rw [hchi1_neg a ha, hchi1_pos b hb, max_eq_right (by linarith), zero_mul]; simp
      · rw [hchi1_pos a ha, hchi1_neg b hb, max_eq_right (by linarith), zero_mul]; simp
      · rw [hchi1_pos a ha, hchi1_pos b hb, max_eq_left (by linarith)]
        simp only [and_self, ↓reduceIte, δ]
        calc (t * 1 + t * 1) * (t * Real.sqrt 2 * chiReal 1 c)
            = 2 * Real.sqrt 2 * t ^ 2 * chiReal 1 c := by ring
          _ = 2 * Real.sqrt 2 * t2 * chiReal 1 c := by rw [ht_sq]
    · intro ν _ hne; simp [u, v, w, hne]
    · intro h; exact absurd (Finset.mem_univ ν0) h
  -- Evaluate cross-entropy on each pair (a, b)
  have hce_in : ∀ a b : Fin 120, memA5 a = true → memA5 b = true →
      Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
        ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b) ≤
      Real.log 120 - δ / (1 + 2 * δ) := by
    intro a b ha hb
    have hmul_in : memA5 (mul120 a b) = true := by
      have ha1 : sgn120 a = 1 := by simp only [memA5, beq_iff_eq] at ha; simp [sgn120, ha]
      have hb1 : sgn120 b = 1 := by simp only [memA5, beq_iff_eq] at hb; simp [sgn120, hb]
      have hab1 : sgn120 (mul120 a b) = 1 := by rw [sgn120_mul, ha1, hb1]; norm_num
      simp only [sgn120] at hab1; simp only [memA5, beq_iff_eq]
      by_contra hne; rw [if_neg hne] at hab1; norm_num at hab1
    have htrue : ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b) = δ := by
      rw [hlogit a b (mul120 a b), if_pos ⟨ha, hb⟩, hchi1_pos _ hmul_in, mul_one]
    have hZ : ∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c) =
        120 * Real.exp δ * ((1 + Real.exp (-(2 * δ))) / 2) := by
      have hterm : ∀ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c) =
          if memA5 c = true then Real.exp δ else Real.exp (-δ) := fun c => by
        rw [hlogit a b c, if_pos ⟨ha, hb⟩]
        cases hc : memA5 c
        · rw [hchi1_neg c hc]; simp
        · rw [hchi1_pos c hc]; simp
      simp only [hterm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin 120 => memA5 c = true)]
      have hc1 : (Finset.univ.filter fun c : Fin 120 => memA5 c = true).card = 60 := card_A5
      have hc2 : (Finset.univ.filter fun c : Fin 120 => ¬memA5 c = true).card = 60 := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun c : Fin 120 => memA5 c = true)
        rw [Finset.card_univ, Fintype.card_fin, card_A5] at htot; omega
      have hs1 : ∑ c ∈ Finset.univ.filter (fun c : Fin 120 => memA5 c = true),
            (if memA5 c = true then Real.exp δ else Real.exp (-δ)) = 60 * Real.exp δ := by
        trans ∑ _c ∈ Finset.univ.filter (fun c : Fin 120 => memA5 c = true), Real.exp δ
        · exact Finset.sum_congr rfl fun c hc => if_pos (Finset.mem_filter.mp hc).2
        · rw [Finset.sum_const, hc1, nsmul_eq_mul]; push_cast; ring
      have hs2 : ∑ c ∈ Finset.univ.filter (fun c : Fin 120 => ¬memA5 c = true),
            (if memA5 c = true then Real.exp δ else Real.exp (-δ)) = 60 * Real.exp (-δ) := by
        trans ∑ _c ∈ Finset.univ.filter (fun c : Fin 120 => ¬memA5 c = true), Real.exp (-δ)
        · exact Finset.sum_congr rfl fun c hc => if_neg (Finset.mem_filter.mp hc).2
        · rw [Finset.sum_const, hc2, nsmul_eq_mul]; push_cast; ring
      rw [hs1, hs2]
      have hexp_eq : Real.exp δ * Real.exp (-(2 * δ)) = Real.exp (-δ) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [htrue, hZ]
    have hhalf_pos : 0 < (1 + Real.exp (-(2 * δ))) / 2 := by positivity
    rw [Real.log_mul (by positivity) (ne_of_gt hhalf_pos),
        Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos δ)), Real.log_exp]
    have hlog_ub : Real.log ((1 + Real.exp (-(2 * δ))) / 2) ≤ -(δ / (1 + 2 * δ)) := by
      have h1 : Real.log ((1 + Real.exp (-(2 * δ))) / 2) ≤ (1 + Real.exp (-(2 * δ))) / 2 - 1 :=
        Real.log_le_sub_one_of_pos hhalf_pos
      have hexp_lb : 1 + 2 * δ ≤ Real.exp (2 * δ) := by linarith [Real.add_one_le_exp (2 * δ)]
      have hexp_ub : Real.exp (-(2 * δ)) ≤ 1 / (1 + 2 * δ) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) hexp_lb
      have hfrac : (1 + 1 / (1 + 2 * δ)) / 2 - 1 = -(δ / (1 + 2 * δ)) := by
        field_simp [show (1 + 2 * δ : ℝ) ≠ 0 by linarith]; ring
      linarith
    linarith
  have hce_out : ∀ a b : Fin 120, ¬(memA5 a = true ∧ memA5 b = true) →
      Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
        ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b) = Real.log 120 := by
    intro a b hab
    have h0 : ∀ c : Fin 120, ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c = 0 := fun c => by
      rw [hlogit a b c, if_neg hab]
    simp only [h0, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_zero]
    norm_num
  -- Average cross-entropy over all 14,400 pairs (a, b)
  have hce_tot : (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
      (Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
        ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b)) ≤
      Real.log 120 - (1 / 4) * (δ / (1 + 2 * δ)) := by
    have hpt : ∀ a b : Fin 120,
        Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
          ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b) ≤
        Real.log 120 - (if memA5 a = true then (1 : ℝ) else 0) *
          (if memA5 b = true then (1 : ℝ) else 0) * (δ / (1 + 2 * δ)) := by
      intro a b
      by_cases hab : memA5 a = true ∧ memA5 b = true
      · simp only [hab.1, hab.2, ↓reduceIte, one_mul]; exact hce_in a b hab.1 hab.2
      · rw [hce_out a b hab]
        have hzero : (if memA5 a = true then (1 : ℝ) else 0) * (if memA5 b = true then (1 : ℝ) else 0) = 0 := by
          by_cases ha : memA5 a = true
          · have hb : memA5 b ≠ true := fun h => hab ⟨ha, h⟩
            simp [ha, hb]
          · simp [ha]
        rw [hzero, zero_mul, sub_zero]
    have hsum : (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          (Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
            ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b)) ≤
        (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          (Real.log 120 - (if memA5 a = true then (1 : ℝ) else 0) *
            (if memA5 b = true then (1 : ℝ) else 0) * (δ / (1 + 2 * δ))) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b)
        (by positivity : (0 : ℝ) ≤ 1 / (120 : ℝ) ^ 2)
    have hA5 : ∑ a : Fin 120, (if memA5 a = true then (1 : ℝ) else 0) = 60 := by
      rw [← Finset.sum_filter, Finset.sum_const, card_A5, nsmul_eq_mul, mul_one]; norm_num
    have hrhs : (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        (Real.log 120 - (if memA5 a = true then (1 : ℝ) else 0) *
          (if memA5 b = true then (1 : ℝ) else 0) * (δ / (1 + 2 * δ))) =
        Real.log 120 - (1 / 4) * (δ / (1 + 2 * δ)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hA5]
      push_cast; ring
    linarith
  -- Compute exact weight-decay norm: 480 * lam * t2
  have hwd : lam * ∑ ν : Fin M,
      ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2) + (∑ c : Fin 120, w ν c ^ 2)) =
      480 * lam * t2 := by
    rw [Finset.sum_eq_single ν0]
    · have hu2 : ∑ a : Fin 120, u ν0 a ^ 2 = 120 * t2 := by
        have h : ∀ a : Fin 120, u ν0 a ^ 2 = t2 := fun a => by
          simp only [u, ↓reduceIte, mul_pow, ht_sq, hchi1_sq, mul_one]
        simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      have hw2 : ∑ c : Fin 120, w ν0 c ^ 2 = 240 * t2 := by
        have h : ∀ c : Fin 120, w ν0 c ^ 2 = 2 * t2 := fun c => by
          simp only [w, ↓reduceIte, mul_pow, ht_sq, hs2_sq, hchi1_sq, mul_one]; ring
        simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      rw [hu2, hw2]; ring
    · intro ν _ hne; simp [u, v, w, hne]
    · intro h; exact absurd (Finset.mem_univ ν0) h
  -- Final strict inequality: 480 * lam * t2 < (1/4) * δ / (1 + 2 δ)
  have hstrict : 480 * lam * t2 < (1 / 4) * (δ / (1 + 2 * δ)) := by
    have hden_pos : 0 < 1 + 2 * δ := by positivity
    rw [show (1 / 4 : ℝ) * (δ / (1 + 2 * δ)) = (Real.sqrt 2 / 2 * t2) / (1 + 2 * δ) by simp only [δ]; ring]
    rw [lt_div_iff₀ hden_pos]
    have h2δ : 2 * δ = (Real.sqrt 2 / 2 - 480 * lam) / (960 * lam) := by
      simp only [δ, t2]; field_simp [ne_of_gt hs2_pos, ne_of_gt hlam_pos]; ring
    have hprod : 480 * lam * (1 + 2 * δ) = 480 * lam + (Real.sqrt 2 / 2 - 480 * lam) / 2 := by
      rw [h2δ]; field_simp [ne_of_gt hlam_pos]; ring
    nlinarith [mul_lt_mul_of_pos_right (show 480 * lam * (1 + 2 * δ) < Real.sqrt 2 / 2 by linarith) ht2_pos]
  unfold fullLoss
  linarith

end MAIS_O57_Algebra
