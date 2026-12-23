import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MAIS-O77 (MAIS-A7, Problem 3.9): Machine-Checked Pillars

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
-/

noncomputable section

open scoped BigOperators Matrix
open Real MeasureTheory Set Filter

namespace MAIS_O77

/-! ## Pillar 1: Fiber Normal Form & Norm Equivalences -/

/-- Exact `[1/2, 2]` quadratic comparison for `‖u‖² + ‖v + w‖²` when `‖w‖ ≤ (1/2) ‖u‖`. -/
theorem norm_equivalence_regular_plus_residual
    {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (u : E) (v w : F) (hw : ‖w‖ ≤ (1 / 2 : ℝ) * ‖u‖) :
    (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ ‖u‖ ^ 2 + ‖v + w‖ ^ 2 ∧
    ‖u‖ ^ 2 + ‖v + w‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hw2 : ‖w‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 := by nlinarith
  have htri_up : ‖v + w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have h1 : ‖v + w‖ ≤ ‖v‖ + ‖w‖ := norm_add_le v w
    have h2 : (‖v‖ + ‖w‖) ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
    nlinarith [norm_nonneg (v + w)]
  have htri_lo : ‖v‖ ^ 2 ≤ 2 * ‖v + w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have h1 : ‖v‖ ≤ ‖v + w‖ + ‖w‖ := by
      calc ‖v‖ = ‖(v + w) - w‖ := by simp
        _ ≤ ‖v + w‖ + ‖w‖ := norm_sub_le (v + w) w
    have h2 : (‖v + w‖ + ‖w‖) ^ 2 ≤ 2 * ‖v + w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v + w‖ - ‖w‖)]
    nlinarith
  constructor <;> nlinarith

/-- Frobenius norm squared and Frobenius inner product of real matrices. -/
def frobSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j) ^ 2

def frobInner {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, X i j * Y i j

/-- Exact `[1/(2q), 2q]` Frobenius comparison for one Aoyagi blow-up step
`Y X = t [y₁, y₁ uᵀ + Y' X']` when `‖u‖_∞ ≤ 1` (`q = q1 + 1 ≥ 1`). -/
theorem blowup_frobenius_equivalence
    {p q1 : ℕ} (y₁ : Fin p → ℝ) (u : Fin q1 → ℝ) (R : Matrix (Fin p) (Fin q1) ℝ)
    (hu : ∀ j, |u j| ≤ 1) :
    (1 / (2 * ((q1 + 1 : ℕ) : ℝ))) * ((∑ i, (y₁ i) ^ 2) + frobSq R) ≤
      (∑ i, (y₁ i) ^ 2) + frobSq (Matrix.of fun i j => y₁ i * u j + R i j) ∧
    (∑ i, (y₁ i) ^ 2) + frobSq (Matrix.of fun i j => y₁ i * u j + R i j) ≤
      (2 * ((q1 + 1 : ℕ) : ℝ)) * ((∑ i, (y₁ i) ^ 2) + frobSq R) := by
  set a : ℝ := ∑ i, (y₁ i) ^ 2
  set b : ℝ := frobSq R
  set c : ℝ := frobSq (Matrix.of fun i j => y₁ i * u j + R i j)
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hu2 : ∑ j : Fin q1, (u j) ^ 2 ≤ (q1 : ℝ) := by
    calc ∑ j : Fin q1, (u j) ^ 2
        ≤ ∑ _j : Fin q1, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          have h := hu j
          rw [← sq_abs (u j)]
          nlinarith [abs_nonneg (u j)]
      _ = (q1 : ℝ) := by simp
  have hrank1 : ∑ i : Fin p, ∑ j : Fin q1, (y₁ i * u j) ^ 2 ≤ (q1 : ℝ) * a := by
    have hfact : ∑ i : Fin p, ∑ j : Fin q1, (y₁ i * u j) ^ 2 =
        (∑ j : Fin q1, (u j) ^ 2) * a := by
      simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, a]
      ring
    rw [hfact]
    exact mul_le_mul_of_nonneg_right hu2 ha0
  have hup_c : c ≤ 2 * (q1 : ℝ) * a + 2 * b := by
    have hpt : ∀ i j, (y₁ i * u j + R i j) ^ 2 ≤ 2 * (y₁ i * u j) ^ 2 + 2 * (R i j) ^ 2 := by
      intro i j; nlinarith [sq_nonneg (y₁ i * u j - R i j)]
    have hsum : c ≤ 2 * (∑ i : Fin p, ∑ j : Fin q1, (y₁ i * u j) ^ 2) + 2 * b := by
      simp only [c, b, frobSq, Matrix.of_apply]
      calc ∑ i, ∑ j, (y₁ i * u j + R i j) ^ 2
          ≤ ∑ i, ∑ j, (2 * (y₁ i * u j) ^ 2 + 2 * (R i j) ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = 2 * (∑ i, ∑ j, (y₁ i * u j) ^ 2) + 2 * (∑ i, ∑ j, (R i j) ^ 2) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith
  have hlo_b : b ≤ 2 * c + 2 * (q1 : ℝ) * a := by
    have hpt : ∀ i j, (R i j) ^ 2 ≤ 2 * (y₁ i * u j + R i j) ^ 2 + 2 * (y₁ i * u j) ^ 2 := by
      intro i j; nlinarith [sq_nonneg (y₁ i * u j + R i j + y₁ i * u j)]
    have hsum : b ≤ 2 * c + 2 * (∑ i : Fin p, ∑ j : Fin q1, (y₁ i * u j) ^ 2) := by
      simp only [c, b, frobSq, Matrix.of_apply]
      calc ∑ i, ∑ j, (R i j) ^ 2
          ≤ ∑ i, ∑ j, (2 * (y₁ i * u j + R i j) ^ 2 + 2 * (y₁ i * u j) ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = 2 * (∑ i, ∑ j, (y₁ i * u j + R i j) ^ 2) + 2 * (∑ i, ∑ j, (y₁ i * u j) ^ 2) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith
  have hqpos : (0 : ℝ) < 2 * ((q1 + 1 : ℕ) : ℝ) := by positivity
  have hqcast : ((q1 + 1 : ℕ) : ℝ) = (q1 : ℝ) + 1 := by push_cast; ring
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hqpos, hqcast]
    nlinarith
  · rw [hqcast]
    nlinarith

/-- Exact algebraic elimination identity for the canonical block normal form:
eliminating `A₁₃` via `M_B⁻¹` yields `E_br = Y * A₄ + L_U`. -/
theorem canonical_block_elimination
    {b p q d2 h : Type*} [Fintype b] [Fintype p] [Fintype q] [Fintype d2] [Fintype h]
    [DecidableEq b]
    (M_B M_B_inv : Matrix b b ℝ) (hinv : M_B_inv * M_B = 1)
    (A₁₃ : Matrix b q ℝ) (A₂ : Matrix d2 q ℝ) (A₄ : Matrix h q ℝ)
    (B_U2 : Matrix b d2 ℝ) (B_U4 : Matrix b h ℝ)
    (B_313 : Matrix p b ℝ) (B_32 : Matrix p d2 ℝ) (B_34 : Matrix p h ℝ) :
    let E_tr := M_B * A₁₃ + B_U2 * A₂ + B_U4 * A₄
    let E_br := B_313 * A₁₃ + B_32 * A₂ + B_34 * A₄
    let Y := B_34 - B_313 * M_B_inv * B_U4
    let L_U := B_313 * M_B_inv * E_tr + B_32 * A₂ - B_313 * M_B_inv * B_U2 * A₂
    E_br = Y * A₄ + L_U := by
  intro E_tr E_br Y L_U
  have h1 : B_313 * (M_B_inv * (M_B * A₁₃)) = B_313 * A₁₃ := by
    rw [← Matrix.mul_assoc M_B_inv M_B A₁₃, hinv, Matrix.one_mul]
  simp only [E_br, Y, L_U, E_tr, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h1]
  abel

/-! ## Pillar 2: Aoyagi Blow-Up Recursion, Four-Case Closed Form, Unified Quadratic `ψ`,
and Minimal/Extremal Stratum Classification -/

/-- Residual quadratic `c(t) = (h - t)(q - t) + p t` on `0 ≤ t ≤ min h q`. -/
def cQuad (p q h t : ℕ) : ℕ :=
  (h - t) * (q - t) + p * t

/-- One-step Aoyagi blow-up recursion returning `(2 Λ₀(p, q, h), m₀(p, q, h))`. -/
def blowupRec (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | _, 0 => (0, 1)
  | q + 1, h + 1 =>
      let (d_sub, m_sub) := blowupRec p q h
      let a_val := (h + 1) * (q + 1)
      let b_val := p + d_sub
      if a_val < b_val then (a_val, 1)
      else if b_val < a_val then (b_val, m_sub)
      else (a_val, m_sub + 1)

private lemma range_succ_nonempty (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩

/-- Discrete minimum value `min_{0 ≤ t ≤ min h q} c(t)` and number of minimizing integers. -/
def discreteMinVal (p q h : ℕ) : ℕ :=
  ((Finset.range (min h q + 1)).image (cQuad p q h)).min' ((range_succ_nonempty _).image _)

def discreteMinCount (p q h : ℕ) : ℕ :=
  ((Finset.range (min h q + 1)).filter fun t => cQuad p q h t = discreteMinVal p q h).card

theorem discreteMinVal_le (p q h t : ℕ) (ht : t ≤ min h q) :
    discreteMinVal p q h ≤ cQuad p q h t := by
  apply Finset.min'_le
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

theorem exists_discreteMinVal (p q h : ℕ) :
    ∃ t ≤ min h q, cQuad p q h t = discreteMinVal p q h := by
  have hmem := Finset.min'_mem ((Finset.range (min h q + 1)).image (cQuad p q h))
    ((range_succ_nonempty _).image _)
  rcases Finset.mem_image.mp hmem with ⟨t, ht, hEq⟩
  exact ⟨t, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht), hEq⟩

private lemma discreteMin_eq_zero_one_of_min_zero (p q h : ℕ) (hm : min h q = 0) :
    discreteMinVal p q h = 0 ∧ discreteMinCount p q h = 1 := by
  have hc0 : cQuad p q h 0 = 0 := by
    simp only [cQuad, Nat.sub_zero, mul_zero, add_zero]
    rcases (by omega : h = 0 ∨ q = 0) with rfl | rfl <;> simp
  have hval : discreteMinVal p q h = 0 := by
    apply Nat.eq_zero_of_le_zero
    calc discreteMinVal p q h ≤ cQuad p q h 0 := discreteMinVal_le p q h 0 (Nat.zero_le _)
      _ = 0 := hc0
  have hset : (Finset.range (min h q + 1)).filter (fun t => cQuad p q h t = discreteMinVal p q h) = {0} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hm, hval]
    constructor
    · intro ht; omega
    · rintro rfl; exact ⟨Nat.succ_pos 0, hc0⟩
  exact ⟨hval, by simp [discreteMinCount, hset]⟩

/-- The one-step Aoyagi blow-up recursion agrees identically with `(discreteMinVal, discreteMinCount)`
for every `(p, q, h) ∈ ℕ³`. -/
theorem blowupRec_eq_discreteMin (p q h : ℕ) :
    blowupRec p q h = (discreteMinVal p q h, discreteMinCount p q h) := by
  induction q generalizing h with
  | zero =>
      rcases discreteMin_eq_zero_one_of_min_zero p 0 h (Nat.min_zero h) with ⟨h1, h2⟩
      simp [blowupRec, h1, h2]
  | succ q ih =>
      cases h with
      | zero =>
          rcases discreteMin_eq_zero_one_of_min_zero p (q + 1) 0 (Nat.zero_min _) with ⟨h1, h2⟩
          simp [blowupRec, h1, h2]
      | succ h =>
          have hrec : blowupRec p q h = (discreteMinVal p q h, discreteMinCount p q h) := ih h
          have hshift : ∀ t, cQuad p (q + 1) (h + 1) (t + 1) = p + cQuad p q h t := by
            intro t
            simp only [cQuad, Nat.succ_sub_succ_eq_sub]
            ring
          have hmin_shift : discreteMinVal p (q + 1) (h + 1) =
              min ((h + 1) * (q + 1)) (p + discreteMinVal p q h) := by
            apply le_antisymm
            · apply le_min
              · have := discreteMinVal_le p (q + 1) (h + 1) 0 (Nat.zero_le _)
                simpa [cQuad] using this
              · rcases exists_discreteMinVal p q h with ⟨t, ht, hEq⟩
                have ht' : t + 1 ≤ min (h + 1) (q + 1) := by omega
                have hle := discreteMinVal_le p (q + 1) (h + 1) (t + 1) ht'
                rw [hshift, hEq] at hle
                exact hle
            · rcases exists_discreteMinVal p (q + 1) (h + 1) with ⟨t, ht, hEq⟩
              rw [← hEq]
              cases t with
              | zero =>
                  simp only [cQuad, Nat.sub_zero, mul_zero, add_zero]
                  exact min_le_left _ _
              | succ t =>
                  rw [hshift]
                  have ht' : t ≤ min h q := by omega
                  have hle := discreteMinVal_le p q h t ht'
                  exact le_trans (min_le_right _ _) (Nat.add_le_add_left hle p)
          have hcard_split : ∀ v : ℕ,
              ((Finset.range (min (h + 1) (q + 1) + 1)).filter
                fun t => cQuad p (q + 1) (h + 1) t = v).card =
              (if (h + 1) * (q + 1) = v then 1 else 0) +
              ((Finset.range (min h q + 1)).filter fun t => p + cQuad p q h t = v).card := by
            intro v
            have hrange : Finset.range (min (h + 1) (q + 1) + 1) =
                insert 0 ((Finset.range (min h q + 1)).image Nat.succ) := by
              ext x
              simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
              cases x with
              | zero => simp
              | succ x =>
                  constructor
                  · intro hx; right; exact ⟨x, by omega, rfl⟩
                  · rintro (habs | ⟨y, hy, hxy⟩)
                    · exact absurd habs (Nat.succ_ne_zero x)
                    · omega
            rw [hrange, Finset.filter_insert]
            have h0_val : cQuad p (q + 1) (h + 1) 0 = (h + 1) * (q + 1) := by simp [cQuad]
            have h0_not_mem : (0 : ℕ) ∉ (Finset.range (min h q + 1)).image Nat.succ := by simp
            have hfilt_img :
                (((Finset.range (min h q + 1)).image Nat.succ).filter
                  fun t => cQuad p (q + 1) (h + 1) t = v).card =
                ((Finset.range (min h q + 1)).filter fun t => p + cQuad p q h t = v).card := by
              rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
              congr 1
              ext t
              simp [hshift]
            rw [h0_val]
            split_ifs with h0eq
            · rw [Finset.card_insert_of_notMem (fun hm =>
                h0_not_mem (Finset.mem_of_mem_filter _ hm)), hfilt_img]
              omega
            · rw [hfilt_img]
              omega
          have hcnt_eq : discreteMinCount p (q + 1) (h + 1) =
              (if (h + 1) * (q + 1) = discreteMinVal p (q + 1) (h + 1) then 1 else 0) +
              ((Finset.range (min h q + 1)).filter
                fun t => p + cQuad p q h t = discreteMinVal p (q + 1) (h + 1)).card :=
            hcard_split (discreteMinVal p (q + 1) (h + 1))
          simp only [blowupRec, hrec]
          split_ifs with hlt hgt
          · have hmin_eq : discreteMinVal p (q + 1) (h + 1) = (h + 1) * (q + 1) := by
              rw [hmin_shift]; exact min_eq_left (le_of_lt hlt)
            have hzero : ((Finset.range (min h q + 1)).filter
                fun t => p + cQuad p q h t = (h + 1) * (q + 1)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro t ht
              have hle := discreteMinVal_le p q h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
              omega
            refine Prod.ext hmin_eq.symm ?_
            dsimp only
            rw [hcnt_eq, hmin_eq, if_pos rfl, hzero]
          · have hmin_eq : discreteMinVal p (q + 1) (h + 1) = p + discreteMinVal p q h := by
              rw [hmin_shift]; exact min_eq_right (le_of_lt hgt)
            have hne : (h + 1) * (q + 1) ≠ p + discreteMinVal p q h := by omega
            have hsame : ((Finset.range (min h q + 1)).filter
                fun t => p + cQuad p q h t = p + discreteMinVal p q h).card =
                discreteMinCount p q h := by
              simp only [discreteMinCount, Nat.add_left_cancel_iff]
            refine Prod.ext hmin_eq.symm ?_
            dsimp only
            rw [hcnt_eq, hmin_eq, if_neg hne, hsame, Nat.zero_add]
          · have heq : (h + 1) * (q + 1) = p + discreteMinVal p q h := by omega
            have hmin_eq : discreteMinVal p (q + 1) (h + 1) = (h + 1) * (q + 1) := by
              rw [hmin_shift, heq, min_self]
            have hsame : ((Finset.range (min h q + 1)).filter
                fun t => p + cQuad p q h t = (h + 1) * (q + 1)).card =
                discreteMinCount p q h := by
              rw [heq]
              simp only [discreteMinCount, Nat.add_left_cancel_iff]
            refine Prod.ext hmin_eq.symm ?_
            dsimp only
            rw [hcnt_eq, hmin_eq, if_pos rfl, hsame, Nat.add_comm]

/-- Four-case permutation-invariant closed formula for `(2 Λ₀(p, q, h), m₀(p, q, h))`.
No separate degenerate zero-dimension branch is required. -/
def closedFormZero (p q h : ℕ) : ℕ × ℕ :=
  if h + q ≤ p then (h * q, 1)
  else if h + p ≤ q then (h * p, 1)
  else if p + q ≤ h then (p * q, 1)
  else
    let odd := (p + q + h) % 2
    let num := 2 * (p * q + p * h + q * h) + odd - (p * p + q * q + h * h)
    (num / 4, 1 + odd)

/-- The four-case closed formula agrees identically with `(discreteMinVal, discreteMinCount)`
for every `(p, q, h) ∈ ℕ³`, with no positivity or nondegeneracy side conditions. -/
theorem closedFormZero_eq_discreteMin (p q h : ℕ) :
    closedFormZero p q h = (discreteMinVal p q h, discreteMinCount p q h) := by
  have hcast : ∀ t ≤ min h q, (cQuad p q h t : ℤ) =
      ((h : ℤ) - t) * ((q : ℤ) - t) + (p : ℤ) * t := by
    intro t ht
    have h1 : t ≤ h := le_trans ht (min_le_left _ _)
    have h2 : t ≤ q := le_trans ht (min_le_right _ _)
    simp only [cQuad]
    push_cast [h1, h2]
    ring
  unfold closedFormZero
  split_ifs with h1 h2 h3
  · have hgt : ∀ t ≤ min h q, t ≠ 0 → h * q < cQuad p q h t := by
      intro t ht hne
      zify
      rw [hcast t ht]
      have ht1 : (1 : ℤ) ≤ t := by omega
      nlinarith
    have hmin : discreteMinVal p q h = h * q := by
      apply le_antisymm
      · simpa [cQuad] using discreteMinVal_le p q h 0 (Nat.zero_le _)
      · rcases exists_discreteMinVal p q h with ⟨t, ht, hEq⟩
        rw [← hEq]
        by_cases h0 : t = 0
        · simp [h0, cQuad]
        · exact le_of_lt (hgt t ht h0)
    have hcnt : discreteMinCount p q h = 1 := by
      have hset : (Finset.range (min h q + 1)).filter
          (fun t => cQuad p q h t = discreteMinVal p q h) = {0} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmin]
        constructor
        · rintro ⟨ht, hEq⟩
          by_contra hne
          have := hgt t (Nat.lt_succ_iff.mp ht) hne
          omega
        · rintro rfl
          exact ⟨Nat.succ_pos _, by simp [cQuad]⟩
      simp [discreteMinCount, hset]
    exact Prod.ext hmin.symm hcnt.symm
  · have hgt : ∀ t ≤ min h q, t ≠ h → h * p < cQuad p q h t := by
      intro t ht hne
      zify
      rw [hcast t ht]
      have hth : (t : ℤ) + 1 ≤ h := by omega
      nlinarith
    have hmin : discreteMinVal p q h = h * p := by
      apply le_antisymm
      · have hle := discreteMinVal_le p q h h (by omega)
        simpa [cQuad, Nat.mul_comm] using hle
      · rcases exists_discreteMinVal p q h with ⟨t, ht, hEq⟩
        rw [← hEq]
        by_cases hh : t = h
        · simp [hh, cQuad, Nat.mul_comm]
        · exact le_of_lt (hgt t ht hh)
    have hcnt : discreteMinCount p q h = 1 := by
      have hset : (Finset.range (min h q + 1)).filter
          (fun t => cQuad p q h t = discreteMinVal p q h) = {h} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmin]
        constructor
        · rintro ⟨ht, hEq⟩
          by_contra hne
          have := hgt t (Nat.lt_succ_iff.mp ht) hne
          omega
        · rintro rfl
          exact ⟨by omega, by simp [cQuad, Nat.mul_comm]⟩
      simp [discreteMinCount, hset]
    exact Prod.ext hmin.symm hcnt.symm
  · have hgt : ∀ t ≤ min h q, t ≠ q → p * q < cQuad p q h t := by
      intro t ht hne
      zify
      rw [hcast t ht]
      have htq : (t : ℤ) + 1 ≤ q := by omega
      nlinarith
    have hmin : discreteMinVal p q h = p * q := by
      apply le_antisymm
      · have hle := discreteMinVal_le p q h q (by omega)
        simpa [cQuad] using hle
      · rcases exists_discreteMinVal p q h with ⟨t, ht, hEq⟩
        rw [← hEq]
        by_cases hq : t = q
        · simp [hq, cQuad]
        · exact le_of_lt (hgt t ht hq)
    have hcnt : discreteMinCount p q h = 1 := by
      have hset : (Finset.range (min h q + 1)).filter
          (fun t => cQuad p q h t = discreteMinVal p q h) = {q} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmin]
        constructor
        · rintro ⟨ht, hEq⟩
          by_contra hne
          have := hgt t (Nat.lt_succ_iff.mp ht) hne
          omega
        · rintro rfl
          exact ⟨by omega, by simp [cQuad]⟩
      simp [discreteMinCount, hset]
    exact Prod.ext hmin.symm hcnt.symm
  · push Not at h1 h2 h3
    set odd := (p + q + h) % 2
    set t0 := (h + q - p) / 2
    have h2t0 : 2 * t0 + odd = h + q - p := by omega
    have ht0_le : t0 ≤ min h q := by omega
    have hnum_ge : p * p + q * q + h * h ≤ 2 * (p * q + p * h + q * h) + odd := by
      zify; nlinarith
    have hodd_sq : (odd : ℤ) ^ 2 = odd := by
      rcases Nat.mod_two_eq_zero_or_one (p + q + h) with hz | ho
      · simp [odd, hz]
      · simp [odd, ho]
    have hnum_div : 4 * cQuad p q h t0 =
        2 * (p * q + p * h + q * h) + odd - (p * p + q * q + h * h) := by
      zify [hnum_ge]
      rw [hcast t0 ht0_le]
      have h2t0z : (2 : ℤ) * t0 + odd = (h : ℤ) + q - p := by omega
      nlinarith
    have hval_eq : (2 * (p * q + p * h + q * h) + odd - (p * p + q * q + h * h)) / 4 =
        cQuad p q h t0 := by
      rw [← hnum_div]; omega
    have hquad_diff : ∀ t ≤ min h q,
        4 * (cQuad p q h t : ℤ) - 4 * (cQuad p q h t0 : ℤ) =
          (2 * (t : ℤ) - (2 * t0 + odd)) ^ 2 - (odd : ℤ) ^ 2 := by
      intro t ht
      rw [hcast t ht, hcast t0 ht0_le]
      have h2t0z : (2 : ℤ) * t0 + odd = (h : ℤ) + q - p := by omega
      nlinarith
    have hle_all : ∀ t ≤ min h q, cQuad p q h t0 ≤ cQuad p q h t := by
      intro t ht
      have hd := hquad_diff t ht
      rcases Nat.mod_two_eq_zero_or_one (p + q + h) with hz | ho
      · have h0 : odd = 0 := hz
        rw [h0] at hd
        have hsq : (0 : ℤ) ≤ (2 * (t : ℤ) - (2 * t0 + (0 : ℕ))) ^ 2 := sq_nonneg _
        have hge : (cQuad p q h t0 : ℤ) ≤ (cQuad p q h t : ℤ) := by
          simp only [Nat.cast_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, sub_zero] at hd hsq
          linarith
        exact Int.ofNat_le.mp hge
      · have h1' : odd = 1 := ho
        rw [h1'] at hd
        have hne : (2 * (t : ℤ) - (2 * t0 + 1)) ≠ 0 := by omega
        have hpos : (1 : ℤ) ≤ |2 * (t : ℤ) - (2 * t0 + 1)| := Int.one_le_abs hne
        have hsq : (1 : ℤ) ≤ (2 * (t : ℤ) - (2 * t0 + 1)) ^ 2 := by
          rw [← sq_abs]; nlinarith
        have hge : (cQuad p q h t0 : ℤ) ≤ (cQuad p q h t : ℤ) := by
          simp only [Nat.cast_one, one_pow] at hd
          linarith
        exact Int.ofNat_le.mp hge
    have hmin : discreteMinVal p q h = cQuad p q h t0 := by
      apply le_antisymm
      · exact discreteMinVal_le p q h t0 ht0_le
      · rcases exists_discreteMinVal p q h with ⟨t, ht, hEq⟩
        rw [← hEq]
        exact hle_all t ht
    rcases Nat.mod_two_eq_zero_or_one (p + q + h) with hz | ho
    · have h0 : odd = 0 := hz
      have hset : (Finset.range (min h q + 1)).filter
          (fun t => cQuad p q h t = discreteMinVal p q h) = {t0} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmin]
        constructor
        · rintro ⟨ht, hEq⟩
          have hd := hquad_diff t (Nat.lt_succ_iff.mp ht)
          rw [h0, hEq] at hd
          simp only [Nat.cast_zero, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow] at hd
          have hsq0 : (2 * (t : ℤ) - 2 * t0) ^ 2 = 0 := by linarith
          have hlin0 : 2 * (t : ℤ) - 2 * t0 = 0 := sq_eq_zero_iff.mp hsq0
          omega
        · rintro rfl
          exact ⟨Nat.lt_succ_of_le ht0_le, rfl⟩
      exact Prod.ext (by dsimp only; rw [hval_eq, hmin]) (by simp [discreteMinCount, hset, odd, hz])
    · have h1' : odd = 1 := ho
      have ht1_le : t0 + 1 ≤ min h q := by omega
      have hEq1 : cQuad p q h (t0 + 1) = cQuad p q h t0 := by
        have hd := hquad_diff (t0 + 1) ht1_le
        rw [h1'] at hd
        push_cast at hd
        have : (2 * ((t0 : ℤ) + 1) - (2 * (t0 : ℤ) + 1)) ^ 2 - 1 ^ 2 = 0 := by ring
        omega
      have hset : (Finset.range (min h q + 1)).filter
          (fun t => cQuad p q h t = discreteMinVal p q h) = {t0, t0 + 1} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, hmin]
        constructor
        · rintro ⟨ht, hEq⟩
          have hd := hquad_diff t (Nat.lt_succ_iff.mp ht)
          rw [h1', hEq] at hd
          push_cast at hd
          have hsq : (2 * (t : ℤ) - (2 * t0 + 1)) ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp hsq with hc | hc <;> omega
        · rintro (rfl | rfl)
          · exact ⟨Nat.lt_succ_of_le ht0_le, rfl⟩
          · exact ⟨Nat.lt_succ_of_le ht1_le, hEq1⟩
      exact Prod.ext (by dsimp only; rw [hval_eq, hmin]) (by simp [discreteMinCount, hset, odd, ho])

/-- Full `S₃` permutation invariance of `(2 Λ₀(p, q, h), m₀(p, q, h))` in `(p, q, h)`. -/
theorem closedFormZero_swap_pq (p q h : ℕ) :
    closedFormZero p q h = closedFormZero q p h := by
  unfold closedFormZero
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first
    | (exfalso; omega)
    | exact Prod.ext (by nlinarith) rfl
    | (have hmod : (p + q + h) % 2 = (q + p + h) % 2 := by congr 1; ring
       have h1' : 2 * (p * q + p * h + q * h) = 2 * (q * p + q * h + p * h) := by ring
       have h2' : p * p + q * q + h * h = q * q + p * p + h * h := by ring
       dsimp only
       rw [hmod, h1', h2'])

theorem closedFormZero_swap_qh (p q h : ℕ) :
    closedFormZero p q h = closedFormZero p h q := by
  unfold closedFormZero
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first
    | (exfalso; omega)
    | exact Prod.ext (by nlinarith) rfl
    | (have hmod : (p + q + h) % 2 = (p + h + q) % 2 := by congr 1; ring
       have h1' : 2 * (p * q + p * h + q * h) = 2 * (p * h + p * q + h * q) := by ring
       have h2' : p * p + q * q + h * h = p * p + h * h + q * q := by ring
       dsimp only
       rw [hmod, h1', h2'])

/-- Unified fiber quadratic `ψ(x) = N x + (H + r - x)(M - x)` (independent of `(a, b)`!). -/
def psiQuad (M N H r x : ℕ) : ℕ :=
  N * x + (H + r - x) * (M - x)

/-- Exact cancellation identity: for any feasible `(a, b)` and `0 ≤ t ≤ min(h, q)`,
`s + c(t) = ψ(a + t)`. -/
theorem unified_quadratic_identity
    (M N H r a b t : ℕ)
    (ha : a ≤ M) (hb : b ≤ N) (hab : a + b ≤ H + r)
    (ht1 : t ≤ H + r - a - b) (ht2 : t ≤ M - a) :
    (N * M - (N - b) * (M - a)) + cQuad (N - b) (M - a) (H + r - a - b) t =
      psiQuad M N H r (a + t) := by
  have hs_le : (N - b) * (M - a) ≤ N * M := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h1 : a + t ≤ H + r := by omega
  have h2 : a + t ≤ M := by omega
  simp only [cQuad, psiQuad]
  have h4 : ((H + r - a - b - t : ℕ) : ℤ) = (H : ℤ) + r - a - b - t := by omega
  have h5 : ((M - a - t : ℕ) : ℤ) = (M : ℤ) - a - t := by omega
  have h6 : ((N - b : ℕ) : ℤ) = (N : ℤ) - b := by omega
  have h7 : ((M - a : ℕ) : ℤ) = (M : ℤ) - a := by omega
  have h8 : ((H + r - (a + t) : ℕ) : ℤ) = (H : ℤ) + r - a - t := by omega
  have h9 : ((M - (a + t) : ℕ) : ℤ) = (M : ℤ) - a - t := by omega
  zify [hs_le]
  rw [h4, h5, h6, h7, h8, h9]
  ring

/-- Feasible rank pairs on the exact-fit fiber `F_Φ`. -/
def IsFeasibleRankPair (M N H r a b : ℕ) : Prop :=
  r ≤ a ∧ a ≤ min M H ∧ r ≤ b ∧ b ≤ min N H ∧ a + b ≤ H + r

/-- Local fiber invariant `(2 λ(a, b), m(a, b))` and integer interval `I(a, b)`. -/
def fiberLocal2Lam (M N H r a b : ℕ) : ℕ :=
  (N * M - (N - b) * (M - a)) + discreteMinVal (N - b) (M - a) (H + r - a - b)

def fiberLocalMult (M N H r a b : ℕ) : ℕ :=
  discreteMinCount (N - b) (M - a) (H + r - a - b)

def intervalI (M H r a b : ℕ) : Finset ℕ :=
  Finset.Icc a (min (H + r - b) M)

/-- Exact characterization of `(2 λ(a, b), m(a, b))` as the minimum and minimizer count of
the single fixed quadratic `ψ(x)` over `x ∈ I(a, b)`. -/
theorem fiberLocal_eq_psi_on_I
    (M N H r a b : ℕ) (hfeas : IsFeasibleRankPair M N H r a b) :
    (∀ x ∈ intervalI M H r a b, fiberLocal2Lam M N H r a b ≤ psiQuad M N H r x) ∧
    (∃ x ∈ intervalI M H r a b, psiQuad M N H r x = fiberLocal2Lam M N H r a b) ∧
    fiberLocalMult M N H r a b =
      ((intervalI M H r a b).filter fun x => psiQuad M N H r x = fiberLocal2Lam M N H r a b).card := by
  rcases hfeas with ⟨hra, haMH, hrb, hbNH, hab⟩
  have haM : a ≤ M := le_trans haMH (min_le_left _ _)
  have hbN : b ≤ N := le_trans hbNH (min_le_left _ _)
  set p := N - b
  set q := M - a
  set h := H + r - a - b
  set s := N * M - p * q
  have hshift_eq : ∀ t ≤ min h q, s + cQuad p q h t = psiQuad M N H r (a + t) := by
    intro t ht
    exact unified_quadratic_identity M N H r a b t haM hbN hab
      (le_trans ht (min_le_left _ _)) (le_trans ht (min_le_right _ _))
  have himg : intervalI M H r a b = (Finset.range (min h q + 1)).image (a + ·) := by
    ext x
    simp only [intervalI, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hax, hxhi⟩
      exact ⟨x - a, by omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [himg] at hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    have ht' : t ≤ min h q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [← hshift_eq t ht']
    exact Nat.add_le_add_left (discreteMinVal_le p q h t ht') s
  · rcases exists_discreteMinVal p q h with ⟨t, ht, hEq⟩
    refine ⟨a + t, ?_, ?_⟩
    · rw [himg]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩
    · rw [← hshift_eq t ht, hEq]; rfl
  · rw [himg, Finset.filter_image, Finset.card_image_of_injective _ (add_right_injective a)]
    simp only [fiberLocalMult, discreteMinCount, fiberLocal2Lam]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro t ht
    have hst := hshift_eq t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    rw [← hst]
    exact ⟨fun h => by rw [h], fun h => Nat.add_left_cancel h⟩

/-- Global Aoyagi–Watanabe Theorem 2.6 pair `(4 λ^AW, m^AW)` in closed four-case form. -/
def awThm26 (M N H r : ℕ) : ℕ × ℕ :=
  if M + H < N + r then (2 * (H * M + N * r - H * r), 1)
  else if N + H < M + r then (2 * (H * N + M * r - H * r), 1)
  else if M + N < H + r then (2 * (M * N), 1)
  else
    let odd := (M + H + N + r) % 2
    let d := if M ≥ N then M - N else N - M
    let num := 2 * (H + r) * (M + N) + odd - d * d - (H + r) * (H + r)
    (num / 2, 1 + odd)

private lemma aw_num_div_eq (M N H r val : ℕ)
    (hodd : (M + H + N + r) % 2 = 0)
    (hbig : 2 * ((H : ℤ) + r) * (M + N) - ((M : ℤ) - N) ^ 2 - ((H : ℤ) + r) ^ 2 = 4 * (val : ℤ)) :
    (let d := if M ≥ N then M - N else N - M
     (2 * (H + r) * (M + N) + (M + H + N + r) % 2 - d * d - (H + r) * (H + r)) / 2) = 2 * val := by
  dsimp only
  set d := if M ≥ N then M - N else N - M
  have hd_sq : (d : ℤ) * d = ((M : ℤ) - N) ^ 2 := by
    dsimp only [d]; split_ifs with hMN
    · zify [hMN]; ring
    · have hNM : N ≥ M := by omega
      zify [hNM]; ring
  have hge1 : d * d ≤ 2 * (H + r) * (M + N) := by
    zify; rw [hd_sq]; nlinarith [sq_nonneg ((H : ℤ) + r)]
  have hge2 : (H + r) * (H + r) ≤ 2 * (H + r) * (M + N) - d * d := by
    zify [hge1]; rw [hd_sq]; nlinarith
  have hnat : 2 * (H + r) * (M + N) + (M + H + N + r) % 2 - d * d - (H + r) * (H + r) = 4 * val := by
    rw [hodd, Nat.add_zero]
    zify [hge1, hge2]
    rw [hd_sq]; linarith
  rw [hnat]; omega

private lemma aw_bdry_id1 (M N H r : ℕ) (hrM : r ≤ M) (hrN : r ≤ N) (hrH : r ≤ H)
    (hs_le : (N - r) * (M - r) ≤ N * M) (hEq : M + H = N + r) :
    2 * ((H : ℤ) + r) * (M + N) - ((M : ℤ) - N) ^ 2 - ((H : ℤ) + r) ^ 2 =
      4 * ((N * M - (N - r) * (M - r) + (H - r) * (M - r) : ℕ) : ℤ) := by
  have h1 : (M : ℤ) + H = N + r := by exact_mod_cast hEq
  zify [hs_le, hrM, hrN, hrH]
  nlinarith

private lemma aw_bdry_id2 (M N H r : ℕ) (hrM : r ≤ M) (hrN : r ≤ N) (hrH : r ≤ H)
    (hs_le : (N - r) * (M - r) ≤ N * M) (hEq : N + H = M + r) :
    2 * ((H : ℤ) + r) * (M + N) - ((M : ℤ) - N) ^ 2 - ((H : ℤ) + r) ^ 2 =
      4 * ((N * M - (N - r) * (M - r) + (H - r) * (N - r) : ℕ) : ℤ) := by
  have h1 : (N : ℤ) + H = M + r := by exact_mod_cast hEq
  zify [hs_le, hrM, hrN, hrH]
  nlinarith

private lemma aw_bdry_id3 (M N H r : ℕ) (hs_le : (N - r) * (M - r) ≤ N * M) (hEq : M + N = H + r) :
    2 * ((H : ℤ) + r) * (M + N) - ((M : ℤ) - N) ^ 2 - ((H : ℤ) + r) ^ 2 =
      4 * ((N * M - (N - r) * (M - r) + (N - r) * (M - r) : ℕ) : ℤ) := by
  have h1 : (M : ℤ) + N = H + r := by exact_mod_cast hEq
  zify [hs_le]
  nlinarith

private lemma aw_interior_eq (M N H r : ℕ) (hrM : r ≤ M) (hrN : r ≤ N) (hrH : r ≤ H)
    (ht1 : N - r < H - r + (M - r)) (ht2 : M - r < H - r + (N - r))
    (ht3 : H - r < N - r + (M - r)) :
    (let odd := (M + H + N + r) % 2
     let d := if M ≥ N then M - N else N - M
     let num := 2 * (H + r) * (M + N) + odd - d * d - (H + r) * (H + r)
     (num / 2, 1 + odd)) =
    (let p := N - r
     let q := M - r
     let h := H - r
     let odd := (p + q + h) % 2
     let num := 2 * (p * q + p * h + q * h) + odd - (p * p + q * q + h * h)
     (2 * (N * M - p * q + num / 4), 1 + odd)) := by
  dsimp only
  set p := N - r
  set q := M - r
  set h := H - r
  have hodd : (M + H + N + r) % 2 = (p + q + h) % 2 := by omega
  set odd := (p + q + h) % 2
  have hodd_sq : (odd : ℤ) ^ 2 = odd := by
    rcases Nat.mod_two_eq_zero_or_one (p + q + h) with hz | ho
    · have : odd = 0 := hz; rw [this]; norm_num
    · have : odd = 1 := ho; rw [this]; norm_num
  have hge1 : p * p + q * q + h * h ≤ 2 * (p * q + p * h + q * h) + odd := by
    zify; nlinarith
  have hdiv4 : ∃ m : ℕ, 4 * m =
      2 * (p * q + p * h + q * h) + odd - (p * p + q * q + h * h) := by
    set k : ℕ := (p + q + h - odd) / 2
    have h2k : (p : ℤ) + q + h = 2 * k + odd := by omega
    have hid : (2 * ((p : ℤ) * q + p * h + q * h) + odd - ((p : ℤ) * p + q * q + h * h)) =
        4 * ((p : ℤ) * q + p * h + q * h - k * k - k * odd) := by
      nlinarith
    have hnn : (0 : ℤ) ≤ (p : ℤ) * q + p * h + q * h - k * k - k * odd := by
      have hgez : (0 : ℤ) ≤ 2 * ((p : ℤ) * q + p * h + q * h) + odd -
          ((p : ℤ) * p + q * q + h * h) := by
        zify at hge1; linarith
      linarith
    refine ⟨((p : ℤ) * q + p * h + q * h - k * k - k * odd).toNat, ?_⟩
    zify [hge1]
    rw [Int.toNat_of_nonneg hnn]
    linarith
  rcases hdiv4 with ⟨m, hm⟩
  have hm_div : (2 * (p * q + p * h + q * h) + odd - (p * p + q * q + h * h)) / 4 = m := by
    rw [← hm]; omega
  refine Prod.ext ?_ (by rw [hodd])
  rw [hm_div]
  set d := if M ≥ N then M - N else N - M
  have hd_sq : (d : ℤ) * d = ((M : ℤ) - N) ^ 2 := by
    dsimp only [d]; split_ifs with hMN
    · zify [hMN]; ring
    · have hNM : N ≥ M := by omega
      zify [hNM]; ring
  have hs_le : p * q ≤ N * M := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hmz : (4 : ℤ) * m = 2 * ((p : ℤ) * q + p * h + q * h) + odd -
      ((p : ℤ) * p + q * q + h * h) := by
    zify [hge1] at hm; exact hm
  have hpz : (p : ℤ) = N - r := by omega
  have hqz : (q : ℤ) = M - r := by omega
  have hhz : (h : ℤ) = H - r := by omega
  have hbig : (2 * ((H : ℤ) + r) * (M + N) + odd - d * d - (H + r) * (H + r)) =
      4 * ((N : ℤ) * M - p * q + m) := by
    have h4m : (4 : ℤ) * ((N : ℤ) * M - p * q + m) = 4 * ((N : ℤ) * M - p * q) + 4 * m := by ring
    rw [h4m, hmz, hd_sq, hpz, hqz, hhz]
    ring
  have hs_z : (p : ℤ) * q ≤ (N : ℤ) * M := by exact_mod_cast hs_le
  have hge_top : d * d ≤ 2 * (H + r) * (M + N) + (M + H + N + r) % 2 := by
    have hz : (d : ℤ) * d ≤ 2 * ((H : ℤ) + r) * (M + N) + odd := by
      have hsq : (0 : ℤ) ≤ ((H : ℤ) + r) * ((H : ℤ) + r) := mul_self_nonneg _
      have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      linarith [hbig, hs_z]
    rw [hodd]
    exact_mod_cast hz
  have hge_top2 : (H + r) * (H + r) ≤
      2 * (H + r) * (M + N) + (M + H + N + r) % 2 - d * d := by
    have hz : ((H : ℤ) + r) * ((H : ℤ) + r) ≤
        2 * ((H : ℤ) + r) * (M + N) + odd - d * d := by
      have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      linarith [hbig, hs_z]
    rw [hodd]
    rw [hodd] at hge_top
    zify [hge_top]
    exact hz
  have hnat_eq : 2 * (H + r) * (M + N) + (M + H + N + r) % 2 - d * d - (H + r) * (H + r) =
      4 * (N * M - p * q + m) := by
    rw [hodd]
    rw [hodd] at hge_top hge_top2
    zify [hge_top, hge_top2, hs_le]
    exact hbig
  rw [hnat_eq]; omega

/-- Global Aoyagi–Watanabe Theorem 2.6 equals the value at `(a, b) = (r, r)`. -/
theorem awThm26_eq_at_rr (M N H r : ℕ) (hrM : r ≤ M) (hrN : r ≤ N) (hrH : r ≤ H) :
    awThm26 M N H r = (2 * fiberLocal2Lam M N H r r r, fiberLocalMult M N H r r r) := by
  have hcf := closedFormZero_eq_discreteMin (N - r) (M - r) (H - r)
  have hEqH : H + r - r - r = H - r := by omega
  have h2lam : fiberLocal2Lam M N H r r r =
      (N * M - (N - r) * (M - r)) + (closedFormZero (N - r) (M - r) (H - r)).1 := by
    simp only [fiberLocal2Lam, hEqH, hcf]
  have hmult : fiberLocalMult M N H r r r = (closedFormZero (N - r) (M - r) (H - r)).2 := by
    simp only [fiberLocalMult, hEqH, hcf]
  rw [h2lam, hmult]
  unfold awThm26 closedFormZero
  have hs_le : (N - r) * (M - r) ≤ N * M := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  by_cases c1 : M + H < N + r
  · have d1 : H - r + (M - r) ≤ N - r := by omega
    rw [if_pos c1, if_pos d1]
    refine Prod.ext ?_ rfl
    have hHr : H * r ≤ H * M + N * r := by nlinarith
    zify [hs_le, hrM, hrN, hrH, hHr]; ring
  · rw [if_neg c1]
    by_cases c2 : N + H < M + r
    · have d1 : ¬(H - r + (M - r) ≤ N - r) := by omega
      have d2 : H - r + (N - r) ≤ M - r := by omega
      rw [if_pos c2, if_neg d1, if_pos d2]
      refine Prod.ext ?_ rfl
      have hHr : H * r ≤ H * N + M * r := by nlinarith
      zify [hs_le, hrM, hrN, hrH, hHr]; ring
    · rw [if_neg c2]
      by_cases c3 : M + N < H + r
      · have d1 : ¬(H - r + (M - r) ≤ N - r) := by omega
        have d2 : ¬(H - r + (N - r) ≤ M - r) := by omega
        have d3 : N - r + (M - r) ≤ H - r := by omega
        rw [if_pos c3, if_neg d1, if_neg d2, if_pos d3]
        refine Prod.ext ?_ rfl
        zify [hs_le, hrM, hrN, hrH]; ring
      · rw [if_neg c3]
        by_cases d1 : H - r + (M - r) ≤ N - r
        · rw [if_pos d1]
          have hodd0 : (M + H + N + r) % 2 = 0 := by omega
          refine Prod.ext ?_ (by dsimp only; omega)
          exact aw_num_div_eq M N H r _ hodd0 (aw_bdry_id1 M N H r hrM hrN hrH hs_le (by omega))
        · rw [if_neg d1]
          by_cases d2 : H - r + (N - r) ≤ M - r
          · rw [if_pos d2]
            have hodd0 : (M + H + N + r) % 2 = 0 := by omega
            refine Prod.ext ?_ (by dsimp only; omega)
            exact aw_num_div_eq M N H r _ hodd0 (aw_bdry_id2 M N H r hrM hrN hrH hs_le (by omega))
          · rw [if_neg d2]
            by_cases d3 : N - r + (M - r) ≤ H - r
            · rw [if_pos d3]
              have hodd0 : (M + H + N + r) % 2 = 0 := by omega
              refine Prod.ext ?_ (by dsimp only; omega)
              exact aw_num_div_eq M N H r _ hodd0 (aw_bdry_id3 M N H r hs_le (by omega))
            · rw [if_neg d3]
              exact aw_interior_eq M N H r hrM hrN hrH (by omega) (by omega) (by omega)

/-- Global minimizer set `X_min = {x ∈ [r, min H M] : ψ(x) = 2 λ^AW}`. -/
def globalMinSet (M N H r : ℕ) : Finset ℕ :=
  (intervalI M H r r r).filter fun x => psiQuad M N H r x = fiberLocal2Lam M N H r r r

theorem fiberLocal_ge_global_min
    (M N H r a b : ℕ) (hfeas : IsFeasibleRankPair M N H r a b) :
    fiberLocal2Lam M N H r r r ≤ fiberLocal2Lam M N H r a b := by
  have hsub : intervalI M H r a b ⊆ intervalI M H r r r := by
    intro x hx
    simp only [intervalI, Finset.mem_Icc] at hx ⊢
    rcases hfeas with ⟨hra, _, hrb, _, _⟩
    omega
  have hrfeas : IsFeasibleRankPair M N H r r r := by
    rcases hfeas with ⟨hra, haMH, hrb, hbNH, hab⟩
    exact ⟨le_rfl, le_trans hra haMH, le_rfl, le_trans hrb hbNH, by omega⟩
  rcases fiberLocal_eq_psi_on_I M N H r a b hfeas with ⟨_, ⟨x, hx, hEq⟩, _⟩
  rcases fiberLocal_eq_psi_on_I M N H r r r hrfeas with ⟨hle, _, _⟩
  rw [← hEq]
  exact hle x (hsub hx)

theorem minimal_stratum_iff
    (M N H r a b : ℕ) (hfeas : IsFeasibleRankPair M N H r a b) :
    fiberLocal2Lam M N H r a b = fiberLocal2Lam M N H r r r ↔
      (intervalI M H r a b ∩ globalMinSet M N H r).Nonempty := by
  have hsub : intervalI M H r a b ⊆ intervalI M H r r r := by
    intro x hx
    simp only [intervalI, Finset.mem_Icc] at hx ⊢
    rcases hfeas with ⟨hra, _, hrb, _, _⟩
    omega
  rcases fiberLocal_eq_psi_on_I M N H r a b hfeas with ⟨hle_ab, ⟨x0, hx0, hEq0⟩, _⟩
  constructor
  · intro hEq
    exact ⟨x0, Finset.mem_inter.mpr ⟨hx0, Finset.mem_filter.mpr ⟨hsub hx0, by omega⟩⟩⟩
  · rintro ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxab, hxgl⟩
    rcases Finset.mem_filter.mp hxgl with ⟨_, hpsi⟩
    have h1 := hle_ab x hxab
    have h2 := fiberLocal_ge_global_min M N H r a b hfeas
    omega

theorem extremal_stratum_iff
    (M N H r a b : ℕ) (hfeas : IsFeasibleRankPair M N H r a b) :
    (fiberLocal2Lam M N H r a b = fiberLocal2Lam M N H r r r ∧
      fiberLocalMult M N H r a b = fiberLocalMult M N H r r r) ↔
      globalMinSet M N H r ⊆ intervalI M H r a b := by
  have hsub : intervalI M H r a b ⊆ intervalI M H r r r := by
    intro x hx
    simp only [intervalI, Finset.mem_Icc] at hx ⊢
    rcases hfeas with ⟨hra, _, hrb, _, _⟩
    omega
  have hrfeas : IsFeasibleRankPair M N H r r r := by
    rcases hfeas with ⟨hra, haMH, hrb, hbNH, hab⟩
    exact ⟨le_rfl, le_trans hra haMH, le_rfl, le_trans hrb hbNH, by omega⟩
  rcases fiberLocal_eq_psi_on_I M N H r a b hfeas with ⟨_, _, hcard_ab⟩
  rcases fiberLocal_eq_psi_on_I M N H r r r hrfeas with ⟨_, ⟨xr, hxr, hEqr⟩, hcard_rr⟩
  have hne : (globalMinSet M N H r).Nonempty :=
    ⟨xr, Finset.mem_filter.mpr ⟨hxr, hEqr⟩⟩
  constructor
  · rintro ⟨hEq, hMult⟩
    have hfilt_sub :
        (intervalI M H r a b).filter (fun x => psiQuad M N H r x = fiberLocal2Lam M N H r r r) ⊆
        globalMinSet M N H r := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxab, hpx⟩
      exact Finset.mem_filter.mpr ⟨hsub hxab, hpx⟩
    have hcard_eq :
        ((intervalI M H r a b).filter (fun x => psiQuad M N H r x = fiberLocal2Lam M N H r r r)).card =
        (globalMinSet M N H r).card := by
      rw [← hEq, ← hcard_ab, hMult, hcard_rr]; rfl
    have heq_sets := Finset.eq_of_subset_of_card_le hfilt_sub (le_of_eq hcard_eq.symm)
    rw [← heq_sets]
    exact Finset.filter_subset _ _
  · intro hincl
    have hEq : fiberLocal2Lam M N H r a b = fiberLocal2Lam M N H r r r := by
      rw [minimal_stratum_iff M N H r a b hfeas]
      rcases hne with ⟨x, hx⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hincl hx, hx⟩⟩
    refine ⟨hEq, ?_⟩
    rw [hcard_ab, hcard_rr, hEq]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxab, hpx⟩
      exact ⟨hsub hxab, hpx⟩
    · rintro ⟨hxrr, hpx⟩
      exact ⟨hincl (Finset.mem_filter.mpr ⟨hxrr, hpx⟩), hpx⟩

/-- Concrete witness of non-constant multiplicity on the minimal-`λ` locus:
at `M = N = H = 3, r = 0`, both `(1, 2)` and `(0, 0)` attain `2 λ = 7`,
yet `m(1, 2) = 1` while `m(0, 0) = 2`. -/
theorem nonconstant_multiplicity_witness :
    fiberLocal2Lam 3 3 3 0 1 2 = 7 ∧ fiberLocalMult 3 3 3 0 1 2 = 1 ∧
    fiberLocal2Lam 3 3 3 0 0 0 = 7 ∧ fiberLocalMult 3 3 3 0 0 0 = 2 := by
  decide

/-- MAIS-O7 opposing-staircases criterion for `r = 1, H > 1`:
since every non-minimal saddle has `λ₀ = 1`, strict ascent `λ₀ < λ₁ = λ^AW(M, N, H, 1)`
holds if and only if `M * N ≥ 3`. -/
theorem opposing_staircases_r1_iff (M N H : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 2 ≤ H) :
    4 < (awThm26 M N H 1).1 ↔ 3 ≤ M * N := by
  rw [awThm26_eq_at_rr M N H 1 hM hN (by omega)]
  have hfeas : IsFeasibleRankPair M N H 1 1 1 :=
    ⟨le_rfl, le_min hM (by omega), le_rfl, le_min hN (by omega), by omega⟩
  rcases fiberLocal_eq_psi_on_I M N H 1 1 1 hfeas with ⟨hle, ⟨x0, hx0, hEq0⟩, _⟩
  simp only [intervalI, Finset.mem_Icc] at hx0
  have hpsi_gt : ∀ x, 1 ≤ x → x ≤ min H M → 3 ≤ M * N → 3 ≤ psiQuad M N H 1 x := by
    intro x hx1 hxmin hMN
    simp only [psiQuad]
    have hxH : x ≤ H := le_trans hxmin (min_le_left _ _)
    have hxM : x ≤ M := le_trans hxmin (min_le_right _ _)
    by_cases hN3 : 3 ≤ N
    · nlinarith
    · by_cases hM3 : 3 ≤ M
      · by_cases hx3 : 3 ≤ x
        · nlinarith
        · rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl
          · have hsub1 : 2 ≤ M - 1 := by omega
            have hsub2 : 2 ≤ H + 1 - 1 := by omega
            nlinarith
          · have hsub1 : 1 ≤ M - 2 := by omega
            have hsub2 : 1 ≤ H + 1 - 2 := by omega
            nlinarith
      · have hM2 : M = 2 := by nlinarith
        have hN2 : N = 2 := by nlinarith
        subst hM2; subst hN2
        rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl <;> omega
  constructor
  · intro hgt
    dsimp only at hgt
    by_contra hlt
    push Not at hlt
    have hM2 : M ≤ 2 := by nlinarith
    have hN2 : N ≤ 2 := by nlinarith
    have hcases : (M = 1 ∧ N = 1) ∨ (M = 1 ∧ N = 2) ∨ (M = 2 ∧ N = 1) := by
      interval_cases M <;> interval_cases N <;> simp_all
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := hle 1 (by simp [intervalI]; omega)
      simp [psiQuad] at h1; omega
    · have h1 := hle 1 (by simp [intervalI]; omega)
      simp [psiQuad] at h1; omega
    · have h2 := hle 2 (by simp [intervalI]; omega)
      simp [psiQuad] at h2; omega
  · intro hMN
    dsimp only
    have h3 := hpsi_gt x0 hx0.1 (by omega) hMN
    rw [← hEq0]
    omega

/-! ## Pillar 3: Universal Non-Minimal Critical Point Hessian Signature (Part (b)) -/

/-- First-order criticality `Bᵀ R = 0`, `R Aᵀ = 0` plus any positive singular triple
`(s, u, v)` of `R = Φ - B A` immediately enforces `Bᵀ u = 0`, `A v = 0`, and
`(B A)ᵀ R = 0`, `(B A) Rᵀ = 0` — with no simple-spectrum or top-`k` assumption. -/
theorem critical_point_orthogonality
    {M N H : Type*} [Fintype M] [Fintype N] [Fintype H]
    (A : Matrix H M ℝ) (B : Matrix N H ℝ) (R : Matrix N M ℝ)
    (hcritA : Bᵀ * R = 0) (hcritB : R * Aᵀ = 0)
    (s : ℝ) (hs : s ≠ 0) (u : N → ℝ) (v : M → ℝ)
    (hRv : R *ᵥ v = s • u) (hRtu : Rᵀ *ᵥ u = s • v) :
    Bᵀ *ᵥ u = 0 ∧ A *ᵥ v = 0 ∧ (B * A)ᵀ * R = 0 ∧ (B * A) * Rᵀ = 0 := by
  have hBu : Bᵀ *ᵥ u = 0 := by
    have h1 : s • (Bᵀ *ᵥ u) = 0 := by
      calc s • (Bᵀ *ᵥ u) = Bᵀ *ᵥ (s • u) := (Matrix.mulVec_smul Bᵀ s u).symm
        _ = Bᵀ *ᵥ (R *ᵥ v) := by rw [hRv]
        _ = (Bᵀ * R) *ᵥ v := Matrix.mulVec_mulVec v Bᵀ R
        _ = (0 : Matrix H M ℝ) *ᵥ v := by rw [hcritA]
        _ = 0 := Matrix.zero_mulVec v
    exact (smul_eq_zero.mp h1).resolve_left hs
  have hAv : A *ᵥ v = 0 := by
    have h1 : s • (A *ᵥ v) = 0 := by
      calc s • (A *ᵥ v) = A *ᵥ (s • v) := (Matrix.mulVec_smul A s v).symm
        _ = A *ᵥ (Rᵀ *ᵥ u) := by rw [hRtu]
        _ = (A * Rᵀ) *ᵥ u := Matrix.mulVec_mulVec u A Rᵀ
        _ = (R * Aᵀ)ᵀ *ᵥ u := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (0 : Matrix N H ℝ)ᵀ *ᵥ u := by rw [hcritB]
        _ = 0 := by simp
    exact (smul_eq_zero.mp h1).resolve_left hs
  have hBAR : (B * A)ᵀ * R = 0 := by
    calc (B * A)ᵀ * R = Aᵀ * Bᵀ * R := by rw [Matrix.transpose_mul]
      _ = Aᵀ * (Bᵀ * R) := Matrix.mul_assoc _ _ _
      _ = Aᵀ * (0 : Matrix H M ℝ) := by rw [hcritA]
      _ = 0 := Matrix.mul_zero Aᵀ
  have hBARt : (B * A) * Rᵀ = 0 := by
    calc (B * A) * Rᵀ = B * (A * Rᵀ) := Matrix.mul_assoc _ _ _
      _ = B * (R * Aᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = B * (0 : Matrix N H ℝ)ᵀ := by rw [hcritB]
      _ = 0 := by simp
  exact ⟨hBu, hAv, hBAR, hBARt⟩

private lemma dotProduct_mulVec_transpose
    {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    dotProduct u (M *ᵥ v) = dotProduct (Mᵀ *ᵥ u) v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc ∑ i, u i * ∑ j, M i j * v j
      = ∑ i, ∑ j, u i * (M i j * v j) := by congr 1; ext i; rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, u i * (M i j * v j) := Finset.sum_comm
    _ = ∑ j, (∑ i, M i j * u i) * v j := by
        congr 1; ext j; rw [Finset.sum_mul]; congr 1; ext i; ring

/-- Strict rank drop at every non-minimal critical point:
if `Pᵀ * R = 0`, `P * Rᵀ = 0`, and `R ≠ 0`, then `rank(P) < rank(P + R)`. -/
theorem saddle_rank_drop
    {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (P R : Matrix N M ℝ) (hcol : Pᵀ * R = 0) (hrow : P * Rᵀ = 0) (hR : R ≠ 0) :
    P.rank < (P + R).rank := by
  have hker_sub : LinearMap.ker (Matrix.mulVecLin (P + R)) ≤ LinearMap.ker (Matrix.mulVecLin P) := by
    intro x hx
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec] at hx ⊢
    have hRx : R *ᵥ x = -(P *ᵥ x) := eq_neg_of_add_eq_zero_right hx
    have hdot : dotProduct (P *ᵥ x) (P *ᵥ x) = 0 := by
      have h1 : dotProduct (P *ᵥ x) (R *ᵥ x) = 0 := by
        calc dotProduct (P *ᵥ x) (R *ᵥ x)
            = dotProduct (Rᵀ *ᵥ (P *ᵥ x)) x := dotProduct_mulVec_transpose R (P *ᵥ x) x
          _ = dotProduct ((Rᵀ * P) *ᵥ x) x := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct (((Pᵀ * R)ᵀ) *ᵥ x) x := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = dotProduct ((0 : Matrix M M ℝ)ᵀ *ᵥ x) x := by rw [hcol]
          _ = 0 := by simp
      rw [hRx, dotProduct_neg, neg_eq_zero] at h1
      exact h1
    ext i
    have hsq : ∑ j, (P *ᵥ x) j ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((P *ᵥ x) j))).mp hsq i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hzero
  have hex : ∃ x, x ∈ LinearMap.ker (Matrix.mulVecLin P) ∧
      x ∉ LinearMap.ker (Matrix.mulVecLin (P + R)) := by
    have hne : ∃ i j, R i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hR
      ext i j
      exact hall i j
    rcases hne with ⟨i₀, j₀, hij⟩
    let u : N → ℝ := Pi.single i₀ 1
    let x : M → ℝ := Rᵀ *ᵥ u
    refine ⟨x, ?_, ?_⟩
    · simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, x]
      rw [Matrix.mulVec_mulVec, hrow, Matrix.zero_mulVec]
    · simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, x]
      rw [Matrix.mulVec_mulVec, hrow, Matrix.zero_mulVec, zero_add]
      intro hRx0
      have hdot0 : dotProduct u (R *ᵥ (Rᵀ *ᵥ u)) = 0 := by
        rw [hRx0, dotProduct_zero]
      have hdot_pos : 0 < dotProduct u (R *ᵥ (Rᵀ *ᵥ u)) := by
        rw [dotProduct_mulVec_transpose R u (Rᵀ *ᵥ u)]
        have hEq : dotProduct (Rᵀ *ᵥ u) (Rᵀ *ᵥ u) = ∑ j, (R i₀ j) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, u, Pi.single_apply]
          congr 1; ext j
          simp [sq]
        rw [hEq]
        exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij⟩
      linarith
  have hlt_ker : LinearMap.ker (Matrix.mulVecLin (P + R)) < LinearMap.ker (Matrix.mulVecLin P) :=
    lt_of_le_of_ne hker_sub (fun hEq => by
      rcases hex with ⟨x, hxP, hxPR⟩
      exact hxPR (hEq ▸ hxP))
  have hdim_lt : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (P + R))) <
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin P)) :=
    Submodule.finrank_lt_finrank_of_lt hlt_ker
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin P)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (P + R))
  simp only [Matrix.rank]
  omega

/-- Exact zero-cubic quartic expansion of the two-layer loss along the discarded-mode
subspace `V_{u,v} = {(x vᵀ, u yᵀ) : x, y ∈ ℝ^H}`:
`½ ‖(B + u yᵀ)(A + x vᵀ) - Φ‖_F² - ½ ‖B A - Φ‖_F² = ½ ‖B x‖² + ½ ‖Aᵀ y‖² - s ⟨x, y⟩ + ½ ⟨x, y⟩²`. -/
theorem saddle_exact_quartic_expansion
    {M N H : Type*} [Fintype M] [Fintype N] [Fintype H]
    (A : Matrix H M ℝ) (B : Matrix N H ℝ) (Φ : Matrix N M ℝ)
    (u : N → ℝ) (v : M → ℝ) (s : ℝ)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1)
    (hBu : Bᵀ *ᵥ u = 0) (hAv : A *ᵥ v = 0)
    (hcritA : Bᵀ * (Φ - B * A) = 0) (hcritB : (Φ - B * A) * Aᵀ = 0)
    (hs : dotProduct u ((Φ - B * A) *ᵥ v) = s)
    (x y : H → ℝ) :
    let dA : Matrix H M ℝ := Matrix.of fun k j => x k * v j
    let dB : Matrix N H ℝ := Matrix.of fun i k => u i * y k
    (1 / 2 : ℝ) * frobSq ((B + dB) * (A + dA) - Φ) - (1 / 2 : ℝ) * frobSq (B * A - Φ) =
      (1 / 2 : ℝ) * dotProduct (B *ᵥ x) (B *ᵥ x) +
      (1 / 2 : ℝ) * dotProduct (Aᵀ *ᵥ y) (Aᵀ *ᵥ y) -
      s * dotProduct x y +
      (1 / 2 : ℝ) * (dotProduct x y) ^ 2 := by
  intro dA dB
  set R : Matrix N M ℝ := Φ - B * A
  set P1 : Matrix N M ℝ := B * dA
  set P2 : Matrix N M ℝ := dB * A
  set P3 : Matrix N M ℝ := dB * dA
  have hBA : (B + dB) * (A + dA) - Φ = (P1 + P2 + P3) - R := by
    simp only [R, P1, P2, P3, Matrix.add_mul, Matrix.mul_add]
    abel
  have hP1 : ∀ i j, P1 i j = (B *ᵥ x) i * v j := by
    intro i j
    simp only [P1, Matrix.mul_apply, dA, Matrix.of_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]; congr 1; ext k; ring
  have hP2 : ∀ i j, P2 i j = u i * (Aᵀ *ᵥ y) j := by
    intro i j
    simp only [P2, Matrix.mul_apply, dB, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    rw [Finset.mul_sum]; congr 1; ext k; ring
  have hP3 : ∀ i j, P3 i j = dotProduct x y * (u i * v j) := by
    intro i j
    simp only [P3, Matrix.mul_apply, dB, dA, Matrix.of_apply, dotProduct]
    calc ∑ k, u i * y k * (x k * v j)
        = ∑ k, (x k * y k) * (u i * v j) := by congr 1; ext k; ring
      _ = (∑ k, x k * y k) * (u i * v j) := (Finset.sum_mul _ _ _).symm
  have huBx : dotProduct u (B *ᵥ x) = 0 := by
    rw [dotProduct_mulVec_transpose, hBu, zero_dotProduct]
  have hvAty : dotProduct v (Aᵀ *ᵥ y) = 0 := by
    rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, hAv, zero_dotProduct]
  have hrank1_ip : ∀ (a c : N → ℝ) (b d : M → ℝ),
      (∑ i, ∑ j, (a i * b j) * (c i * d j)) = dotProduct a c * dotProduct b d := by
    intro a c b d
    simp only [dotProduct]
    calc ∑ i, ∑ j, (a i * b j) * (c i * d j)
        = ∑ i, (a i * c i) * ∑ j, b j * d j := by
          congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = (∑ i, a i * c i) * ∑ j, b j * d j := (Finset.sum_mul _ _ _).symm
  have hsq_P1 : frobSq P1 = dotProduct (B *ᵥ x) (B *ᵥ x) := by
    have h := hrank1_ip (B *ᵥ x) (B *ᵥ x) v v
    rw [hv, mul_one] at h
    simpa [frobSq, hP1, sq] using h
  have hsq_P2 : frobSq P2 = dotProduct (Aᵀ *ᵥ y) (Aᵀ *ᵥ y) := by
    have h := hrank1_ip u u (Aᵀ *ᵥ y) (Aᵀ *ᵥ y)
    rw [hu, one_mul] at h
    simpa [frobSq, hP2, sq] using h
  have hsq_P3 : frobSq P3 = (dotProduct x y) ^ 2 := by
    have h := hrank1_ip u u v v
    rw [hu, hv, mul_one] at h
    simp only [frobSq, hP3]
    calc ∑ i, ∑ j, (dotProduct x y * (u i * v j)) ^ 2
        = (dotProduct x y) ^ 2 * ∑ i, ∑ j, (u i * v j) * (u i * v j) := by
          rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = (dotProduct x y) ^ 2 * 1 := by rw [h]
      _ = (dotProduct x y) ^ 2 := mul_one _
  have hip_12 : frobInner P1 P2 = 0 := by
    have h := hrank1_ip (B *ᵥ x) u v (Aᵀ *ᵥ y)
    rw [dotProduct_comm (B *ᵥ x) u, huBx, zero_mul] at h
    simpa [frobInner, hP1, hP2] using h
  have hip_13 : frobInner P1 P3 = 0 := by
    have h := hrank1_ip (B *ᵥ x) u v v
    rw [dotProduct_comm (B *ᵥ x) u, huBx, zero_mul] at h
    simp only [frobInner, hP1, hP3]
    calc ∑ i, ∑ j, (B *ᵥ x) i * v j * (dotProduct x y * (u i * v j))
        = dotProduct x y * ∑ i, ∑ j, ((B *ᵥ x) i * v j) * (u i * v j) := by
          rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = dotProduct x y * 0 := by rw [h]
      _ = 0 := mul_zero _
  have hip_23 : frobInner P2 P3 = 0 := by
    have h := hrank1_ip u u (Aᵀ *ᵥ y) v
    rw [dotProduct_comm (Aᵀ *ᵥ y) v, hvAty, mul_zero] at h
    simp only [frobInner, hP2, hP3]
    calc ∑ i, ∑ j, u i * (Aᵀ *ᵥ y) j * (dotProduct x y * (u i * v j))
        = dotProduct x y * ∑ i, ∑ j, (u i * (Aᵀ *ᵥ y) j) * (u i * v j) := by
          rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = dotProduct x y * 0 := by rw [h]
      _ = 0 := mul_zero _
  have hip_1R : frobInner P1 R = 0 := by
    have h1 : frobInner P1 R = dotProduct (B *ᵥ x) (R *ᵥ v) := by
      simp only [frobInner, hP1, dotProduct, Matrix.mulVec]
      congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
    rw [h1, dotProduct_comm, dotProduct_mulVec_transpose B (R *ᵥ v) x, Matrix.mulVec_mulVec, hcritA,
      Matrix.zero_mulVec, zero_dotProduct]
  have hip_2R : frobInner P2 R = 0 := by
    have h1 : frobInner P2 R = dotProduct (Aᵀ *ᵥ y) (Rᵀ *ᵥ u) := by
      simp only [frobInner, hP2, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      congr 1; ext j; rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [h1, dotProduct_comm, dotProduct_mulVec_transpose Aᵀ (Rᵀ *ᵥ u) y, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec]
    have hARt : A * Rᵀ = 0 := by
      calc A * Rᵀ = (R * Aᵀ)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (0 : Matrix N H ℝ)ᵀ := by rw [hcritB]
        _ = 0 := Matrix.transpose_zero
    rw [hARt, Matrix.zero_mulVec, zero_dotProduct]
  have hip_3R : frobInner P3 R = s * dotProduct x y := by
    have h1 : frobInner P3 R = dotProduct x y * dotProduct u (R *ᵥ v) := by
      simp only [frobInner, hP3, dotProduct, Matrix.mulVec]
      rw [Finset.mul_sum]; congr 1; ext i
      rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext j; ring
    rw [h1, hs, mul_comm]
  have hexpand : frobSq ((P1 + P2 + P3) - R) - frobSq (B * A - Φ) =
      frobSq P1 + frobSq P2 + frobSq P3 +
      2 * frobInner P1 P2 + 2 * frobInner P1 P3 + 2 * frobInner P2 P3 -
      2 * frobInner P1 R - 2 * frobInner P2 R - 2 * frobInner P3 R := by
    have hRsq : frobSq (B * A - Φ) = frobSq R := by
      simp only [frobSq, R, Matrix.sub_apply]
      congr 1; ext i; congr 1; ext j; ring
    rw [hRsq]
    simp only [frobSq, frobInner, Matrix.sub_apply, Matrix.add_apply]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; ext i; congr 1; ext j; ring
  rw [hBA]
  have hdiff : (1 / 2 : ℝ) * frobSq (P1 + P2 + P3 - R) - (1 / 2 : ℝ) * frobSq (B * A - Φ) =
      (1 / 2 : ℝ) * (frobSq (P1 + P2 + P3 - R) - frobSq (B * A - Φ)) := by ring
  rw [hdiff, hexpand, hsq_P1, hsq_P2, hsq_P3, hip_12, hip_13, hip_23, hip_1R, hip_2R, hip_3R]
  ring

/-- Quadratic form `Q_{u,v}(x, y) = ½ ‖B x‖² + ½ ‖Aᵀ y‖² - s ⟨x, y⟩` on `ℝ^H × ℝ^H`. -/
def saddleQuadForm {M N H : Type*} [Fintype M] [Fintype N] [Fintype H]
    (A : Matrix H M ℝ) (B : Matrix N H ℝ) (s : ℝ) (x y : H → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (B *ᵥ x) (B *ᵥ x) +
  (1 / 2 : ℝ) * dotProduct (Aᵀ *ᵥ y) (Aᵀ *ᵥ y) -
  s * dotProduct x y

/-- The `H`-dimensional subspace `{(x, -x) : x ∈ ℝ^H}` is strictly positive definite
for `Q_{u,v}`, witnessing `n₊(H_{u,v}) ≥ H`. -/
theorem saddle_hessian_pos_subspace
    {M N H : Type*} [Fintype M] [Fintype N] [Fintype H]
    (A : Matrix H M ℝ) (B : Matrix N H ℝ) {s : ℝ} (hs : 0 < s)
    (x : H → ℝ) (hx : x ≠ 0) :
    0 < saddleQuadForm A B s x (-x) := by
  have hdot_pos : 0 < dotProduct x x := by
    have hne : ∃ k, x k ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hne with ⟨k₀, hk₀⟩
    simpa [dotProduct, sq] using
      Finset.sum_pos' (fun k _ => sq_nonneg (x k)) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
  have hBx : 0 ≤ dotProduct (B *ᵥ x) (B *ᵥ x) := by
    simpa [dotProduct, sq] using Finset.sum_nonneg (fun i _ => sq_nonneg ((B *ᵥ x) i))
  have hAx : 0 ≤ dotProduct (Aᵀ *ᵥ (-x)) (Aᵀ *ᵥ (-x)) := by
    simpa [dotProduct, sq] using Finset.sum_nonneg (fun j _ => sq_nonneg ((Aᵀ *ᵥ (-x)) j))
  simp only [saddleQuadForm, dotProduct_neg]
  nlinarith

/-- The injective linear embedding `φ_ε(w) = (s⁻¹ A Aᵀ w + ε w, w)` on `W = ker(B A Aᵀ)`
is strictly negative definite for `Q_{u,v}` whenever `0 < ε < 2s / (‖B‖_F² + 1)`,
and `finrank W ≥ H - rank(B A)` (so `n₋(H_{u,v}) ≥ H - r + 1` at every non-minimal
critical point, with zero simple-spectrum assumption). -/
theorem saddle_hessian_neg_subspace
    {M N H : Type*} [Fintype M] [Fintype N] [Fintype H] [DecidableEq H]
    (A : Matrix H M ℝ) (B : Matrix N H ℝ) {s : ℝ} (hs : 0 < s)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε * (frobSq B + 1) < 2 * s) :
    (∀ w : H → ℝ, (B * A * Aᵀ) *ᵥ w = 0 → w ≠ 0 →
      saddleQuadForm A B s (s⁻¹ • ((A * Aᵀ) *ᵥ w) + ε • w) w < 0) ∧
    (Fintype.card H - (B * A).rank ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (B * A * Aᵀ)))) := by
  constructor
  · intro w hw hne
    have hdot_pos : 0 < dotProduct w w := by
      have hex : ∃ k, w k ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hex with ⟨k₀, hk₀⟩
      simpa [dotProduct, sq] using
        Finset.sum_pos' (fun k _ => sq_nonneg (w k)) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
    have hBw_bound : dotProduct (B *ᵥ w) (B *ᵥ w) ≤ frobSq B * dotProduct w w := by
      -- Cauchy–Schwarz row-by-row: (∑ k, B i k * w k)^2 ≤ (∑ k, B i k ^ 2) * (∑ k, w k ^ 2)
      simp only [dotProduct, Matrix.mulVec, frobSq]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => B i k) w
      simpa [sq] using hcs
    have hBAAw : B *ᵥ ((A * Aᵀ) *ᵥ w) = 0 := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hw]
    have hBx : B *ᵥ (s⁻¹ • ((A * Aᵀ) *ᵥ w) + ε • w) = ε • (B *ᵥ w) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBAAw, smul_zero, zero_add]
    have hAA_dot : dotProduct ((A * Aᵀ) *ᵥ w) w = dotProduct (Aᵀ *ᵥ w) (Aᵀ *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec_transpose]
    have hA_nn : 0 ≤ dotProduct (Aᵀ *ᵥ w) (Aᵀ *ᵥ w) := by
      simpa [dotProduct, sq] using Finset.sum_nonneg (fun j _ => sq_nonneg ((Aᵀ *ᵥ w) j))
    simp only [saddleQuadForm, hBx, smul_dotProduct, dotProduct_smul, add_dotProduct, smul_eq_mul]
    rw [hAA_dot]
    have hsimpl : (1 / 2 : ℝ) * (ε * (ε * dotProduct (B *ᵥ w) (B *ᵥ w))) +
        (1 / 2 : ℝ) * dotProduct (Aᵀ *ᵥ w) (Aᵀ *ᵥ w) -
        s * (s⁻¹ * dotProduct (Aᵀ *ᵥ w) (Aᵀ *ᵥ w) + ε * dotProduct w w) =
        -(1 / 2 : ℝ) * dotProduct (Aᵀ *ᵥ w) (Aᵀ *ᵥ w) +
        (1 / 2 : ℝ) * ε * (ε * dotProduct (B *ᵥ w) (B *ᵥ w) - 2 * s * dotProduct w w) := by
      have hsne : s ≠ 0 := ne_of_gt hs
      field_simp [hsne]
      ring
    rw [hsimpl]
    have hterm : ε * dotProduct (B *ᵥ w) (B *ᵥ w) < 2 * s * dotProduct w w := by
      calc ε * dotProduct (B *ᵥ w) (B *ᵥ w)
          ≤ ε * (frobSq B * dotProduct w w) := mul_le_mul_of_nonneg_left hBw_bound (le_of_lt hε0)
        _ ≤ ε * ((frobSq B + 1) * dotProduct w w) := by nlinarith
        _ = (ε * (frobSq B + 1)) * dotProduct w w := by ring
        _ < (2 * s) * dotProduct w w := mul_lt_mul_of_pos_right hε1 hdot_pos
    nlinarith
  · -- Dimension bound: finrank ker(B A Aᵀ) = card H - rank(B A Aᵀ) ≥ card H - rank(B A)
    have hrank_le : (B * A * Aᵀ).rank ≤ (B * A).rank := by
      exact Matrix.rank_mul_le_left (B * A) Aᵀ
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (B * A * Aᵀ))
    have hcard : Module.finrank ℝ (H → ℝ) = Fintype.card H :=
      Module.finrank_fintype_fun_eq_card ℝ
    simp only [Matrix.rank] at hrank_le ⊢
    rw [hcard] at hrn
    omega

/-! ## Pillar 4: Analytic Core — Blow-Up Integrals, Saddle Strip Bounds,
Zeta–Volume Pole Bridge (`A7ZetaVolumeBridge`), and Zero-Hironaka Saddle Meromorphic Continuation -/

/-- Exact blow-up integral for `γ = 0`: `∫₀^L u^k du = L^{k+1} / (k + 1)`. -/
theorem blowup_integral_zero (L : ℝ) (k : ℕ) :
    ∫ u in (0 : ℝ)..L, u ^ k = L ^ (k + 1) / (k + 1 : ℝ) := by
  simp [integral_pow]

/-- Exact two-sided bounds for the blow-up integral `∫₀^L e^{γ u} u^k du` when `γ > 0`
and `L ≥ 2 / γ`: both bounds scale as `Θ(e^{γ L} L^k)`. -/
theorem blowup_integral_pos {γ L : ℝ} (hγ : 0 < γ) (hL : 2 / γ ≤ L) (k : ℕ) :
    ((1 - Real.exp (-1)) / (2 ^ k * γ)) * (Real.exp (γ * L) * L ^ k) ≤
      ∫ u in (0 : ℝ)..L, Real.exp (γ * u) * u ^ k ∧
    ∫ u in (0 : ℝ)..L, Real.exp (γ * u) * u ^ k ≤
      (1 / γ) * (Real.exp (γ * L) * L ^ k) := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hL2 : 0 ≤ L / 2 := by linarith
  have hL2_le : L / 2 ≤ L := by linarith
  have hcont : Continuous (fun u : ℝ => Real.exp (γ * u) * u ^ k) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_pow k)
  have hexp_int : ∀ a b : ℝ,
      ∫ u in a..b, Real.exp (γ * u) = (Real.exp (γ * b) - Real.exp (γ * a)) / γ := by
    intro a b
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ => Real.exp (γ * u) / γ) (Real.exp (γ * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => γ * u) γ x := by
        simpa using (hasDerivAt_id x).const_mul γ
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (γ * u)) (Real.exp (γ * x) * γ) x :=
        (Real.hasDerivAt_exp (γ * x)).comp x h1
      have h3 := h2.div_const γ
      rwa [mul_div_cancel_right₀ _ (ne_of_gt hγ)] at h3
    have hcont_exp : Continuous (fun u : ℝ => Real.exp (γ * u)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_exp.intervalIntegrable a b)]
    ring
  have hcont_exp : Continuous (fun u : ℝ => Real.exp (γ * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  constructor
  · -- Lower bound via [L/2, L]
    have hsplit : ∫ u in (0 : ℝ)..L, Real.exp (γ * u) * u ^ k =
        (∫ u in (0 : ℝ)..(L / 2), Real.exp (γ * u) * u ^ k) +
        (∫ u in (L / 2)..L, Real.exp (γ * u) * u ^ k) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..(L / 2), Real.exp (γ * u) * u ^ k := by
      apply intervalIntegral.integral_nonneg hL2
      intro u hu
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg hu.1 k)
    have hlo2 : (L / 2) ^ k * ((Real.exp (γ * L) - Real.exp (γ * (L / 2))) / γ) ≤
        ∫ u in (L / 2)..L, Real.exp (γ * u) * u ^ k := by
      rw [← hexp_int (L / 2) L, ← intervalIntegral.integral_const_mul]
      have hcm : Continuous (fun u : ℝ => (L / 2) ^ k * Real.exp (γ * u)) :=
        continuous_const.mul hcont_exp
      apply intervalIntegral.integral_mono_on hL2_le
        (hcm.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      intro u hu
      rw [mul_comm ((L / 2) ^ k)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL2 hu.1 k) (le_of_lt (Real.exp_pos _))
    have hγL : 1 ≤ γ * (L / 2) := by
      have h1 : 2 ≤ L * γ := (div_le_iff₀ hγ).mp hL
      linarith
    have hexp_ratio : Real.exp (γ * (L / 2)) ≤ Real.exp (-1) * Real.exp (γ * L) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hdiff : (1 - Real.exp (-1)) * Real.exp (γ * L) ≤
        Real.exp (γ * L) - Real.exp (γ * (L / 2)) := by linarith
    have hdiv : (L / 2) ^ k * (((1 - Real.exp (-1)) * Real.exp (γ * L)) / γ) ≤
        (L / 2) ^ k * ((Real.exp (γ * L) - Real.exp (γ * (L / 2))) / γ) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL2 k)
      exact div_le_div_of_nonneg_right hdiff (le_of_lt hγ)
    have hpow : (L / 2) ^ k = L ^ k / 2 ^ k := div_pow L 2 k
    have hrew : ((1 - Real.exp (-1)) / (2 ^ k * γ)) * (Real.exp (γ * L) * L ^ k) =
        (L / 2) ^ k * (((1 - Real.exp (-1)) * Real.exp (γ * L)) / γ) := by
      rw [hpow]; ring
    linarith
  · -- Upper bound on [0, L]
    have hup : ∫ u in (0 : ℝ)..L, Real.exp (γ * u) * u ^ k ≤
        L ^ k * ∫ u in (0 : ℝ)..L, Real.exp (γ * u) := by
      rw [← intervalIntegral.integral_const_mul]
      have hcm : Continuous (fun u : ℝ => L ^ k * Real.exp (γ * u)) :=
        continuous_const.mul hcont_exp
      apply intervalIntegral.integral_mono_on (le_of_lt hLpos)
        (hcont.intervalIntegrable _ _) (hcm.intervalIntegrable _ _)
      intro u hu
      rw [mul_comm (L ^ k)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 k) (le_of_lt (Real.exp_pos _))
    rw [hexp_int 0 L, mul_zero, Real.exp_zero] at hup
    have h1 : (Real.exp (γ * L) - 1) / γ ≤ Real.exp (γ * L) / γ :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hγ)
    have h2 : L ^ k * ((Real.exp (γ * L) - 1) / γ) ≤ L ^ k * (Real.exp (γ * L) / γ) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt hLpos) k)
    have hrew : (1 / γ) * (Real.exp (γ * L) * L ^ k) = L ^ k * (Real.exp (γ * L) / γ) := by ring
    linarith

/-- Exact two-sided bounds for the blow-up integral `∫₀^L e^{-c u} u^k du` when `c > 0`
and `L ≥ 1`: bounded above and below by positive constants independent of `L`. -/
theorem blowup_integral_neg {c L : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (k : ℕ) :
    0 < ∫ u in (0 : ℝ)..1, Real.exp (-c * u) * u ^ k ∧
    ∫ u in (0 : ℝ)..1, Real.exp (-c * u) * u ^ k ≤
      ∫ u in (0 : ℝ)..L, Real.exp (-c * u) * u ^ k ∧
    ∫ u in (0 : ℝ)..L, Real.exp (-c * u) * u ^ k ≤
      c ^ (-(k + 1 : ℝ)) * Real.Gamma (k + 1) := by
  have hcont : Continuous (fun u : ℝ => Real.exp (-c * u) * u ^ k) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_pow k)
  refine ⟨?_, ?_, ?_⟩
  · apply intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    · intro u hu; exact mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_of_lt hu.1) k)
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by positivity⟩
  · have hsplit : ∫ u in (0 : ℝ)..L, Real.exp (-c * u) * u ^ k =
        (∫ u in (0 : ℝ)..1, Real.exp (-c * u) * u ^ k) +
        (∫ u in (1 : ℝ)..L, Real.exp (-c * u) * u ^ k) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hnn : 0 ≤ ∫ u in (1 : ℝ)..L, Real.exp (-c * u) * u ^ k := by
      apply intervalIntegral.integral_nonneg hL
      intro u hu
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith [hu.1]) k)
    linarith
  · have hsub : ∫ u in (0 : ℝ)..L, Real.exp (-c * u) * u ^ k =
        c ^ (-(k + 1 : ℝ)) * ∫ x in (0 : ℝ)..(c * L), Real.exp (-x) * x ^ k := by
      have h1 := intervalIntegral.integral_comp_mul_left
        (fun x : ℝ => Real.exp (-x) * x ^ k) (a := (0 : ℝ)) (b := L) (ne_of_gt hc)
      simp only [mul_zero, smul_eq_mul] at h1
      have h2 : ∫ u in (0 : ℝ)..L, Real.exp (-(c * u)) * (c * u) ^ k =
          c ^ k * ∫ u in (0 : ℝ)..L, Real.exp (-c * u) * u ^ k := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext u; rw [mul_pow, neg_mul]; ring
      rw [h2] at h1
      have hcne : c ≠ 0 := ne_of_gt hc
      have hpow : c ^ (-(k + 1 : ℝ)) = (c * c ^ k)⁻¹ := by
        rw [Real.rpow_neg (le_of_lt hc), ← Real.rpow_natCast c k,
          ← Real.rpow_one_add' (le_of_lt hc) (by positivity : (1 : ℝ) + k ≠ 0)]
        congr 2; ring
      rw [hpow]
      have hck : c ^ k ≠ 0 := pow_ne_zero k hcne
      have hsolve : ∫ u in (0 : ℝ)..L, Real.exp (-c * u) * u ^ k =
          (c ^ k)⁻¹ * (c⁻¹ * ∫ x in (0 : ℝ)..(c * L), Real.exp (-x) * x ^ k) := by
        rw [← h1, ← mul_assoc, inv_mul_cancel₀ hck, one_mul]
      rw [hsolve, mul_inv]
      ring
    rw [hsub]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt hc) _)
    rw [Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hIoc : ∫ x in (0 : ℝ)..(c * L), Real.exp (-x) * x ^ k =
        ∫ x in Set.Ioc (0 : ℝ) (c * L), Real.exp (-x) * x ^ k :=
      intervalIntegral.integral_of_le (by positivity)
    rw [hIoc]
    have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (((k : ℝ) + 1) - 1))
        (Set.Ioi 0) volume :=
      Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    have hEq_Ioc : ∫ x in Set.Ioc (0 : ℝ) (c * L), Real.exp (-x) * x ^ k =
        ∫ x in Set.Ioc (0 : ℝ) (c * L), Real.exp (-x) * x ^ (((k : ℝ) + 1) - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _; simp [Real.rpow_natCast]
    rw [hEq_Ioc]
    exact setIntegral_mono_set hint_Ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt hx) _))
      (Eventually.of_forall fun x (hx : x ∈ Set.Ioc (0 : ℝ) (c * L)) => hx.1)

/-- Uniform two-sided `Θ(ε)` bounds for the weighted 2D strip integral
`∫₀^R (∫_{A(v)}^{B(v)} u^a v^b du) dv` over `{(u, v) ∈ [0, R]² : |u - v + c| ≤ ε}`
(`a, b ≥ 0`, corresponding to saddle signatures `p ≥ 2, q ≥ 2`), holding uniformly for all
shifts `|c| ≤ R / 8` and `0 < ε ≤ R / 8`. -/
theorem indefinite_2d_strip_bounds
    {a b R c ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R)
    (hc : |c| ≤ R / 8) (hε0 : 0 < ε) (hε1 : ε ≤ R / 8) :
    let lo (v : ℝ) := min R (max 0 (v - c - ε))
    let hi (v : ℝ) := max (lo v) (min R (v - c + ε))
    let strip (v : ℝ) := ∫ u in lo v..hi v, u ^ a * v ^ b
    (R / 8) * (R / 4) ^ a * (R / 2) ^ b * ε ≤ ∫ v in (0 : ℝ)..R, strip v ∧
    ∫ v in (0 : ℝ)..R, strip v ≤ 2 * R ^ (a + b + 1) * ε := by
  intro lo hi strip
  have hlo_cont : Continuous lo :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).sub continuous_const))
  have hhi_cont : Continuous hi :=
    hlo_cont.max (continuous_const.min ((continuous_id.sub continuous_const).add continuous_const))
  have hlo_nn : ∀ v, 0 ≤ lo v := fun v => le_min (le_of_lt hR) (le_max_left 0 _)
  have hlo_le_hi : ∀ v, lo v ≤ hi v := fun v => le_max_left _ _
  have hhi_le_R : ∀ v, hi v ≤ R := fun v => max_le (min_le_left _ _) (min_le_left _ _)
  have hwidth : ∀ v, hi v - lo v ≤ 2 * ε := by
    intro v
    simp only [hi, lo]
    by_cases hcmp : min R (max 0 (v - c - ε)) ≤ min R (v - c + ε)
    · rw [max_eq_right hcmp]
      have h1 : v - c - ε ≤ max 0 (v - c - ε) := le_max_right _ _
      by_cases hR1 : max 0 (v - c - ε) ≤ R
      · rw [min_eq_right hR1]
        have h2 : min R (v - c + ε) ≤ v - c + ε := min_le_right _ _
        linarith
      · rw [min_eq_left (le_of_not_ge hR1)]
        have h2 : min R (v - c + ε) ≤ R := min_le_left _ _
        linarith
    · rw [max_eq_left (le_of_not_ge hcmp)]; linarith
  have hstrip_formula : ∀ v, 0 ≤ v →
      strip v = v ^ b * ((hi v ^ (a + 1) - lo v ^ (a + 1)) / (a + 1)) := by
    intro v _
    simp only [strip]
    rw [intervalIntegral.integral_mul_const, mul_comm]
    congr 1
    exact integral_rpow (Or.inl (by linarith))
  have hstrip_cont : ContinuousOn strip (Set.Icc 0 R) := by
    have hcont_rhs : ContinuousOn
        (fun v => v ^ b * ((hi v ^ (a + 1) - lo v ^ (a + 1)) / (a + 1))) (Set.Icc 0 R) := by
      refine ContinuousOn.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hb) ?_
      refine ContinuousOn.div_const ?_ _
      refine ContinuousOn.sub ?_ ?_
      · exact hhi_cont.continuousOn.rpow_const fun _ _ => Or.inr (by linarith)
      · exact hlo_cont.continuousOn.rpow_const fun _ _ => Or.inr (by linarith)
    exact hcont_rhs.congr fun v hv => hstrip_formula v hv.1
  have hstrip_nn : ∀ v ∈ Set.Icc (0 : ℝ) R, 0 ≤ strip v := by
    intro v hv
    apply intervalIntegral.integral_nonneg (hlo_le_hi v)
    intro u hu
    exact mul_nonneg (Real.rpow_nonneg (le_trans (hlo_nn v) hu.1) a) (Real.rpow_nonneg hv.1 b)
  have hstrip_le : ∀ v ∈ Set.Icc (0 : ℝ) R, strip v ≤ 2 * R ^ (a + b) * ε := by
    intro v hv
    have hint_u : IntervalIntegrable (fun u : ℝ => u ^ a * v ^ b) volume (lo v) (hi v) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
    have hle : strip v ≤ ∫ _u in lo v..hi v, (R ^ (a + b) : ℝ) := by
      apply intervalIntegral.integral_mono_on (hlo_le_hi v) hint_u intervalIntegrable_const
      intro u hu
      rw [Real.rpow_add hR]
      exact mul_le_mul (Real.rpow_le_rpow (le_trans (hlo_nn v) hu.1) (le_trans hu.2 (hhi_le_R v)) ha)
        (Real.rpow_le_rpow hv.1 hv.2 hb) (Real.rpow_nonneg hv.1 b) (Real.rpow_nonneg (le_of_lt hR) a)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hmul : (hi v - lo v) * R ^ (a + b) ≤ (2 * ε) * R ^ (a + b) :=
      mul_le_mul_of_nonneg_right (hwidth v) (Real.rpow_nonneg (le_of_lt hR) _)
    linarith
  have hstrip_ge : ∀ v ∈ Set.Icc (R / 2) (5 * R / 8),
      (R / 4) ^ a * (R / 2) ^ b * (2 * ε) ≤ strip v := by
    intro v hv
    have hc1 : -(R / 8) ≤ c := (abs_le.mp hc).1
    have hc2 : c ≤ R / 8 := (abs_le.mp hc).2
    have hlo_eq : lo v = v - c - ε := by
      simp only [lo]
      rw [max_eq_right (by linarith [hv.1]), min_eq_right (by linarith [hv.2])]
    have hhi_eq : hi v = v - c + ε := by
      simp only [hi, hlo_eq]
      rw [min_eq_right (by linarith [hv.2]), max_eq_right (by linarith)]
    have hint_u : IntervalIntegrable (fun u : ℝ => u ^ a * v ^ b) volume (lo v) (hi v) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
    have hge : ∫ _u in lo v..hi v, ((R / 4) ^ a * (R / 2) ^ b : ℝ) ≤ strip v := by
      apply intervalIntegral.integral_mono_on (hlo_le_hi v) intervalIntegrable_const hint_u
      intro u hu
      have hu_lo : R / 4 ≤ u := by rw [hlo_eq] at hu; linarith [hu.1, hv.1]
      exact mul_le_mul (Real.rpow_le_rpow (by linarith) hu_lo ha)
        (Real.rpow_le_rpow (by linarith) hv.1 hb)
        (Real.rpow_nonneg (by linarith) b) (Real.rpow_nonneg (by linarith) a)
    rw [intervalIntegral.integral_const, smul_eq_mul, hhi_eq, hlo_eq] at hge
    linarith
  constructor
  · have hsplit1 : ∫ v in (0 : ℝ)..R, strip v =
        (∫ v in (0 : ℝ)..(R / 2), strip v) +
        (∫ v in (R / 2)..(5 * R / 8), strip v) +
        (∫ v in (5 * R / 8)..R, strip v) := by
      have hi1 : IntervalIntegrable strip volume 0 (R / 2) :=
        (hstrip_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable strip volume (R / 2) (5 * R / 8) :=
        (hstrip_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).intervalIntegrable
      have hi3 : IntervalIntegrable strip volume (5 * R / 8) R :=
        (hstrip_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    have hnn1 : 0 ≤ ∫ v in (0 : ℝ)..(R / 2), strip v :=
      intervalIntegral.integral_nonneg (by linarith) fun v hv => hstrip_nn v ⟨hv.1, by linarith [hv.2]⟩
    have hnn3 : 0 ≤ ∫ v in (5 * R / 8)..R, strip v :=
      intervalIntegral.integral_nonneg (by linarith) fun v hv => hstrip_nn v ⟨by linarith [hv.1], hv.2⟩
    have hi2 : IntervalIntegrable strip volume (R / 2) (5 * R / 8) :=
      (hstrip_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).intervalIntegrable
    have hmid : (5 * R / 8 - R / 2) * ((R / 4) ^ a * (R / 2) ^ b * (2 * ε)) ≤
        ∫ v in (R / 2)..(5 * R / 8), strip v := by
      have hcint : (5 * R / 8 - R / 2) * ((R / 4) ^ a * (R / 2) ^ b * (2 * ε)) =
          ∫ _v in (R / 2)..(5 * R / 8), ((R / 4) ^ a * (R / 2) ^ b * (2 * ε) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hcint]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi2 hstrip_ge
    have hpos_c : 0 ≤ (R / 8) * (R / 4) ^ a * (R / 2) ^ b * ε := by positivity
    linarith
  · have hi_all : IntervalIntegrable strip volume 0 R :=
      (hstrip_cont.mono (by rw [Set.uIcc_of_le (le_of_lt hR)])).intervalIntegrable
    have hup := intervalIntegral.integral_mono_on (le_of_lt hR) hi_all intervalIntegrable_const hstrip_le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hup
    have hpow : R * (2 * R ^ (a + b) * ε) = 2 * R ^ (a + b + 1) * ε := by
      rw [Real.rpow_add_one (ne_of_gt hR)]; ring
    linarith

/-- Contrast at the `p = q = 1` boundary (`H = r = 1, min(M, N) = 1`):
the unweighted hyperbola strip has logarithmic volume `Ω(ε log(R / (2 ε)))`, giving `(λ, m) = (1, 2)`. -/
theorem indefinite_1d_1d_log_lower {R ε : ℝ} (hε : 0 < ε) (hR : 2 * ε ≤ R) :
    ε * Real.log (R / (2 * ε)) ≤
      ∫ v in (2 * ε)..R, ∫ u in (v - ε)..v, u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)) := by
  have hinner : ∀ v ∈ Set.Icc (2 * ε) R,
      ε * v⁻¹ ≤ ∫ u in (v - ε)..v, u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)) := by
    intro v hv
    have hvpos : 0 < v := by linarith [hv.1]
    have hle : v - ε ≤ v := by linarith
    have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)))
        volume (v - ε) v :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_const _
    have hconst : ε * v⁻¹ = ∫ _u in (v - ε)..v, (v⁻¹ : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    apply intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
    intro u hu
    have hupos : 0 < u := by linarith [hv.1, hu.1]
    have hpow_ge : v ^ (-(1 / 2 : ℝ)) ≤ u ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hupos hu.2 (by norm_num)
    have hprod : v ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)) = v⁻¹ := by
      rw [← Real.rpow_add hvpos]; norm_num; exact Real.rpow_neg_one v
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg (le_of_lt hvpos) _)
  have hformula : ∀ v ∈ Set.Icc (2 * ε) R,
      (∫ u in (v - ε)..v, u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ))) =
        (2 * (v ^ (1 / 2 : ℝ) - (v - ε) ^ (1 / 2 : ℝ))) * v ^ (-(1 / 2 : ℝ)) := by
    intro v hv
    rw [intervalIntegral.integral_mul_const]
    congr 1
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  have hcont_rhs : ContinuousOn
      (fun v : ℝ => ∫ u in (v - ε)..v, u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)))
      (Set.Icc (2 * ε) R) := by
    have hc : ContinuousOn
        (fun v : ℝ => (2 * (v ^ (1 / 2 : ℝ) - (v - ε) ^ (1 / 2 : ℝ))) * v ^ (-(1 / 2 : ℝ)))
        (Set.Icc (2 * ε) R) := by
      refine ContinuousOn.mul (continuousOn_const.mul (ContinuousOn.sub ?_ ?_)) ?_
      · exact continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num)
      · exact (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ => Or.inr (by norm_num)
      · exact continuousOn_id.rpow_const fun v hv => Or.inl (ne_of_gt (by show 0 < v; linarith [hv.1]))
    exact hc.congr hformula
  have hint_lhs : IntervalIntegrable (fun v : ℝ => ε * v⁻¹) volume (2 * ε) R := by
    have hc : ContinuousOn (fun v : ℝ => ε * v⁻¹) (Set.uIcc (2 * ε) R) := by
      rw [Set.uIcc_of_le hR]
      exact continuousOn_const.mul (continuousOn_id.inv₀ fun v hv => ne_of_gt (by show 0 < v; linarith [hv.1]))
    exact hc.intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun v : ℝ => ∫ u in (v - ε)..v, u ^ (-(1 / 2 : ℝ)) * v ^ (-(1 / 2 : ℝ)))
      volume (2 * ε) R :=
    (hcont_rhs.mono (by rw [Set.uIcc_of_le hR])).intervalIntegrable
  have hlog : ∫ v in (2 * ε)..R, (ε * v⁻¹) = ε * Real.log (R / (2 * ε)) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by linarith)]
  rw [← hlog]
  exact intervalIntegral.integral_mono_on hR hint_lhs hint_rhs hinner

/-- Exact 1D FTC identity connecting the Mellin integral of `t^{η - 1} (log(1/t))^k` on `[δ, ε₀]`
to the truncated Gamma integral `η^{-(k+1)} ∫_{η log(1/ε₀)}^{η log(1/δ)} e^{-u} u^k du`. -/
theorem ftc_log_power_integral {η δ ε₀ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hδε : δ ≤ ε₀) (k : ℕ) :
    ∫ t in δ..ε₀, t ^ (η - 1) * (Real.log (1 / t)) ^ k =
      η ^ (-(k + 1 : ℝ)) *
        ∫ u in (η * Real.log (1 / ε₀))..(η * Real.log (1 / δ)), Real.exp (-u) * u ^ k := by
  let F : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, Real.exp (-u) * u ^ k
  have hFcont : Continuous (fun u : ℝ => Real.exp (-u) * u ^ k) :=
    (Real.continuous_exp.comp continuous_neg).mul (continuous_pow k)
  have hFderiv : ∀ x : ℝ, HasDerivAt F (Real.exp (-x) * x ^ k) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hFcont.intervalIntegrable _ _)
      (hFcont.stronglyMeasurableAtFilter _ _) hFcont.continuousAt
  let G : ℝ → ℝ := fun t => -(η ^ (-(k + 1 : ℝ))) * F (η * Real.log (1 / t))
  have hGderiv : ∀ t ∈ Set.uIcc δ ε₀,
      HasDerivAt G (t ^ (η - 1) * (Real.log (1 / t)) ^ k) t := by
    intro t ht
    rw [Set.uIcc_of_le hδε] at ht
    have htpos : 0 < t := lt_of_lt_of_le hδ ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have hlog : HasDerivAt (fun s : ℝ => η * Real.log (1 / s)) (-(η / t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log htne
      have h2 : HasDerivAt (fun s : ℝ => η * (-Real.log s)) (η * (-t⁻¹)) t :=
        (h1.neg).const_mul η
      have heq : (fun s : ℝ => η * Real.log (1 / s)) =ᶠ[nhds t] (fun s : ℝ => η * (-Real.log s)) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioi htpos] with s hs
        rw [one_div, Real.log_inv]
      have h3 := h2.congr_of_eventuallyEq heq
      have hder : η * (-t⁻¹) = -(η / t) := by ring
      rwa [hder] at h3
    have hcomp : HasDerivAt (fun s => F (η * Real.log (1 / s)))
        (Real.exp (-(η * Real.log (1 / t))) * (η * Real.log (1 / t)) ^ k * -(η / t)) t := by
      simpa [Function.comp_def] using (hFderiv (η * Real.log (1 / t))).comp t hlog
    have hmul : HasDerivAt G
        (-(η ^ (-(k + 1 : ℝ))) *
          (Real.exp (-(η * Real.log (1 / t))) * (η * Real.log (1 / t)) ^ k * -(η / t))) t :=
      hcomp.const_mul (-(η ^ (-(k + 1 : ℝ))))
    have hexp_eq : Real.exp (-(η * Real.log (1 / t))) = t ^ η := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, mul_comm, Real.rpow_def_of_pos htpos]
    have hηne : η ≠ 0 := ne_of_gt hη
    have hpow_η : η ^ (-(k + 1 : ℝ)) * (η ^ k * η) = 1 := by
      rw [← Real.rpow_natCast η k, ← Real.rpow_add_one hηne,
        ← Real.rpow_add hη, neg_add_cancel, Real.rpow_zero]
    have ht_pow : t ^ η / t = t ^ (η - 1) := by
      rw [Real.rpow_sub htpos, Real.rpow_one]
    have hEq_val : -(η ^ (-(k + 1 : ℝ))) *
        (Real.exp (-(η * Real.log (1 / t))) * (η * Real.log (1 / t)) ^ k * -(η / t)) =
        t ^ (η - 1) * (Real.log (1 / t)) ^ k := by
      rw [hexp_eq, mul_pow]
      calc -(η ^ (-(k + 1 : ℝ))) * (t ^ η * (η ^ k * Real.log (1 / t) ^ k) * -(η / t))
          = (η ^ (-(k + 1 : ℝ)) * (η ^ k * η)) * (t ^ η / t * Real.log (1 / t) ^ k) := by ring
        _ = 1 * (t ^ (η - 1) * Real.log (1 / t) ^ k) := by rw [hpow_η, ht_pow]
        _ = t ^ (η - 1) * Real.log (1 / t) ^ k := one_mul _
    rwa [hEq_val] at hmul
  have hcont_lhs : ContinuousOn (fun t : ℝ => t ^ (η - 1) * (Real.log (1 / t)) ^ k) (Set.uIcc δ ε₀) := by
    rw [Set.uIcc_of_le hδε]
    refine ContinuousOn.mul (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hδ ht.1))) ?_
    refine ContinuousOn.pow ?_ k
    exact ContinuousOn.log (continuousOn_const.div continuousOn_id fun t ht =>
      ne_of_gt (lt_of_lt_of_le hδ ht.1)) (fun t ht => div_ne_zero one_ne_zero (ne_of_gt (lt_of_lt_of_le hδ ht.1)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hcont_lhs.intervalIntegrable]
  have hdiffF : F (η * Real.log (1 / δ)) - F (η * Real.log (1 / ε₀)) =
      ∫ u in (η * Real.log (1 / ε₀))..(η * Real.log (1 / δ)), Real.exp (-u) * u ^ k := by
    simp only [F]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := η * Real.log (1 / ε₀)) (c := η * Real.log (1 / δ))
      (hFcont.intervalIntegrable _ _) (hFcont.intervalIntegrable _ _)
    linarith
  dsimp only [G]
  linarith [congrArg (η ^ (-(k + 1 : ℝ)) * ·) hdiffF]

/-- Unconditional Mellin / real-axis pole-order bridge (`A7ZetaVolumeBridge`):
if a volume function `V` satisfies `c₁ t^λ (log(1/t))^k ≤ V(t) ≤ c₂ t^λ (log(1/t))^k`
on `(0, ε₀]` (`ε₀ ≤ e⁻¹`, multiplicity `m = k + 1`), then for every `0 < η ≤ 1 / log(1/ε₀)`
and every cutoff `0 < δ` with `2 ≤ η log(1/δ)`, the Mellin integral
`∫_δ^{ε₀} t^{-λ + η - 1} V(t) dt` obeys exact two-sided `Θ(η^{-(k+1)})` bounds with constants
independent of `η` and `δ`. -/
theorem zeta_volume_pole_bridge
    {V : ℝ → ℝ} {lam c₁ c₂ ε₀ : ℝ} {k : ℕ}
    (hc₁ : 0 < c₁) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ Real.exp (-1))
    (hV_meas : ∀ η > 0, ∀ δ > 0, δ ≤ ε₀ → IntervalIntegrable (fun t => t ^ (-lam + η - 1) * V t) volume δ ε₀)
    (hV_bounds : ∀ t ∈ Set.Ioc (0 : ℝ) ε₀,
      c₁ * (t ^ lam * (Real.log (1 / t)) ^ k) ≤ V t ∧
      V t ≤ c₂ * (t ^ lam * (Real.log (1 / t)) ^ k))
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η * Real.log (1 / ε₀) ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : 2 ≤ η * Real.log (1 / δ)) :
    (c₁ * ∫ u in (1 : ℝ)..2, Real.exp (-u) * u ^ k) * η ^ (-(k + 1 : ℝ)) ≤
      ∫ t in δ..ε₀, t ^ (-lam + η - 1) * V t ∧
    ∫ t in δ..ε₀, t ^ (-lam + η - 1) * V t ≤
      (c₂ * Real.Gamma (k + 1)) * η ^ (-(k + 1 : ℝ)) := by
  have hlog_ge1 : 1 ≤ Real.log (1 / ε₀) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hε₀_pos hε₀_le
    rw [Real.log_exp] at this
    linarith
  have hδε : δ ≤ ε₀ := by
    have hlog_lt : Real.log (1 / ε₀) < Real.log (1 / δ) := by nlinarith
    have h1 : 1 / ε₀ < 1 / δ := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
    have h2 : δ < ε₀ := by
      rw [one_div, one_div, inv_lt_inv₀ hε₀_pos hδ0] at h1
      exact h1
    exact le_of_lt h2
  have hcont_std : ContinuousOn (fun t : ℝ => t ^ (η - 1) * (Real.log (1 / t)) ^ k) (Set.uIcc δ ε₀) := by
    rw [Set.uIcc_of_le hδε]
    refine ContinuousOn.mul (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hδ0 ht.1))) ?_
    exact (ContinuousOn.log (continuousOn_const.div continuousOn_id fun t ht =>
      ne_of_gt (lt_of_lt_of_le hδ0 ht.1)) (fun t ht => div_ne_zero one_ne_zero (ne_of_gt (lt_of_lt_of_le hδ0 ht.1)))).pow k
  have hpt : ∀ t ∈ Set.Icc δ ε₀,
      c₁ * (t ^ (η - 1) * (Real.log (1 / t)) ^ k) ≤ t ^ (-lam + η - 1) * V t ∧
      t ^ (-lam + η - 1) * V t ≤ c₂ * (t ^ (η - 1) * (Real.log (1 / t)) ^ k) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hδ0 ht.1
    have hpow : t ^ (-lam + η - 1) * t ^ lam = t ^ (η - 1) := by
      rw [← Real.rpow_add htpos]; congr 1; ring
    rcases hV_bounds t ⟨htpos, ht.2⟩ with ⟨hlo, hup⟩
    have htnn : 0 ≤ t ^ (-lam + η - 1) := Real.rpow_nonneg (le_of_lt htpos) _
    constructor
    · calc c₁ * (t ^ (η - 1) * (Real.log (1 / t)) ^ k)
          = t ^ (-lam + η - 1) * (c₁ * (t ^ lam * (Real.log (1 / t)) ^ k)) := by
            rw [← hpow]; ring
        _ ≤ t ^ (-lam + η - 1) * V t := mul_le_mul_of_nonneg_left hlo htnn
    · calc t ^ (-lam + η - 1) * V t
          ≤ t ^ (-lam + η - 1) * (c₂ * (t ^ lam * (Real.log (1 / t)) ^ k)) :=
            mul_le_mul_of_nonneg_left hup htnn
        _ = c₂ * (t ^ (η - 1) * (Real.log (1 / t)) ^ k) := by
            rw [← hpow]; ring
  have hlo_int : c₁ * ∫ t in δ..ε₀, t ^ (η - 1) * (Real.log (1 / t)) ^ k ≤
      ∫ t in δ..ε₀, t ^ (-lam + η - 1) * V t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hδε
      ((continuousOn_const.mul hcont_std).intervalIntegrable)
      (hV_meas η hη0 δ hδ0 hδε) (fun t ht => (hpt t ht).1)
  have hup_int : ∫ t in δ..ε₀, t ^ (-lam + η - 1) * V t ≤
      c₂ * ∫ t in δ..ε₀, t ^ (η - 1) * (Real.log (1 / t)) ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hδε
      (hV_meas η hη0 δ hδ0 hδε)
      ((continuousOn_const.mul hcont_std).intervalIntegrable) (fun t ht => (hpt t ht).2)
  have hftc := ftc_log_power_integral hη0 hδ0 hδε k
  have hFcont : Continuous (fun u : ℝ => Real.exp (-u) * u ^ k) :=
    (Real.continuous_exp.comp continuous_neg).mul (continuous_pow k)
  have ha_nn : 0 ≤ η * Real.log (1 / ε₀) := mul_nonneg (le_of_lt hη0) (by linarith)
  have hc₂ : 0 ≤ c₂ := by
    have hεb := hV_bounds ε₀ ⟨hε₀_pos, le_rfl⟩
    have hpos : 0 < ε₀ ^ lam * (Real.log (1 / ε₀)) ^ k :=
      mul_pos (Real.rpow_pos_of_pos hε₀_pos lam) (pow_pos (by linarith) k)
    nlinarith
  constructor
  · have hsub12 : ∫ u in (1 : ℝ)..2, Real.exp (-u) * u ^ k ≤
        ∫ u in (η * Real.log (1 / ε₀))..(η * Real.log (1 / δ)), Real.exp (-u) * u ^ k := by
      have h1 : ∫ u in (η * Real.log (1 / ε₀))..(η * Real.log (1 / δ)), Real.exp (-u) * u ^ k =
          (∫ u in (η * Real.log (1 / ε₀))..1, Real.exp (-u) * u ^ k) +
          (∫ u in (1 : ℝ)..2, Real.exp (-u) * u ^ k) +
          (∫ u in (2 : ℝ)..(η * Real.log (1 / δ)), Real.exp (-u) * u ^ k) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hFcont.intervalIntegrable _ _) (hFcont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
          (hFcont.intervalIntegrable _ _) (hFcont.intervalIntegrable _ _)]
      have hnn1 : 0 ≤ ∫ u in (η * Real.log (1 / ε₀))..1, Real.exp (-u) * u ^ k :=
        intervalIntegral.integral_nonneg hη1 fun u hu =>
          mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_trans ha_nn hu.1) k)
      have hnn2 : 0 ≤ ∫ u in (2 : ℝ)..(η * Real.log (1 / δ)), Real.exp (-u) * u ^ k :=
        intervalIntegral.integral_nonneg hδ1 fun u hu =>
          mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith [hu.1]) k)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub12 (Real.rpow_nonneg (le_of_lt hη0) (-(k + 1 : ℝ)))
    have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hc₁)
    rw [← hftc] at hmul2
    linarith
  · have hGamma : ∫ u in (η * Real.log (1 / ε₀))..(η * Real.log (1 / δ)), Real.exp (-u) * u ^ k ≤
        Real.Gamma (k + 1) := by
      rw [Real.Gamma_eq_integral (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hle_ab : η * Real.log (1 / ε₀) ≤ η * Real.log (1 / δ) := by linarith
      rw [intervalIntegral.integral_of_le hle_ab]
      have hEq : ∫ u in Set.Ioc (η * Real.log (1 / ε₀)) (η * Real.log (1 / δ)), Real.exp (-u) * u ^ k =
          ∫ u in Set.Ioc (η * Real.log (1 / ε₀)) (η * Real.log (1 / δ)),
            Real.exp (-u) * u ^ (((k : ℝ) + 1) - 1) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u _; simp [Real.rpow_natCast]
      rw [hEq]
      have hint_Ioi := Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      have hsub : Set.Ioc (η * Real.log (1 / ε₀)) (η * Real.log (1 / δ)) ⊆ Set.Ioi (0 : ℝ) := by
        intro u hu; exact lt_of_le_of_lt ha_nn hu.1
      exact setIntegral_mono_set hint_Ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
          mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt hu) _))
        (Eventually.of_forall hsub)
    have hmul := mul_le_mul_of_nonneg_left hGamma (Real.rpow_nonneg (le_of_lt hη0) (-(k + 1 : ℝ)))
    have hmul2 := mul_le_mul_of_nonneg_left hmul hc₂
    rw [← hftc] at hmul2
    linarith

/-- Uniqueness of pole order from real-axis asymptotics:
if `η^p Z(η) → L ≠ 0` as `η → 0⁺` and `C₁ η^{-m} ≤ Z(η) ≤ C₂ η^{-m}` (`0 < C₁ ≤ C₂`),
then `p = m` and `C₁ ≤ L ≤ C₂`. -/
theorem pole_order_unique_of_real_asymp
    {Z : ℝ → ℝ} {p m : ℕ} {L C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hL : L ≠ 0)
    (htend : Tendsto (fun η : ℝ => η ^ p * Z η) (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hbound : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      C₁ * (η ^ m)⁻¹ ≤ Z η ∧ Z η ≤ C₂ * (η ^ m)⁻¹) :
    p = m ∧ C₁ ≤ L ∧ L ≤ C₂ := by
  have hpos : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) < η := self_mem_nhdsWithin
  have hpm : p = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
          C₁ * (η ^ (m - p))⁻¹ ≤ η ^ p * Z η := by
        filter_upwards [hpos, hbound] with η hη ⟨hlo, _⟩
        have hηne : η ≠ 0 := ne_of_gt hη
        have hpow : η ^ p * (η ^ m)⁻¹ = (η ^ (m - p))⁻¹ := by
          have hm : m = p + (m - p) := (Nat.add_sub_cancel' (le_of_lt hlt)).symm
          conv_lhs => rw [hm, pow_add, mul_inv]
          field_simp [hηne]
        calc C₁ * (η ^ (m - p))⁻¹ = η ^ p * (C₁ * (η ^ m)⁻¹) := by rw [← hpow]; ring
          _ ≤ η ^ p * Z η := mul_le_mul_of_nonneg_left hlo (pow_nonneg (le_of_lt hη) p)
      have hinf : Tendsto (fun η : ℝ => C₁ * (η ^ (m - p))⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have hmp : 0 < m - p := Nat.sub_pos_of_lt hlt
        have hpow0 : Tendsto (fun η : ℝ => η ^ (m - p))
            (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Continuous (fun η : ℝ => η ^ (m - p)) := continuous_pow (m - p)
            have h0 : (0 : ℝ) ^ (m - p) = 0 := zero_pow (Nat.ne_of_gt hmp)
            have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            rwa [h0] at ht
          · filter_upwards [hpos] with η hη; exact pow_pos hη _
        exact (tendsto_inv_nhdsGT_zero.comp hpow0).const_mul_atTop hC₁
      have htop : Tendsto (fun η : ℝ => η ^ p * Z η) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_atTop_mono' _ hge hinf
      exact not_tendsto_nhds_of_tendsto_atTop htop L htend
    · have h0 : Tendsto (fun η : ℝ => η ^ p * Z η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hpm_pos : 0 < p - m := Nat.sub_pos_of_lt hgt
        have hlo0 : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) ≤ η ^ p * Z η := by
          filter_upwards [hpos, hbound] with η hη ⟨hlo, _⟩
          exact mul_nonneg (pow_nonneg (le_of_lt hη) p)
            (le_trans (mul_nonneg (le_of_lt hC₁) (inv_nonneg.mpr (pow_nonneg (le_of_lt hη) m))) hlo)
        have hup0 : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
            η ^ p * Z η ≤ C₂ * η ^ (p - m) := by
          filter_upwards [hpos, hbound] with η hη ⟨_, hup⟩
          have hηne : η ≠ 0 := ne_of_gt hη
          have hpow : η ^ p * (η ^ m)⁻¹ = η ^ (p - m) := by
            have hp : p = m + (p - m) := (Nat.add_sub_cancel' (le_of_lt hgt)).symm
            conv_lhs => rw [hp, pow_add]
            field_simp [hηne]
          calc η ^ p * Z η ≤ η ^ p * (C₂ * (η ^ m)⁻¹) :=
                mul_le_mul_of_nonneg_left hup (pow_nonneg (le_of_lt hη) p)
            _ = C₂ * η ^ (p - m) := by rw [← hpow]; ring
        have htop0 : Tendsto (fun η : ℝ => C₂ * η ^ (p - m))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hc : Continuous (fun η : ℝ => C₂ * η ^ (p - m)) :=
            continuous_const.mul (continuous_pow (p - m))
          have hv : C₂ * (0 : ℝ) ^ (p - m) = 0 := by rw [zero_pow (Nat.ne_of_gt hpm_pos), mul_zero]
          have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rwa [hv] at ht
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop0 hlo0 hup0
      exact hL (tendsto_nhds_unique htend h0)
  subst hpm
  have hsand : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      C₁ ≤ η ^ p * Z η ∧ η ^ p * Z η ≤ C₂ := by
    filter_upwards [hpos, hbound] with η hη ⟨hlo, hup⟩
    have hηp : η ^ p ≠ 0 := pow_ne_zero p (ne_of_gt hη)
    constructor
    · calc C₁ = η ^ p * (C₁ * (η ^ p)⁻¹) := by field_simp [hηp]
        _ ≤ η ^ p * Z η := mul_le_mul_of_nonneg_left hlo (pow_nonneg (le_of_lt hη) p)
    · calc η ^ p * Z η ≤ η ^ p * (C₂ * (η ^ p)⁻¹) :=
            mul_le_mul_of_nonneg_left hup (pow_nonneg (le_of_lt hη) p)
        _ = C₂ := by field_simp [hηp]
  refine ⟨rfl, ?_, ?_⟩
  · exact ge_of_tendsto htend (hsand.mono fun _ h => h.1)
  · exact le_of_tendsto htend (hsand.mono fun _ h => h.2)

/-- Elementary `|log x| x^δ` uniform bound on `(0, M]` for any `δ > 0`, `M > 0`. -/
private lemma abs_log_mul_rpow_le {x M δ : ℝ} (hx0 : 0 < x) (hxM : x ≤ M) (hδ : 0 < δ) :
    |Real.log x| * x ^ δ ≤ 1 / δ + M ^ (1 + δ) := by
  by_cases hx1 : x ≤ 1
  · have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx0) hx1
    rw [abs_of_nonpos hlog_neg]
    have h1 : Real.log (x ^ (-δ)) ≤ x ^ (-δ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (-δ))
      linarith
    rw [Real.log_rpow hx0] at h1
    have h2 : (-Real.log x) * x ^ δ ≤ 1 / δ := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hx0) δ)
      rw [← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero] at hmul
      have hdiv : (-Real.log x) * x ^ δ ≤ 1 / δ := by
        rw [le_div_iff₀ hδ]; linarith
      exact hdiv
    have hMnn : 0 ≤ M ^ (1 + δ) := Real.rpow_nonneg (le_trans (le_of_lt hx0) hxM) _
    linarith
  · push Not at hx1
    have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx1)
    rw [abs_of_nonneg hlog_pos]
    have hlog_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
    have h1 : Real.log x * x ^ δ ≤ x ^ (1 + δ) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg (le_of_lt hx0) δ)
    have h2 : x ^ (1 + δ) ≤ M ^ (1 + δ) := Real.rpow_le_rpow (le_of_lt hx0) hxM (by linarith)
    have hδnn : 0 ≤ 1 / δ := by positivity
    linarith

/-- Direct, zero-Hironaka complex meromorphic continuation of the saddle zeta integral:
for any `M > 0` and continuous `G : ℝ → ℝ` satisfying `|G(t) - G(0)| ≤ K |t|` on `[-M, M]`,
the remainder `R_G(z) = ∫_{(-M, M)} |t|^z (G(t) - G(0)) dt` is **complex-holomorphic**
(`DifferentiableOn ℂ`) on the entire half-plane `{z : ℂ | -2 < z.re}`, and for all
`z` with `-1 < z.re` the full zeta integral decomposes as
`Z_G(z) = 2 G(0) M^{z+1} / (z + 1) + R_G(z)`, exhibiting a unique simple pole at `z = -1`
with residue `2 G(0)`. -/
def saddleZeta (M : ℝ) (G : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioo (-M) M, ((|t| : ℝ) : ℂ) ^ z * (G t : ℂ)

def saddleRemainder (M : ℝ) (G : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioo (-M) M, ((|t| : ℝ) : ℂ) ^ z * ((G t - G 0 : ℝ) : ℂ)

private lemma ae_Ioo_sdiff_zero {M : ℝ} :
    (Set.Ioo (-M) M \ ({0} : Set ℝ) : Set ℝ) =ᵐ[volume] (Set.Ioo (-M) M : Set ℝ) := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · have h : (Set.Ioo (-M) M \ ({0} : Set ℝ)) \ Set.Ioo (-M) M = ∅ := by ext x; simp
    rw [h]; simp
  · have h : Set.Ioo (-M) M \ (Set.Ioo (-M) M \ ({0} : Set ℝ)) ⊆ {0} := by
      intro x hx; by_contra h0; exact hx.2 ⟨hx.1, h0⟩
    exact measure_mono_null h (measure_singleton 0)

private lemma ae_Ioo_eq_union {M : ℝ} :
    (Set.Ioo (-M) M : Set ℝ) =ᵐ[volume] (Set.Ioo (-M) 0 ∪ Set.Ioo 0 M : Set ℝ) := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · have h : Set.Ioo (-M) M \ (Set.Ioo (-M) 0 ∪ Set.Ioo 0 M) ⊆ {0} := by
      intro x hx
      by_contra h0
      apply hx.2
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact Or.inl ⟨hx.1.1, hlt⟩
      · exact Or.inr ⟨hgt, hx.1.2⟩
    exact measure_mono_null h (measure_singleton 0)
  · have h : (Set.Ioo (-M) 0 ∪ Set.Ioo 0 M) \ Set.Ioo (-M) M = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩
      · exact hnot ⟨h1, by linarith⟩
      · exact hnot ⟨by linarith, h2⟩
    rw [h]; simp

private lemma integrableOn_abs_rpow_Ioo {M α : ℝ} (hM : 0 < M) (hα : -1 < α) :
    IntegrableOn (fun t : ℝ => |t| ^ α) (Set.Ioo (-M) M) volume := by
  have hint_pos : IntegrableOn (fun t : ℝ => |t| ^ α) (Set.Ioo (0 : ℝ) M) volume := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ α) volume 0 M :=
      intervalIntegral.intervalIntegrable_rpow' hα
    have h2 : IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioc 0 M) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hM)).mp h1
    have h3 : IntegrableOn (fun t : ℝ => t ^ α) (Set.Ioo 0 M) volume :=
      h2.mono_set Set.Ioo_subset_Ioc_self
    exact h3.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioo
  have hint_neg : IntegrableOn (fun t : ℝ => |t| ^ α) (Set.Ioo (-M) 0) volume := by
    have hcomp := hint_pos.comp_neg
    simp only [Set.neg_Ioo, neg_zero, abs_neg] at hcomp
    exact hcomp
  exact (hint_neg.union hint_pos).congr_set_ae ae_Ioo_eq_union

private lemma aestronglyMeasurable_of_continuousOn_sdiff_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Set.Ioo (-M) M \ {0})) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioo (-M) M)) := by
  have h1 : AEStronglyMeasurable f (volume.restrict (Set.Ioo (-M) M \ {0})) :=
    hf.aestronglyMeasurable (measurableSet_Ioo.diff (measurableSet_singleton 0))
  rwa [MeasureTheory.Measure.restrict_congr_set ae_Ioo_sdiff_zero] at h1

private lemma ae_ne_zero_restrict {M : ℝ} :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (-M) M)), t ≠ 0 := by
  rw [ae_iff]
  have hsub : {t : ℝ | ¬t ≠ 0} ⊆ {0} := by intro t ht; simpa using ht
  have hle : volume.restrict (Set.Ioo (-M) M) {0} ≤ volume ({0} : Set ℝ) :=
    Measure.restrict_apply_le _ _
  have h0 : volume.restrict (Set.Ioo (-M) M) {0} = 0 :=
    le_antisymm (le_trans hle (by simp)) bot_le
  exact measure_mono_null hsub h0

theorem saddle_remainder_holomorphic
    {M K : ℝ} (hM : 0 < M) (hK : 0 ≤ K) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Icc (-M) M))
    (hG_lip : ∀ t ∈ Set.Icc (-M) M, |G t - G 0| ≤ K * |t|) :
    DifferentiableOn ℂ (saddleRemainder M G) {z : ℂ | -2 < z.re} := by
  intro z₀ hz₀
  apply DifferentiableAt.differentiableWithinAt
  have hz₀' : -2 < z₀.re := hz₀
  set ρ : ℝ := (z₀.re + 2) / 3
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  set σ₀ : ℝ := z₀.re - ρ
  have hσ₀ : -2 < σ₀ := by dsimp only [σ₀, ρ]; linarith
  set δ : ℝ := (σ₀ + 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let μ := volume.restrict (Set.Ioo (-M) M)
  let F : ℂ → ℝ → ℂ := fun z t => ((|t| : ℝ) : ℂ) ^ z * ((G t - G 0 : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t => Complex.log ((|t| : ℝ) : ℂ) * ((|t| : ℝ) : ℂ) ^ z * ((G t - G 0 : ℝ) : ℂ)
  have hM_bound : ∀ z ∈ Metric.ball z₀ ρ, ∀ t ∈ Set.Ioo (-M) M, t ≠ 0 →
      |t| ^ z.re ≤ max 1 (M ^ (2 * ρ)) * |t| ^ σ₀ := by
    intro z hz t ht ht0
    have htp : 0 < |t| := abs_pos.mpr ht0
    have htM : |t| ≤ M := by rw [abs_le]; exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hzre_lo : σ₀ ≤ z.re := by
      have hdist : ‖z - z₀‖ < ρ := mem_ball_iff_norm.mp hz
      have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      linarith [(abs_le.mp (le_trans hre (le_of_lt hdist))).1]
    have hzre_hi : z.re - σ₀ ≤ 2 * ρ := by
      have hdist : ‖z - z₀‖ < ρ := mem_ball_iff_norm.mp hz
      have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      linarith [(abs_le.mp (le_trans hre (le_of_lt hdist))).2]
    have h1 : |t| ^ z.re = (|t| / M) ^ (z.re - σ₀) * M ^ (z.re - σ₀) * |t| ^ σ₀ := by
      rw [Real.div_rpow (le_of_lt htp) (le_of_lt hM),
        div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hM _)),
        ← Real.rpow_add htp, sub_add_cancel]
    rw [h1]
    have hfrac : (|t| / M) ^ (z.re - σ₀) ≤ 1 :=
      Real.rpow_le_one (div_nonneg (le_of_lt htp) (le_of_lt hM)) ((div_le_one hM).mpr htM) (by linarith)
    have hMpow : M ^ (z.re - σ₀) ≤ max 1 (M ^ (2 * ρ)) := by
      by_cases hM1 : 1 ≤ M
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hM1 hzre_hi) (le_max_right _ _)
      · push Not at hM1
        exact le_trans (Real.rpow_le_one (le_of_lt hM) (le_of_lt hM1) (by linarith)) (le_max_left _ _)
    have hprod : (|t| / M) ^ (z.re - σ₀) * M ^ (z.re - σ₀) ≤ max 1 (M ^ (2 * ρ)) := by
      calc (|t| / M) ^ (z.re - σ₀) * M ^ (z.re - σ₀)
          ≤ 1 * M ^ (z.re - σ₀) := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg (le_of_lt hM) _)
        _ = M ^ (z.re - σ₀) := one_mul _
        _ ≤ max 1 (M ^ (2 * ρ)) := hMpow
    exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (le_of_lt htp) _)
  set C_dom : ℝ := K * max 1 (M ^ (2 * ρ)) * (1 / δ + M ^ (1 + δ))
  let bound : ℝ → ℝ := fun t => C_dom * |t| ^ (-1 + δ)
  have hbound_int : Integrable bound μ :=
    (integrableOn_abs_rpow_Ioo hM (by linarith : -1 < -1 + δ)).const_mul C_dom
  have hae_nz : ∀ᵐ t ∂μ, t ∈ Set.Ioo (-M) M ∧ t ≠ 0 :=
    (ae_restrict_mem measurableSet_Ioo).and ae_ne_zero_restrict
  have hcont_abs_c : ContinuousOn (fun t : ℝ => ((|t| : ℝ) : ℂ)) (Set.Ioo (-M) M \ {0}) :=
    Complex.continuous_ofReal.continuousOn.comp continuous_abs.continuousOn (fun _ _ => Set.mem_univ _)
  have hcont_Gdiff : ContinuousOn (fun t : ℝ => ((G t - G 0 : ℝ) : ℂ)) (Set.Ioo (-M) M \ {0}) :=
    Complex.continuous_ofReal.continuousOn.comp
      ((hG_cont.mono (Set.sdiff_subset.trans Set.Ioo_subset_Icc_self)).sub continuousOn_const)
      (fun _ _ => Set.mem_univ _)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := by
    intro z
    apply aestronglyMeasurable_of_continuousOn_sdiff_zero
    refine ContinuousOn.mul ?_ hcont_Gdiff
    exact hcont_abs_c.cpow_const fun t ht => Or.inl (by simp [abs_pos.mpr ht.2])
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    apply aestronglyMeasurable_of_continuousOn_sdiff_zero
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) hcont_Gdiff
    · exact hcont_abs_c.clog fun t ht => Or.inl (by simp [abs_pos.mpr ht.2])
    · exact hcont_abs_c.cpow_const fun t ht => Or.inl (by simp [abs_pos.mpr ht.2])
  have hF_int : Integrable (F z₀) μ := by
    have hdom_int : Integrable (fun t : ℝ => K * |t| ^ (z₀.re + 1)) μ :=
      (integrableOn_abs_rpow_Ioo hM (by linarith)).const_mul K
    refine hdom_int.mono' (hF_meas z₀) ?_
    filter_upwards [hae_nz] with t ⟨ht, ht0⟩
    have htp : 0 < |t| := abs_pos.mpr ht0
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos htp]
    calc |t| ^ z₀.re * |G t - G 0|
        ≤ |t| ^ z₀.re * (K * |t|) :=
          mul_le_mul_of_nonneg_left (hG_lip t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) (Real.rpow_nonneg (le_of_lt htp) _)
      _ = K * (|t| ^ z₀.re * |t| ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = K * |t| ^ (z₀.re + 1) := by rw [← Real.rpow_add htp]
  have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ ρ, ‖F' z t‖ ≤ bound t := by
    filter_upwards [hae_nz] with t ⟨ht, ht0⟩ z hz
    have htp : 0 < |t| := abs_pos.mpr ht0
    have htM : |t| ≤ M := by rw [abs_le]; exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hlog_c : Complex.log ((|t| : ℝ) : ℂ) = ((Real.log |t| : ℝ) : ℂ) :=
      (Complex.ofReal_log (le_of_lt htp)).symm
    simp only [F', bound, C_dom, hlog_c, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos htp]
    have h1 := hM_bound z hz t ht ht0
    have h2 := hG_lip t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have h3 := abs_log_mul_rpow_le htp htM hδ
    have hsplit_pow : |t| ^ σ₀ * |t| = |t| ^ δ * |t| ^ (-1 + δ) := by
      have h4 : |t| ^ σ₀ * |t| = |t| ^ (σ₀ + 1) := by
        calc |t| ^ σ₀ * |t| = |t| ^ σ₀ * |t| ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = |t| ^ (σ₀ + 1) := (Real.rpow_add htp _ _).symm
      rw [h4, ← Real.rpow_add htp]
      congr 1; dsimp only [δ]; linarith
    have hmid : |Real.log (|t|)| * (max 1 (M ^ (2 * ρ)) * |t| ^ σ₀) * (K * |t|) =
        K * max 1 (M ^ (2 * ρ)) * ((|Real.log (|t|)| * |t| ^ δ) * |t| ^ (-1 + δ)) := by
      calc |Real.log (|t|)| * (max 1 (M ^ (2 * ρ)) * |t| ^ σ₀) * (K * |t|)
          = K * max 1 (M ^ (2 * ρ)) * (|Real.log (|t|)| * (|t| ^ σ₀ * |t|)) := by ring
        _ = K * max 1 (M ^ (2 * ρ)) * (|Real.log (|t|)| * (|t| ^ δ * |t| ^ (-1 + δ))) := by rw [hsplit_pow]
        _ = K * max 1 (M ^ (2 * ρ)) * ((|Real.log (|t|)| * |t| ^ δ) * |t| ^ (-1 + δ)) := by ring
    calc |Real.log (|t|)| * |t| ^ z.re * |G t - G 0|
        ≤ |Real.log (|t|)| * (max 1 (M ^ (2 * ρ)) * |t| ^ σ₀) * (K * |t|) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          · exact h2
          · exact abs_nonneg _
          · exact mul_nonneg (abs_nonneg _) (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
              (Real.rpow_nonneg (le_of_lt htp) _))
      _ = K * max 1 (M ^ (2 * ρ)) * ((|Real.log (|t|)| * |t| ^ δ) * |t| ^ (-1 + δ)) := hmid
      _ ≤ K * max 1 (M ^ (2 * ρ)) * ((1 / δ + M ^ (1 + δ)) * |t| ^ (-1 + δ)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (le_trans zero_le_one (le_max_left _ _)))
          exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (le_of_lt htp) _)
      _ = K * max 1 (M ^ (2 * ρ)) * (1 / δ + M ^ (1 + δ)) * |t| ^ (-1 + δ) := by ring
  have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ ρ, HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards [hae_nz] with t ⟨_, ht0⟩ z _
    have htp : ((|t| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ht0)
    have h1 : HasDerivAt (fun w : ℂ => ((|t| : ℝ) : ℂ) ^ w)
        (((|t| : ℝ) : ℂ) ^ z * Complex.log ((|t| : ℝ) : ℂ) * 1) z :=
      (hasDerivAt_id z).const_cpow (Or.inl htp)
    have h2 := h1.mul_const ((G t - G 0 : ℝ) : ℂ)
    have hEq_d : (((|t| : ℝ) : ℂ) ^ z * Complex.log ((|t| : ℝ) : ℂ) * 1) * ((G t - G 0 : ℝ) : ℂ) = F' z t := by
      simp only [F']; ring
    rwa [hEq_d] at h2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hρ)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

theorem saddle_zeta_meromorphic_decomp
    {M K : ℝ} (hM : 0 < M) {G : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Set.Icc (-M) M))
    (hG_lip : ∀ t ∈ Set.Icc (-M) M, |G t - G 0| ≤ K * |t|)
    {z : ℂ} (hz : -1 < z.re) :
    saddleZeta M G z =
      (2 * (G 0 : ℂ) * (M : ℂ) ^ (z + 1)) / (z + 1) + saddleRemainder M G z := by
  let μ := volume.restrict (Set.Ioo (-M) M)
  have hcont_abs_c : ContinuousOn (fun t : ℝ => ((|t| : ℝ) : ℂ)) (Set.Ioo (-M) M \ {0}) :=
    Complex.continuous_ofReal.continuousOn.comp continuous_abs.continuousOn (fun _ _ => Set.mem_univ _)
  have hcont_Gdiff : ContinuousOn (fun t : ℝ => ((G t - G 0 : ℝ) : ℂ)) (Set.Ioo (-M) M \ {0}) :=
    Complex.continuous_ofReal.continuousOn.comp
      ((hG_cont.mono (Set.sdiff_subset.trans Set.Ioo_subset_Icc_self)).sub continuousOn_const)
      (fun _ _ => Set.mem_univ _)
  have hpow_int : IntegrableOn (fun t : ℝ => ((|t| : ℝ) : ℂ) ^ z) (Set.Ioo (-M) M) volume := by
    have hdom := integrableOn_abs_rpow_Ioo hM hz
    refine hdom.mono' ?_ ?_
    · apply aestronglyMeasurable_of_continuousOn_sdiff_zero
      exact hcont_abs_c.cpow_const fun t ht => Or.inl (by simp [abs_pos.mpr ht.2])
    · filter_upwards [ae_ne_zero_restrict] with t ht0
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr ht0)]
  have hrem_int : IntegrableOn (fun t : ℝ => ((|t| : ℝ) : ℂ) ^ z * ((G t - G 0 : ℝ) : ℂ))
      (Set.Ioo (-M) M) volume := by
    have hdom : Integrable (fun t : ℝ => K * |t| ^ (z.re + 1)) μ :=
      (integrableOn_abs_rpow_Ioo hM (by linarith)).const_mul K
    refine hdom.mono' ?_ ?_
    · apply aestronglyMeasurable_of_continuousOn_sdiff_zero
      exact (hcont_abs_c.cpow_const fun t ht => Or.inl (by simp [abs_pos.mpr ht.2])).mul hcont_Gdiff
    · filter_upwards [(ae_restrict_mem measurableSet_Ioo).and ae_ne_zero_restrict] with t ⟨ht, ht0⟩
      have htp : 0 < |t| := abs_pos.mpr ht0
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos htp]
      calc |t| ^ z.re * |G t - G 0|
          ≤ |t| ^ z.re * (K * |t|) :=
            mul_le_mul_of_nonneg_left (hG_lip t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) (Real.rpow_nonneg (le_of_lt htp) _)
        _ = K * (|t| ^ z.re * |t| ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = K * |t| ^ (z.re + 1) := by rw [← Real.rpow_add htp]
  -- Evaluate ∫_{(-M, M)} |t|^z dt = 2 M^{z+1} / (z + 1)
  have hpow_eval : ∫ t in Set.Ioo (-M) M, ((|t| : ℝ) : ℂ) ^ z =
      2 * (M : ℂ) ^ (z + 1) / (z + 1) := by
    have hsplit : ∫ t in Set.Ioo (-M) M, ((|t| : ℝ) : ℂ) ^ z =
        (∫ t in Set.Ioo (-M) 0, ((|t| : ℝ) : ℂ) ^ z) +
        (∫ t in Set.Ioo (0 : ℝ) M, ((|t| : ℝ) : ℂ) ^ z) := by
      rw [setIntegral_congr_set ae_Ioo_eq_union]
      exact setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1])
        measurableSet_Ioo
        (hpow_int.mono_set (fun t ht => ⟨ht.1, by linarith [ht.2]⟩))
        (hpow_int.mono_set (fun t ht => ⟨by linarith [ht.1], ht.2⟩))
    have hneg_eq : ∫ t in Set.Ioo (-M) 0, ((|t| : ℝ) : ℂ) ^ z =
        ∫ t in Set.Ioo (0 : ℝ) M, ((|t| : ℝ) : ℂ) ^ z := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -M ≤ 0),
        ← intervalIntegral.integral_of_le (le_of_lt hM)]
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := M)
        (f := fun t : ℝ => ((|t| : ℝ) : ℂ) ^ z)
      simpa [abs_neg] using hcomp.symm
    have hhalf : ∫ t in Set.Ioo (0 : ℝ) M, ((|t| : ℝ) : ℂ) ^ z = (M : ℂ) ^ (z + 1) / (z + 1) := by
      have hz1 : z + 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this; linarith
      have hpos_int : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z) (Set.Ioo 0 M) volume :=
        (hpow_int.mono_set (fun t ht => ⟨by linarith [ht.1], ht.2⟩)).congr_fun
          (fun t ht => by dsimp only; rw [abs_of_pos ht.1]) measurableSet_Ioo
      have hEq_abs : ∫ t in Set.Ioo (0 : ℝ) M, ((|t| : ℝ) : ℂ) ^ z =
          ∫ t in Set.Ioo (0 : ℝ) M, (t : ℂ) ^ z :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [abs_of_pos ht.1]
      rw [hEq_abs]
      have hftc : ∀ δ : ℝ, 0 < δ → δ ≤ M →
          ∫ t in Set.Ioc δ M, (t : ℂ) ^ z = ((M : ℂ) ^ (z + 1) - (δ : ℂ) ^ (z + 1)) / (z + 1) := by
        intro δ hδ hδM
        rw [← intervalIntegral.integral_of_le hδM]
        have hderiv : ∀ t ∈ Set.uIcc δ M,
            HasDerivAt (fun s : ℝ => (s : ℂ) ^ (z + 1) / (z + 1)) ((t : ℂ) ^ z) t := by
          intro t ht
          rw [Set.uIcc_of_le hδM] at ht
          have htpos : 0 < t := lt_of_lt_of_le hδ ht.1
          have h1 : HasDerivAt (fun w : ℂ => w ^ (z + 1)) ((z + 1) * (t : ℂ) ^ ((z + 1) - 1) * 1) (t : ℂ) :=
            (hasDerivAt_id (t : ℂ)).cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [htpos])))
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (z + 1))
              ((z + 1) * (t : ℂ) ^ ((z + 1) - 1) * 1) t := h1.comp_ofReal
          have h3 := h2.div_const (z + 1)
          have hEq_v : (z + 1) * (t : ℂ) ^ ((z + 1) - 1) * 1 / (z + 1) = (t : ℂ) ^ z := by
            have hsub : (z + 1) - 1 = z := by ring
            rw [hsub, mul_one, mul_div_cancel_left₀ _ hz1]
          rwa [hEq_v] at h3
        have hcont_seg : ContinuousOn (fun t : ℝ => (t : ℂ) ^ z) (Set.uIcc δ M) := by
          rw [Set.uIcc_of_le hδM]
          exact Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
            Or.inl (by simp [lt_of_lt_of_le hδ ht.1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_seg.intervalIntegrable]
        ring
      have htend_lhs : Tendsto (fun δ : ℝ => ∫ t in Set.Ioc δ M, (t : ℂ) ^ z)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioo (0 : ℝ) M, (t : ℂ) ^ z)) := by
        have hrewrite : ∀ δ : ℝ, 0 < δ → δ ≤ M →
            ∫ t in Set.Ioc δ M, (t : ℂ) ^ z =
              ∫ t in Set.Ioo (0 : ℝ) M, Set.indicator (Set.Ioc δ M) (fun s => (s : ℂ) ^ z) t := by
          intro δ hδ hδM
          rw [setIntegral_indicator measurableSet_Ioc]
          have hinter : Set.Ioo (0 : ℝ) M ∩ Set.Ioc δ M = Set.Ioo δ M := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
            constructor
            · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h3, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨lt_trans hδ h1, h2⟩, ⟨h1, le_of_lt h2⟩⟩
          rw [hinter, integral_Ioc_eq_integral_Ioo]
        have hdom_tend : Tendsto
            (fun δ : ℝ => ∫ t in Set.Ioo (0 : ℝ) M, Set.indicator (Set.Ioc δ M) (fun s => (s : ℂ) ^ z) t)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioo (0 : ℝ) M, (t : ℂ) ^ z)) := by
          apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun t : ℝ => ‖(t : ℂ) ^ z‖)
          · exact Eventually.of_forall fun δ => hpos_int.aestronglyMeasurable.indicator measurableSet_Ioc
          · exact Eventually.of_forall fun δ => ae_of_all _ fun t => by
              by_cases ht : t ∈ Set.Ioc δ M <;> simp [ht]
          · exact hpos_int.norm
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hmem : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioc δ M := by
              filter_upwards [Ioo_mem_nhdsGT ht.1] with δ hδ
              exact ⟨hδ.2, le_of_lt ht.2⟩
            exact tendsto_const_nhds.congr' (hmem.mono fun δ hδ => (Set.indicator_of_mem hδ _).symm)
        refine hdom_tend.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hM] with δ hδ
        exact (hrewrite δ hδ.1 (le_of_lt hδ.2)).symm
      have htend_rhs : Tendsto (fun δ : ℝ => ((M : ℂ) ^ (z + 1) - (δ : ℂ) ^ (z + 1)) / (z + 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((M : ℂ) ^ (z + 1) / (z + 1))) := by
        have hδ_zero : Tendsto (fun δ : ℝ => (δ : ℂ) ^ (z + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have heq : (fun δ : ℝ => ‖(δ : ℂ) ^ (z + 1)‖) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
              (fun δ : ℝ => δ ^ (z.re + 1)) := by
            filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
            simpa [Complex.add_re, Complex.one_re] using Complex.norm_cpow_eq_rpow_re_of_pos hδ (z + 1)
          have hr : Tendsto (fun δ : ℝ => δ ^ (z.re + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have hc : ContinuousAt (fun δ : ℝ => δ ^ (z.re + 1)) 0 :=
              continuousAt_id.rpow_const (Or.inr (by linarith))
            have h0 : (0 : ℝ) ^ (z.re + 1) = 0 := Real.zero_rpow (by linarith)
            have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            rwa [h0] at ht
          exact hr.congr' heq.symm
        have hsub := (tendsto_const_nhds (x := (M : ℂ) ^ (z + 1))).sub hδ_zero
        simpa using hsub.div_const (z + 1)
      have hEq_ev : (fun δ : ℝ => ∫ t in Set.Ioc δ M, (t : ℂ) ^ z) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun δ : ℝ => ((M : ℂ) ^ (z + 1) - (δ : ℂ) ^ (z + 1)) / (z + 1)) := by
        filter_upwards [Ioo_mem_nhdsGT hM] with δ hδ
        exact hftc δ hδ.1 (le_of_lt hδ.2)
      exact tendsto_nhds_unique (htend_lhs.congr' hEq_ev) htend_rhs
    rw [hsplit, hneg_eq, hhalf]
    ring
  have hlin : saddleZeta M G z =
      (G 0 : ℂ) * (∫ t in Set.Ioo (-M) M, ((|t| : ℝ) : ℂ) ^ z) + saddleRemainder M G z := by
    simp only [saddleZeta, saddleRemainder]
    rw [← integral_const_mul, ← integral_add (hpow_int.const_mul (G 0 : ℂ)) hrem_int]
    congr 1; ext t; push_cast; ring
  rw [hlin, hpow_eval]
  ring

end MAIS_O77
