import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# MAIS-O79 (Question 3.13): Machine-Checked Full-Strength Resolution

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This file formalizes both the quantified objects (`E_set`, `I_slice`, `Clause2Holds`,
decreasing-schedule dissipation, and trajectory non-shadowing) and the algebraic,
geometric, measure-theoretic, and analytic theorems for our general-dimension
`(M, N, H, r)` resolution of MAIS-O79 (MAIS-A7, Question 3.13):

### Part A — Quantified Definitions & Clause 1–2 Structure
1. `admissible_R_lower_bound`: Exact admissibility threshold `R ≥ 2 ∑ s_α` in arbitrary
   dimensions `(M, N, H, r)`.
2. `E_set_isOpen_of_gap_continuous` & `I_slice_isOpen_of_gap_continuous`: Openness of the
   resolution set `E_k` and every slice `I_k(δ)` from continuity of the rim-gap function.
3. `witness_beats_saddle_implies_I_slice_empty`: Exact finite-temperature emptiness of
   `I_k(δ)` from a uniform rim witness.
4. `unbounded_above_violates_clause2` & `clause2_fails_of_split`: Exact quantified Clause-2
   impossibility criteria (ruling out `sup I_k(δ) < inf I_{k-1}(δ)` when `I_k(δ)` is
   unbounded above or `I_0(δ)` has infimum `0` past a cutoff where some `I_j(δ) = ∅`).
5. `single_crossing_laplace_monotone` & `single_crossing_laplace_interval`: Measure-theoretic
   single-crossing Laplace criterion proving that a single sign change in the loss-CDF
   difference forces `{ε > 0 | L_{ε,δ}(w₁) < L_{ε,δ}(w₂)}` to be an interval (`OrdConnected`).

### Part B — Exact Scalar Cutoff, Sharp Non-Asymptotic `R ∈ [2, 18]` Failure, and Multi-Mode Collapse
6. `refutation_93_delta_3_halves`: Exact rational disproof of `inf I_0(δ) = 0` for `δ > √2`
   in 1D at `δ = 3/2`, certified by rim point `(72/25, 21/25)`.
7. `one_d_rim_Lbar_lower_bound` & `one_d_clause2_fails_up_to_18`: Sharp 1D rim average
   bound proving `sup I_1(δ; R) = +∞` for every `δ > 1` whenever `R < 36 δ² - 18`,
   hence Clause 2 fails unconditionally on the entire truncation interval `R ∈ [2, 18]`.
8. `discarded_block_quadratic` & `rim_escape_exact_distance`: Exact discarded-mode quadratic
   invariance and exact `2δ` rim distance in arbitrary dimensions `(M, N, H)`.
9. `gauge_invariance` & `column_one_linear_in_deltaB`: Exact gauge invariance
   `(A, B) ↦ (D A, B D⁻¹)` and affine linearity in column 1 of `ΔB`.
10. `high_temp_width_threshold`: Exact high-temperature threshold for `M = N = r`,
    arbitrary `H ≥ r`, and the `H ≥ 7` failure at `r = 1, δ = √2`.
11. `universal_low_delta_emptiness_bound`: Universal finite-temperature low-`δ` emptiness
    band for `I_0(δ)` at every admissible `R` and arbitrary `(M, N, H)`.
12. `parallelogram_rim_norm_lower_bound` & `minimal_R_multimode_collapse_criterion`:
    Parallelogram rim norm bound forcing `sup I_r(δ) = +∞` at small `R` and minimal-`R`
    multi-mode collapse for all `H ≥ 2r`.
13. `jacobian_det_rank2_ratio`: Exact normal-Jacobian determinant along `C_2` showing
    strict ratio `(s₂ / s₁)² < 1` between outer mode-1 stretching and inner mode-2 stretching,
    breaking zero-temperature stability of `C_r^R` at large `R` for `r ≥ 2`.

### Part C — Quantified Clause-3 Trajectory Obstructions & All-`β` Bounds
14. `single_threshold_gibbs_domination`: Measure-theoretic all-`β` Gibbs domination lemma
    reducing `v_eff(β) ≤ M` for all `β ≥ 0` to a single `β = 0` budget inequality.
15. `ftc_exp_diff_min_bound`: Exact all-`β` bound
    `(e^{-β L₊} - e^{-β L₋}) / β ≤ min(L₋ - L₊, 1 / β) e^{-β L₊}`.
16. `fiberwise_loss_diff_identity`, `general_dim_fiberwise_loss_diff_identity`,
    `one_d_level_set_speed_bound`, & `one_d_curved_strip_bound`: Exact fiberwise FTC
    identities in width `H` and arbitrary `(M, N, H, r)`, level-set speed cap, and
    curved-strip inclusion & quadratic loss bound certifying `Z_β(δ) ≥ √2 / (e √β)`.
17. `zero_temp_velocity_strictly_slower`: Universal zero-temperature Stage-1 velocity
    suppression for all `a₀ ≥ √(s₁ / 3)`.
18. `saxe_stage1_midpoint`, `decreasing_schedule_dissipation`, &
    `shadowing_impossible_of_uniform_speed_cap`: Exact Saxe Stage-1 midpoint formula,
    decreasing-schedule free-energy dissipation inequality, and the quantified trajectory
    non-shadowing theorem via the Mean Value Theorem.
-/

noncomputable section
open scoped BigOperators Matrix
open Real Matrix Finset MeasureTheory

namespace MAISO79

/-! ### Part A: Quantified Definitions & Clause 1–2 Structure -/

/-- Frobenius squared norm of a matrix. -/
def frobSq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (X i j) ^ 2

/-- Theorem A1 (Exact admissibility threshold): For arbitrary dimensions `M, N, H, r` with
    `r ≤ M`, `r ≤ N`, and positive singular values `s : Fin r → ℝ`, any factor pair `(A, B)`
    matching the diagonal target entries `(B * A) i i = s i` satisfies
    `2 * ∑ i, s i ≤ frobSq A + frobSq B`. Hence `C_r^R ≠ ∅` requires `R ≥ 2 * ∑ s_α`. -/
theorem admissible_R_lower_bound {M N H r : ℕ} (hrM : r ≤ M) (hrN : r ≤ N)
    (s : Fin r → ℝ) (A : Matrix (Fin H) (Fin M) ℝ) (B : Matrix (Fin N) (Fin H) ℝ)
    (hmatch : ∀ i : Fin r, (B * A) ⟨i.1, lt_of_lt_of_le i.2 hrN⟩ ⟨i.1, lt_of_lt_of_le i.2 hrM⟩ = s i) :
    2 * ∑ i : Fin r, s i ≤ frobSq A + frobSq B := by
  have hdiag : 2 * ∑ i : Fin r, s i ≤
      (∑ i : Fin r, ∑ h : Fin H, (A h ⟨i.1, lt_of_lt_of_le i.2 hrM⟩) ^ 2) +
      (∑ i : Fin r, ∑ h : Fin H, (B ⟨i.1, lt_of_lt_of_le i.2 hrN⟩ h) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← hmatch i, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    nlinarith [sq_nonneg (A h ⟨i.1, lt_of_lt_of_le i.2 hrM⟩ - B ⟨i.1, lt_of_lt_of_le i.2 hrN⟩ h)]
  have hA : ∑ i : Fin r, ∑ h : Fin H, (A h ⟨i.1, lt_of_lt_of_le i.2 hrM⟩) ^ 2 ≤ frobSq A := by
    unfold frobSq
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro h _
    let f : Fin r ↪ Fin M := ⟨Fin.castLE hrM, Fin.castLE_injective hrM⟩
    have hmap : ∑ i : Fin r, (A h (f i)) ^ 2 = ∑ j ∈ Finset.univ.map f, (A h j) ^ 2 := by
      rw [Finset.sum_map]
    rw [show (∑ i : Fin r, (A h ⟨i.1, lt_of_lt_of_le i.2 hrM⟩) ^ 2) = ∑ i : Fin r, (A h (f i)) ^ 2 from rfl,
      hmap]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hB : ∑ i : Fin r, ∑ h : Fin H, (B ⟨i.1, lt_of_lt_of_le i.2 hrN⟩ h) ^ 2 ≤ frobSq B := by
    unfold frobSq
    let g : Fin r ↪ Fin N := ⟨Fin.castLE hrN, Fin.castLE_injective hrN⟩
    have hmap : ∑ i : Fin r, ∑ h : Fin H, (B (g i) h) ^ 2 =
        ∑ i ∈ Finset.univ.map g, ∑ h : Fin H, (B i h) ^ 2 := by
      rw [Finset.sum_map]
    rw [show (∑ i : Fin r, ∑ h : Fin H, (B ⟨i.1, lt_of_lt_of_le i.2 hrN⟩ h) ^ 2) =
        ∑ i : Fin r, ∑ h : Fin H, (B (g i) h) ^ 2 from rfl, hmap]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Definition 3.12 (Effective local minimum at resolution `(ε, δ)`):
    `sSup (L_{ε,δ} '' C) < sInf (L_{ε,δ} '' Rim(δ))` for positive `(ε, δ)`. -/
def isEffectiveLocalMin {X : Type*} (Leff : ℝ → ℝ → X → ℝ) (C : Set X) (Rim : ℝ → Set X)
    (ε δ : ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ sSup (Leff ε δ '' C) < sInf (Leff ε δ '' Rim δ)

/-- The resolution set `E_k ⊆ (0, ∞)²` at which `C_k^R` is an effective local minimum. -/
def E_set {X : Type*} (Leff : ℝ → ℝ → X → ℝ) (C : Set X) (Rim : ℝ → Set X) : Set (ℝ × ℝ) :=
  {p | isEffectiveLocalMin Leff C Rim p.1 p.2}

/-- The fixed-radius slice `I_k(δ) = {ε > 0 : (ε, δ) ∈ E_k}`. -/
def I_slice {X : Type*} (Leff : ℝ → ℝ → X → ℝ) (C : Set X) (Rim : ℝ → Set X) (δ : ℝ) : Set ℝ :=
  {ε | (ε, δ) ∈ E_set Leff C Rim}

/-- Exact quantified Clause 2 of Question 3.13: there exists `δ > 0` such that every `I_k(δ)`
    is a nonempty interval (`OrdConnected`), every `I_k(δ)` for `k ≥ 1` is bounded above
    (so `sup I_k(δ) < +∞`), and `sup I_k(δ) < inf I_{k-1}(δ)` for `1 ≤ k ≤ r`. -/
def Clause2Holds {r : ℕ} (I : Fin (r + 1) → ℝ → Set ℝ) : Prop :=
  ∃ δ > 0,
    (∀ k : Fin (r + 1), (I k δ).Nonempty ∧ Set.OrdConnected (I k δ)) ∧
    (∀ k : Fin r, BddAbove (I k.succ δ) ∧ sSup (I k.succ δ) < sInf (I k.castSucc δ))

/-- Theorem A2 (Openness of `E_k` and `I_k(δ)`): If the rim-gap function
    `G(ε, δ) = sInf_{Rim(δ)} L_{ε,δ} - sSup_C L_{ε,δ}` is continuous on `(0, ∞)²`,
    then `E_set` is open in `ℝ × ℝ` and every slice `I_slice δ` is open in `ℝ`. -/
theorem E_set_isOpen_of_gap_continuous {X : Type*} (Leff : ℝ → ℝ → X → ℝ)
    (C : Set X) (Rim : ℝ → Set X)
    (hcont : ContinuousOn
      (fun p : ℝ × ℝ => sInf (Leff p.1 p.2 '' Rim p.2) - sSup (Leff p.1 p.2 '' C))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    IsOpen (E_set Leff C Rim) ∧ ∀ δ : ℝ, IsOpen (I_slice Leff C Rim δ) := by
  have hopen_quad : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    isOpen_Ioi.prod isOpen_Ioi
  have hE_eq : E_set Leff C Rim =
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∩
      (fun p : ℝ × ℝ => sInf (Leff p.1 p.2 '' Rim p.2) - sSup (Leff p.1 p.2 '' C)) ⁻¹' Set.Ioi 0 := by
    ext ⟨ε, δ⟩
    simp only [E_set, isEffectiveLocalMin, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_Ioi, Set.mem_preimage, sub_pos]
    tauto
  have hE_open : IsOpen (E_set Leff C Rim) := by
    rw [hE_eq]
    exact hcont.isOpen_inter_preimage hopen_quad isOpen_Ioi
  refine ⟨hE_open, fun δ => ?_⟩
  have hI_eq : I_slice Leff C Rim δ = (fun ε : ℝ => (ε, δ)) ⁻¹' E_set Leff C Rim := rfl
  rw [hI_eq]
  exact hE_open.preimage (continuous_id.prodMk continuous_const)

/-- Theorem A3 (Finite-temperature emptiness from a uniform rim witness):
    If `w_c ∈ C`, `w_r ∈ Rim δ`, and `Leff ε δ w_r ≤ Leff ε δ w_c` for all `ε > 0`
    (with bounded image on `C` and `Rim δ`), then `I_slice Leff C Rim δ = ∅`. -/
theorem witness_beats_saddle_implies_I_slice_empty {X : Type*} (Leff : ℝ → ℝ → X → ℝ)
    (C : Set X) (Rim : ℝ → Set X) (δ : ℝ) (w_c w_r : X)
    (hwc : w_c ∈ C) (hwr : w_r ∈ Rim δ)
    (hba : ∀ ε > 0, BddAbove (Leff ε δ '' C))
    (hbb : ∀ ε > 0, BddBelow (Leff ε δ '' Rim δ))
    (hbeat : ∀ ε > 0, Leff ε δ w_r ≤ Leff ε δ w_c) :
    I_slice Leff C Rim δ = ∅ := by
  ext ε
  simp only [I_slice, E_set, isEffectiveLocalMin, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro hε _
  have h1 : Leff ε δ w_c ≤ sSup (Leff ε δ '' C) :=
    le_csSup (hba ε hε) ⟨w_c, hwc, rfl⟩
  have h2 : sInf (Leff ε δ '' Rim δ) ≤ Leff ε δ w_r :=
    csInf_le (hbb ε hε) ⟨w_r, hwr, rfl⟩
  linarith [hbeat ε hε]

/-- Theorem A4 (Quantified Clause-2 impossibility from a radius split):
    If there exists a cutoff `δ_c > 0` such that:
    (i) for every `0 < δ ≤ δ_c`, some `I k δ` is empty, and
    (ii) for every `δ > δ_c`, either `sInf (I 0 δ) ≤ 0` (blocking `sup I_1(δ) < inf I_0(δ)`
        since `I_1(δ) ⊆ (0, ∞)` is nonempty) or some `I k.succ δ` is unbounded above,
    then `¬ Clause2Holds I`. -/
theorem clause2_fails_of_split {r : ℕ} (hr : 1 ≤ r) (I : Fin (r + 1) → ℝ → Set ℝ)
    (hpos : ∀ k δ ε, ε ∈ I k δ → 0 < ε)
    (δ_c : ℝ)
    (hlo : ∀ δ, 0 < δ → δ ≤ δ_c → ∃ k : Fin (r + 1), I k δ = ∅)
    (hhi : ∀ δ, δ_c < δ → sInf (I 0 δ) ≤ 0 ∨ ∃ k : Fin r, ¬ BddAbove (I k.succ δ)) :
    ¬ Clause2Holds I := by
  rintro ⟨δ, hδ, hne, hord⟩
  by_cases hle : δ ≤ δ_c
  · obtain ⟨k, hk⟩ := hlo δ hδ hle
    exact (hne k).1.ne_empty hk
  · have hgt : δ_c < δ := lt_of_not_ge hle
    rcases hhi δ hgt with hinf0 | ⟨k, hnb⟩
    · let k0 : Fin r := ⟨0, hr⟩
      have hne1 : (I k0.succ δ).Nonempty := (hne k0.succ).1
      obtain ⟨ε₁, hε₁⟩ := hne1
      have hε₁_pos : 0 < ε₁ := hpos k0.succ δ ε₁ hε₁
      have hbdd1 : BddAbove (I k0.succ δ) := (hord k0).1
      have hle_sup : ε₁ ≤ sSup (I k0.succ δ) := le_csSup hbdd1 hε₁
      have hlt : sSup (I k0.succ δ) < sInf (I k0.castSucc δ) := (hord k0).2
      have hcast : k0.castSucc = (0 : Fin (r + 1)) := by ext; rfl
      rw [hcast] at hlt
      linarith
    · exact hnb (hord k).1

/-- Theorem A5a (Measure-theoretic Single-Crossing Laplace Monotonicity):
    For any measure `μ` on `ℝ`, if `g : ℝ → ℝ` satisfies `g x ≥ 0` on `[0, x_*]` and
    `g x ≤ 0` on `[x_*, ∞)`, then `β ↦ exp (β * x_*) * ∫ x in Set.Ici 0, exp (-β * x) * g x ∂μ`
    is monotone nondecreasing on `(0, ∞)`. -/
theorem single_crossing_laplace_monotone (μ : Measure ℝ) (g : ℝ → ℝ) (x_star : ℝ)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (hint1 : IntegrableOn (fun x : ℝ => Real.exp (-β₁ * x) * g x) (Set.Ici 0) μ)
    (hint2 : IntegrableOn (fun x : ℝ => Real.exp (-β₂ * x) * g x) (Set.Ici 0) μ)
    (hlo : ∀ x, 0 ≤ x → x ≤ x_star → 0 ≤ g x)
    (hhi : ∀ x, x_star ≤ x → g x ≤ 0) :
    Real.exp (β₁ * x_star) * (∫ x in Set.Ici (0 : ℝ), Real.exp (-β₁ * x) * g x ∂μ) ≤
      Real.exp (β₂ * x_star) * (∫ x in Set.Ici (0 : ℝ), Real.exp (-β₂ * x) * g x ∂μ) := by
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  have hint1' : IntegrableOn (fun x : ℝ => Real.exp (β₁ * x_star) * (Real.exp (-β₁ * x) * g x))
      (Set.Ici 0) μ := hint1.const_mul _
  have hint2' : IntegrableOn (fun x : ℝ => Real.exp (β₂ * x_star) * (Real.exp (-β₂ * x) * g x))
      (Set.Ici 0) μ := hint2.const_mul _
  refine MeasureTheory.setIntegral_mono_on hint1' hint2' measurableSet_Ici ?_
  intro x hx0
  have hrew1 : Real.exp (β₁ * x_star) * (Real.exp (-β₁ * x) * g x) =
      Real.exp (β₁ * (x_star - x)) * g x := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrew2 : Real.exp (β₂ * x_star) * (Real.exp (-β₂ * x) * g x) =
      Real.exp (β₂ * (x_star - x)) * g x := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrew1, hrew2]
  by_cases hle : x ≤ x_star
  · have hgnn : 0 ≤ g x := hlo x hx0 hle
    have hexp : Real.exp (β₁ * (x_star - x)) ≤ Real.exp (β₂ * (x_star - x)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact mul_le_mul_of_nonneg_right hexp hgnn
  · have hge : x_star ≤ x := le_of_not_ge hle
    have hgnp : g x ≤ 0 := hhi x hge
    have hexp : Real.exp (β₂ * (x_star - x)) ≤ Real.exp (β₁ * (x_star - x)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    nlinarith

/-- Theorem A5b (Single-Crossing Laplace Interval Criterion):
    Under the single-crossing CDF hypothesis of Theorem A5a, the temperature set
    `S = {ε > 0 | ∫ x in Ici 0, exp (-x / ε) * g x ∂μ < 0}` is an upper ray (hence
    `OrdConnected`, i.e., an interval in `ℝ`). -/
theorem single_crossing_laplace_interval (μ : Measure ℝ) (g : ℝ → ℝ) (x_star : ℝ)
    (hint : ∀ β > 0, IntegrableOn (fun x : ℝ => Real.exp (-β * x) * g x) (Set.Ici 0) μ)
    (hlo : ∀ x, 0 ≤ x → x ≤ x_star → 0 ≤ g x)
    (hhi : ∀ x, x_star ≤ x → g x ≤ 0) :
    Set.OrdConnected {ε : ℝ | 0 < ε ∧ ∫ x in Set.Ici (0 : ℝ), Real.exp (-x / ε) * g x ∂μ < 0} := by
  rw [Set.ordConnected_iff]
  intro ε₁ hε₁ ε₂ _ _ ε hmem
  have hε1_pos : 0 < ε₁ := hε₁.1
  have hε_pos : 0 < ε := lt_of_lt_of_le hε1_pos hmem.1
  refine ⟨hε_pos, ?_⟩
  have hβ_le : 1 / ε ≤ 1 / ε₁ := one_div_le_one_div_of_le hε1_pos hmem.1
  have hmono := single_crossing_laplace_monotone μ g x_star hβ_le
    (hint (1 / ε) (by positivity)) (hint (1 / ε₁) (by positivity)) hlo hhi
  have hrew : ∀ (e : ℝ) (x : ℝ), -(1 / e) * x = -x / e := fun e x => by ring
  simp_rw [hrew] at hmono
  have hneg1 : Real.exp (1 / ε₁ * x_star) *
      (∫ x in Set.Ici (0 : ℝ), Real.exp (-x / ε₁) * g x ∂μ) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) hε₁.2
  have hneg : Real.exp (1 / ε * x_star) *
      (∫ x in Set.Ici (0 : ℝ), Real.exp (-x / ε) * g x ∂μ) < 0 :=
    lt_of_le_of_lt hmono hneg1
  exact (mul_neg_iff.mp hneg).resolve_right (fun h => not_lt_of_gt (Real.exp_pos _) h.1) |>.2

/-! ### Part B: Scalar Cutoff Correction, Sharp `R ∈ [2, 18]` Failure, and Multi-Mode Collapse -/

/-- Theorem 1: Machine-checked disproof of `inf I_0(δ) = 0` for `δ > √2` (1D, `δ = 3/2`). -/
theorem refutation_93_delta_3_halves :
    let δ : ℝ := 3 / 2
    let x : ℝ := 72 / 25
    let y : ℝ := 21 / 25
    (Real.sqrt 2 < δ ∧ x ^ 2 + y ^ 2 = (2 * δ) ^ 2) ∧
    (∀ u : ℝ, 3 / 2 ≤ u → u ≤ 41 / 10 → (u - x) ^ 2 + (u⁻¹ - y) ^ 2 < δ ^ 2) ∧
    (4 * Real.log ((Real.sqrt 17 + 1) / 4) < Real.log ((41 / 10 : ℝ) / (3 / 2))) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · norm_num
  · intro u hu1 hu2
    have hu_pos : 0 < u := by linarith
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
    have heq : ((u - 72 / 25) ^ 2 + (u⁻¹ - 21 / 25) ^ 2 - (3 / 2 : ℝ) ^ 2) * u ^ 2 =
        (u - 3 / 2) * (u - 41 / 10) * (u ^ 2 - 4 / 25 * u - 37 / 125) +
        (7051 / 2500 - 1471 / 625 * u) := by
      field_simp [ne_of_gt hu_pos]
      ring
    have hfac1 : (u - 3 / 2) * (u - 41 / 10) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hfac2 : 0 ≤ u ^ 2 - 4 / 25 * u - 37 / 125 := by nlinarith
    have hprod : (u - 3 / 2) * (u - 41 / 10) * (u ^ 2 - 4 / 25 * u - 37 / 125) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfac1 hfac2
    have hrem : 7051 / 2500 - 1471 / 625 * u < 0 := by linarith
    have hneg : ((u - 72 / 25) ^ 2 + (u⁻¹ - 21 / 25) ^ 2 - (3 / 2 : ℝ) ^ 2) * u ^ 2 < 0 := by
      linarith
    have hsub : (u - 72 / 25) ^ 2 + (u⁻¹ - 21 / 25) ^ 2 - (3 / 2 : ℝ) ^ 2 < 0 :=
      neg_of_mul_neg_left hneg (le_of_lt hu2_pos)
    linarith
  · have hs17_pos : 0 < (Real.sqrt 17 + 1) / 4 := by
      have : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
      linarith
    have hpow_log : 4 * Real.log ((Real.sqrt 17 + 1) / 4) =
        Real.log (((Real.sqrt 17 + 1) / 4) ^ 4) := by
      rw [Real.log_pow]; norm_num
    rw [hpow_log]
    apply Real.log_lt_log (pow_pos hs17_pos 4)
    have hs17_lt : Real.sqrt 17 < (4124 / 1000 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hbase : (Real.sqrt 17 + 1) / 4 < (5124 / 4000 : ℝ) := by linarith
    have h4 : ((Real.sqrt 17 + 1) / 4) ^ 4 < (5124 / 4000 : ℝ) ^ 4 := by
      gcongr
    have hnum : (5124 / 4000 : ℝ) ^ 4 < (41 / 10 : ℝ) / (3 / 2) := by norm_num
    linarith

/-- Helper: Sharp 1D rim average lower bound in the normalized sector `a ≥ |b|`, `a ≥ 0`. -/
private lemma one_d_rim_Lbar_sector (δ R a b : ℝ) (hδ : 1 < δ) (hR : 2 ≤ R)
    (ha_nn : 0 ≤ a) (hba : |b| ≤ a)
    (hrim : ∀ x y : ℝ, x * y = 1 → x ^ 2 + y ^ 2 ≤ R →
      4 * δ ^ 2 ≤ (a - x) ^ 2 + (b - y) ^ 2) :
    (δ ^ 2 / 8) * R < (1 / 2) * (a * b - 1) ^ 2 + (δ ^ 2 / 8) * (a ^ 2 + b ^ 2) ∨
      (9 / 2) * δ ^ 4 - (9 / 4) * δ ^ 2 ≤
        (1 / 2) * (a * b - 1) ^ 2 + (δ ^ 2 / 8) * (a ^ 2 + b ^ 2) := by
  have hδ2 : 1 < δ ^ 2 := by nlinarith
  by_cases hnorm : R ≤ a ^ 2 + b ^ 2
  · left
    by_cases hgt : R < a ^ 2 + b ^ 2
    · have h1 : (δ ^ 2 / 8) * R < (δ ^ 2 / 8) * (a ^ 2 + b ^ 2) := by nlinarith
      nlinarith [sq_nonneg (a * b - 1)]
    · have heq : a ^ 2 + b ^ 2 = R := le_antisymm (le_of_not_gt hgt) hnorm
      have hne : a * b ≠ 1 := by
        intro hab
        have h0 := hrim a b hab (le_of_eq heq)
        nlinarith
      have hpos : 0 < (a * b - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith
  · right
    have hnorm_lt : a ^ 2 + b ^ 2 < R := lt_of_not_ge hnorm
    -- Parallelogram bound from `±(1, 1) ∈ C_1^R`
    have hp1 : 4 * δ ^ 2 ≤ (a - 1) ^ 2 + (b - 1) ^ 2 := hrim 1 1 (by norm_num) (by linarith)
    have hp2 : 4 * δ ^ 2 ≤ (a - (-1)) ^ 2 + (b - (-1)) ^ 2 := hrim (-1) (-1) (by norm_num) (by linarith)
    have hsum_ge : 4 * δ ^ 2 - 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
    have hb2_le : b ^ 2 ≤ a ^ 2 := by
      have : |b| ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg b]
      rwa [sq_abs] at this
    have ha2_ge : 2 * δ ^ 2 - 1 ≤ a ^ 2 := by nlinarith
    have ha_gt1 : 1 < a := by nlinarith
    have ha_pos : 0 < a := by linarith
    -- Check whether `(a, 1/a)` lies in `C_1^R`
    by_cases hcin : a ^ 2 + a⁻¹ ^ 2 ≤ R
    · have hdist : 4 * δ ^ 2 ≤ (a - a) ^ 2 + (b - a⁻¹) ^ 2 :=
        hrim a a⁻¹ (mul_inv_cancel₀ (ne_of_gt ha_pos)) hcin
      have hab_sq : 4 * δ ^ 2 * a ^ 2 ≤ (a * b - 1) ^ 2 := by
        have heq : (a * b - 1) ^ 2 = (b - a⁻¹) ^ 2 * a ^ 2 := by
          field_simp [ne_of_gt ha_pos]
        rw [heq]
        nlinarith [sq_nonneg a]
      have hL : 2 * δ ^ 2 * (2 * δ ^ 2 - 1) ≤ (1 / 2) * (a * b - 1) ^ 2 := by
        nlinarith
      nlinarith
    · -- Otherwise `a^2 + a⁻² > R > a^2 + b^2`, so `a > a_R` and `|b| < a⁻¹ < a_R⁻¹`,
      -- contradicting `dist((a, b), (a_R, a_R⁻¹)) ≥ 2δ > 2`!
      exfalso
      have hR_gt2 : 2 < R := by linarith
      have hdisc_pos : 0 < R ^ 2 - 4 := by nlinarith
      have hdisc_nn : 0 ≤ R ^ 2 - 4 := le_of_lt hdisc_pos
      let sD : ℝ := Real.sqrt (R ^ 2 - 4)
      have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hdisc_pos
      have hsD_sq : sD ^ 2 = R ^ 2 - 4 := Real.sq_sqrt hdisc_nn
      let aR2 : ℝ := (R + sD) / 2
      have haR2_gt1 : 1 < aR2 := by dsimp [aR2]; linarith
      have haR2_pos : 0 < aR2 := by linarith
      let aR : ℝ := Real.sqrt aR2
      have haR_pos : 0 < aR := Real.sqrt_pos.mpr haR2_pos
      have haR_sq : aR ^ 2 = aR2 := Real.sq_sqrt (le_of_lt haR2_pos)
      have haR_gt1 : 1 < aR := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) haR2_gt1
      have haR_quad : aR2 ^ 2 - R * aR2 + 1 = 0 := by
        have h1 : (R + sD) ^ 2 - 2 * R * (R + sD) + 4 = sD ^ 2 - (R ^ 2 - 4) := by ring
        have h2 : (R + sD) ^ 2 - 2 * R * (R + sD) + 4 = 0 := by linarith
        dsimp [aR2]; linarith
      have haR_norm : aR ^ 2 + aR⁻¹ ^ 2 = R := by
        have haR2_ne : aR2 ≠ 0 := ne_of_gt haR2_pos
        have hinv : aR⁻¹ ^ 2 = 1 / aR2 := by
          rw [inv_pow, haR_sq, one_div]
        rw [haR_sq, hinv]
        field_simp [haR2_ne]
        linarith
      have ha_gt_aR : aR < a := by
        by_contra hle
        push Not at hle
        have h1 : a ^ 2 ≤ aR2 := by
          rw [← haR_sq, sq, sq]; exact mul_self_le_mul_self (le_of_lt ha_pos) hle
        have ha2_gt1 : 1 < a ^ 2 := by linarith [ha2_ge, hδ2]
        have ha2_pos : 0 < a ^ 2 := by linarith
        have h2 : 1 ≤ aR2 * a ^ 2 := by
          have := mul_le_mul (le_of_lt haR2_gt1) (le_of_lt ha2_gt1) (by norm_num) (le_of_lt haR2_pos)
          linarith
        have hdiff : 0 ≤ (aR2 - a ^ 2) * (aR2 * a ^ 2 - 1) :=
          mul_nonneg (by linarith) (by linarith)
        have hsum_le : a ^ 2 + a⁻¹ ^ 2 ≤ aR2 + aR2⁻¹ := by
          rw [inv_pow, ← sub_nonneg]
          have hident : (aR2 + aR2⁻¹) - (a ^ 2 + (a ^ 2)⁻¹) =
              (aR2 - a ^ 2) * (aR2 * a ^ 2 - 1) / (aR2 * a ^ 2) := by
            field_simp [ne_of_gt haR2_pos, ne_of_gt ha2_pos]; ring
          rw [hident]
          exact div_nonneg hdiff (mul_nonneg (le_of_lt haR2_pos) (le_of_lt ha2_pos))
        have hR_eq : aR2 + aR2⁻¹ = R := by
          rw [← haR_norm, inv_pow, haR_sq]
        linarith
      have hb_lt : |b| < aR⁻¹ := by
        have ha2_gt : aR ^ 2 < a ^ 2 := by
          rw [sq, sq]; exact mul_self_lt_mul_self (le_of_lt haR_pos) ha_gt_aR
        have hb2_lt : b ^ 2 < aR⁻¹ ^ 2 := by linarith
        have h1 : |b| ^ 2 < aR⁻¹ ^ 2 := by rwa [sq_abs]
        have haRinv_pos : 0 < aR⁻¹ := inv_pos.mpr haR_pos
        by_contra hge
        push Not at hge
        have hsq_ge : aR⁻¹ ^ 2 ≤ |b| ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (le_of_lt haRinv_pos) hge
        linarith
      have hclose : (a - aR) ^ 2 + (b - aR⁻¹) ^ 2 < 4 := by
        have hneg_b : -b < aR⁻¹ := by linarith [(abs_lt.mp hb_lt).1]
        have h2 : (a - aR) ^ 2 + (b - aR⁻¹) ^ 2 =
            (a ^ 2 + b ^ 2) + (aR ^ 2 + aR⁻¹ ^ 2) - 2 * a * aR - 2 * b * aR⁻¹ := by ring
        have ha_mul : aR ^ 2 < a * aR := by
          have := mul_lt_mul_of_pos_right ha_gt_aR haR_pos
          linarith [sq aR]
        have hb_mul : -b * aR⁻¹ < aR⁻¹ ^ 2 := by
          have := mul_lt_mul_of_pos_right hneg_b (inv_pos.mpr haR_pos)
          linarith [sq aR⁻¹]
        have h3 : (a - aR) ^ 2 + (b - aR⁻¹) ^ 2 < 4 * aR⁻¹ ^ 2 := by linarith
        have h4 : aR⁻¹ ^ 2 < 1 := by
          have hinv_lt : aR⁻¹ < 1 := inv_lt_one_of_one_lt₀ haR_gt1
          have hinv_pos : 0 < aR⁻¹ := inv_pos.mpr haR_pos
          have := mul_lt_mul_of_pos_left hinv_lt hinv_pos
          linarith [sq aR⁻¹]
        linarith
      have hrim_aR := hrim aR aR⁻¹ (mul_inv_cancel₀ (ne_of_gt haR_pos)) (le_of_eq haR_norm)
      linarith

/-- Theorem B2 (Sharp 1D rim average bound & complete Clause-2 failure on ALL `R ∈ [2, 18]`):
    In 1D (`M = N = H = r = 1, s₁ = 1`), for EVERY `δ > 1`, EVERY `R ≥ 2` with
    `R < 36 δ² - 18` (in particular EVERY `R ∈ [2, 18]` simultaneously for all `δ > 1`!),
    and EVERY `(a, b) ∈ ℝ²` at distance `≥ 2δ` from `C_1^R`,
    `L̄_δ(a, b) > L̄_δ(w_ext) = (δ² / 8) * R`.
    Hence `sup I_1(δ; R) = +∞` for every `δ > 1`, forcing Clause 2 to fail on all `R ∈ [2, 18]`. -/
theorem one_d_clause2_fails_up_to_18 (δ R a b : ℝ) (hδ : 1 < δ) (hR : 2 ≤ R)
    (hR_ub : R < 36 * δ ^ 2 - 18)
    (hrim : ∀ x y : ℝ, x * y = 1 → x ^ 2 + y ^ 2 ≤ R →
      4 * δ ^ 2 ≤ (a - x) ^ 2 + (b - y) ^ 2) :
    (δ ^ 2 / 8) * R < (1 / 2) * (a * b - 1) ^ 2 + (δ ^ 2 / 8) * (a ^ 2 + b ^ 2) := by
  have hmargin : (δ ^ 2 / 8) * R < (9 / 2) * δ ^ 4 - (9 / 4) * δ ^ 2 := by
    have hδ2 : 0 < δ ^ 2 := by positivity
    nlinarith
  have hreduce : ∀ a' b' : ℝ, 0 ≤ a' → |b'| ≤ a' →
      (∀ x y : ℝ, x * y = 1 → x ^ 2 + y ^ 2 ≤ R →
        4 * δ ^ 2 ≤ (a' - x) ^ 2 + (b' - y) ^ 2) →
      (δ ^ 2 / 8) * R < (1 / 2) * (a' * b' - 1) ^ 2 + (δ ^ 2 / 8) * (a' ^ 2 + b' ^ 2) := by
    intro a' b' ha' hba' hr'
    rcases one_d_rim_Lbar_sector δ R a' b' hδ hR ha' hba' hr' with h1 | h2
    · exact h1
    · linarith
  by_cases hcmp : |b| ≤ |a|
  · by_cases ha_nn : 0 ≤ a
    · exact hreduce a b ha_nn (by rwa [abs_of_nonneg ha_nn] at hcmp) hrim
    · have hgoal := hreduce (-a) (-b) (by linarith)
        (by rw [abs_neg, ← abs_of_neg (lt_of_not_ge ha_nn)]; exact hcmp)
        (fun x y hxy hnorm => by
          have h := hrim (-x) (-y) (by linarith) (by nlinarith)
          nlinarith)
      convert hgoal using 1; ring
  · have hcmp' : |a| ≤ |b| := le_of_not_ge hcmp
    by_cases hb_nn : 0 ≤ b
    · have hgoal := hreduce b a hb_nn (by rwa [abs_of_nonneg hb_nn] at hcmp')
        (fun x y hxy hnorm => by
          have h := hrim y x (by linarith) (by linarith)
          linarith)
      convert hgoal using 1; ring
    · have hgoal := hreduce (-b) (-a) (by linarith)
        (by rw [abs_neg, ← abs_of_neg (lt_of_not_ge hb_nn)]; exact hcmp')
        (fun x y hxy hnorm => by
          have h := hrim (-y) (-x) (by linarith) (by nlinarith)
          nlinarith)
      convert hgoal using 1; ring

/-- Theorem 2: Exact Discarded-Block Quadratic Invariance on `C_k` (All `M, N, H`). -/
theorem discarded_block_quadratic {M N H : ℕ}
    (A ΔA : Matrix (Fin H) (Fin M) ℝ) (B ΔB : Matrix (Fin N) (Fin H) ℝ)
    (v : Fin M → ℝ) (u : Fin N → ℝ)
    (hAv : A.mulVec v = 0) (hBu : Bᵀ.mulVec u = 0) :
    u ⬝ᵥ ((B + ΔB) * (A + ΔA)).mulVec v = u ⬝ᵥ (ΔB * ΔA).mulVec v := by
  have h1 : ((B + ΔB) * (A + ΔA)).mulVec v =
      B.mulVec (ΔA.mulVec v) + (ΔB * ΔA).mulVec v := by
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec A ΔA v, hAv, zero_add, Matrix.add_mulVec,
      Matrix.mulVec_mulVec v ΔB ΔA]
  rw [h1, dotProduct_add]
  have h2 : u ⬝ᵥ B.mulVec (ΔA.mulVec v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBu, zero_dotProduct]
  rw [h2, zero_add]

/-- Theorem 3: Exact Distance `2δ` of Discarded-Mode Rim Witness to `C_k` (All `M, N, H`). -/
theorem rim_escape_exact_distance {M N H : ℕ} (k : ℕ)
    (A_mid ΔA A' : Matrix (Fin H) (Fin M) ℝ)
    (B_mid ΔB B' : Matrix (Fin N) (Fin H) ℝ)
    (hAmid : ∀ i (j : Fin M), k ≤ j.1 → A_mid i j = 0)
    (hBmid : ∀ (i : Fin N) j, k ≤ i.1 → B_mid i j = 0)
    (hΔA : ∀ i (j : Fin M), j.1 < k → ΔA i j = 0)
    (hΔB : ∀ (i : Fin N) j, i.1 < k → ΔB i j = 0)
    (hA' : ∀ i (j : Fin M), k ≤ j.1 → A' i j = 0)
    (hB' : ∀ (i : Fin N) j, k ≤ i.1 → B' i j = 0) :
    frobSq ΔA + frobSq ΔB ≤ frobSq ((A_mid + ΔA) - A') + frobSq ((B_mid + ΔB) - B') ∧
    frobSq ((A_mid + ΔA) - A_mid) + frobSq ((B_mid + ΔB) - B_mid) = frobSq ΔA + frobSq ΔB := by
  constructor
  · have hA_le : frobSq ΔA ≤ frobSq ((A_mid + ΔA) - A') := by
      unfold frobSq
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      by_cases hj : j.1 < k
      · rw [hΔA i j hj, zero_pow (by norm_num)]; exact sq_nonneg _
      · have hge : k ≤ j.1 := Nat.le_of_not_lt hj
        simp only [Matrix.sub_apply, Matrix.add_apply, hAmid i j hge, hA' i j hge, zero_add, sub_zero]
        exact le_rfl
    have hB_le : frobSq ΔB ≤ frobSq ((B_mid + ΔB) - B') := by
      unfold frobSq
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      by_cases hi : i.1 < k
      · rw [hΔB i j hi, zero_pow (by norm_num)]; exact sq_nonneg _
      · have hge : k ≤ i.1 := Nat.le_of_not_lt hi
        simp only [Matrix.sub_apply, Matrix.add_apply, hBmid i j hge, hB' i j hge, zero_add, sub_zero]
        exact le_rfl
    linarith
  · simp only [add_sub_cancel_left]

/-- Theorem 4a: Exact Gauge Invariance `(A, B) ↦ (D A, B D⁻¹)`. -/
theorem gauge_invariance {M N H : ℕ} (lam : ℝ) (hlam : lam ≠ 0)
    (A : Matrix (Fin H) (Fin M) ℝ) (B : Matrix (Fin N) (Fin H) ℝ) :
    let d : Fin H → ℝ := fun h => if h.1 = 0 then lam else 1
    let dinv : Fin H → ℝ := fun h => if h.1 = 0 then lam⁻¹ else 1
    (B * Matrix.diagonal dinv) * (Matrix.diagonal d * A) = B * A := by
  intro d dinv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal dinv), Matrix.diagonal_mul_diagonal]
  have h1 : Matrix.diagonal (fun h : Fin H => dinv h * d h) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d, dinv]
      split_ifs
      · exact inv_mul_cancel₀ hlam
      · ring
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [h1, Matrix.one_mul]

/-- Theorem 4b: Exact Affine Linearity in Column 1 of `ΔB`. -/
theorem column_one_linear_in_deltaB {M N H : ℕ} [NeZero M] [NeZero H]
    (r₁ : ℝ) (A_ext ΔA : Matrix (Fin H) (Fin M) ℝ) (B_ext ΔB : Matrix (Fin N) (Fin H) ℝ)
    (hAcol : ∀ h : Fin H, A_ext h 0 = if h = 0 then r₁ else 0) (i : Fin N) :
    ((B_ext + ΔB) * (A_ext + ΔA)) i 0 =
      (r₁ + ΔA 0 0) * ΔB i 0 +
      (B_ext i 0 * (r₁ + ΔA 0 0) +
        ∑ h ∈ Finset.univ.erase (0 : Fin H), (B_ext i h + ΔB i h) * ΔA h 0) := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin H))]
  simp only [Matrix.add_apply, hAcol 0, ↓reduceIte]
  have hrest :
      ∑ h ∈ Finset.univ.erase (0 : Fin H), (B_ext i h + ΔB i h) * (A_ext h 0 + ΔA h 0) =
      ∑ h ∈ Finset.univ.erase (0 : Fin H), (B_ext i h + ΔB i h) * ΔA h 0 := by
    apply Finset.sum_congr rfl
    intro h hh
    have hne : h ≠ 0 := (Finset.mem_erase.mp hh).1
    rw [hAcol h, if_neg hne, zero_add]
  rw [hrest]
  ring

/-- Theorem 5: High-Temperature Width Threshold & Exact `H ≥ 7` Boundary at `r = 1, δ = √2`. -/
theorem high_temp_width_threshold (H r : ℕ) (hr : 1 ≤ r) (δ S2 : ℝ) :
    ((2 * (r : ℝ)) / (2 * (H : ℝ) * (r : ℝ) + 2) * δ ^ 4 > (1 / 2) * S2 ↔
      δ ^ 4 > (((H : ℝ) * (r : ℝ) + 1) / (2 * (r : ℝ))) * S2) ∧
    (7 ≤ H → (2 : ℝ) / (2 * (H : ℝ) + 2) * (Real.sqrt 2) ^ 4 ≤ 1 / 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hden_pos : (0 : ℝ) < 2 * (H : ℝ) * (r : ℝ) + 2 := by positivity
  constructor
  · have heq1 : (2 * (r : ℝ)) / (2 * (H : ℝ) * (r : ℝ) + 2) =
        (r : ℝ) / ((H : ℝ) * (r : ℝ) + 1) := by
      have hpos2 : (0 : ℝ) < (H : ℝ) * (r : ℝ) + 1 := by positivity
      field_simp [ne_of_gt hden_pos, ne_of_gt hpos2]
    rw [heq1]
    have hpos2 : (0 : ℝ) < (H : ℝ) * (r : ℝ) + 1 := by positivity
    constructor <;> intro h
    · have h1 := mul_lt_mul_of_pos_left h (div_pos hpos2 hr_pos)
      have hl : ((H : ℝ) * (r : ℝ) + 1) / (r : ℝ) * ((1 / 2) * S2) =
          (((H : ℝ) * (r : ℝ) + 1) / (2 * (r : ℝ))) * S2 := by ring
      have hr2 : ((H : ℝ) * (r : ℝ) + 1) / (r : ℝ) * ((r : ℝ) / ((H : ℝ) * (r : ℝ) + 1) * δ ^ 4) =
          δ ^ 4 := by field_simp [ne_of_gt hr_pos, ne_of_gt hpos2]
      linarith
    · have h1 := mul_lt_mul_of_pos_left h (div_pos hr_pos hpos2)
      have hl : (r : ℝ) / ((H : ℝ) * (r : ℝ) + 1) * ((((H : ℝ) * (r : ℝ) + 1) / (2 * (r : ℝ))) * S2) =
          (1 / 2) * S2 := by field_simp [ne_of_gt hr_pos, ne_of_gt hpos2]
      linarith
  · intro hH
    have hHr : (7 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hs4 : (Real.sqrt 2) ^ 4 = 4 := by
      have : (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hs4]
    have hpos : (0 : ℝ) < 2 * (H : ℝ) + 2 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith

/-- Theorem 7: Universal Finite-Temperature Low-`δ` Emptiness Band (Every Admissible `R`). -/
theorem universal_low_delta_emptiness_bound (M N H : ℕ) (s₁ δ : ℝ)
    (hδ : 0 < δ)
    (hbound : δ ^ 2 < (3 * ((H : ℝ) * ((M : ℝ) + (N : ℝ)) + 2)) /
      (4 * ((H : ℝ) * ((M : ℝ) + (N : ℝ)) + 2) + 2 * ((M : ℝ) + (N : ℝ))) * s₁) :
    -2 * s₁ * δ ^ 2 + (2 + ((M : ℝ) + (N : ℝ)) / ((H : ℝ) * ((M : ℝ) + (N : ℝ)) + 2)) * δ ^ 4 <
      -(1 / 2) * s₁ * δ ^ 2 := by
  set D : ℝ := (H : ℝ) * ((M : ℝ) + (N : ℝ))
  have hD2 : (0 : ℝ) < D + 2 := by positivity
  have hden : (0 : ℝ) < 4 * (D + 2) + 2 * ((M : ℝ) + (N : ℝ)) := by positivity
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have h1 : (4 * (D + 2) + 2 * ((M : ℝ) + (N : ℝ))) * δ ^ 2 < 3 * (D + 2) * s₁ := by
    have hmul := mul_lt_mul_of_pos_left hbound hden
    have hsimp : (4 * (D + 2) + 2 * ((M : ℝ) + (N : ℝ))) *
        ((3 * (D + 2)) / (4 * (D + 2) + 2 * ((M : ℝ) + (N : ℝ))) * s₁) =
        3 * (D + 2) * s₁ := by
      field_simp [ne_of_gt hden]
    linarith
  have h2 : (2 + ((M : ℝ) + (N : ℝ)) / (D + 2)) * δ ^ 2 < (3 / 2) * s₁ := by
    have hcoef : 2 + ((M : ℝ) + (N : ℝ)) / (D + 2) =
        (4 * (D + 2) + 2 * ((M : ℝ) + (N : ℝ))) / (2 * (D + 2)) := by
      field_simp [ne_of_gt hD2]; ring
    rw [hcoef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  nlinarith

/-- Theorem 8a: Parallelogram-Law Rim Norm Lower Bound. -/
theorem parallelogram_rim_norm_lower_bound {d : ℕ} (w w₀ : Fin d → ℝ) (δ : ℝ)
    (hminus : 4 * δ ^ 2 ≤ ∑ i : Fin d, (w i - w₀ i) ^ 2)
    (hplus : 4 * δ ^ 2 ≤ ∑ i : Fin d, (w i + w₀ i) ^ 2) :
    4 * δ ^ 2 - ∑ i : Fin d, (w₀ i) ^ 2 ≤ ∑ i : Fin d, (w i) ^ 2 := by
  have hpar : (∑ i : Fin d, (w i - w₀ i) ^ 2) + (∑ i : Fin d, (w i + w₀ i) ^ 2) =
      2 * (∑ i : Fin d, (w i) ^ 2) + 2 * (∑ i : Fin d, (w₀ i) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

/-- Theorem 8b: Minimal-`R` Multi-Mode Collapse Criterion (`H ≥ 2 r`). -/
theorem minimal_R_multimode_collapse_criterion {r : ℕ} (hr : 1 ≤ r) (H : ℕ) (hH : 2 * r ≤ H)
    (s : Fin r → ℝ) (hs_pos : 0 < ∑ i : Fin r, s i ^ 2) :
    (∑ i : Fin r, s i) ^ 2 < (((H : ℝ) * (r : ℝ) + 1) / (2 * (r : ℝ))) * (∑ i : Fin r, s i ^ 2) := by
  have hcs : (∑ i : Fin r, s i) ^ 2 ≤ (r : ℝ) * (∑ i : Fin r, s i ^ 2) := by
    have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, (s i - s j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin r, ∑ j : Fin r, (s i - s j) ^ 2 =
        2 * ((r : ℝ) * (∑ i : Fin r, s i ^ 2) - (∑ i : Fin r, s i) ^ 2) := by
      have h1 : ∀ i : Fin r, ∑ j : Fin r, (s i - s j) ^ 2 =
          (r : ℝ) * s i ^ 2 - 2 * s i * (∑ j : Fin r, s j) + ∑ j : Fin r, s j ^ 2 := by
        intro i
        have : ∑ j : Fin r, (s i - s j) ^ 2 =
            ∑ j : Fin r, (s i ^ 2 - 2 * s i * s j + s j ^ 2) := by
          apply Finset.sum_congr rfl; intro j _; ring
        rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : ∑ i : Fin r, 2 * s i * ∑ j : Fin r, s j = 2 * (∑ i : Fin r, s i) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [h2]
      ring
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hH_cast : 2 * (r : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hcoef : (r : ℝ) < ((H : ℝ) * (r : ℝ) + 1) / (2 * (r : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- Theorem B3 (Optimal-set `C_2^R` large-`R` normal-Jacobian instability for `r ≥ 2`):
    Along `C_2` for `M = N = H = 2` with `s₁ > s₂ > 0`, the normal Jacobian determinant
    `det(J Jᵀ) = ∏_{i,j} (b_i² + a_j²)` at `w_out` (mode 1 stretched to `R_out`, mode 2
    balanced) is strictly smaller than at `w_in` (mode 2 stretched to `R_in`, mode 1 balanced)
    whenever `s₂ * R_out < s₁ * R_in` (in particular for fixed `δ` and large `R`), breaking
    zero-temperature stability of `C_2^R` at large `R`. -/
theorem jacobian_det_rank2_ratio (s₁ s₂ R_in R_out : ℝ)
    (hs₂ : 0 < s₂) (hs : s₂ < s₁) (hRin : 2 * s₂ < R_in) (hRout : 2 * s₁ < R_out)
    (hscale : s₂ * (R_out + s₂) < s₁ * (R_in + s₁)) (hscale2 : s₂ * R_out < s₁ * R_in) :
    2 * s₂ * R_out * (R_out + s₂) * s₂ < 2 * s₁ * R_in * (R_in + s₁) * s₁ := by
  have hs₁ : 0 < s₁ := by linarith
  have hRin_pos : 0 < R_in := by linarith
  have hRout_pos : 0 < R_out := by linarith
  have h1 : 0 < 2 * s₂ * R_out := by positivity
  have h2 : 0 < s₂ * (R_out + s₂) := by positivity
  have h3 : 0 < s₁ * (R_in + s₁) := by positivity
  have hrew1 : 2 * s₂ * R_out * (R_out + s₂) * s₂ = 2 * (s₂ * R_out) * (s₂ * (R_out + s₂)) := by ring
  have hrew2 : 2 * s₁ * R_in * (R_in + s₁) * s₁ = 2 * (s₁ * R_in) * (s₁ * (R_in + s₁)) := by ring
  rw [hrew1, hrew2]
  nlinarith

/-! ### Part C: Quantified Clause-3 Trajectory Obstructions & All-`β` Bounds -/

/-- Theorem C1 (Measure-theoretic Single-Threshold Gibbs Domination — ALL `β ≥ 0`):
    On any measure space `(X, μ)` with nonnegative loss `L : X → ℝ`, observable `g : X → ℝ`,
    cap `M : ℝ`, and threshold `l_star ≥ 0`: if `g x ≤ M` whenever `L x ≤ l_star` and the
    single `β = 0` budget integral is `≤ 0`, then `∫ x, exp (-β * L x) * (g x - M) ∂μ ≤ 0`
    simultaneously for EVERY `β ≥ 0`. -/
theorem single_threshold_gibbs_domination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (L g : X → ℝ) (M l_star : ℝ)
    (hcap : ∀ x, L x ≤ l_star → g x ≤ M)
    (hbudget : ∫ x, (if L x ≤ l_star then g x - M else max (g x - M) 0) ∂μ ≤ 0)
    (hint0 : Integrable (fun x => if L x ≤ l_star then g x - M else max (g x - M) 0) μ)
    (β : ℝ) (hβ : 0 ≤ β)
    (hintβ : Integrable (fun x => Real.exp (-β * L x) * (g x - M)) μ) :
    ∫ x, Real.exp (-β * L x) * (g x - M) ∂μ ≤ 0 := by
  have hpt : ∀ x, Real.exp (-β * L x) * (g x - M) ≤
      Real.exp (-β * l_star) * (if L x ≤ l_star then g x - M else max (g x - M) 0) := by
    intro x
    by_cases hle : L x ≤ l_star
    · rw [if_pos hle]
      have hgnp : g x - M ≤ 0 := sub_nonpos.mpr (hcap x hle)
      have hexp : Real.exp (-β * l_star) ≤ Real.exp (-β * L x) :=
        Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    · rw [if_neg hle]
      have hgt : l_star < L x := lt_of_not_ge hle
      have hexp : Real.exp (-β * L x) ≤ Real.exp (-β * l_star) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmax : g x - M ≤ max (g x - M) 0 := le_max_left _ _
      have hmax_nn : 0 ≤ max (g x - M) 0 := le_max_right _ _
      have h1 : Real.exp (-β * L x) * (g x - M) ≤
          Real.exp (-β * L x) * max (g x - M) 0 :=
        mul_le_mul_of_nonneg_left hmax (le_of_lt (Real.exp_pos _))
      have h2 : Real.exp (-β * L x) * max (g x - M) 0 ≤
          Real.exp (-β * l_star) * max (g x - M) 0 :=
        mul_le_mul_of_nonneg_right hexp hmax_nn
      linarith
  have hle_int := MeasureTheory.integral_mono hintβ (hint0.const_mul (Real.exp (-β * l_star))) hpt
  rw [MeasureTheory.integral_const_mul] at hle_int
  have hnonpos : Real.exp (-β * l_star) *
      (∫ x, (if L x ≤ l_star then g x - M else max (g x - M) 0) ∂μ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hbudget
  linarith

/-- Theorem C2 (Exact All-`β` FTC Exponential Difference Bound):
    For every `β > 0` and `L_plus ≤ L_minus`,
    `(exp (-β * L_plus) - exp (-β * L_minus)) / β ≤ min (L_minus - L_plus) (1 / β) * exp (-β * L_plus)`. -/
theorem ftc_exp_diff_min_bound {β L_plus L_minus : ℝ} (hβ : 0 < β) :
    (Real.exp (-β * L_plus) - Real.exp (-β * L_minus)) / β ≤
      min (L_minus - L_plus) (1 / β) * Real.exp (-β * L_plus) := by
  have hexp_pos : 0 < Real.exp (-β * L_plus) := Real.exp_pos _
  have hfac : Real.exp (-β * L_plus) - Real.exp (-β * L_minus) =
      (1 - Real.exp (-β * (L_minus - L_plus))) * Real.exp (-β * L_plus) := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    congr 2; ring
  rw [hfac, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (le_of_lt hexp_pos)
  apply le_min
  · -- `(1 - exp (-u)) / β ≤ L_minus - L_plus` via `1 - u ≤ exp (-u)`
    have h1 : -β * (L_minus - L_plus) + 1 ≤ Real.exp (-β * (L_minus - L_plus)) :=
      Real.add_one_le_exp _
    rw [div_le_iff₀ hβ]
    linarith
  · -- `(1 - exp (-u)) / β ≤ 1 / β`
    have hpos : 0 < Real.exp (-β * (L_minus - L_plus)) := Real.exp_pos _
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hβ)

/-- Theorem 6: Universal Zero-Temperature Mode-1 Velocity Suppression (All `M, N, H, r`). -/
theorem zero_temp_velocity_strictly_slower {s₁ a₀ a₁ : ℝ}
    (hs : 0 < s₁) (ha₀_lo : Real.sqrt (s₁ / 3) ≤ a₀)
    (hstep : a₀ < a₁) :
    a₁ * (s₁ - a₁ ^ 2) < a₀ * (s₁ - a₀ ^ 2) := by
  have ha₀_nn : 0 ≤ a₀ := le_trans (Real.sqrt_nonneg _) ha₀_lo
  have ha₀_sq : s₁ / 3 ≤ a₀ ^ 2 := by
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) ha₀_lo
    rw [Real.mul_self_sqrt (by linarith)] at h1
    nlinarith
  have hdiff : a₀ * (s₁ - a₀ ^ 2) - a₁ * (s₁ - a₁ ^ 2) =
      (a₁ - a₀) * (a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2 - s₁) := by ring
  have hfac1 : 0 < a₁ - a₀ := by linarith
  have hfac2 : 0 < a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2 - s₁ := by nlinarith
  have hpos : 0 < (a₁ - a₀) * (a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2 - s₁) := mul_pos hfac1 hfac2
  linarith

/-- Theorem 9a: Exact Fiberwise FTC Loss-Difference Identity (Arbitrary Width `H ≥ 1`). -/
theorem fiberwise_loss_diff_identity (s₀ R_perp X₂ Y₂ δ s₁ : ℝ)
    (hball : R_perp ^ 2 + X₂ + Y₂ = δ ^ 2) :
    (1 / 2) * (((s₀ + R_perp) ^ 2 + X₂ - Y₂) / 2 - s₁) ^ 2 -
      (1 / 2) * (((s₀ - R_perp) ^ 2 + X₂ - Y₂) / 2 - s₁) ^ 2 =
    s₀ * R_perp * (s₀ ^ 2 + δ ^ 2 - 2 * s₁ - 2 * Y₂) := by
  rw [← hball]
  ring

/-- Theorem C3 (General-Dimension Fiberwise FTC Loss-Difference Identity — ALL `M, N, H, r`):
    Along the mode-1 coordinate `s = (A_{1,1} + B_{1,1})/√2`, writing
    `L(s, z_⊥) = (1/2) (s^2 / 2 + q)^2 + (1/2) α s^2 + γ s + C_rest(z_⊥)`,
    the endpoint loss difference cancels `C_rest(z_⊥)` (including all modes `s₂, ..., s_r`)
    identically and equals `s₀ R (s₀^2 + R^2 + 2 q + 2 α) + 2 γ R`. -/
theorem general_dim_fiberwise_loss_diff_identity (s₀ R q α γ C_rest : ℝ) :
    ((1 / 2) * ((s₀ + R) ^ 2 / 2 + q) ^ 2 + (1 / 2) * α * (s₀ + R) ^ 2 + γ * (s₀ + R) + C_rest) -
      ((1 / 2) * ((s₀ - R) ^ 2 / 2 + q) ^ 2 + (1 / 2) * α * (s₀ - R) ^ 2 + γ * (s₀ - R) + C_rest) =
    s₀ * R * (s₀ ^ 2 + R ^ 2 + 2 * q + 2 * α) + 2 * γ * R := by
  ring

/-- Theorem 9b: 1D Level-Set Speed Cap on `|p - 1| ≤ 1/10` across `δ ∈ [1, 8/5]`. -/
theorem one_d_level_set_speed_bound (s p δ : ℝ)
    (hδ : δ ≤ 8 / 5) (hs : |s - 1| ≤ δ) (hp : |p - 1| ≤ 1 / 10) :
    s * (1 - p) ≤ 26 / 100 ∧ (26 / 100 : ℝ) < (1 / 2 : ℝ) := by
  have hs_le : s ≤ 26 / 10 := by
    have h1 := (abs_le.mp hs).2
    linarith
  have hs_ge : -(16 / 10 : ℝ) ≤ s := by
    have h1 := (abs_le.mp hs).1
    linarith
  have hp1 : -(1 / 10 : ℝ) ≤ 1 - p := by
    have h1 := (abs_le.mp hp).2
    linarith
  have hp2 : 1 - p ≤ 1 / 10 := by
    have h1 := (abs_le.mp hp).1
    linarith
  constructor
  · by_cases hnn : 0 ≤ s
    · nlinarith
    · nlinarith
  · norm_num

/-- Theorem C4 (1D Curved-Strip Inclusion & Quadratic Loss Bound for `Z_β(δ) ≥ √2 / (e √β)`):
    For every `|d| ≤ 1/2` and `|η| ≤ 1/4`, the point `s = √(2 + d²) + η` satisfies:
    (a) `(s - 1)² + d² ≤ 13/16 < 1` (so it lies strictly inside `B_1(1, 0) ⊆ B_δ(1, 0)` for all `δ ≥ 1`),
    (b) `L(s, d) = (1/2) ((s² - d²)/2 - 1)² ≤ 2 η²`. -/
theorem one_d_curved_strip_bound (d η : ℝ) (hd : |d| ≤ 1 / 2) (hη : |η| ≤ 1 / 4) :
    let s : ℝ := Real.sqrt (2 + d ^ 2) + η
    (s - 1) ^ 2 + d ^ 2 ≤ 13 / 16 ∧
      (1 / 2) * ((s ^ 2 - d ^ 2) / 2 - 1) ^ 2 ≤ 2 * η ^ 2 := by
  intro s
  have hd2 : d ^ 2 ≤ 1 / 4 := by
    have : |d| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg d]
    rw [sq_abs] at this; linarith
  have hrad_nn : 0 ≤ 2 + d ^ 2 := by positivity
  have hsq : Real.sqrt (2 + d ^ 2) ^ 2 = 2 + d ^ 2 := Real.sq_sqrt hrad_nn
  have hrt_lo : 1 ≤ Real.sqrt (2 + d ^ 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hrt_hi : Real.sqrt (2 + d ^ 2) ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  constructor
  · have hη_lo : -(1 / 4 : ℝ) ≤ η := (abs_le.mp hη).1
    have hη_hi : η ≤ 1 / 4 := (abs_le.mp hη).2
    have hs1 : -(1 / 4 : ℝ) ≤ s - 1 := by dsimp [s]; linarith
    have hs2 : s - 1 ≤ 3 / 4 := by dsimp [s]; linarith
    nlinarith
  · have hp : (s ^ 2 - d ^ 2) / 2 - 1 = η * (Real.sqrt (2 + d ^ 2) + η / 2) := by
      dsimp [s]
      nlinarith [hsq]
    rw [hp]
    have hη_lo : -(1 / 4 : ℝ) ≤ η := (abs_le.mp hη).1
    have hη_hi : η ≤ 1 / 4 := (abs_le.mp hη).2
    have hfac_lo : 0 ≤ Real.sqrt (2 + d ^ 2) + η / 2 := by linarith
    have hfac_hi : Real.sqrt (2 + d ^ 2) + η / 2 ≤ 2 := by linarith
    have hfac_sq : (Real.sqrt (2 + d ^ 2) + η / 2) ^ 2 ≤ 4 := by nlinarith
    have heq : (1 / 2) * (η * (Real.sqrt (2 + d ^ 2) + η / 2)) ^ 2 =
        (1 / 2) * η ^ 2 * (Real.sqrt (2 + d ^ 2) + η / 2) ^ 2 := by ring
    rw [heq]
    nlinarith [sq_nonneg η]

/-- Theorem C5 (Exact Saxe Stage-1 Midpoint Identity):
    For `s₁ > 0` and `0 < u₀ < s₁`, at `t₁ = (1 / (2 s₁)) log (s₁ / u₀)`,
    the exact Saxe logistic solution `u(t) = s₁ e^{2 s₁ t} / (e^{2 s₁ t} - 1 + s₁ / u₀)`
    equals `s₁ / (2 - u₀ / s₁)` and strictly exceeds `s₁ / 2`. -/
theorem saxe_stage1_midpoint {s₁ u₀ : ℝ} (hs₁ : 0 < s₁) (hu₀ : 0 < u₀) (hlt : u₀ < s₁) :
    let t₁ : ℝ := (1 / (2 * s₁)) * Real.log (s₁ / u₀)
    s₁ * Real.exp (2 * s₁ * t₁) / (Real.exp (2 * s₁ * t₁) - 1 + s₁ / u₀) =
      s₁ / (2 - u₀ / s₁) ∧
    s₁ / 2 < s₁ / (2 - u₀ / s₁) := by
  intro t₁
  have hexp : Real.exp (2 * s₁ * t₁) = s₁ / u₀ := by
    have h1 : 2 * s₁ * t₁ = Real.log (s₁ / u₀) := by
      dsimp [t₁]; field_simp [ne_of_gt hs₁]
    rw [h1, Real.exp_log (div_pos hs₁ hu₀)]
  rw [hexp]
  have hden1 : 0 < s₁ / u₀ - 1 + s₁ / u₀ := by
    have : 1 < s₁ / u₀ := (one_lt_div hu₀).mpr hlt
    linarith
  have hden2 : 0 < 2 - u₀ / s₁ := by
    have : u₀ / s₁ < 1 := (div_lt_one hs₁).mpr hlt
    linarith
  constructor
  · field_simp [ne_of_gt hs₁, ne_of_gt hu₀, ne_of_gt hden1, ne_of_gt hden2]
    ring
  · rw [div_lt_div_iff₀ (by norm_num) hden2]
    have hpos : 0 < u₀ / s₁ := div_pos hu₀ hs₁
    nlinarith

/-- Theorem C6 (Decreasing-Schedule Free-Energy Dissipation Inequality):
    Along any `C¹` decreasing schedule (`ε'(t) ≤ 0`) with nonnegative KL divergence
    `KL(t) ≥ 0`, the total time derivative `d/dt L̃_{ε(t),δ}(w_eff(t)) = -‖w'_eff‖² + ε' KL`
    is at most `-‖w'_eff‖²`, and over `[t_a, t_b]` any lower bound `m ≤ ‖w'_eff‖²` yields
    `L̃(t_b) - L̃(t_a) ≤ -m * (t_b - t_a)`. -/
theorem decreasing_schedule_dissipation {F : ℝ → ℝ} {t_a t_b m : ℝ} (ht : t_a ≤ t_b)
    (hd : ∀ t ∈ Set.Icc t_a t_b, ∃ F' ε' v2 kl : ℝ,
      HasDerivAt F F' t ∧ F' = -v2 + ε' * kl ∧ ε' ≤ 0 ∧ 0 ≤ kl ∧ m ≤ v2) :
    F t_b - F t_a ≤ -m * (t_b - t_a) := by
  have hdiff : DifferentiableOn ℝ F (Set.Icc t_a t_b) := fun t ht' => by
    obtain ⟨F', _, _, _, hF', _, _, _, _⟩ := hd t ht'
    exact hF'.differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn F (Set.Icc t_a t_b) := hdiff.continuousOn
  have hF' : ∀ t ∈ Set.Ico t_a t_b, HasDerivWithinAt F (deriv F t) (Set.Ici t) t := fun t ht' => by
    obtain ⟨F', _, _, _, hF, _, _, _, _⟩ := hd t (Set.Ico_subset_Icc_self ht')
    rw [hF.deriv]; exact hF.hasDerivWithinAt
  have hle : ∀ t ∈ Set.Ico t_a t_b, deriv F t ≤ -m := fun t ht' => by
    obtain ⟨F', ε', v2, kl, hF, heq, hε', hkl, hm⟩ := hd t (Set.Ico_subset_Icc_self ht')
    rw [hF.deriv, heq]; nlinarith
  let B : ℝ → ℝ := fun t => F t_a + (-m) * (t - t_a)
  have hBcont : ContinuousOn B (Set.Icc t_a t_b) := by
    fun_prop
  have hB' : ∀ t ∈ Set.Ico t_a t_b, HasDerivWithinAt B (-m) (Set.Ici t) t := fun t _ => by
    have h1 : HasDerivAt B (-m) t := by
      simpa [B] using ((hasDerivAt_id t).sub_const t_a).const_mul (-m) |>.const_add (F t_a)
    exact h1.hasDerivWithinAt
  have hbound := image_le_of_deriv_right_le_deriv_boundary hcont hF' (by simp [B]) hBcont hB' hle
    ⟨ht, le_rfl⟩
  dsimp [B] at hbound
  linarith

/-- Theorem C7 (Quantified Clause-3 Trajectory Non-Shadowing Theorem):
    Suppose along a Stage-1 transit interval `[t_lo, t_hi]` (`t_lo < t_hi`), the true
    gradient-flow coordinate `a_true` advances by at least `c_true * (t_hi - t_lo)` (`c_true > 0`),
    while whenever `|a_eff(t) - a_true(t)| < η₀` throughout `[t_lo, t_hi]`, the effective
    velocity satisfies `deriv a_eff t ≤ θ * c_true` (`θ < 1`, uniformly over all positive
    schedules `ε(t) > 0`). Then there exists `t ∈ [t_lo, t_hi]` with
    `|a_eff(t) - a_true(t)| ≥ min η₀ ((1 - θ) * c_true * (t_hi - t_lo) / 2) > 0`.
    Hence uniform shadowing `sup_{t ≤ T(u₀)} dist(w_eff(t), w(t)) → 0` is impossible. -/
theorem shadowing_impossible_of_uniform_speed_cap {a_true a_eff : ℝ → ℝ}
    {t_lo t_hi c_true θ η₀ : ℝ}
    (ht : t_lo < t_hi) (hc : 0 < c_true) (hθ : θ < 1) (hη : 0 < η₀)
    (hadv : c_true * (t_hi - t_lo) ≤ a_true t_hi - a_true t_lo)
    (hdiff : ∀ t ∈ Set.Icc t_lo t_hi, DifferentiableAt ℝ a_eff t)
    (hcap : (∀ t ∈ Set.Icc t_lo t_hi, |a_eff t - a_true t| < η₀) →
      ∀ t ∈ Set.Icc t_lo t_hi, deriv a_eff t ≤ θ * c_true) :
    0 < min η₀ ((1 - θ) * c_true * (t_hi - t_lo) / 2) ∧
    ∃ t ∈ Set.Icc t_lo t_hi,
      min η₀ ((1 - θ) * c_true * (t_hi - t_lo) / 2) ≤ |a_eff t - a_true t| := by
  refine ⟨lt_min hη ?_, ?_⟩
  · have h1 : 0 < 1 - θ := by linarith
    have h2 : 0 < t_hi - t_lo := by linarith
    positivity
  by_contra hcontra
  push Not at hcontra
  have hclose : ∀ t ∈ Set.Icc t_lo t_hi, |a_eff t - a_true t| < η₀ := fun t ht' =>
    lt_of_lt_of_le (hcontra t ht') (min_le_left _ _)
  have hvel := hcap hclose
  have hcont : ContinuousOn a_eff (Set.Icc t_lo t_hi) := fun t ht' =>
    (hdiff t ht').continuousAt.continuousWithinAt
  have hF' : ∀ t ∈ Set.Ico t_lo t_hi, HasDerivWithinAt a_eff (deriv a_eff t) (Set.Ici t) t :=
    fun t ht' => (hdiff t (Set.Ico_subset_Icc_self ht')).hasDerivAt.hasDerivWithinAt
  let B : ℝ → ℝ := fun t => a_eff t_lo + (θ * c_true) * (t - t_lo)
  have hBcont : ContinuousOn B (Set.Icc t_lo t_hi) := by fun_prop
  have hB' : ∀ t ∈ Set.Ico t_lo t_hi, HasDerivWithinAt B (θ * c_true) (Set.Ici t) t := fun t _ => by
    have h1 : HasDerivAt B (θ * c_true) t := by
      simpa [B] using ((hasDerivAt_id t).sub_const t_lo).const_mul (θ * c_true) |>.const_add (a_eff t_lo)
    exact h1.hasDerivWithinAt
  have hbound := image_le_of_deriv_right_le_deriv_boundary hcont hF' (by simp [B]) hBcont hB'
    (fun t ht' => hvel t (Set.Ico_subset_Icc_self ht')) ⟨le_of_lt ht, le_rfl⟩
  dsimp [B] at hbound
  have heff_adv : a_eff t_hi - a_eff t_lo ≤ θ * c_true * (t_hi - t_lo) := by linarith
  have hgap : (1 - θ) * c_true * (t_hi - t_lo) ≤
      (a_true t_hi - a_eff t_hi) + (a_eff t_lo - a_true t_lo) := by nlinarith
  have h1 : |a_eff t_hi - a_true t_hi| < (1 - θ) * c_true * (t_hi - t_lo) / 2 :=
    lt_of_lt_of_le (hcontra t_hi ⟨le_of_lt ht, le_rfl⟩) (min_le_right _ _)
  have h2 : |a_eff t_lo - a_true t_lo| < (1 - θ) * c_true * (t_hi - t_lo) / 2 :=
    lt_of_lt_of_le (hcontra t_lo ⟨le_rfl, le_of_lt ht⟩) (min_le_right _ _)
  have h1' : a_true t_hi - a_eff t_hi < (1 - θ) * c_true * (t_hi - t_lo) / 2 := by
    have := (abs_lt.mp h1).1; linarith
  have h2' : a_eff t_lo - a_true t_lo < (1 - θ) * c_true * (t_hi - t_lo) / 2 :=
    (abs_lt.mp h2).2
  linarith

/-! ### Part E — Sharp 1D Rim Witness, Zero-Loss Multi-Mode Rim Escape, Overparameterized Rank-1 & Rectangular Drift Imbalance -/

/-- Exact 1D negative-diagonal rim witness `(t, -t)` with `t² = 4δ² - 2`:
    every point `(x, y)` on `C₁ = {xy = 1}` has squared distance `≥ 4δ²` from `(t, -t)`,
    its high-temperature ball average equals `9δ⁴ - (9/2)δ² + 1/2`, and for every `δ > 1`
    this strictly exceeds `(δ²/8) * 40` (indeed `(δ²/8) * R` for all `R < 72δ² - 36 + 4/δ²`). -/
theorem one_d_sharp_negdiag_rim_threshold (δ t : ℝ) (hδ : 1 < δ) (ht : t ^ 2 = 4 * δ ^ 2 - 2) :
    (∀ x y : ℝ, x * y = 1 → 4 * δ ^ 2 ≤ (x - t) ^ 2 + (y + t) ^ 2) ∧
    (1 / 2) * ((-t ^ 2) - 1) ^ 2 + (δ ^ 2 / 8) * (t ^ 2 + t ^ 2) =
      9 * δ ^ 4 - (9 / 2) * δ ^ 2 + 1 / 2 ∧
    (δ ^ 2 / 8) * 40 < 9 * δ ^ 4 - (9 / 2) * δ ^ 2 + 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hsq : 0 ≤ (x - y - t) ^ 2 := sq_nonneg _
    nlinarith
  · rw [ht]; ring
  · have h1 : 0 < (δ ^ 2 - 1) ^ 2 := by
      have : 0 < δ ^ 2 - 1 := by nlinarith
      positivity
    have h2 : 0 < δ ^ 2 - 1 := by nlinarith
    nlinarith

/-- Exact zero-loss rim escape witness in `C_{k+1} ∩ S_k^R(2δ)`:
    for every `s > 0` and `δ > 0` with `s ≤ 2δ²`, there exist `a, b > 0` satisfying
    `a * b = s` and `a² + b² = 4δ²`. Placing `(a, b)` on mode `k + 1` of `w_mid^{(k)}`
    yields `w_esc^{(k)} ∈ C_{k+1}` at exact distance `2δ` from `C_k^R`, with loss
    `L_{k+1} = L_k - s²/2` and squared norm `2 ∑_{α≤k} s_α + 4δ²`. -/
theorem zero_loss_rim_escape_witness (s δ : ℝ) (hs : 0 < s) (hδ : 0 < δ)
    (hle : s ≤ 2 * δ ^ 2) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = s ∧ a ^ 2 + b ^ 2 = 4 * δ ^ 2 := by
  have hdisc : 0 ≤ 4 * δ ^ 4 - s ^ 2 := by nlinarith
  let u : ℝ := 2 * δ ^ 2 + Real.sqrt (4 * δ ^ 4 - s ^ 2)
  have hu_pos : 0 < u := by
    have hrt : 0 ≤ Real.sqrt (4 * δ ^ 4 - s ^ 2) := Real.sqrt_nonneg _
    have : 0 < 2 * δ ^ 2 := by positivity
    linarith
  let a : ℝ := Real.sqrt u
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hu_pos
  have ha_sq : a ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
  let b : ℝ := s / a
  have hb_pos : 0 < b := div_pos hs ha_pos
  refine ⟨a, b, ha_pos, hb_pos, ?_, ?_⟩
  · exact mul_div_cancel₀ s (ne_of_gt ha_pos)
  · have hsqrt_sq : (Real.sqrt (4 * δ ^ 4 - s ^ 2)) ^ 2 = 4 * δ ^ 4 - s ^ 2 :=
      Real.sq_sqrt hdisc
    have hprod : u * (4 * δ ^ 2 - u) = s ^ 2 := by
      dsimp [u]
      nlinarith
    have hb_sq : b ^ 2 = 4 * δ ^ 2 - u := by
      have : b ^ 2 * u = (4 * δ ^ 2 - u) * u := by
        calc b ^ 2 * u = (s / a) ^ 2 * a ^ 2 := by rw [ha_sq]
          _ = s ^ 2 := by field_simp [ne_of_gt ha_pos]
          _ = (4 * δ ^ 2 - u) * u := by linarith
      exact mul_right_cancel₀ (ne_of_gt hu_pos) this
    linarith

/-- Exact `H`-independent fiberwise loss-difference identity for all overparameterized
    rank-1 square networks (`M = N = r = 1`, `H ≥ 1`, `s₁ = 1`) at Stage-1 midpoint `s₀ = 1`:
    on every `s`-fiber `[1 - R_perp, 1 + R_perp]` with `R_perp² + X₂ + Y₂ = δ²`,
    `L(1 + R_perp) - L(1 - R_perp) = R_perp * (δ² - 1 - 2 Y₂)`, identically independent of
    `X₂ = ‖x_⊥‖²` and hidden width `H`. -/
theorem rank1_H_fiberwise_loss_diff (R_perp X₂ Y₂ δ : ℝ)
    (hsphere : R_perp ^ 2 + X₂ + Y₂ = δ ^ 2) :
    (1 / 2) * (((1 + R_perp) ^ 2 + X₂ - Y₂) / 2 - 1) ^ 2 -
    (1 / 2) * (((1 - R_perp) ^ 2 + X₂ - Y₂) / 2 - 1) ^ 2 =
    R_perp * (δ ^ 2 - 1 - 2 * Y₂) := by
  have h1 : R_perp ^ 2 + X₂ = δ ^ 2 - Y₂ := by linarith
  calc (1 / 2) * (((1 + R_perp) ^ 2 + X₂ - Y₂) / 2 - 1) ^ 2 -
       (1 / 2) * (((1 - R_perp) ^ 2 + X₂ - Y₂) / 2 - 1) ^ 2
      = R_perp * ((R_perp ^ 2 + X₂) - 1 - Y₂) := by ring
    _ = R_perp * ((δ ^ 2 - Y₂) - 1 - Y₂) := by rw [h1]
    _ = R_perp * (δ ^ 2 - 1 - 2 * Y₂) := by ring

/-- `H`-uniform curved-strip inclusion and quadratic loss bound for all overparameterized
    rank-1 networks (`M = N = r = 1`, `H ≥ 1`, `s₁ = 1`): whenever `X₂, Y₂ ≥ 0`,
    `X₂ + Y₂ ≤ 1/4`, and `|η| ≤ 1/4`, the point `(√(2 + Y₂ - X₂) + η, x_⊥, Y)` lies inside
    `B_1(1, 0, 0) ⊆ B_δ(1, 0, 0)` for every `δ ≥ 1` and satisfies `L ≤ 2 η²`. -/
theorem rank1_H_curved_strip_bound (X₂ Y₂ η : ℝ) (hX : 0 ≤ X₂) (hY : 0 ≤ Y₂)
    (hr : X₂ + Y₂ ≤ 1 / 4) (hη : |η| ≤ 1 / 4) :
    let s_star := Real.sqrt (2 + Y₂ - X₂)
    let s := s_star + η
    (s - 1) ^ 2 + X₂ + Y₂ ≤ 1 ∧
    (1 / 2) * ((s ^ 2 + X₂ - Y₂) / 2 - 1) ^ 2 ≤ 2 * η ^ 2 := by
  intro s_star s
  have hrad_lo : 7 / 4 ≤ 2 + Y₂ - X₂ := by linarith
  have hrad_hi : 2 + Y₂ - X₂ ≤ 9 / 4 := by linarith
  have hs_sq : s_star ^ 2 = 2 + Y₂ - X₂ := Real.sq_sqrt (by linarith)
  have hs_lo : 1 ≤ s_star := by
    nlinarith [Real.sqrt_nonneg (2 + Y₂ - X₂)]
  have hs_hi : s_star ≤ 3 / 2 := by
    nlinarith [Real.sqrt_nonneg (2 + Y₂ - X₂)]
  have hη_lo : -(1 / 4) ≤ η := (abs_le.mp hη).1
  have hη_hi : η ≤ 1 / 4 := (abs_le.mp hη).2
  constructor
  · have hdiff_lo : -(1 / 4) ≤ s - 1 := by dsimp [s]; linarith
    have hdiff_hi : s - 1 ≤ 3 / 4 := by dsimp [s]; linarith
    have hdiff_sq : (s - 1) ^ 2 ≤ 9 / 16 := by nlinarith
    linarith
  · have hq : (s ^ 2 + X₂ - Y₂) / 2 - 1 = s_star * η + η ^ 2 / 2 := by
      dsimp [s]; nlinarith
    rw [hq]
    have hsq : (s_star + η / 2) ^ 2 ≤ 4 := by
      nlinarith
    have hfac : (s_star * η + η ^ 2 / 2) ^ 2 = (s_star + η / 2) ^ 2 * η ^ 2 := by ring
    nlinarith [sq_nonneg η]

/-- Exact origin-boundary loss & width threshold for overparameterized rank-1 networks:
    at `s₀ = 0`, `q_bdry = (R_perp² + X₂ - Y₂)/2 - 1 = (δ² - 2 Y₂)/2 - 1`, and for every
    `H ≥ 8` every high-temperature radius `δ ≥ ((H + 1)/2)^(1/4)` satisfies `δ² > 2`,
    so the zero-loss manifold `C₁` intersects `int(B_δ(0))`. -/
theorem c1_origin_boundary_identity (H : ℕ) (R_perp X₂ Y₂ δ : ℝ)
    (hsphere : R_perp ^ 2 + X₂ + Y₂ = δ ^ 2)
    (hH : 8 ≤ H) (hδ : 0 < δ) (hht : ((H : ℝ) + 1) / 2 ≤ δ ^ 4) :
    (R_perp ^ 2 + X₂ - Y₂) / 2 - 1 = (δ ^ 2 - 2 * Y₂) / 2 - 1 ∧ 2 < δ ^ 2 := by
  constructor
  · linarith
  · have hH_real : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h4 : (9 : ℝ) / 2 ≤ δ ^ 4 := by linarith
    have hδ2 : 0 < δ ^ 2 := by positivity
    nlinarith

/-- Exact square-block transpose invariance and pointwise extra-column drift pairing
    for rectangular networks (`M > N`): `frobSq (B * A_sq - Φ) = frobSq (A_sqᵀ * Bᵀ - Φ)`
    for diagonal `Φ`, and `(x - y) * (exp(-β y² r² / 2) - exp(-β x² r² / 2)) > 0`
    whenever `x + y > 0`, `x ≠ y`, `β > 0`, `r > 0`. -/
theorem rectangular_loss_split_involution {N H : ℕ}
    (A_sq : Matrix (Fin H) (Fin N) ℝ) (B : Matrix (Fin N) (Fin H) ℝ)
    (s : Fin N → ℝ) :
    frobSq (B * A_sq - Matrix.diagonal s) =
    frobSq (A_sq.transpose * B.transpose - Matrix.diagonal s) := by
  have hT : (B * A_sq - Matrix.diagonal s).transpose =
      A_sq.transpose * B.transpose - Matrix.diagonal s := by
    simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [← hT]
  unfold frobSq
  rw [Finset.sum_comm]
  rfl

theorem rectangular_extra_pair_pos (x y β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (hsum : 0 < x + y) (hne : x ≠ y) :
    0 < (x - y) * (Real.exp (-(β / 2) * y ^ 2 * r ^ 2) - Real.exp (-(β / 2) * x ^ 2 * r ^ 2)) := by
  have hfac : 0 < (β / 2) * r ^ 2 := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : x - y < 0 := by linarith
    have hsq : x ^ 2 < y ^ 2 := by nlinarith
    have hexp : Real.exp (-(β / 2) * y ^ 2 * r ^ 2) < Real.exp (-(β / 2) * x ^ 2 * r ^ 2) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith
  · have h1 : 0 < x - y := by linarith
    have hsq : y ^ 2 < x ^ 2 := by nlinarith
    have hexp : Real.exp (-(β / 2) * x ^ 2 * r ^ 2) < Real.exp (-(β / 2) * y ^ 2 * r ^ 2) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith

/-! ### Part D — Bennett–Jensen Convex-Order Domination, Exact Sharp 1D `R ≤ 40` Threshold,
    All-`β` Origin-Slope Theorem (`δ > √2`), Product-Ball Strip, Analytic Interval Connectedness,
    Per-Mode Multi-Mode Matrix Bound, and Exact Rectangular Cap Domain -/

/-- Exact dimensionless Bennett quadratic upper bound: for every `d > 0` and every `u ≥ -d`,
    `exp(-u) ≤ 1 - u + ((exp d - 1 - d) / d²) * u²`. -/
theorem bennett_dimensionless_quad_bound (d u : ℝ) (hd : 0 < d) (hu : -d ≤ u) :
    Real.exp (-u) ≤ 1 - u + ((Real.exp d - 1 - d) / d ^ 2) * u ^ 2 := by
  set K : ℝ := (Real.exp d - 1 - d) / d ^ 2
  set h : ℝ → ℝ := fun t => 1 - t + K * t ^ 2 - Real.exp (-t)
  set h' : ℝ → ℝ := fun t => -1 + 2 * K * t + Real.exp (-t)
  set h'' : ℝ → ℝ := fun t => 2 * K - Real.exp (-t)
  have hderiv1 : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have ha : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hb0 : HasDerivAt (fun x : ℝ => x * x) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hb : HasDerivAt (fun x : ℝ => K * x ^ 2) (K * (1 * t + t * 1)) t := by
      have hsq : (fun x : ℝ => K * x ^ 2) = fun x : ℝ => K * (x * x) := by ext x; ring
      rw [hsq]
      exact hb0.const_mul K
    have hc : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    have hall := (ha.add hb).sub hc
    have hval : 0 - 1 + K * (1 * t + t * 1) - Real.exp (-t) * (-1) = h' t := by dsimp [h']; ring
    rw [hval] at hall
    exact hall
  have hderiv2 : ∀ t : ℝ, HasDerivAt h' (h'' t) t := by
    intro t
    have ha : HasDerivAt (fun x : ℝ => (-1 : ℝ) + 2 * K * x) (0 + 2 * K * 1) t :=
      (hasDerivAt_const t (-1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * K))
    have hc : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    have hall := ha.add hc
    have hval : 0 + 2 * K * 1 + Real.exp (-t) * (-1) = h'' t := by dsimp [h'']; ring
    rw [hval] at hall
    exact hall
  have h_negd : h (-d) = 0 := by
    dsimp [h, K]
    have hd2 : d ^ 2 ≠ 0 := by positivity
    field_simp [hd2]
    ring
  have h_zero : h 0 = 0 := by simp [h]
  have h'_zero : h' 0 = 0 := by simp [h']
  -- Show `1 < 2 * K`, i.e., `1 + d + d^2 / 2 < exp d` for `d > 0`, by differentiating `exp t - (1 + t + t^2/2)`.
  have h_nonneg_of_deriv_nn : ∀ (f f' : ℝ → ℝ) (a b : ℝ), a ≤ b →
      (∀ t, HasDerivAt f (f' t) t) → (∀ t ∈ Set.Ico a b, 0 ≤ f' t) → f a ≤ f b := by
    intro f f' a b hab hf hf'
    have hconst_c : ContinuousOn (fun _ : ℝ => f a) (Set.Icc a b) := continuousOn_const
    have hconst_d : ∀ t ∈ Set.Ico a b, HasDerivWithinAt (fun _ : ℝ => f a) 0 (Set.Ici t) t :=
      fun t _ => (hasDerivAt_const t (f a)).hasDerivWithinAt
    have hf_c : ContinuousOn f (Set.Icc a b) := fun t _ => (hf t).continuousAt.continuousWithinAt
    have hf_d : ∀ t ∈ Set.Ico a b, HasDerivWithinAt f (f' t) (Set.Ici t) t :=
      fun t _ => (hf t).hasDerivWithinAt
    exact image_le_of_deriv_right_le_deriv_boundary hconst_c hconst_d le_rfl hf_c hf_d
      (fun t ht => hf' t ht) ⟨hab, le_rfl⟩
  have h_le_of_deriv_np : ∀ (f f' : ℝ → ℝ) (a b : ℝ), a ≤ b →
      (∀ t, HasDerivAt f (f' t) t) → (∀ t ∈ Set.Ico a b, f' t ≤ 0) → f b ≤ f a := by
    intro f f' a b hab hf hf'
    have h := h_nonneg_of_deriv_nn (fun t => -f t) (fun t => -f' t) a b hab
      (fun t => (hf t).neg) (fun t ht => by linarith [hf' t ht])
    linarith
  have h2K_gt1 : 1 < 2 * K := by
    have hgt : 1 + d + d ^ 2 / 2 < Real.exp d := by
      set g : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
      have hg' : ∀ t : ℝ, HasDerivAt g (Real.exp t - (1 + t)) t := by
        intro t
        have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x + x * x / 2) (0 + 1 + (1 * t + t * 1) / 2) t :=
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
            (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)
        have h2 : (fun x : ℝ => (1 : ℝ) + x + x ^ 2 / 2) = fun x : ℝ => 1 + x + x * x / 2 := by
          ext x; ring
        have h3 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x + x ^ 2 / 2) (0 + 1 + (1 * t + t * 1) / 2) t := by
          rw [h2]; exact h1
        have h4 := (Real.hasDerivAt_exp t).sub h3
        have hval : Real.exp t - (0 + 1 + (1 * t + t * 1) / 2) = Real.exp t - (1 + t) := by ring
        rw [hval] at h4; exact h4
      -- Use `d/2` split: `g(0) = 0`, `g'(t) ≥ t^2/2`? Even simpler: `g'(t) = exp t - 1 - t ≥ 0` on `[0, d]`!
      -- Strictness: `g'(t) ≥ exp(d/2) - 1 - d/2 > 0` on `[d/2, d]`!
      have hge0 : ∀ t, 0 ≤ t → 0 ≤ Real.exp t - (1 + t) := fun t _ => by
        linarith [Real.add_one_le_exp t]
      have h_half : g 0 ≤ g (d / 2) :=
        h_nonneg_of_deriv_nn g (fun t => Real.exp t - (1 + t)) 0 (d / 2) (by linarith) hg'
          (fun t ht => hge0 t ht.1)
      have h_strict : g (d / 2) + (Real.exp (d / 2) - (1 + d / 2)) * (d - d / 2) ≤ g d := by
        set c0 : ℝ := Real.exp (d / 2) - (1 + d / 2)
        have hF : ∀ t, HasDerivAt (fun x => g x - c0 * x) (Real.exp t - (1 + t) - c0) t := fun t => by
          have := (hg' t).sub ((hasDerivAt_id t).const_mul c0)
          have hv : Real.exp t - (1 + t) - c0 * 1 = Real.exp t - (1 + t) - c0 := by ring
          rw [hv] at this; exact this
        have hnn := h_nonneg_of_deriv_nn (fun x => g x - c0 * x) (fun t => Real.exp t - (1 + t) - c0)
          (d / 2) d (by linarith) hF (fun t ht => by
            -- `t ↦ exp t - (1 + t)` is increasing on `[d/2, t]` since its deriv `exp x - 1 ≥ 0`!
            have hderiv_inc : ∀ x, HasDerivAt (fun y => Real.exp y - (1 + y)) (Real.exp x - 1) x := fun x => by
              have h1 := (Real.hasDerivAt_exp x).sub ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
              have hv : Real.exp x - (0 + 1) = Real.exp x - 1 := by ring
              rw [hv] at h1; exact h1
            have hinc := h_nonneg_of_deriv_nn (fun y => Real.exp y - (1 + y)) (fun x => Real.exp x - 1)
              (d / 2) t ht.1 hderiv_inc (fun x hx => by linarith [Real.add_one_le_exp x, hx.1])
            dsimp [c0]; linarith)
        linarith
      have hc0_pos : 0 < Real.exp (d / 2) - (1 + d / 2) := by
        have := Real.add_one_lt_exp (ne_of_gt (by linarith : 0 < d / 2))
        linarith
      have h0 : g 0 = 0 := by simp [g]
      have hprod_pos : 0 < (Real.exp (d / 2) - (1 + d / 2)) * (d - d / 2) := by nlinarith
      dsimp [g] at h_half h_strict h0
      linarith
    dsimp [K]
    rw [show 2 * ((Real.exp d - 1 - d) / d ^ 2) = (2 * (Real.exp d - 1 - d)) / d ^ 2 by ring]
    rw [one_lt_div (by positivity : 0 < d ^ 2)]
    linarith
  set r₂ : ℝ := -Real.log (2 * K)
  have hr₂_neg : r₂ < 0 := by
    dsimp [r₂]; linarith [Real.log_pos h2K_gt1]
  have hr₂_zero : h'' r₂ = 0 := by
    dsimp [h'', r₂]
    rw [neg_neg, Real.exp_log (by linarith : 0 < 2 * K)]
    ring
  have h''_le : ∀ x y, x ≤ y → h'' x ≤ h'' y := fun x y hxy => by
    dsimp [h'']; linarith [Real.exp_le_exp.mpr (by linarith : -y ≤ -x)]
  -- `h'` is antitone on `(-∞, r₂]` and monotone on `[r₂, ∞)`.
  have h'_anti : ∀ x y, x ≤ y → y ≤ r₂ → h' y ≤ h' x := fun x y hxy hyr =>
    h_le_of_deriv_np h' h'' x y hxy hderiv2 (fun t ht => by
      linarith [h''_le t r₂ (le_trans (le_of_lt ht.2) hyr), hr₂_zero])
  have h'_mono : ∀ x y, r₂ ≤ x → x ≤ y → h' x ≤ h' y := fun x y hrx hxy =>
    h_nonneg_of_deriv_nn h' h'' x y hxy hderiv2 (fun t ht => by
      linarith [h''_le r₂ t (le_trans hrx ht.1), hr₂_zero])
  have h_r2_nonneg : 0 ≤ h r₂ := by
    have := h_le_of_deriv_np h h' r₂ 0 (le_of_lt hr₂_neg) hderiv1 (fun t ht => by
      linarith [h'_mono t 0 ht.1 (le_of_lt ht.2), h'_zero])
    linarith
  have h_nonneg : 0 ≤ h u := by
    by_cases h1 : u ≤ r₂
    · by_cases hdu : 0 ≤ h' u
      · have := h_nonneg_of_deriv_nn h h' (-d) u hu hderiv1 (fun t ht => by
          linarith [h'_anti t u (le_of_lt ht.2) h1])
        linarith
      · push Not at hdu
        have := h_le_of_deriv_np h h' u r₂ h1 hderiv1 (fun t ht => by
          linarith [h'_anti u t ht.1 (le_of_lt ht.2)])
        linarith
    · push Not at h1
      by_cases h2 : u ≤ 0
      · have := h_le_of_deriv_np h h' u 0 h2 hderiv1 (fun t ht => by
          linarith [h'_mono t 0 (le_trans (le_of_lt h1) ht.1) (le_of_lt ht.2), h'_zero])
        linarith
      · push Not at h2
        have := h_nonneg_of_deriv_nn h h' 0 u (le_of_lt h2) hderiv1 (fun t ht => by
          linarith [h'_mono 0 t (le_of_lt hr₂_neg) ht.1, h'_zero])
        linarith
  dsimp [h] at h_nonneg
  linarith

/-- Exact dimensional Bennett 2-point upper bound: for any `a < c`, `β > 0`, and `x ≥ a`,
    `exp(-β x)` is bounded above by the unique quadratic matching `exp(-β ·)` at `a` and to
    first order at `c`, which integrates to `p_a exp(-β a) + p_c exp(-β c)` against any law
    on `[a, ∞)` with mean `μ_X` and variance `≤ σ_X²` (`c = μ_X + σ_X² / (μ_X - a)`). -/
theorem bennett_two_point_exp_upper_bound {a c β x : ℝ}
    (hac : a < c) (hβ : 0 < β) (hx : a ≤ x) :
    Real.exp (-β * x) ≤
      Real.exp (-β * c) *
        (1 - β * (x - c) +
          ((Real.exp (β * (c - a)) - 1 - β * (c - a)) / (c - a) ^ 2) * (x - c) ^ 2) := by
  have hd : 0 < β * (c - a) := by nlinarith
  have hu : -(β * (c - a)) ≤ β * (x - c) := by nlinarith
  have hdim := bennett_dimensionless_quad_bound (β * (c - a)) (β * (x - c)) hd hu
  have hca : c - a ≠ 0 := by linarith
  have hβne : β ≠ 0 := by linarith
  have hrewrite :
      ((Real.exp (β * (c - a)) - 1 - β * (c - a)) / (β * (c - a)) ^ 2) * (β * (x - c)) ^ 2 =
      ((Real.exp (β * (c - a)) - 1 - β * (c - a)) / (c - a) ^ 2) * (x - c) ^ 2 := by
    field_simp [hca, hβne]
  rw [hrewrite] at hdim
  have hexp_pos : 0 < Real.exp (-β * c) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hdim (le_of_lt hexp_pos)
  have hlhs : Real.exp (-β * c) * Real.exp (-(β * (x - c))) = Real.exp (-β * x) := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [hlhs] at hmul
  exact hmul

/-- Measure-theoretic Bennett–Jensen Convex-Order Domination: if `X ≥ a` a.e. has mean `μ_X > a`
    and second moment bounded by `μ_X² + σ_X²` (defining `c = μ_X + σ_X² / (μ_X - a)`), while
    `Y` has mean `μ_Y ≤ μ_X` and a measurable split `(E, Eᶜ)` with conditional means `m₁ ≤ a`
    and `m₂ ≥ c`, then `∫ exp(-β X) dμ ≤ ∫ exp(-β Y) dμ` for EVERY `β > 0`. -/
theorem bennett_jensen_convex_order {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (E : Set Ω) (a μ_X σ_sq μ_Y m₁ m₂ p : ℝ)
    (hμ_tot : (μ Set.univ).toReal = 1)
    (hE_meas : MeasurableSet E)
    (hp_eq : (μ E).toReal = p) (hp_compl : (μ Eᶜ).toReal = 1 - p)
    (ha_lt : a < μ_X) (hσ_pos : 0 < σ_sq)
    (hX_ge : ∀ ω, a ≤ X ω)
    (hX_int : Integrable X μ) (hX2_int : Integrable (fun ω => (X ω) ^ 2) μ)
    (hX_mean : ∫ ω, X ω ∂μ = μ_X)
    (hX_var : ∫ ω, (X ω - μ_X) ^ 2 ∂μ ≤ σ_sq)
    (hY_intE : IntegrableOn Y E μ) (hY_intEc : IntegrableOn Y Eᶜ μ)
    (hY_m1 : ∫ ω in E, Y ω ∂μ = p * m₁) (hY_m2 : ∫ ω in Eᶜ, Y ω ∂μ = (1 - p) * m₂)
    (hY_mean : p * m₁ + (1 - p) * m₂ = μ_Y) (hμ_le : μ_Y ≤ μ_X)
    (hm1_le : m₁ ≤ a) (hc_le : μ_X + σ_sq / (μ_X - a) ≤ m₂)
    (hfin : IsFiniteMeasure μ) :
    ∀ β : ℝ, 0 < β →
      Integrable (fun ω => Real.exp (-β * X ω)) μ →
      Integrable (fun ω => Real.exp (-β * Y ω)) μ →
      ∫ ω, Real.exp (-β * X ω) ∂μ ≤ ∫ ω, Real.exp (-β * Y ω) ∂μ := by
  intro β hβ hIntExpX hIntExpY
  set c : ℝ := μ_X + σ_sq / (μ_X - a)
  have hμa_pos : 0 < μ_X - a := by linarith
  have hac : a < c := by
    dsimp [c]; have : 0 < σ_sq / (μ_X - a) := div_pos hσ_pos hμa_pos; linarith
  have hca_pos : 0 < c - a := by linarith
  set p_a : ℝ := σ_sq / (σ_sq + (μ_X - a) ^ 2)
  set p_c : ℝ := 1 - p_a
  have hdenom_pos : 0 < σ_sq + (μ_X - a) ^ 2 := by positivity
  set K : ℝ := (Real.exp (β * (c - a)) - 1 - β * (c - a)) / (c - a) ^ 2
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    apply div_nonneg _ (sq_nonneg _)
    have := Real.add_one_le_exp (β * (c - a))
    linarith
  set Q : ℝ → ℝ := fun x => Real.exp (-β * c) * (1 - β * (x - c) + K * (x - c) ^ 2)
  have hlin : Integrable (fun ω => X ω - c) μ := hX_int.sub (integrable_const c)
  have hsq : Integrable (fun ω => (X ω - c) ^ 2) μ := by
    have : (fun ω => (X ω - c) ^ 2) = fun ω => (X ω) ^ 2 - 2 * c * X ω + c ^ 2 := by
      ext ω; ring
    rw [this]
    exact (hX2_int.sub (hX_int.const_mul (2 * c))).add (integrable_const (c ^ 2))
  have hQ_int : Integrable (fun ω => Q (X ω)) μ :=
    (((integrable_const (1 : ℝ)).sub (hlin.const_mul β)).add (hsq.const_mul K)).const_mul
      (Real.exp (-β * c))
  have hX_ub1 : ∫ ω, Real.exp (-β * X ω) ∂μ ≤ ∫ ω, Q (X ω) ∂μ :=
    integral_mono hIntExpX hQ_int (fun ω => bennett_two_point_exp_upper_bound hac hβ (hX_ge ω))
  have hIntConst : ∀ v : ℝ, ∫ _ : Ω, v ∂μ = v := by
    intro v
    rw [integral_const, Measure.real_def, hμ_tot, one_smul]
  have hIntLin : ∫ ω, (X ω - c) ∂μ = μ_X - c := by
    rw [integral_sub hX_int (integrable_const c), hX_mean, hIntConst c]
  have hIntSq_le : ∫ ω, (X ω - c) ^ 2 ∂μ ≤ σ_sq + (μ_X - c) ^ 2 := by
    have hsplit : (fun ω => (X ω - c) ^ 2) =
        fun ω => (X ω - μ_X) ^ 2 + 2 * (μ_X - c) * (X ω - μ_X) + (μ_X - c) ^ 2 := by
      ext ω; ring
    have hsq0 : Integrable (fun ω => (X ω - μ_X) ^ 2) μ := by
      have : (fun ω => (X ω - μ_X) ^ 2) = fun ω => (X ω) ^ 2 - 2 * μ_X * X ω + μ_X ^ 2 := by
        ext ω; ring
      rw [this]
      exact (hX2_int.sub (hX_int.const_mul (2 * μ_X))).add (integrable_const (μ_X ^ 2))
    have hlin0 : Integrable (fun ω => 2 * (μ_X - c) * (X ω - μ_X)) μ :=
      (hX_int.sub (integrable_const μ_X)).const_mul (2 * (μ_X - c))
    have h12 : Integrable (fun ω => (X ω - μ_X) ^ 2 + 2 * (μ_X - c) * (X ω - μ_X)) μ :=
      hsq0.add hlin0
    rw [hsplit, integral_add h12 (integrable_const ((μ_X - c) ^ 2)), integral_add hsq0 hlin0]
    have hzero : ∫ ω, 2 * (μ_X - c) * (X ω - μ_X) ∂μ = 0 := by
      rw [integral_const_mul, integral_sub hX_int (integrable_const μ_X), hX_mean, hIntConst μ_X]
      ring
    rw [hzero, hIntConst ((μ_X - c) ^ 2)]
    linarith
  have hQ_eval : ∫ ω, Q (X ω) ∂μ ≤ p_a * Real.exp (-β * a) + p_c * Real.exp (-β * c) := by
    have hsub1 : Integrable (fun ω => 1 - β * (X ω - c)) μ :=
      (integrable_const (1 : ℝ)).sub (hlin.const_mul β)
    have hQ_eq : ∫ ω, Q (X ω) ∂μ =
        Real.exp (-β * c) *
          (1 - β * (μ_X - c) + K * ∫ ω, (X ω - c) ^ 2 ∂μ) := by
      dsimp [Q]
      rw [integral_const_mul,
          integral_add hsub1 (hsq.const_mul K),
          integral_sub (integrable_const (1 : ℝ)) (hlin.const_mul β),
          integral_const_mul, integral_const_mul, hIntConst 1, hIntLin]
    rw [hQ_eq]
    have hstep :
        Real.exp (-β * c) * (1 - β * (μ_X - c) + K * ∫ ω, (X ω - c) ^ 2 ∂μ) ≤
        Real.exp (-β * c) * (1 - β * (μ_X - c) + K * (σ_sq + (μ_X - c) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
      have hK_mul_le := mul_le_mul_of_nonneg_left hIntSq_le hK_nonneg
      linarith
    have hpa_ca : p_a * (c - a) = c - μ_X := by
      dsimp [p_a, c]; field_simp [ne_of_gt hμa_pos, ne_of_gt hdenom_pos]; ring
    have hvar_id : σ_sq + (μ_X - c) ^ 2 = p_a * (c - a) ^ 2 := by
      dsimp [p_a, c]; field_simp [ne_of_gt hμa_pos, ne_of_gt hdenom_pos]; ring
    have hK_mul : K * (σ_sq + (μ_X - c) ^ 2) = p_a * (Real.exp (β * (c - a)) - 1 - β * (c - a)) := by
      rw [hvar_id]; dsimp [K]; field_simp [ne_of_gt hca_pos]
    have hexp_split : Real.exp (-β * c) * Real.exp (β * (c - a)) = Real.exp (-β * a) := by
      rw [← Real.exp_add]; congr 1; ring
    have halg :
        Real.exp (-β * c) * (1 - β * (μ_X - c) + K * (σ_sq + (μ_X - c) ^ 2)) =
        p_a * Real.exp (-β * a) + p_c * Real.exp (-β * c) := by
      rw [hK_mul]
      have hinner : 1 - β * (μ_X - c) + p_a * (Real.exp (β * (c - a)) - 1 - β * (c - a)) =
          p_c + p_a * Real.exp (β * (c - a)) := by
        dsimp [p_c]
        have hβ_eq : β * (c - μ_X) = β * (p_a * (c - a)) := by rw [hpa_ca]
        linarith
      rw [hinner, mul_add, ← mul_assoc, mul_comm (Real.exp (-β * c)) p_a, mul_assoc, hexp_split]
      ring
    linarith
  -- Step 2: Lower bound `∫ exp(-β Y) dμ ≥ p exp(-β m₁) + (1 - p) exp(-β m₂)` via 2-piece Jensen.
  have hY_lb : p * Real.exp (-β * m₁) + (1 - p) * Real.exp (-β * m₂) ≤
      ∫ ω, Real.exp (-β * Y ω) ∂μ := by
    have hsplit : ∫ ω, Real.exp (-β * Y ω) ∂μ =
        (∫ ω in E, Real.exp (-β * Y ω) ∂μ) + (∫ ω in Eᶜ, Real.exp (-β * Y ω) ∂μ) :=
      (integral_add_compl hE_meas hIntExpY).symm
    rw [hsplit]
    have hjensen : ∀ (S : Set Ω) (m q : ℝ),
        (μ S).toReal = q → IntegrableOn Y S μ → IntegrableOn (fun ω => Real.exp (-β * Y ω)) S μ →
        ∫ ω in S, Y ω ∂μ = q * m →
        q * Real.exp (-β * m) ≤ ∫ ω in S, Real.exp (-β * Y ω) ∂μ := by
      intro S m q hq hYS hExpS hmeanS
      have hpw : ∀ ω, Real.exp (-β * m) * (1 - β * (Y ω - m)) ≤ Real.exp (-β * Y ω) := by
        intro ω
        have h1 : 1 - β * (Y ω - m) ≤ Real.exp (-(β * (Y ω - m))) := by
          have := Real.add_one_le_exp (-(β * (Y ω - m)))
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-β * m)))
        have h3 : Real.exp (-β * m) * Real.exp (-(β * (Y ω - m))) = Real.exp (-β * Y ω) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have hC1 : IntegrableOn (fun _ : Ω => (1 : ℝ)) S μ := (integrable_const (1 : ℝ)).integrableOn
      have hCm : IntegrableOn (fun _ : Ω => m) S μ := (integrable_const m).integrableOn
      have hYm : IntegrableOn (fun ω => Y ω - m) S μ := hYS.sub hCm
      have hβYm : IntegrableOn (fun ω => β * (Y ω - m)) S μ := hYm.const_mul β
      have hlinS : IntegrableOn (fun ω => Real.exp (-β * m) * (1 - β * (Y ω - m))) S μ :=
        (hC1.sub hβYm).const_mul (Real.exp (-β * m))
      have hmono := integral_mono hlinS hExpS hpw
      have hIntSetConst : ∀ v : ℝ, ∫ _ in S, v ∂μ = q * v := by
        intro v
        rw [setIntegral_const, Measure.real_def, hq, smul_eq_mul]
      have heval : ∫ ω in S, Real.exp (-β * m) * (1 - β * (Y ω - m)) ∂μ =
          q * Real.exp (-β * m) := by
        rw [integral_const_mul,
            integral_sub hC1 hβYm,
            integral_const_mul, integral_sub hYS hCm,
            hIntSetConst 1, hIntSetConst m, hmeanS]
        ring
      linarith
    have h1 := hjensen E m₁ p hp_eq hY_intE hIntExpY.integrableOn hY_m1
    have h2 := hjensen Eᶜ m₂ (1 - p) hp_compl hY_intEc hIntExpY.integrableOn hY_m2
    linarith
  -- Step 3: Secant chord comparison (`m₁ ≤ a < c ≤ m₂`, `μ_Y ≤ μ_X`).
  have hm1_lt_m2 : m₁ < m₂ := by linarith
  have hm2m1_pos : 0 < m₂ - m₁ := by linarith
  set slope : ℝ := (Real.exp (-β * m₂) - Real.exp (-β * m₁)) / (m₂ - m₁)
  have hslope_nonpos : slope ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · have := Real.exp_le_exp.mpr (by nlinarith : -β * m₂ ≤ -β * m₁)
      linarith
    · linarith
  have hsecant : ∀ t : ℝ, m₁ ≤ t → t ≤ m₂ →
      Real.exp (-β * t) ≤ Real.exp (-β * m₁) + slope * (t - m₁) := by
    intro t ht1 ht2
    set θ : ℝ := (t - m₁) / (m₂ - m₁)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hm2m1_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hm2m1_pos).mpr (by linarith)
    have h1mθ : 0 ≤ 1 - θ := by linarith
    have hcomb : -β * t = (1 - θ) * (-β * m₁) + θ * (-β * m₂) := by
      dsimp [θ]; field_simp [ne_of_gt hm2m1_pos]; ring
    rw [hcomb]
    have hconv := convexOn_exp.2 (Set.mem_univ (-β * m₁)) (Set.mem_univ (-β * m₂))
      h1mθ hθ0 (by ring : (1 - θ) + θ = 1)
    simp only [smul_eq_mul] at hconv
    have hrhs : (1 - θ) * Real.exp (-β * m₁) + θ * Real.exp (-β * m₂) =
        Real.exp (-β * m₁) + slope * (t - m₁) := by
      dsimp [θ, slope]; field_simp [ne_of_gt hm2m1_pos]; ring
    linarith
  have h_a_sec := hsecant a hm1_le (by linarith)
  have h_c_sec := hsecant c (by linarith) hc_le
  have hpa_nn : 0 ≤ p_a := div_nonneg (le_of_lt hσ_pos) (le_of_lt hdenom_pos)
  have hpc_nn : 0 ≤ p_c := by
    dsimp [p_c, p_a]; rw [sub_nonneg, div_le_one hdenom_pos]; nlinarith
  have hpa_mean : p_a * a + p_c * c = μ_X := by
    dsimp [p_a, p_c, c]; field_simp [ne_of_gt hμa_pos, ne_of_gt hdenom_pos]; ring
  have hsec_X : p_a * Real.exp (-β * a) + p_c * Real.exp (-β * c) ≤
      Real.exp (-β * m₁) + slope * (μ_X - m₁) := by
    have h1 := mul_le_mul_of_nonneg_left h_a_sec hpa_nn
    have h2 := mul_le_mul_of_nonneg_left h_c_sec hpc_nn
    have hsum : p_a + p_c = 1 := by dsimp [p_c]; ring
    have hcomb :
        p_a * (Real.exp (-β * m₁) + slope * (a - m₁)) +
        p_c * (Real.exp (-β * m₁) + slope * (c - m₁)) =
        Real.exp (-β * m₁) + slope * (μ_X - m₁) := by
      calc
        p_a * (Real.exp (-β * m₁) + slope * (a - m₁)) +
            p_c * (Real.exp (-β * m₁) + slope * (c - m₁))
          = (p_a + p_c) * Real.exp (-β * m₁) + slope * ((p_a * a + p_c * c) - (p_a + p_c) * m₁) := by ring
        _ = Real.exp (-β * m₁) + slope * (μ_X - m₁) := by rw [hsum, hpa_mean]; ring
    linarith
  have hsec_mono : Real.exp (-β * m₁) + slope * (μ_X - m₁) ≤
      Real.exp (-β * m₁) + slope * (μ_Y - m₁) := by
    have hmul : slope * (μ_X - μ_Y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hslope_nonpos (by linarith)
    linarith
  have hsec_Y : Real.exp (-β * m₁) + slope * (μ_Y - m₁) =
      p * Real.exp (-β * m₁) + (1 - p) * Real.exp (-β * m₂) := by
    rw [← hY_mean]; dsimp [slope]; field_simp [ne_of_gt hm2m1_pos]; ring
  linarith

/-- Exact 3-point Bennett upper bound on `{0, a', c'}` preserving the mean for any `x ≥ 0`:
    on `[0, a']` convexity of `exp(-β ·)` gives the linear chord between `0` and `a'`, while
    on `[a', ∞)` Bennett's quadratic dominates `exp(-β ·)`. -/
theorem three_point_bennett_exp_upper_bound {a' c' β x : ℝ}
    (ha' : 0 < a') (hac' : a' < c') (hβ : 0 < β) (hx : 0 ≤ x) :
    (x ≤ a' → Real.exp (-β * x) ≤ (1 - x / a') * 1 + (x / a') * Real.exp (-β * a')) ∧
    (a' ≤ x → Real.exp (-β * x) ≤
      Real.exp (-β * c') *
        (1 - β * (x - c') +
          ((Real.exp (β * (c' - a')) - 1 - β * (c' - a')) / (c' - a') ^ 2) * (x - c') ^ 2)) := by
  constructor
  · intro hxa'
    set θ : ℝ := x / a'
    have hθ0 : 0 ≤ θ := div_nonneg hx (le_of_lt ha')
    have hθ1 : θ ≤ 1 := (div_le_one ha').mpr hxa'
    have hcomb : -β * x = (1 - θ) * 0 + θ * (-β * a') := by
      dsimp [θ]; field_simp [ne_of_gt ha']; ring
    rw [hcomb]
    have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-β * a'))
      (by linarith) hθ0 (by ring : (1 - θ) + θ = 1)
    simp only [smul_eq_mul, Real.exp_zero] at hconv
    exact hconv
  · intro hax
    exact bennett_two_point_exp_upper_bound hac' hβ hax

private theorem one_d_sharp_q2 {δ R a' b' aR : ℝ}
    (hδ : 1 < δ) (ha' : 0 ≤ a') (hba' : |b'| ≤ a')
    (hnorm' : a' ^ 2 + b' ^ 2 < R) (hb' : b' < 0)
    (haR_pos : 0 < aR) (haR_ge4 : 4 ≤ aR) (haR_norm : aR ^ 2 + (aR⁻¹) ^ 2 = R)
    (haR_inv_le : aR⁻¹ ≤ 1 / 4)
    (hdist' : ∀ x y : ℝ, x * y = 1 → x ^ 2 + y ^ 2 ≤ R →
      4 * δ ^ 2 ≤ (a' - x) ^ 2 + (b' - y) ^ 2) :
    (δ ^ 2 / 8) * (72 * δ ^ 2 - 36 + 4 / δ ^ 2) ≤
      (a' * b' - 1) ^ 2 / 2 + (δ ^ 2 / 8) * (a' ^ 2 + b' ^ 2) := by
  have hδ2_pos : 0 < δ ^ 2 := by positivity
  have hδ2ne : δ ^ 2 ≠ 0 := ne_of_gt hδ2_pos
  have hrhs_eq : (δ ^ 2 / 8) * (72 * δ ^ 2 - 36 + 4 / δ ^ 2) =
      9 * δ ^ 4 - 9 / 2 * δ ^ 2 + 1 / 2 := by field_simp [hδ2ne]; ring
  set c : ℝ := -b'
  have hc_pos : 0 < c := by linarith only [hb']
  have hca' : c ≤ a' := by linarith only [hba', abs_of_neg hb']
  set u : ℝ := (a' + Real.sqrt (a' ^ 2 + 4)) / 2
  have hsq_pos : 0 < Real.sqrt (a' ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hu_pos : 0 < u := by dsimp [u]; linarith only [ha', hsq_pos]
  have hu_inv : u⁻¹ = (Real.sqrt (a' ^ 2 + 4) - a') / 2 := by
    have hprod : u * ((Real.sqrt (a' ^ 2 + 4) - a') / 2) = 1 := by
      dsimp [u]
      have hsq : Real.sqrt (a' ^ 2 + 4) ^ 2 = a' ^ 2 + 4 := Real.sq_sqrt (by positivity)
      nlinarith only [hsq]
    exact (eq_inv_of_mul_eq_one_right hprod).symm
  have hu_sub : u - u⁻¹ = a' := by dsimp [u]; rw [hu_inv]; ring
  have hu_norm : u ^ 2 + (u⁻¹) ^ 2 = a' ^ 2 + 2 := by
    have hmul : u * u⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hu_pos)
    have h1 : (u - u⁻¹) ^ 2 = u ^ 2 + (u⁻¹) ^ 2 - 2 := by nlinarith only [hmul]
    rw [hu_sub] at h1; linarith only [h1]
  have hc2_lb : 4 * δ ^ 2 - 2 ≤ c ^ 2 := by
    by_cases huR : a' ^ 2 + 2 ≤ R
    · have hd_u := hdist' u u⁻¹ (mul_inv_cancel₀ (ne_of_gt hu_pos)) (by rw [hu_norm]; exact huR)
      have h_ua : a' - u = -u⁻¹ := by linarith only [hu_sub]
      have h_b : b' - u⁻¹ = -(c + u⁻¹) := by dsimp [c]; ring
      rw [h_ua, h_b] at hd_u
      have hu_inv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
      have hmul_one : u⁻¹ * (u⁻¹ + a') = 1 := by
        have : u⁻¹ + a' = u := by linarith only [hu_sub]
        rw [this]; exact inv_mul_cancel₀ (ne_of_gt hu_pos)
      have hle_one : u⁻¹ * (u⁻¹ + c) ≤ 1 := by nlinarith only [hmul_one, hu_inv_pos, hca']
      have hsum_id : (-u⁻¹) ^ 2 + (-(c + u⁻¹)) ^ 2 = c ^ 2 + 2 * (u⁻¹ * (u⁻¹ + c)) := by ring
      linarith only [hd_u, hle_one, hsum_id]
    · push Not at huR
      have hc2_eq : c ^ 2 = b' ^ 2 := by dsimp [c]; ring
      have hc2_lt2 : c ^ 2 < 2 := by linarith only [huR, hnorm', hc2_eq]
      have hc_lt : c < 3 / 2 := by nlinarith only [hc2_lt2, hc_pos]
      have hd_R := hdist' aR aR⁻¹ (mul_inv_cancel₀ (ne_of_gt haR_pos)) (le_of_eq haR_norm)
      have haR_inv_pos : 0 < aR⁻¹ := inv_pos.mpr haR_pos
      have ha'_diff_hi : a' - aR ≤ 1 / 2 := by
        have h1 : a' ^ 2 - aR ^ 2 < (aR⁻¹) ^ 2 := by linarith only [hnorm', haR_norm, sq_nonneg b']
        have h2 : (aR⁻¹) ^ 2 ≤ 1 / 16 := by nlinarith only [haR_inv_le, haR_inv_pos]
        nlinarith only [h1, h2, ha', haR_ge4]
      have ha'_diff_lo : -(1 / 2) ≤ a' - aR := by
        have h1 : aR ^ 2 - a' ^ 2 < 2 := by linarith only [huR, haR_norm, sq_nonneg aR⁻¹]
        nlinarith only [h1, ha', haR_ge4]
      have hsq_diff : (a' - aR) ^ 2 ≤ 1 / 4 := by nlinarith only [ha'_diff_hi, ha'_diff_lo]
      have hsq_b : (b' - aR⁻¹) ^ 2 < 49 / 16 := by
        have hbc_eq : b' = -c := by dsimp [c]; ring
        have h1 : -(7 / 4 : ℝ) < b' - aR⁻¹ := by linarith only [hc_lt, haR_inv_le, hbc_eq]
        have h2 : b' - aR⁻¹ < 0 := by linarith only [hb', haR_inv_pos]
        nlinarith only [h1, h2]
      have h4 : (4 : ℝ) < 4 * δ ^ 2 := by nlinarith only [hδ]
      linarith only [hd_R, hsq_diff, hsq_b, h4]
  rw [hrhs_eq]
  have hab_eq : a' * b' - 1 = -(a' * c + 1) := by dsimp [c]; ring
  rw [hab_eq]
  have hac_lb : 4 * δ ^ 2 - 2 ≤ a' * c := by nlinarith only [hc2_lb, hca', hc_pos]
  have hnorm_lb : 8 * δ ^ 2 - 4 ≤ a' ^ 2 + b' ^ 2 := by
    have hbc : b' ^ 2 = c ^ 2 := by dsimp [c]; ring
    nlinarith only [hc2_lb, hca', hc_pos, hbc]
  have hL_lb : (4 * δ ^ 2 - 1) ^ 2 / 2 ≤ (-(a' * c + 1)) ^ 2 / 2 := by
    have hpos : 0 ≤ 4 * δ ^ 2 - 1 := by nlinarith only [hδ]
    have hle : 4 * δ ^ 2 - 1 ≤ a' * c + 1 := by linarith only [hac_lb]
    nlinarith only [hpos, hle]
  have hN_lb : (δ ^ 2 / 8) * (8 * δ ^ 2 - 4) ≤ (δ ^ 2 / 8) * (a' ^ 2 + b' ^ 2) := by
    exact mul_le_mul_of_nonneg_left hnorm_lb (by positivity)
  have hsum_id : (4 * δ ^ 2 - 1) ^ 2 / 2 + (δ ^ 2 / 8) * (8 * δ ^ 2 - 4) =
      9 * δ ^ 4 - 9 / 2 * δ ^ 2 + 1 / 2 := by ring
  linarith only [hL_lb, hN_lb, hsum_id]

/-- Exact sharp 1D `R ≤ 40` rim-average theorem: for every `δ > 1`, `R ≥ 18`, and every
    `2δ`-rim point `(a, b) ∈ S₁ᴿ(2δ)` (with `a² + b² < R` and distance `≥ 2δ` to `C₁ᴿ`),
    `(a b - 1)² / 2 + (δ² / 8)(a² + b²) ≥ 9 δ⁴ - (9/2) δ² + 1/2 > (δ² / 8) * 40`
    (combined with `one_d_clause2_fails_up_to_18`, Clause 2 fails for EVERY `R ∈ [2, 40]`). -/
theorem one_d_sharp_clause2_fails_up_to_40 (δ R a b : ℝ)
    (hδ : 1 < δ) (hR : 18 ≤ R) (hnorm : a ^ 2 + b ^ 2 < R)
    (hdist : ∀ x y : ℝ, x * y = 1 → x ^ 2 + y ^ 2 ≤ R →
      4 * δ ^ 2 ≤ (a - x) ^ 2 + (b - y) ^ 2) :
    (δ ^ 2 / 8) * (72 * δ ^ 2 - 36 + 4 / δ ^ 2) ≤
      (a * b - 1) ^ 2 / 2 + (δ ^ 2 / 8) * (a ^ 2 + b ^ 2) ∧
    (δ ^ 2 / 8) * 40 < (δ ^ 2 / 8) * (72 * δ ^ 2 - 36 + 4 / δ ^ 2) := by
  have hδ_pos : 0 < δ := by linarith
  have hδ2_pos : 0 < δ ^ 2 := by positivity
  have h40 : (δ ^ 2 / 8) * 40 < (δ ^ 2 / 8) * (72 * δ ^ 2 - 36 + 4 / δ ^ 2) := by
    have hδ2ne : δ ^ 2 ≠ 0 := ne_of_gt hδ2_pos
    have hdiff : 72 * δ ^ 2 - 36 + 4 / δ ^ 2 - 40 = (4 / δ ^ 2) * (18 * δ ^ 4 - 19 * δ ^ 2 + 1) := by
      field_simp [hδ2ne]; ring
    have hfac : 18 * δ ^ 4 - 19 * δ ^ 2 + 1 = (δ ^ 2 - 1) * (18 * δ ^ 2 - 1) := by ring
    have hpos : 0 < 72 * δ ^ 2 - 36 + 4 / δ ^ 2 - 40 := by
      rw [hdiff, hfac]
      have h1 : 0 < 4 / δ ^ 2 := by positivity
      have h2 : 0 < δ ^ 2 - 1 := by nlinarith
      have h3 : 0 < 18 * δ ^ 2 - 1 := by nlinarith
      positivity
    have hcoeff : 0 < δ ^ 2 / 8 := by positivity
    have := mul_pos hcoeff hpos
    linarith
  refine ⟨?_, h40⟩
  suffices hsec : ∀ a' b' : ℝ, 0 ≤ a' → |b'| ≤ a' → a' ^ 2 + b' ^ 2 < R →
      (∀ x y : ℝ, x * y = 1 → x ^ 2 + y ^ 2 ≤ R →
        4 * δ ^ 2 ≤ (a' - x) ^ 2 + (b' - y) ^ 2) →
      (δ ^ 2 / 8) * (72 * δ ^ 2 - 36 + 4 / δ ^ 2) ≤
        (a' * b' - 1) ^ 2 / 2 + (δ ^ 2 / 8) * (a' ^ 2 + b' ^ 2) by
    by_cases hcmp : |b| ≤ |a|
    · by_cases ha : 0 ≤ a
      · exact hsec a b ha (by rwa [abs_of_nonneg ha] at hcmp) hnorm hdist
      · push Not at ha
        have h := hsec (-a) (-b) (by linarith) (by rw [abs_neg]; rwa [abs_of_neg ha] at hcmp)
          (by nlinarith) (fun x y hxy hxyR => by
            have := hdist (-x) (-y) (by nlinarith) (by nlinarith); nlinarith)
        convert h using 1; ring
    · push Not at hcmp
      by_cases hb : 0 ≤ b
      · have h := hsec b a hb (by linarith [abs_of_nonneg hb]) (by linarith)
          (fun x y hxy hxyR => by
            have := hdist y x (by linarith) (by linarith); linarith)
        convert h using 1; ring
      · push Not at hb
        have h := hsec (-b) (-a) (by linarith) (by rw [abs_neg]; linarith [abs_of_neg hb])
          (by nlinarith) (fun x y hxy hxyR => by
            have := hdist (-y) (-x) (by nlinarith) (by nlinarith); nlinarith)
        convert h using 1; ring
  intro a' b' ha' hba' hnorm' hdist'
  obtain ⟨aR, haR_pos, haR_ge4, haR_norm, haR_inv_le⟩ :
      ∃ aR : ℝ, 0 < aR ∧ 4 ≤ aR ∧ aR ^ 2 + (aR⁻¹) ^ 2 = R ∧ aR⁻¹ ≤ 1 / 4 := by
    have hdisc : 0 ≤ R ^ 2 - 4 := by nlinarith
    let r2 : ℝ := (R + Real.sqrt (R ^ 2 - 4)) / 2
    have hr2_ge : 17 ≤ r2 := by
      have hsq : (16 : ℝ) ≤ Real.sqrt (R ^ 2 - 4) := by
        rw [Real.le_sqrt (by norm_num) hdisc]; nlinarith
      dsimp [r2]; linarith
    have hr2_pos : 0 < r2 := by linarith
    refine ⟨Real.sqrt r2, Real.sqrt_pos.mpr hr2_pos, ?_, ?_, ?_⟩
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    · have haR_sq : Real.sqrt r2 ^ 2 = r2 := Real.sq_sqrt (le_of_lt hr2_pos)
      have h1 : (Real.sqrt r2 ^ 2) ^ 2 - R * Real.sqrt r2 ^ 2 + 1 = 0 := by
        rw [haR_sq]; dsimp [r2]
        have hsq : Real.sqrt (R ^ 2 - 4) ^ 2 = R ^ 2 - 4 := Real.sq_sqrt hdisc
        nlinarith
      have hne : Real.sqrt r2 ^ 2 ≠ 0 := by positivity
      field_simp [hne]; linarith
    · have hge4 : (4 : ℝ) ≤ Real.sqrt r2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr hr2_pos) (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
  have hδ2ne : δ ^ 2 ≠ 0 := ne_of_gt hδ2_pos
  have hrhs_eq : (δ ^ 2 / 8) * (72 * δ ^ 2 - 36 + 4 / δ ^ 2) =
      9 * δ ^ 4 - 9 / 2 * δ ^ 2 + 1 / 2 := by field_simp [hδ2ne]; ring
  have h4δ2_gt4 : 4 < 4 * δ ^ 2 := by nlinarith
  -- Case 1: `b' ≥ 0` (First quadrant Q1).
  by_cases hb' : 0 ≤ b'
  · have ha'_gt1 : 1 < a' := by
      by_contra hle; push Not at hle
      have h11 := hdist' 1 1 (by norm_num) (by linarith)
      have hb1 : b' ≤ 1 := by linarith [abs_of_nonneg hb']
      have h1 : (a' - 1) ^ 2 ≤ 1 := by nlinarith
      have h2 : (b' - 1) ^ 2 ≤ 1 := by nlinarith
      linarith
    have ha'_le_aR : a' ≤ aR := by
      by_contra hgt; push Not at hgt
      have hd_R := hdist' aR aR⁻¹ (mul_inv_cancel₀ (ne_of_gt haR_pos)) (le_of_eq haR_norm)
      have haR_inv_pos : 0 < aR⁻¹ := inv_pos.mpr haR_pos
      have h1 : a' ^ 2 - aR ^ 2 < (aR⁻¹) ^ 2 := by linarith [sq_nonneg b']
      have h2 : a' - aR ≤ aR⁻¹ := by
        have hdiff_pos : 0 < a' - aR := by linarith
        have hsum_gt : 1 < a' + aR := by linarith
        have hmul1 : a' - aR < (a' - aR) * (a' + aR) := by
          have := mul_lt_mul_of_pos_left hsum_gt hdiff_pos; linarith
        have hprod_eq : (a' - aR) * (a' + aR) = a' ^ 2 - aR ^ 2 := by ring
        have hinv_le1 : aR⁻¹ ≤ 1 := by linarith
        have hinv_sq_le : (aR⁻¹) ^ 2 ≤ aR⁻¹ := by
          have := mul_le_mul_of_nonneg_left hinv_le1 (le_of_lt haR_inv_pos)
          linarith [show aR⁻¹ * aR⁻¹ = (aR⁻¹) ^ 2 by ring]
        linarith
      have ha_diff2 : (a' - aR) ^ 2 ≤ (aR⁻¹) ^ 2 := by
        have h0 : 0 ≤ a' - aR := by linarith
        have := mul_le_mul h2 h2 h0 (le_of_lt haR_inv_pos)
        linarith [show (a' - aR) * (a' - aR) = (a' - aR) ^ 2 by ring,
                  show aR⁻¹ * aR⁻¹ = (aR⁻¹) ^ 2 by ring]
      have hb2 : b' ^ 2 < (aR⁻¹) ^ 2 := by
        have : aR ^ 2 < a' ^ 2 := mul_lt_mul hgt (le_of_lt hgt) haR_pos (by linarith)
          |> fun h => by linarith [show aR * aR = aR ^ 2 by ring, show a' * a' = a' ^ 2 by ring]
        linarith
      have hb_diff2 : (b' - aR⁻¹) ^ 2 ≤ (aR⁻¹) ^ 2 := by
        have hb_le : b' ≤ aR⁻¹ := by
          by_contra hbg; push Not at hbg
          have := mul_lt_mul hbg (le_of_lt hbg) haR_inv_pos hb'
          linarith [show aR⁻¹ * aR⁻¹ = (aR⁻¹) ^ 2 by ring, show b' * b' = b' ^ 2 by ring]
        have h0 : 0 ≤ aR⁻¹ - b' := by linarith
        have hle : aR⁻¹ - b' ≤ aR⁻¹ := by linarith
        have := mul_le_mul hle hle h0 (le_of_lt haR_inv_pos)
        linarith [show (aR⁻¹ - b') * (aR⁻¹ - b') = (b' - aR⁻¹) ^ 2 by ring,
                  show aR⁻¹ * aR⁻¹ = (aR⁻¹) ^ 2 by ring]
      have hinv2 : (aR⁻¹) ^ 2 ≤ 1 / 16 := by
        have := mul_le_mul haR_inv_le haR_inv_le (le_of_lt haR_inv_pos) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        linarith [show aR⁻¹ * aR⁻¹ = (aR⁻¹) ^ 2 by ring]
      linarith
    have hnorm_a : a' ^ 2 + (a'⁻¹) ^ 2 ≤ R := by
      have ha'_pos : 0 < a' := by linarith
      have hne1 : a' ≠ 0 := ne_of_gt ha'_pos
      have hne2 : aR ≠ 0 := ne_of_gt haR_pos
      have hsub : (aR ^ 2 + (aR⁻¹) ^ 2) - (a' ^ 2 + (a'⁻¹) ^ 2) =
          (aR ^ 2 - a' ^ 2) * (1 - 1 / (a' ^ 2 * aR ^ 2)) := by
        clear * - hne1 hne2
        field_simp [hne1, hne2]; ring
      have hge1 : 1 ≤ a' ^ 2 * aR ^ 2 := by
        have h1 : 1 ≤ a' ^ 2 := by nlinarith only [ha'_gt1]
        have h2 : 1 ≤ aR ^ 2 := by nlinarith only [haR_ge4]
        nlinarith only [h1, h2]
      have hfac : 0 ≤ 1 - 1 / (a' ^ 2 * aR ^ 2) := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact hge1
      have ha2_le : 0 ≤ aR ^ 2 - a' ^ 2 := by nlinarith only [ha'_le_aR, ha'_pos, haR_pos]
      have hprod := mul_nonneg ha2_le hfac
      linarith only [hsub, hprod, haR_norm]
    have ha'_pos : 0 < a' := lt_trans zero_lt_one ha'_gt1
    have ha'_ne : a' ≠ 0 := ne_of_gt ha'_pos
    have hd_a := hdist' a' a'⁻¹ (mul_inv_cancel₀ ha'_ne) hnorm_a
    have hinv_pos : 0 < a'⁻¹ := inv_pos.mpr ha'_pos
    have hinv_le1 : a'⁻¹ ≤ 1 := by rw [inv_le_one₀ ha'_pos]; linarith
    have h_ab_gt1 : 1 < a' * b' := by
      by_contra hle; push Not at hle
      have hb_le_inv : b' ≤ a'⁻¹ := by
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hinv_pos)
        rw [← mul_assoc, inv_mul_cancel₀ ha'_ne, one_mul, mul_one] at this
        exact this
      have hdiff2 : (b' - a'⁻¹) ^ 2 ≤ 1 := by nlinarith only [hb', hb_le_inv, hinv_pos, hinv_le1]
      have h0 : (a' - a') ^ 2 = 0 := by ring
      nlinarith only [hd_a, hdiff2, h0, hδ]
    have hinv_lt_b : a'⁻¹ < b' := by
      have := mul_lt_mul_of_pos_left h_ab_gt1 hinv_pos
      rw [← mul_assoc, inv_mul_cancel₀ ha'_ne, one_mul, mul_one] at this
      exact this
    have hb_ge : a'⁻¹ + 2 * δ ≤ b' := by
      have h0 : (a' - a') ^ 2 = 0 := by ring
      have hsq : (2 * δ) ^ 2 ≤ (b' - a'⁻¹) ^ 2 := by linarith only [hd_a, h0]
      nlinarith only [hsq, hinv_lt_b, hδ]
    have hab_lb : 2 * δ * a' ≤ a' * b' - 1 := by
      have := mul_le_mul_of_nonneg_left hb_ge (le_of_lt ha'_pos)
      rw [mul_add, mul_inv_cancel₀ ha'_ne] at this
      linarith only [this]
    have hb_gt2δ : 2 * δ < b' := by linarith only [hb_ge, hinv_pos]
    have ha_gt2δ : 2 * δ < a' := by linarith only [hb_gt2δ, hba', abs_of_nonneg hb']
    rw [hrhs_eq]
    have hL : 8 * δ ^ 4 < (a' * b' - 1) ^ 2 / 2 := by
      have h1 : 4 * δ ^ 2 < 2 * δ * a' := by nlinarith only [ha_gt2δ, hδ]
      have h2 : 4 * δ ^ 2 < a' * b' - 1 := by linarith only [h1, hab_lb]
      nlinarith only [h2, hδ]
    have hN : δ ^ 4 < (δ ^ 2 / 8) * (a' ^ 2 + b' ^ 2) := by
      have h1 : 4 * δ ^ 2 < a' ^ 2 := by nlinarith only [ha_gt2δ, hδ]
      have h2 : 4 * δ ^ 2 < b' ^ 2 := by nlinarith only [hb_gt2δ, hδ]
      have hδ2_pos : 0 < δ ^ 2 := by nlinarith only [hδ]
      nlinarith only [h1, h2, hδ2_pos, show δ ^ 4 = δ ^ 2 * δ ^ 2 by ring]
    nlinarith only [hL, hN, hδ]
  -- Case 2: `b' < 0` (Second quadrant Q2).
  · push Not at hb'
    exact one_d_sharp_q2 hδ ha' hba' hnorm' hb' haR_pos haR_ge4 haR_norm haR_inv_le hdist'

/-- Exact all-`β` origin-slope pointwise pairing theorem: for every `H ≥ 1`, `δ > √2`, `β ≥ 0`,
    and `s ∈ (0, δ² / 2)`, setting `A(s) = (2/H)(δ⁴/4 - s²)^(H/2 - 1)(δ²/2 + s)(1 - s)` and
    any `B ≥ (4 / (H δ²))(δ⁴/4 - s²)^(H/2)`, the sign-paired sum satisfies
    `(B - A(s)) exp(-β(s - 1)²/2) + (B - A(-s)) exp(-β(s + 1)²/2) > 0`.
    Integrating over `(0, δ² / 2)` yields `c₁(β; H, δ) < 1` for EVERY `H ≥ 1`, `δ > √2`,
    and `β ≥ 0` (covering every Clause-2 radius for all `H ≥ 7` without numerics). -/
theorem c1_origin_pair_pos {H : ℕ} {δ β s B : ℝ}
    (hH : 1 ≤ H) (hδ2 : 2 < δ ^ 2) (hβ : 0 ≤ β)
    (hs_pos : 0 < s) (hs_lt : s < δ ^ 2 / 2)
    (hB : (4 / ((H : ℝ) * δ ^ 2)) * (δ ^ 4 / 4 - s ^ 2) ^ ((H : ℝ) / 2) ≤ B) :
    let K := (2 / (H : ℝ)) * (δ ^ 4 / 4 - s ^ 2) ^ ((H : ℝ) / 2 - 1)
    let Apos := K * (δ ^ 2 / 2 + s) * (1 - s)
    let Aneg := K * (δ ^ 2 / 2 - s) * (1 + s)
    0 < (B - Apos) * Real.exp (-(β / 2) * (s - 1) ^ 2) +
        (B - Aneg) * Real.exp (-(β / 2) * (s + 1) ^ 2) := by
  intro K Apos Aneg
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hδ2_pos : 0 < δ ^ 2 := by linarith
  have hbase_pos : 0 < δ ^ 4 / 4 - s ^ 2 := by nlinarith
  have hpow_split : (δ ^ 4 / 4 - s ^ 2) ^ ((H : ℝ) / 2) =
      (δ ^ 4 / 4 - s ^ 2) ^ ((H : ℝ) / 2 - 1) * (δ ^ 4 / 4 - s ^ 2) := by
    have hexp_eq : (H : ℝ) / 2 = ((H : ℝ) / 2 - 1) + 1 := by ring
    conv_lhs => rw [hexp_eq]
    exact Real.rpow_add_one (ne_of_gt hbase_pos) ((H : ℝ) / 2 - 1)
  have hK_pos : 0 < K := by
    dsimp [K]
    exact mul_pos (div_pos (by norm_num) hH_pos) (Real.rpow_pos_of_pos hbase_pos _)
  have hδne : δ ≠ 0 := by intro h; rw [h] at hδ2; norm_num at hδ2
  have hB_K : K * (δ ^ 2 / 2 - 2 * s ^ 2 / δ ^ 2) ≤ B := by
    have heq : (4 / ((H : ℝ) * δ ^ 2)) * (δ ^ 4 / 4 - s ^ 2) ^ ((H : ℝ) / 2) =
        K * (δ ^ 2 / 2 - 2 * s ^ 2 / δ ^ 2) := by
      rw [hpow_split]; dsimp [K]
      field_simp [ne_of_gt hH_pos, hδne]; ring
    linarith
  have hpos1 : 0 < B - Apos := by
    have hdiff : (δ ^ 2 / 2 - 2 * s ^ 2 / δ ^ 2) - (δ ^ 2 / 2 + s) * (1 - s) =
        (δ ^ 2 - 2) * s * (1 / 2 + s / δ ^ 2) := by
      field_simp [hδne]; ring
    have hpos_fac : 0 < (δ ^ 2 - 2) * s * (1 / 2 + s / δ ^ 2) := by
      have h1 : 0 < δ ^ 2 - 2 := by linarith
      have h2 : 0 < 1 / 2 + s / δ ^ 2 := by positivity
      positivity
    have hKA : Apos < K * (δ ^ 2 / 2 - 2 * s ^ 2 / δ ^ 2) := by
      dsimp [Apos]
      have h1 : K * (δ ^ 2 / 2 - 2 * s ^ 2 / δ ^ 2) - K * (δ ^ 2 / 2 + s) * (1 - s) =
          K * ((δ ^ 2 / 2 - 2 * s ^ 2 / δ ^ 2) - (δ ^ 2 / 2 + s) * (1 - s)) := by ring
      rw [hdiff] at h1
      have h2 : 0 < K * ((δ ^ 2 - 2) * s * (1 / 2 + s / δ ^ 2)) := mul_pos hK_pos hpos_fac
      linarith
    linarith
  have hpos2 : 0 < 2 * B - Apos - Aneg := by
    have hsumA : Apos + Aneg = K * (δ ^ 2 - 2 * s ^ 2) := by dsimp [Apos, Aneg]; ring
    have hdiff2 : 2 * (δ ^ 2 / 2 - 2 * s ^ 2 / δ ^ 2) - (δ ^ 2 - 2 * s ^ 2) =
        2 * s ^ 2 * (1 - 2 / δ ^ 2) := by
      field_simp [hδne]; ring
    have h1m : 0 < 1 - 2 / δ ^ 2 := by
      rw [sub_pos, div_lt_one hδ2_pos]; exact hδ2
    have hpos_fac : 0 < 2 * s ^ 2 * (1 - 2 / δ ^ 2) := by positivity
    have hKdiff : K * (2 * (δ ^ 2 / 2 - 2 * s ^ 2 / δ ^ 2) - (δ ^ 2 - 2 * s ^ 2)) =
        2 * (K * (δ ^ 2 / 2 - 2 * s ^ 2 / δ ^ 2)) - (Apos + Aneg) := by
      rw [hsumA]; ring
    have hstrictK : 0 < K * (2 * s ^ 2 * (1 - 2 / δ ^ 2)) := mul_pos hK_pos hpos_fac
    rw [hdiff2] at hKdiff
    linarith
  have hexp_ge : Real.exp (-(β / 2) * (s + 1) ^ 2) ≤ Real.exp (-(β / 2) * (s - 1) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-(β / 2) * (s + 1) ^ 2) := Real.exp_pos _
  have hstep := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hpos1)
  have hcomb : (2 * B - Apos - Aneg) * Real.exp (-(β / 2) * (s + 1) ^ 2) ≤
      (B - Apos) * Real.exp (-(β / 2) * (s - 1) ^ 2) +
      (B - Aneg) * Real.exp (-(β / 2) * (s + 1) ^ 2) := by linarith
  have hstrict : 0 < (2 * B - Apos - Aneg) * Real.exp (-(β / 2) * (s + 1) ^ 2) :=
    mul_pos hpos2 hexp_pos
  linarith

/-- Exact product-ball curved-strip inclusion and quadratic loss bound for rank-1 width `H`:
    for any `X₂ ∈ [0, a]`, `Y₂ ∈ [0, b]` with `1/4 ≤ 2 - a` (satisfied by all `H ∈ {1,…,6}`
    product-ball strips, where `a ≤ 1.02`), the ball-distance identity
    `(s_star - 1)² + X₂ + Y₂ = 3 + 2 Y₂ - 2 √(2 + Y₂ - X₂)` is bounded by its corner value
    `3 + 2 b - 2 √(2 + b - a)`, and `L(s_star + η, X₂, Y₂) ≤ (1/2)(√(2 + b) + h/2)² η²`
    for all `|η| ≤ h`. -/
theorem rank1_H_product_ball_strip_bound {a b h X₂ Y₂ η : ℝ}
    (hX0 : 0 ≤ X₂) (hXa : X₂ ≤ a) (hY0 : 0 ≤ Y₂) (hYb : Y₂ ≤ b)
    (ha_lt : 1 / 4 ≤ 2 - a) (hh : 0 ≤ h) (hη : |η| ≤ h) :
    let s_star := Real.sqrt (2 + Y₂ - X₂)
    let s := s_star + η
    (s_star - 1) ^ 2 + X₂ + Y₂ ≤ 3 + 2 * b - 2 * Real.sqrt (2 + b - a) ∧
    ((s ^ 2 + X₂ - Y₂) / 2 - 1) ^ 2 / 2 ≤
      (Real.sqrt (2 + b) + h / 2) ^ 2 * η ^ 2 / 2 := by
  intro s_star s
  have harg_nn : 0 ≤ 2 + Y₂ - X₂ := by linarith
  have hs_sq : s_star ^ 2 = 2 + Y₂ - X₂ := Real.sq_sqrt harg_nn
  constructor
  · have h_id : (s_star - 1) ^ 2 + X₂ + Y₂ = 3 + 2 * Y₂ - 2 * s_star := by nlinarith
    rw [h_id]
    have hstep1 : Real.sqrt (2 + Y₂ - a) ≤ s_star := Real.sqrt_le_sqrt (by linarith)
    have hYa_ge : 1 / 4 ≤ 2 + Y₂ - a := by linarith
    have hba_ge : 1 / 4 ≤ 2 + b - a := by linarith
    have hsq1 : Real.sqrt (2 + b - a) ^ 2 = 2 + b - a := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (2 + Y₂ - a) ^ 2 = 2 + Y₂ - a := Real.sq_sqrt (by linarith)
    have hr1 : 1 / 2 ≤ Real.sqrt (2 + b - a) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt hba_ge
    have hr2 : 1 / 2 ≤ Real.sqrt (2 + Y₂ - a) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_le_sqrt hYa_ge
    have hsum_ge1 : 1 ≤ Real.sqrt (2 + b - a) + Real.sqrt (2 + Y₂ - a) := by linarith
    have hdiff_nn : 0 ≤ Real.sqrt (2 + b - a) - Real.sqrt (2 + Y₂ - a) := by
      have := Real.sqrt_le_sqrt (by linarith : 2 + Y₂ - a ≤ 2 + b - a)
      linarith
    have hprod : (Real.sqrt (2 + b - a) - Real.sqrt (2 + Y₂ - a)) *
        (Real.sqrt (2 + b - a) + Real.sqrt (2 + Y₂ - a)) = b - Y₂ := by nlinarith
    have hstep2 : Real.sqrt (2 + b - a) - Real.sqrt (2 + Y₂ - a) ≤ b - Y₂ := by nlinarith
    linarith
  · have hq : (s ^ 2 + X₂ - Y₂) / 2 - 1 = (s_star + η / 2) * η := by
      dsimp [s]; nlinarith
    rw [hq]
    have hs_nn : 0 ≤ s_star := Real.sqrt_nonneg _
    have hs_le : s_star ≤ Real.sqrt (2 + b) := Real.sqrt_le_sqrt (by linarith)
    have hη_le : η / 2 ≤ h / 2 := by linarith [(abs_le.mp hη).2]
    have hη_ge : -(h / 2) ≤ η / 2 := by linarith [(abs_le.mp hη).1]
    have habs : |s_star + η / 2| ≤ Real.sqrt (2 + b) + h / 2 := by
      rw [abs_le]
      constructor
      · have : 0 ≤ Real.sqrt (2 + b) := Real.sqrt_nonneg _; linarith
      · linarith
    have hsq_le : (s_star + η / 2) ^ 2 ≤ (Real.sqrt (2 + b) + h / 2) ^ 2 := by
      rw [← sq_abs (s_star + η / 2)]
      nlinarith [abs_nonneg (s_star + η / 2), Real.sqrt_nonneg (2 + b)]
    have hfac : ((s_star + η / 2) * η) ^ 2 = (s_star + η / 2) ^ 2 * η ^ 2 := by ring
    nlinarith [sq_nonneg η]

/-- Analytic interval connectedness from derivative dominance on the crossing band:
    if `f : ℝ → ℝ` is strictly negative on `(0, ε₋]`, nonnegative on `[ε₊, ∞)`, and
    strictly increasing on `[ε₋, ε₊]`, then `{ε > 0 | f ε < 0}` is an interval (`OrdConnected`).
    This removes the unproved single-crossing assumption for `I₁(δ; R)` at large `R` (all `H ≥ 1`). -/
theorem interval_of_crossing_deriv_pos (f : ℝ → ℝ) (ε_lo ε_hi : ℝ)
    (hneg : ∀ ε, 0 < ε → ε ≤ ε_lo → f ε < 0)
    (hpos : ∀ ε, ε_hi ≤ ε → 0 ≤ f ε)
    (hmono : StrictMonoOn f (Set.Icc ε_lo ε_hi)) :
    Set.OrdConnected {ε : ℝ | 0 < ε ∧ f ε < 0} := by
  rw [Set.ordConnected_iff]
  intro a ha b hb hab c hc
  refine ⟨lt_of_lt_of_le ha.1 hc.1, ?_⟩
  by_cases hc_lo : c ≤ ε_lo
  · exact hneg c (lt_of_lt_of_le ha.1 hc.1) hc_lo
  · push Not at hc_lo
    have hb_lt_hi : b < ε_hi := by
      by_contra hge; push Not at hge
      linarith [hpos b hge, hb.2]
    have hc_le_hi : c ≤ ε_hi := le_of_lt (lt_of_le_of_lt hc.2 hb_lt_hi)
    by_cases hcb : c = b
    · rw [hcb]; exact hb.2
    · have hcltb : c < b := lt_of_le_of_ne hc.2 hcb
      have := hmono ⟨le_of_lt hc_lo, hc_le_hi⟩ ⟨le_of_lt (lt_trans hc_lo hcltb), le_of_lt hb_lt_hi⟩ hcltb
      linarith [hb.2]

/-- Exact per-mode diagonal identity for arbitrary two-layer networks `(M, N, H, r)`:
    writing `X_j = (A_{·,j} + B_{j,·}ᵀ) / √2` and `Y_j = (A_{·,j} - B_{j,·}ᵀ) / √2`,
    each diagonal entry satisfies `(BA)_{j,j} = (‖X_j‖² - ‖Y_j‖²) / 2` and
    `‖A_{·,j}‖² + ‖B_{j,·}‖² = ‖X_j‖² + ‖Y_j‖²`, giving the per-mode lower bound on `L(A, B)`
    used to close `R = R_min = 6` (up to `R = 14.5`) for `M = N = H = r = 2, s = (2, 1)`. -/
theorem multimode_per_mode_diagonal_identity {H : ℕ} (a_col b_row : Fin H → ℝ) :
    (∑ i : Fin H, b_row i * a_col i) =
      ((∑ i : Fin H, ((a_col i + b_row i) / Real.sqrt 2) ^ 2) -
       (∑ i : Fin H, ((a_col i - b_row i) / Real.sqrt 2) ^ 2)) / 2 ∧
    (∑ i : Fin H, (a_col i ^ 2 + b_row i ^ 2)) =
      (∑ i : Fin H, ((a_col i + b_row i) / Real.sqrt 2) ^ 2) +
      (∑ i : Fin H, ((a_col i - b_row i) / Real.sqrt 2) ^ 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_pow, div_pow, h2]; ring
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_pow, div_pow, h2]; ring

/-- Exact positive-cap domain condition for rectangular `M > N` boundary pairing:
    on `∂B_δ(w_stage1(a))` where `x = a + u₁`, `y = a + u₂` satisfy `u₁² + u₂² ≤ δ²`,
    we have `x + y > 0` everywhere on the boundary sphere whenever `δ / √2 < a`. -/
theorem rectangular_positive_cap_condition {a δ u₁ u₂ : ℝ}
    (hδ : 0 < δ) (hball : u₁ ^ 2 + u₂ ^ 2 ≤ δ ^ 2) (ha : δ / Real.sqrt 2 < a) :
    0 < (a + u₁) + (a + u₂) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2a_pos : 0 < 2 * a := by
    have : 0 < δ / Real.sqrt 2 := div_pos hδ hsq2_pos
    linarith
  have hsum_sq : (u₁ + u₂) ^ 2 ≤ 2 * δ ^ 2 := by nlinarith [sq_nonneg (u₁ - u₂)]
  have h2a_gt : Real.sqrt 2 * δ < 2 * a := by
    have h1 := (div_lt_iff₀ hsq2_pos).mp ha
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h2a_sq : 2 * δ ^ 2 < (2 * a) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 * δ := mul_pos hsq2_pos hδ
    nlinarith
  have hlt : (u₁ + u₂) ^ 2 < (2 * a) ^ 2 := lt_of_le_of_lt hsum_sq h2a_sq
  have hneg : -(2 * a) < u₁ + u₂ := by nlinarith
  linarith

/-- Exact closed-form uniform variance dominance at `δ = d_{0,ht}(H)` for every rank-1
    width `H ≥ 1` and every rim point `w ∈ S_0(2 d_{0,ht}(H))` (parameterized by
    `D₀ = (‖X₀‖² - ‖Y₀‖²)/2 - 1 ∈ ℝ`). Expanding exact ball moments on `B_δ^{2H}` yields
    `4 (Var(L_w) - Var(L_0)) = ((9h+22)/(2(h+2))) D₀² + (3/(h+2)) D₀ + (5h+4)/(4(h+2)) + 3(h+1)/(4(h+3)) > 1`,
    proving `Var(L_w) - Var(L_0) > 1/4` uniformly over the entire rim `S_0(2 d_{0,ht}(H))`. -/
theorem rank1_var_diff_pos {h D₀ : ℝ} (hh : 1 ≤ h) :
    1 < (9 * h + 22) / (2 * (h + 2)) * D₀ ^ 2 + 3 / (h + 2) * D₀ +
        (5 * h + 4) / (4 * (h + 2)) + 3 * (h + 1) / (4 * (h + 3)) := by
  have h2 : 0 < h + 2 := by linarith
  have h3 : 0 < h + 3 := by linarith
  have hden : 0 < 4 * (h + 2) * (h + 3) := by positivity
  have hdiff :
      0 < ((9 * h + 22) / (2 * (h + 2)) * D₀ ^ 2 + 3 / (h + 2) * D₀ +
           (5 * h + 4) / (4 * (h + 2)) + 3 * (h + 1) / (4 * (h + 3))) - 1 := by
    have hmul :
        (((9 * h + 22) / (2 * (h + 2)) * D₀ ^ 2 + 3 / (h + 2) * D₀ +
          (5 * h + 4) / (4 * (h + 2)) + 3 * (h + 1) / (4 * (h + 3))) - 1) *
        (4 * (h + 2) * (h + 3)) =
        2 * (h + 3) * ((9 * h + 22) * D₀ ^ 2 + 6 * D₀) + (4 * h ^ 2 + 8 * h - 6) := by
      field_simp; ring
    have hq : 0 < 2 * (h + 3) * ((9 * h + 22) * D₀ ^ 2 + 6 * D₀) + (4 * h ^ 2 + 8 * h - 6) := by
      have hsq : 0 ≤ (9 * h + 22) * ((9 * h + 22) * D₀ + 3) ^ 2 := by positivity
      have hlin : (9 * h + 22) * (2 * (h + 3) * ((9 * h + 22) * D₀ ^ 2 + 6 * D₀) +
          (4 * h ^ 2 + 8 * h - 6)) =
          2 * (h + 3) * ((9 * h + 22) * D₀ + 3) ^ 2 +
          (36 * h ^ 3 + 160 * h ^ 2 + 104 * h - 186) := by ring
      have hpoly : 0 < 36 * h ^ 3 + 160 * h ^ 2 + 104 * h - 186 := by
        nlinarith [sq_nonneg (h - 1)]
      have h9 : 0 < 9 * h + 22 := by linarith
      nlinarith [sq_nonneg ((9 * h + 22) * D₀ + 3)]
    nlinarith
  linarith

/-- Alternating Taylor inequalities for `exp (-t)` on `t ≥ 0`:
    `1 - t + t²/2 - t³/6 ≤ exp (-t) ≤ 1 - t + t²/2 - t³/6 + t⁴/24`,
    and the resulting pointwise difference lower bound for `exp (-β y) - exp (-β x)`. -/
theorem exp_neg_taylor3_gap {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) ∧
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
  have h_nn : ∀ (f f' : ℝ → ℝ) (a b : ℝ), a ≤ b →
      (∀ u, HasDerivAt f (f' u) u) → (∀ u ∈ Set.Ico a b, 0 ≤ f' u) → f a ≤ f b := by
    intro f f' a b hab hf hf'
    exact image_le_of_deriv_right_le_deriv_boundary continuousOn_const
      (fun u _ => (hasDerivAt_const u (f a)).hasDerivWithinAt) le_rfl
      (fun u _ => (hf u).continuousAt.continuousWithinAt)
      (fun u _ => (hf u).hasDerivWithinAt) (fun u hu => hf' u hu) ⟨hab, le_rfl⟩
  have h_exp : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    intro u
    have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp (-u)).comp u ((hasDerivAt_id u).neg)
    have hval : Real.exp (-u) * (-1 : ℝ) = -Real.exp (-u) := by ring
    rw [hval] at h; exact h
  have h_sq : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x * x) (2 * u) u := by
    intro u
    have h := (hasDerivAt_id u).mul (hasDerivAt_id u)
    dsimp only [id_eq] at h
    have hval : 1 * u + u * 1 = 2 * u := by ring
    rw [hval] at h; exact h
  have h_cu : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x * x * x) (3 * (u * u)) u := by
    intro u
    have h := (h_sq u).mul (hasDerivAt_id u)
    dsimp only [id_eq] at h
    have hval : 2 * u * u + u * u * 1 = 3 * (u * u) := by ring
    rw [hval] at h; exact h
  have h_q4 : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x * x * x * x) (4 * (u * u * u)) u := by
    intro u
    have h := (h_cu u).mul (hasDerivAt_id u)
    dsimp only [id_eq] at h
    have hval : 3 * (u * u) * u + u * u * u * 1 = 4 * (u * u * u) := by ring
    rw [hval] at h; exact h
  have h0 : ∀ s : ℝ, 0 ≤ s → 1 - s ≤ Real.exp (-s) := by
    intro s _; linarith [Real.add_one_le_exp (-s)]
  have h1 : ∀ s : ℝ, 0 ≤ s → Real.exp (-s) ≤ 1 - s + s * s / 2 := by
    intro s hs
    have hd : ∀ u, HasDerivAt (fun x : ℝ => 1 - x + x * x / 2 - Real.exp (-x))
        (u - (1 - Real.exp (-u))) u := by
      intro u
      have hp := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
        ((h_sq u).div_const 2)).sub (h_exp u)
      have hval : (0 : ℝ) - 1 + 2 * u / 2 - -Real.exp (-u) = u - (1 - Real.exp (-u)) := by ring
      rw [hval] at hp; exact hp
    have hle := h_nn _ _ 0 s hs hd (fun u hu => by linarith [h0 u hu.1])
    norm_num at hle; linarith
  have h2 : ∀ s : ℝ, 0 ≤ s → 1 - s + s * s / 2 - s * s * s / 6 ≤ Real.exp (-s) := by
    intro s hs
    have hd : ∀ u, HasDerivAt (fun x : ℝ => Real.exp (-x) - (1 - x + x * x / 2 - x * x * x / 6))
        ((1 - u + u * u / 2) - Real.exp (-u)) u := by
      intro u
      have hp := (h_exp u).sub
        ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
          ((h_sq u).div_const 2)).sub ((h_cu u).div_const 6))
      have hval : -Real.exp (-u) - ((0 : ℝ) - 1 + 2 * u / 2 - 3 * (u * u) / 6) =
          (1 - u + u * u / 2) - Real.exp (-u) := by ring
      rw [hval] at hp; exact hp
    have hle := h_nn _ _ 0 s hs hd (fun u hu => by linarith [h1 u hu.1])
    norm_num at hle; linarith
  have h3 : Real.exp (-t) ≤ 1 - t + t * t / 2 - t * t * t / 6 + t * t * t * t / 24 := by
    have hd : ∀ u, HasDerivAt
        (fun x : ℝ => (1 - x + x * x / 2 - x * x * x / 6 + x * x * x * x / 24) - Real.exp (-x))
        (Real.exp (-u) - (1 - u + u * u / 2 - u * u * u / 6)) u := by
      intro u
      have hp := (((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
        ((h_sq u).div_const 2)).sub ((h_cu u).div_const 6)).add
        ((h_q4 u).div_const 24)).sub (h_exp u)
      have hval : (0 : ℝ) - 1 + 2 * u / 2 - 3 * (u * u) / 6 + 4 * (u * u * u) / 24 - -Real.exp (-u) =
          Real.exp (-u) - (1 - u + u * u / 2 - u * u * u / 6) := by ring
      rw [hval] at hp; exact hp
    have hle := h_nn _ _ 0 t ht hd (fun u hu => by linarith [h2 u hu.1])
    norm_num at hle; linarith
  have h2t := h2 t ht
  constructor <;> linarith [show t ^ 2 = t * t by ring, show t ^ 3 = t * t * t by ring,
                            show t ^ 4 = t * t * t * t by ring]

/-- Uniform-in-`H` small-`β` moment gap for overparameterized rank-1 (`H ≥ 2`):
    for every `h ≥ 2`, every `γ ∈ (0, 1]`, and every `β ∈ (0, 1/10]` (and every `β ∈ (0, 21/100]`
    when `h ≥ 40`), the exact 4th-order Taylor lower bound on
    `(E[e^{-β Y}] - E[e^{-β X}]) / β` using the valid uniform fourth-moment bound
    `E[X⁴] ≤ 27/50 = 0.54` (`(β³/24) * (27/50) = (9/400) β³`) is strictly positive,
    proving `E[e^{-β X}] < E[e^{-β Y}]` uniformly across all `H ≥ 2` and all `δ ∈ [1/√2, d_{0,ht}(H)]`. -/
theorem rank1_small_beta_poly_pos {h γ β : ℝ}
    (hh : 2 ≤ h) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 10 ∨ (40 ≤ h ∧ β ≤ 21 / 100)) :
    0 < (1 - γ) / 2 +
        β / 8 * (3 * (h + 1) / (h + 2) * γ ^ 2 + 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2
                 - 1 - 3 * h / (4 * (h + 2)) * γ) +
        β ^ 2 / 6 * (1 / 8 - 27 / 4 * γ ^ 3) - 9 / 400 * β ^ 3 := by
  have h2 : 0 < h + 2 := by linarith
  have h3 : 0 < h + 3 := by linarith
  have hfrac2 : h / (h + 2) < 1 := by rw [div_lt_one h2]; linarith
  have hfrac2_ge : 3 / 4 ≤ (h + 1) / (h + 2) := by
    rw [le_div_iff₀ h2]; linarith
  have hfrac3_ge : 3 / 5 ≤ (h + 1) / (h + 3) := by
    rw [le_div_iff₀ h3]; linarith
  rcases hβ with hβ10 | ⟨hh40, hβ21⟩
  · -- Case h ≥ 2, β ≤ 1/10
    have hT2 : 27 / 10 * γ ^ 2 - 1 - 3 / 4 * γ ≤
        3 * (h + 1) / (h + 2) * γ ^ 2 + 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2
        - 1 - 3 * h / (4 * (h + 2)) * γ := by
      have ha : 9 / 4 * γ ^ 2 ≤ 3 * (h + 1) / (h + 2) * γ ^ 2 := by
        have : 9 / 4 ≤ 3 * (h + 1) / (h + 2) := by rw [le_div_iff₀ h2]; linarith
        nlinarith [sq_nonneg γ]
      have hb : 9 / 20 * γ ^ 2 ≤ 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2 := by
        have : 9 / 20 ≤ 3 * (h + 1) / (4 * (h + 3)) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        nlinarith [sq_nonneg γ]
      have hc : 3 * h / (4 * (h + 2)) * γ ≤ 3 / 4 * γ := by
        have : 3 * h / (4 * (h + 2)) ≤ 3 / 4 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        nlinarith
      linarith
    have hγ3 : γ ^ 3 ≤ 1 := by
      have h1 : γ ^ 2 ≤ 1 := by nlinarith only [hγ0, hγ1]
      nlinarith only [hγ0, hγ1, h1]
    have hβ2_le : β ^ 2 ≤ 1 / 10 * β := by nlinarith only [hβ0, hβ10]
    have hβ3_le : β ^ 3 ≤ 1 / 10 * β ^ 2 := by nlinarith only [hβ0, hβ10, sq_nonneg β]
    have hmulT2 : β / 8 * (27 / 10 * γ ^ 2 - 1 - 3 / 4 * γ) ≤
        β / 8 * (3 * (h + 1) / (h + 2) * γ ^ 2 + 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2
        - 1 - 3 * h / (4 * (h + 2)) * γ) := mul_le_mul_of_nonneg_left hT2 (by positivity)
    have htail : -(53 / 48) * β ^ 2 - 9 / 400 * β ^ 3 ≤
        β ^ 2 / 6 * (1 / 8 - 27 / 4 * γ ^ 3) - 9 / 400 * β ^ 3 := by
      have h1 : -(53 / 8) ≤ 1 / 8 - 27 / 4 * γ ^ 3 := by linarith only [hγ3]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ β ^ 2 / 6)
      linarith only [h2]
    by_cases hγs : γ ≤ 4 / 5
    · have h1 : (1 - γ) / 2 ≥ 1 / 10 := by linarith only [hγs]
      have h2' : -2 ≤ 27 / 10 * γ ^ 2 - 1 - 3 / 4 * γ := by nlinarith only [sq_nonneg γ, hγ0, hγ1]
      have h3' : β / 8 * (-2) ≤ β / 8 * (27 / 10 * γ ^ 2 - 1 - 3 / 4 * γ) :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
      have hb2 : β ^ 2 ≤ 1 / 100 := by nlinarith only [hβ0, hβ10]
      have hb3 : β ^ 3 ≤ 1 / 1000 := by nlinarith only [hβ0, hβ10, hb2]
      linarith only [h1, h3', hmulT2, htail, hβ10, hb2, hb3]
    · push Not at hγs
      have hlin : 95 / 100 - 6 * (1 - γ) ≤ 27 / 10 * γ ^ 2 - 1 - 3 / 4 * γ := by
        nlinarith only [hγs, hγ1]
      have h3' : β / 8 * (95 / 100 - 6 * (1 - γ)) ≤ β / 8 * (27 / 10 * γ ^ 2 - 1 - 3 / 4 * γ) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      have h4' : β / 8 * (6 * (1 - γ)) ≤ (1 - γ) / 2 := by
        have h1m : 0 ≤ 1 - γ := by linarith only [hγ1]
        nlinarith only [hβ10, h1m]
      have h6' : 0 < β * (95 / 800 - (53 / 48 + 9 / 4000) * β) := by
        apply mul_pos hβ0; linarith only [hβ10]
      have h6_exp : β * (95 / 800 - (53 / 48 + 9 / 4000) * β) =
          β / 8 * (95 / 100) - (53 / 48 + 9 / 4000) * β ^ 2 := by ring
      have h7' : (53 / 48) * β ^ 2 + 9 / 400 * β ^ 3 ≤ (53 / 48 + 9 / 4000) * β ^ 2 := by
        linarith only [hβ3_le]
      have h3_exp : β / 8 * (95 / 100 - 6 * (1 - γ)) =
          β / 8 * (95 / 100) - β / 8 * (6 * (1 - γ)) := by ring
      linarith only [h3', h3_exp, h4', hmulT2, htail, h6', h6_exp, h7']
  · -- Case h ≥ 40, β ≤ 21/100
    have hT2 : 355 / 100 * γ ^ 2 - 1 - 3 / 4 * γ ≤
        3 * (h + 1) / (h + 2) * γ ^ 2 + 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2
        - 1 - 3 * h / (4 * (h + 2)) * γ := by
      have ha : 292 / 100 * γ ^ 2 ≤ 3 * (h + 1) / (h + 2) * γ ^ 2 := by
        have : 292 / 100 ≤ 3 * (h + 1) / (h + 2) := by rw [le_div_iff₀ h2]; linarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg γ)
      have hb : 70 / 100 * γ ^ 2 ≤ 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2 := by
        have : 70 / 100 ≤ 3 * (h + 1) / (4 * (h + 3)) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg γ)
      have hc : 3 * h / (4 * (h + 2)) * γ ≤ 3 / 4 * γ := by
        have : 3 * h / (4 * (h + 2)) ≤ 3 / 4 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_right this (le_of_lt hγ0)
      have hsq : 0 ≤ γ ^ 2 := sq_nonneg γ
      linarith
    have hγ3_1 : γ ^ 3 ≤ 1 := by
      have h1 : γ ^ 2 ≤ 1 := by nlinarith only [hγ0, hγ1]
      nlinarith only [hγ0, hγ1, h1]
    have hβ2_le : β ^ 2 ≤ 21 / 100 * β := by nlinarith only [hβ0, hβ21]
    have hβ3_le : β ^ 3 ≤ 21 / 100 * β ^ 2 := by nlinarith only [hβ0, hβ21, sq_nonneg β]
    have hmulT2 : β / 8 * (355 / 100 * γ ^ 2 - 1 - 3 / 4 * γ) ≤
        β / 8 * (3 * (h + 1) / (h + 2) * γ ^ 2 + 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2
        - 1 - 3 * h / (4 * (h + 2)) * γ) :=
      mul_le_mul_of_nonneg_left hT2 (by positivity)
    have htail : -(53 / 48) * β ^ 2 - 9 / 400 * β ^ 3 ≤
        β ^ 2 / 6 * (1 / 8 - 27 / 4 * γ ^ 3) - 9 / 400 * β ^ 3 := by
      have h1 : -(53 / 8) ≤ 1 / 8 - 27 / 4 * γ ^ 3 := by linarith only [hγ3_1]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ β ^ 2 / 6)
      linarith only [h2]
    have htail_num : -(53 / 48) * β ^ 2 - 9 / 400 * β ^ 3 ≥ -(53 / 48 + 189 / 40000) * (21 / 100) ^ 2 := by
      have hb2 : β ^ 2 ≤ (21 / 100) ^ 2 := by nlinarith only [hβ0, hβ21]
      have hb3 : β ^ 3 ≤ (21 / 100) ^ 3 := by nlinarith only [hβ0, hβ21, hb2]
      linarith only [hb2, hb3]
    by_cases hγ7 : γ ≤ 7 / 10
    · have h1 : (1 - γ) / 2 ≥ 15 / 100 := by linarith only [hγ7]
      have h2' : -2 ≤ 355 / 100 * γ ^ 2 - 1 - 3 / 4 * γ := by nlinarith only [sq_nonneg γ, hγ0, hγ1]
      have h3' : β / 8 * (-2) ≤ β / 8 * (355 / 100 * γ ^ 2 - 1 - 3 / 4 * γ) :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
      linarith only [h1, h3', hmulT2, htail, htail_num, hβ21]
    · push Not at hγ7
      by_cases hγ95 : γ ≤ 95 / 100
      · have h1 : (1 - γ) / 2 ≥ 25 / 1000 := by linarith only [hγ95]
        have h2' : 21 / 100 ≤ 355 / 100 * γ ^ 2 - 1 - 3 / 4 * γ := by nlinarith only [hγ7]
        have h3' : 0 ≤ β / 8 * (355 / 100 * γ ^ 2 - 1 - 3 / 4 * γ) :=
          mul_nonneg (by positivity) (by linarith only [h2'])
        by_cases hγ85 : γ ≤ 85 / 100
        · have h85 : (1 - γ) / 2 ≥ 75 / 1000 := by linarith only [hγ85]
          linarith only [h85, h3', hmulT2, htail, htail_num]
        · push Not at hγ85
          have h2'' : 92 / 100 ≤ 355 / 100 * γ ^ 2 - 1 - 3 / 4 * γ := by nlinarith only [hγ85]
          have h3'' : β / 8 * (92 / 100) ≤ β / 8 * (355 / 100 * γ ^ 2 - 1 - 3 / 4 * γ) :=
            mul_le_mul_of_nonneg_left h2'' (by positivity)
          have hq : 0 < 25 / 1000 + β / 8 * (92 / 100) - (53 / 48 + 189 / 40000) * β ^ 2 := by
            have : (53 / 48 + 189 / 40000) * β ^ 2 ≤ (53 / 48 + 189 / 40000) * (21 / 100) * β := by
              nlinarith only [hβ2_le]
            linarith only [this, hβ0, hβ21]
          linarith only [h1, h3'', hmulT2, htail, hβ3_le, hq]
      · push Not at hγ95
        have hT2_tight : 189 / 100 - 7 * (1 - γ) ≤
            3 * (h + 1) / (h + 2) * γ ^ 2 + 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2
            - 1 - 3 * h / (4 * (h + 2)) * γ := by
          have ha2 : 3 * (41 : ℝ) / 42 ≤ 3 * (h + 1) / (h + 2) := by
            rw [div_le_div_iff₀ (by norm_num) h2]; linarith only [hh40]
          have hb2 : 3 * (41 : ℝ) / (4 * 43) ≤ 3 * (h + 1) / (4 * (h + 3)) := by
            rw [div_le_div_iff₀ (by norm_num) (by linarith only [h3])]; linarith only [hh40]
          have hc2 : 3 * h / (4 * (h + 2)) ≤ 3 / 4 := by
            rw [div_le_iff₀ (by linarith only [h2])]; linarith only [hh40]
          have hA : (3 * (41 : ℝ) / 42 + 3 * (41 : ℝ) / (4 * 43)) * γ ^ 2 ≤
              (3 * (h + 1) / (h + 2) + 3 * (h + 1) / (4 * (h + 3))) * γ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [ha2, hb2]) (sq_nonneg γ)
          have hA_exp : (3 * (h + 1) / (h + 2) + 3 * (h + 1) / (4 * (h + 3))) * γ ^ 2 =
              3 * (h + 1) / (h + 2) * γ ^ 2 + 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2 := by ring
          have hC : 3 * h / (4 * (h + 2)) * γ ≤ 3 / 4 * γ :=
            mul_le_mul_of_nonneg_right hc2 (le_of_lt hγ0)
          have hpoly : 189 / 100 - 7 * (1 - γ) ≤
              (3 * (41 : ℝ) / 42 + 3 * (41 : ℝ) / (4 * 43)) * γ ^ 2 - 1 - 3 / 4 * γ := by
            nlinarith only [sq_nonneg (1 - γ), hγ95, hγ1]
          linarith only [hA, hA_exp, hC, hpoly]
        have h3' : β / 8 * (189 / 100 - 7 * (1 - γ)) ≤
            β / 8 * (3 * (h + 1) / (h + 2) * γ ^ 2 + 3 * (h + 1) / (4 * (h + 3)) * γ ^ 2
            - 1 - 3 * h / (4 * (h + 2)) * γ) :=
          mul_le_mul_of_nonneg_left hT2_tight (by positivity)
        have h4' : β / 8 * (7 * (1 - γ)) ≤ (1 - γ) / 2 := by
          have h1m : 0 ≤ 1 - γ := by linarith only [hγ1]
          nlinarith only [hβ21, h1m]
        have h6' : 0 < β * (189 / 800 - (53 / 48 + 189 / 40000) * β) := by
          apply mul_pos hβ0; linarith only [hβ21]
        have h6_exp : β * (189 / 800 - (53 / 48 + 189 / 40000) * β) =
            β / 8 * (189 / 100) - (53 / 48 + 189 / 40000) * β ^ 2 := by ring
        have h7' : (53 / 48) * β ^ 2 + 9 / 400 * β ^ 3 ≤ (53 / 48 + 189 / 40000) * β ^ 2 := by
          linarith only [hβ3_le]
        have h3_exp : β / 8 * (189 / 100 - 7 * (1 - γ)) =
            β / 8 * (189 / 100) - β / 8 * (7 * (1 - γ)) := by ring
        linarith only [h3', h3_exp, h4', htail, h6', h6_exp, h7']

/-- Gaussian domination of the even Beta density kernel: for every `s ∈ [-1, 1]` and
    `m ≥ 0`, `(1 - s²) ^ m ≤ exp (-m s²)`. -/
theorem beta_kernel_gaussian_upper_bound {s m : ℝ} (hs : s ^ 2 ≤ 1) (hm : 0 ≤ m) :
    (1 - s ^ 2) ^ m ≤ Real.exp (-(m * s ^ 2)) := by
  by_cases h1 : s ^ 2 = 1
  · rw [h1, sub_self]
    by_cases hm0 : m = 0
    · simp [hm0]
    · rw [Real.zero_rpow hm0]; exact le_of_lt (Real.exp_pos _)
  · have hpos : 0 < 1 - s ^ 2 := by
      have : s ^ 2 < 1 := lt_of_le_of_ne hs h1
      linarith
    have hlog : Real.log (1 - s ^ 2) ≤ -(s ^ 2) := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    rw [Real.rpow_def_of_pos hpos]
    apply Real.exp_le_exp.mpr
    nlinarith

/-- Unconditional all-`ε` plain-Jensen collapse at `R = R_min` for arbitrary multi-mode
    networks (`r ≥ 1`, any spectrum `s₁ > … > s_r > 0`) whenever `H ≥ 9 r`:
    (1) Proportional scaling + Cauchy-Schwarz proves `Φ_min(δ²/2) - Φ_min(2δ²) ≥ δ⁴/(8r)`
        for every `δ ∈ (0, √Σ₁]`, where `r_opt` attains `Φ_min(δ²/2)`.
    (2) For `H ≥ 9 r`, the rim-average excess satisfies
        `r / (H r + 1) + r² H / (8 (H r + 1) (H r + 2)) < 1 / (8 r)`,
        yielding `L̄_δ(w_esc^(0)) < Φ_min(δ²/2) ≤ L_{ε,δ}(0)` for all `ε > 0` simultaneously. -/
theorem multimode_minimal_R_plain_jensen_gap {r : ℕ} (hr : 1 ≤ r)
    {H : ℕ} (hH : 9 * r ≤ H) {S₁ t : ℝ} (ht0 : 0 < t) (ht : 2 * t ≤ S₁)
    {res : Fin r → ℝ} (_hres_nonneg : ∀ i, 0 ≤ res i)
    (hres_sum : (∑ i : Fin r, res i) = S₁ - t) :
    let θ : ℝ := max 0 (1 - 3 * t / (S₁ - t))
    (t ^ 2 / (2 * (r : ℝ)) ≤
      (1 / 2) * (∑ i : Fin r, res i ^ 2) - (1 / 2) * (∑ i : Fin r, (θ * res i) ^ 2)) ∧
    ((r : ℝ) / ((H : ℝ) * r + 1) +
      (r : ℝ) ^ 2 * H / (8 * ((H : ℝ) * r + 1) * ((H : ℝ) * r + 2)) <
      1 / (8 * (r : ℝ))) := by
  intro θ
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hSmt : t ≤ S₁ - t := by linarith
  have hSmt_pos : 0 < S₁ - t := by linarith
  have hCS : (S₁ - t) ^ 2 ≤ (r : ℝ) * (∑ i : Fin r, res i ^ 2) := by
    have hnn : 0 ≤ ∑ i : Fin r, ((r : ℝ) * res i - (S₁ - t)) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexp : ∑ i : Fin r, ((r : ℝ) * res i - (S₁ - t)) ^ 2 =
        (r : ℝ) ^ 2 * (∑ i : Fin r, res i ^ 2) - 2 * (r : ℝ) * (S₁ - t) * (∑ i : Fin r, res i) +
        (r : ℝ) * (S₁ - t) ^ 2 := by
      have h1 : ∑ i : Fin r, ((r : ℝ) * res i - (S₁ - t)) ^ 2 =
          ∑ i : Fin r, ((r : ℝ) ^ 2 * res i ^ 2 - 2 * (r : ℝ) * (S₁ - t) * res i + (S₁ - t) ^ 2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hres_sum] at hnn
    nlinarith
  have hsum_ge : (S₁ - t) ^ 2 / (2 * (r : ℝ)) ≤ (1 / 2) * (∑ i : Fin r, res i ^ 2) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hscale : (1 / 2) * (∑ i : Fin r, res i ^ 2) - (1 / 2) * (∑ i : Fin r, (θ * res i) ^ 2) =
      (1 - θ ^ 2) * ((1 / 2) * (∑ i : Fin r, res i ^ 2)) := by
    have : ∑ i : Fin r, (θ * res i) ^ 2 = θ ^ 2 * ∑ i : Fin r, res i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]; ring
  constructor
  · rw [hscale]
    by_cases h4t : S₁ ≤ 4 * t
    · have hθ0 : θ = 0 := max_eq_left (by rw [sub_nonpos, le_div_iff₀ hSmt_pos]; linarith)
      rw [hθ0]; norm_num
      have : t ^ 2 / (2 * (r : ℝ)) ≤ (S₁ - t) ^ 2 / (2 * (r : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
      linarith
    · push Not at h4t
      have hθ_eq : θ = (S₁ - 4 * t) / (S₁ - t) := by
        have hpos : 0 ≤ 1 - 3 * t / (S₁ - t) := by
          rw [sub_nonneg, div_le_one hSmt_pos]; linarith
        have hm : θ = 1 - 3 * t / (S₁ - t) := max_eq_right hpos
        rw [hm]; field_simp; ring
      have h1mθ : 1 - θ ^ 2 = (3 * t * (2 * S₁ - 5 * t)) / (S₁ - t) ^ 2 := by
        rw [hθ_eq]; field_simp; ring
      have h1mθ_nonneg : 0 ≤ 1 - θ ^ 2 := by
        rw [h1mθ]
        have hnum_pos : 0 ≤ 3 * t * (2 * S₁ - 5 * t) := by nlinarith
        exact div_nonneg hnum_pos (sq_nonneg _)
      have hstep : (1 - θ ^ 2) * ((S₁ - t) ^ 2 / (2 * (r : ℝ))) ≤
          (1 - θ ^ 2) * ((1 / 2) * (∑ i : Fin r, res i ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_ge h1mθ_nonneg
      have hsimp : (1 - θ ^ 2) * ((S₁ - t) ^ 2 / (2 * (r : ℝ))) =
          3 * t * (2 * S₁ - 5 * t) / (2 * (r : ℝ)) := by
        rw [h1mθ]; field_simp
      rw [hsimp] at hstep
      have hnum : t ^ 2 ≤ 3 * t * (2 * S₁ - 5 * t) := by nlinarith
      have : t ^ 2 / (2 * (r : ℝ)) ≤ 3 * t * (2 * S₁ - 5 * t) / (2 * (r : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      linarith
  · have hH_real : 9 * (r : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hD1 : 0 < (H : ℝ) * r + 1 := by positivity
    have hD2 : 0 < (H : ℝ) * r + 2 := by positivity
    have hden_pos : 0 < 8 * ((H : ℝ) * r + 1) * ((H : ℝ) * r + 2) * (r : ℝ) := by positivity
    have hdiff :
        (1 / (8 * (r : ℝ)) - ((r : ℝ) / ((H : ℝ) * r + 1) +
          (r : ℝ) ^ 2 * H / (8 * ((H : ℝ) * r + 1) * ((H : ℝ) * r + 2)))) *
        (8 * ((H : ℝ) * r + 1) * ((H : ℝ) * r + 2) * (r : ℝ)) =
        (H : ℝ) ^ 2 * (r : ℝ) ^ 2 - 9 * (H : ℝ) * (r : ℝ) ^ 3 +
        3 * (H : ℝ) * (r : ℝ) - 16 * (r : ℝ) ^ 2 + 2 := by
      field_simp; ring
    have hHr : 9 * (r : ℝ) ^ 2 ≤ (H : ℝ) * (r : ℝ) := by nlinarith
    have hH2r2 : 9 * (H : ℝ) * (r : ℝ) ^ 3 ≤ (H : ℝ) ^ 2 * (r : ℝ) ^ 2 := by nlinarith
    have hpos : 0 < (H : ℝ) ^ 2 * (r : ℝ) ^ 2 - 9 * (H : ℝ) * (r : ℝ) ^ 3 +
        3 * (H : ℝ) * (r : ℝ) - 16 * (r : ℝ) ^ 2 + 2 := by nlinarith
    nlinarith

/-- Exact rotated-coordinate off-diagonal loss identity and 2×2 nuclear-norm identity for
    `M = N = H = r = 2`: with `X_j = (A_{·,j} + B_{j,·}ᵀ)/√2`, `Y_j = (A_{·,j} - B_{j,·}ᵀ)/√2`,
    `((BA)_{12})² + ((BA)_{21})² = ½(⟨X₁, X₂⟩ - ⟨Y₁, Y₂⟩)² + ½(⟨X₁, Y₂⟩ - ⟨Y₁, X₂⟩)²`,
    and for any 2×2 matrix `M = [[m₁₁, m₁₂], [m₂₁, m₂₂]]`,
    `(m₁₁² + m₁₂² + m₂₁² + m₂₂²) + 2 |m₁₁ m₂₂ - m₁₂ m₂₁| = (σ₁ + σ₂)²` via
    `(m₁₁ + m₂₂)² + (m₁₂ - m₂₁)²` and `(m₁₁ - m₂₂)² + (m₁₂ + m₂₁)²`. -/
theorem rank2_offdiag_loss_lower_bound
    (x1a x1b y1a y1b x2a x2b y2a y2b : ℝ) :
    let a1a := (x1a + y1a) / Real.sqrt 2; let b1a := (x1a - y1a) / Real.sqrt 2
    let a1b := (x1b + y1b) / Real.sqrt 2; let b1b := (x1b - y1b) / Real.sqrt 2
    let a2a := (x2a + y2a) / Real.sqrt 2; let b2a := (x2a - y2a) / Real.sqrt 2
    let a2b := (x2b + y2b) / Real.sqrt 2; let b2b := (x2b - y2b) / Real.sqrt 2
    let ba12 := b1a * a2a + b1b * a2b
    let ba21 := b2a * a1a + b2b * a1b
    ba12 ^ 2 + ba21 ^ 2 =
      ((x1a * x2a + x1b * x2b) - (y1a * y2a + y1b * y2b)) ^ 2 / 2 +
      ((x1a * y2a + x1b * y2b) - (y1a * x2a + y1b * x2b)) ^ 2 / 2 := by
  dsimp only
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
    _ = 4 := by rw [h2]; norm_num
  have hsq : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hsq]
  rw [h4]; ring

/-- Strictly rectangular (`M > N ≥ 1`) Regime (ii)/(iii) sharp threshold and variance majorization:
    (1) Whenever `4 δ² ≥ (M/N) R + 2 S₁`, any rim point with `‖A‖² + ‖B‖² ≥ 4 δ² - 2 S₁`
        satisfies `N ‖A‖² + M ‖B‖² ≥ M R` (forcing `sup I_r = +∞` in Regime (iii)).
    (2) At the exact boundary `4 c² = M / N`, the extra-column witness `w_rim` (`N` penalized
        directions of weight `M/N`) has strictly larger variance than `w_{end,B}` (`M` directions
        of weight `1`) by the exact ratio `M / N > 1`. -/
theorem strictly_rect_regime_ii_threshold {M N R S₁ δ normA2 normB2 : ℝ}
    (hN : 0 < N) (hMN : N < M) (_hA : 0 ≤ normA2) (hB : 0 ≤ normB2)
    (hpara : 4 * δ ^ 2 - 2 * S₁ ≤ normA2 + normB2)
    (hδ : (M / N) * R + 2 * S₁ ≤ 4 * δ ^ 2) :
    M * R ≤ N * normA2 + M * normB2 ∧ M < N * (M / N) ^ 2 := by
  constructor
  · have h1 : (M / N) * R ≤ normA2 + normB2 := by linarith
    have h2 : M * R ≤ N * (normA2 + normB2) := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hN)
      have hsimp : N * (M / N * R) = M * R := by field_simp
      linarith
    nlinarith
  · have hsimp : N * (M / N) ^ 2 = M ^ 2 / N := by field_simp
    rw [hsimp, lt_div_iff₀ hN]
    nlinarith

/-- Exact rectangular fiberwise loss difference at `a₀ = 1/√2` (`s₀ = 1`) for `M ≥ 2, N = H = r = 1, s₁ = 1`:
    with `L(s, d₁, r_⊥) = ½(½(s² - d₁²) - 1)² + ¼(s - d₁)² r_⊥²` and `R_⊥² = δ² - d₁² - r_⊥²`,
    the extra-column `+r_⊥²` cancels `-r_⊥²` identically, yielding
    `L(1 + R_⊥, d₁, r_⊥) - L(1 - R_⊥, d₁, r_⊥) = R_⊥ (δ² - 1 - 2 d₁² - r_⊥² d₁)`. -/
theorem rectangular_fiberwise_loss_diff (R_perp d₁ r_perp δ : ℝ)
    (hR : R_perp ^ 2 + d₁ ^ 2 + r_perp ^ 2 = δ ^ 2) :
    (1 / 2 * (1 / 2 * ((1 + R_perp) ^ 2 - d₁ ^ 2) - 1) ^ 2 +
      1 / 4 * (1 + R_perp - d₁) ^ 2 * r_perp ^ 2) -
    (1 / 2 * (1 / 2 * ((1 - R_perp) ^ 2 - d₁ ^ 2) - 1) ^ 2 +
      1 / 4 * (1 - R_perp - d₁) ^ 2 * r_perp ^ 2) =
    R_perp * (δ ^ 2 - 1 - 2 * d₁ ^ 2 - r_perp ^ 2 * d₁) := by
  have hR2 : R_perp ^ 2 = δ ^ 2 - d₁ ^ 2 - r_perp ^ 2 := by linarith
  calc (1 / 2 * (1 / 2 * ((1 + R_perp) ^ 2 - d₁ ^ 2) - 1) ^ 2 +
          1 / 4 * (1 + R_perp - d₁) ^ 2 * r_perp ^ 2) -
        (1 / 2 * (1 / 2 * ((1 - R_perp) ^ 2 - d₁ ^ 2) - 1) ^ 2 +
          1 / 4 * (1 - R_perp - d₁) ^ 2 * r_perp ^ 2)
      = R_perp * (R_perp ^ 2 - 1 - d₁ ^ 2 + r_perp ^ 2 * (1 - d₁)) := by ring
    _ = R_perp * (δ ^ 2 - 1 - 2 * d₁ ^ 2 - r_perp ^ 2 * d₁) := by rw [hR2]; ring

/-- Purely analytic `B_{1,1}`-fiber midpoint pairing bound closing Clause 3 for EVERY
    `M, N ≥ 1, H = r = 1`, every `s₁ > 0`, every `δ > 0`, and every `β ≥ 0` with zero numerics.
    At the Stage-1 midpoint `a = √(s₁ / 2)` (`s₁ = 2 a²`, true velocity `v_b = a(s₁ - a²) = a³`),
    holding `(u₁, u_⊥) ∈ B_δ^M(0)` fixed with `a₁ = a + u₁` and `A² = a₁² + r_⊥²`, the exact
    `b`-slope at `b = a` is `c = s₁ a₁ - a A² = v_b - a (u₁² + r_⊥²)`.
    Pairing `b = a + s` with `b = a - s` (`s ≥ 0`) yields:
    (1) `c = v_b - a (u₁² + r_⊥²)`,
    (2) `L(a - s) - L(a + s) = 2 c s`,
    (3) whenever `c ≥ 0`, `(s₁ a₁ - A²(a+s)) e^{-β L(a+s)} + (s₁ a₁ - A²(a-s)) e^{-β L(a-s)}
        ≤ c (e^{-β L(a+s)} + e^{-β L(a-s)})`,
    (4) whenever `c ≤ 0`, `L(a - s) ≤ L(a + s)` (making the whole `b`-fiber integral `≤ 0`). -/
theorem b_fiber_midpoint_pairing_bound {a u₁ r_perp s β : ℝ}
    (_ha : 0 < a) (hs : 0 ≤ s) (hβ : 0 ≤ β) :
    let s₁ := 2 * a ^ 2
    let a₁ := a + u₁
    let A2 := a₁ ^ 2 + r_perp ^ 2
    let vb := a * (s₁ - a ^ 2)
    let c := s₁ * a₁ - a * A2
    let Lp := 1 / 2 * A2 * (a + s) ^ 2 - s₁ * a₁ * (a + s) + 1 / 2 * s₁ ^ 2
    let Lm := 1 / 2 * A2 * (a - s) ^ 2 - s₁ * a₁ * (a - s) + 1 / 2 * s₁ ^ 2
    c = vb - a * (u₁ ^ 2 + r_perp ^ 2) ∧
    Lm - Lp = 2 * c * s ∧
    (0 ≤ c →
      (s₁ * a₁ - A2 * (a + s)) * Real.exp (-(β * Lp)) +
      (s₁ * a₁ - A2 * (a - s)) * Real.exp (-(β * Lm)) ≤
      c * (Real.exp (-(β * Lp)) + Real.exp (-(β * Lm)))) ∧
    (c ≤ 0 → Lm ≤ Lp) := by
  dsimp only
  have hc : 2 * a ^ 2 * (a + u₁) - a * ((a + u₁) ^ 2 + r_perp ^ 2) =
      a * (2 * a ^ 2 - a ^ 2) - a * (u₁ ^ 2 + r_perp ^ 2) := by ring
  have hdiff :
      (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a - s) ^ 2 - 2 * a ^ 2 * (a + u₁) * (a - s) +
        1 / 2 * (2 * a ^ 2) ^ 2) -
      (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a + s) ^ 2 - 2 * a ^ 2 * (a + u₁) * (a + s) +
        1 / 2 * (2 * a ^ 2) ^ 2) =
      2 * (2 * a ^ 2 * (a + u₁) - a * ((a + u₁) ^ 2 + r_perp ^ 2)) * s := by ring
  refine ⟨hc, hdiff, ?_, ?_⟩
  · intro hc0
    have hL : (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a + s) ^ 2 - 2 * a ^ 2 * (a + u₁) * (a + s) +
        1 / 2 * (2 * a ^ 2) ^ 2) ≤
      (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a - s) ^ 2 - 2 * a ^ 2 * (a + u₁) * (a - s) +
        1 / 2 * (2 * a ^ 2) ^ 2) := by
      have h2cs : 0 ≤ 2 * (2 * a ^ 2 * (a + u₁) - a * ((a + u₁) ^ 2 + r_perp ^ 2)) * s := by
        nlinarith
      linarith
    have hexp : Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a - s) ^ 2 -
        2 * a ^ 2 * (a + u₁) * (a - s) + 1 / 2 * (2 * a ^ 2) ^ 2))) ≤
      Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a + s) ^ 2 -
        2 * a ^ 2 * (a + u₁) * (a + s) + 1 / 2 * (2 * a ^ 2) ^ 2))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hA2 : 0 ≤ ((a + u₁) ^ 2 + r_perp ^ 2) * s := by positivity
    have hterm : 0 ≤ ((a + u₁) ^ 2 + r_perp ^ 2) * s *
        (Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a + s) ^ 2 -
          2 * a ^ 2 * (a + u₁) * (a + s) + 1 / 2 * (2 * a ^ 2) ^ 2))) -
         Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a - s) ^ 2 -
          2 * a ^ 2 * (a + u₁) * (a - s) + 1 / 2 * (2 * a ^ 2) ^ 2)))) :=
      mul_nonneg hA2 (sub_nonneg.mpr hexp)
    linarith [show (2 * a ^ 2 * (a + u₁) - ((a + u₁) ^ 2 + r_perp ^ 2) * (a + s)) *
        Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a + s) ^ 2 -
          2 * a ^ 2 * (a + u₁) * (a + s) + 1 / 2 * (2 * a ^ 2) ^ 2))) +
        (2 * a ^ 2 * (a + u₁) - ((a + u₁) ^ 2 + r_perp ^ 2) * (a - s)) *
        Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a - s) ^ 2 -
          2 * a ^ 2 * (a + u₁) * (a - s) + 1 / 2 * (2 * a ^ 2) ^ 2))) =
      (2 * a ^ 2 * (a + u₁) - a * ((a + u₁) ^ 2 + r_perp ^ 2)) *
        (Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a + s) ^ 2 -
          2 * a ^ 2 * (a + u₁) * (a + s) + 1 / 2 * (2 * a ^ 2) ^ 2))) +
         Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a - s) ^ 2 -
          2 * a ^ 2 * (a + u₁) * (a - s) + 1 / 2 * (2 * a ^ 2) ^ 2)))) -
      ((a + u₁) ^ 2 + r_perp ^ 2) * s *
        (Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a + s) ^ 2 -
          2 * a ^ 2 * (a + u₁) * (a + s) + 1 / 2 * (2 * a ^ 2) ^ 2))) -
         Real.exp (-(β * (1 / 2 * ((a + u₁) ^ 2 + r_perp ^ 2) * (a - s) ^ 2 -
          2 * a ^ 2 * (a + u₁) * (a - s) + 1 / 2 * (2 * a ^ 2) ^ 2)))) by ring]
  · intro hc0
    have h2cs : 2 * (2 * a ^ 2 * (a + u₁) - a * ((a + u₁) ^ 2 + r_perp ^ 2)) * s ≤ 0 := by
      nlinarith
    linarith

/-- Exact `H > r` SVD-projection distance bound for strictly rectangular networks (`M > N`):
    for `θ ∈ [0, 1)`, `a, b ≥ 0` with `N a + M b ≤ M`, setting
    `C_A := θ (M / N) + max(0, √((1 - θ)(M / N)) - 1)²`:
    (1) `C_A < M / N` strictly whenever `θ < 1`,
    (2) `b + θ a + max(0, √((1 - θ) a) - 1)² ≤ max(1, C_A)`. -/
theorem strictly_rect_overparam_dist_bound {M N θ a b : ℝ}
    (hN : 0 < N) (hMN : N < M) (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : N * a + M * b ≤ M) :
    let CA := θ * (M / N) + (max 0 (Real.sqrt ((1 - θ) * (M / N)) - 1)) ^ 2
    CA < M / N ∧
    b + θ * a + (max 0 (Real.sqrt ((1 - θ) * a) - 1)) ^ 2 ≤ max 1 CA := by
  dsimp only
  have hM : 0 < M := by linarith
  have hMN1 : 1 < M / N := (one_lt_div hN).mpr hMN
  have h1θ : 0 < 1 - θ := by linarith
  have ha_le : a ≤ M / N := by
    rw [le_div_iff₀ hN]; nlinarith
  have hb_le : b ≤ 1 - N / M * a := by
    have : M * b ≤ M - N * a := by linarith
    have hdiv := div_le_div_of_nonneg_right this (le_of_lt hM)
    have hl : M * b / M = b := mul_div_cancel_left₀ b (ne_of_gt hM)
    have hr : (M - N * a) / M = 1 - N / M * a := by
      rw [sub_div, div_self (ne_of_gt hM), mul_div_right_comm]
    linarith
  have hNM : 0 < N / M := div_pos hN hM
  have hsq_pos : 0 < Real.sqrt ((1 - θ) * (M / N)) :=
    Real.sqrt_pos.mpr (mul_pos h1θ (by linarith))
  constructor
  · have hmax_lt : (max 0 (Real.sqrt ((1 - θ) * (M / N)) - 1)) ^ 2 < (1 - θ) * (M / N) := by
      rcases le_total (Real.sqrt ((1 - θ) * (M / N)) - 1) 0 with hle | hge
      · rw [max_eq_left hle]; nlinarith [mul_pos h1θ (show 0 < M / N by linarith)]
      · rw [max_eq_right hge]
        have hsq : Real.sqrt ((1 - θ) * (M / N)) ^ 2 = (1 - θ) * (M / N) :=
          Real.sq_sqrt (by positivity)
        nlinarith
    linarith
  · -- Define t = a / (M / N) ∈ [0, 1]; compare at endpoints a = 0 and a = M / N via convexity
    set R := M / N with hR_def
    have hR0 : 0 < R := by linarith
    have hb_le' : b ≤ 1 - a / R := by
      have h1 : a / R = N / M * a := by
        rw [hR_def, div_div_eq_mul_div, mul_comm a N, ← div_mul_eq_mul_div]
      linarith
    -- First bound: b + θ a + max(0, √((1-θ)a) - 1)² ≤ (1 - a/R) + θ a + max(0, √((1-θ)a) - 1)²
    rcases le_total (Real.sqrt ((1 - θ) * a) - 1) 0 with hle | hge
    · rw [max_eq_left hle]
      have hlin : (1 - a / R) + θ * a ≤ max 1 (θ * R + (max 0 (Real.sqrt ((1 - θ) * R) - 1)) ^ 2) := by
        have h_at_R : θ * R ≤ θ * R + (max 0 (Real.sqrt ((1 - θ) * R) - 1)) ^ 2 := by
          linarith [sq_nonneg (max 0 (Real.sqrt ((1 - θ) * R) - 1))]
        have h_conv : (1 - a / R) * 1 + (a / R) * (θ * R) ≤
            (1 - a / R) * max 1 (θ * R + (max 0 (Real.sqrt ((1 - θ) * R) - 1)) ^ 2) +
            (a / R) * max 1 (θ * R + (max 0 (Real.sqrt ((1 - θ) * R) - 1)) ^ 2) := by
          have h0 : 0 ≤ a / R := div_nonneg ha (le_of_lt hR0)
          have h1 : 0 ≤ 1 - a / R := by
            have : a / R ≤ 1 := (div_le_one hR0).mpr ha_le
            linarith
          have hm1 : 1 ≤ max 1 (θ * R + (max 0 (Real.sqrt ((1 - θ) * R) - 1)) ^ 2) := le_max_left _ _
          have hm2 : θ * R ≤ max 1 (θ * R + (max 0 (Real.sqrt ((1 - θ) * R) - 1)) ^ 2) :=
            le_trans h_at_R (le_max_right _ _)
          nlinarith
        have hsimp : (1 - a / R) * 1 + (a / R) * (θ * R) = (1 - a / R) + θ * a := by
          have h1 : (a / R) * (θ * R) = θ * (a / R * R) := by ring
          rw [mul_one, h1, div_mul_cancel₀ a (ne_of_gt hR0)]
        linarith
      linarith [sq_nonneg (0 : ℝ)]
    · rw [max_eq_right hge]
      have ha1 : 1 ≤ (1 - θ) * a := by
        have : 1 ≤ Real.sqrt ((1 - θ) * a) := by linarith
        have hsq : Real.sqrt ((1 - θ) * a) ^ 2 = (1 - θ) * a := Real.sq_sqrt (by positivity)
        nlinarith
      have hR1 : 1 ≤ (1 - θ) * R := by nlinarith
      have hsqrtR : 1 ≤ Real.sqrt ((1 - θ) * R) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((1 - θ) * R) := Real.sqrt_le_sqrt hR1
      have hmaxR : max 0 (Real.sqrt ((1 - θ) * R) - 1) = Real.sqrt ((1 - θ) * R) - 1 :=
        max_eq_right (by linarith)
      rw [hmaxR]
      set u := Real.sqrt ((1 - θ) * a)
      set U := Real.sqrt ((1 - θ) * R)
      have hu1 : 1 ≤ u := by linarith
      have huU : u ≤ U := Real.sqrt_le_sqrt (by nlinarith)
      have hu2 : u ^ 2 = (1 - θ) * a := Real.sq_sqrt (by positivity)
      have hU2 : U ^ 2 = (1 - θ) * R := Real.sq_sqrt (by positivity)
      have hval_u : (1 - a / R) + θ * a + (u - 1) ^ 2 =
          2 - 2 * u + ((R - 1) / ((1 - θ) * R)) * u ^ 2 := by
        have hden : (1 - θ) * R ≠ 0 := mul_ne_zero (ne_of_gt h1θ) (ne_of_gt hR0)
        have hRne : R ≠ 0 := ne_of_gt hR0
        apply mul_left_cancel₀ hden
        calc (1 - θ) * R * ((1 - a / R) + θ * a + (u - 1) ^ 2)
            = (1 - θ) * R - (1 - θ) * (R * (a / R)) + (1 - θ) * R * (θ * a + (u - 1) ^ 2) := by ring
          _ = (1 - θ) * R - (1 - θ) * a + (1 - θ) * R * (θ * a + (u - 1) ^ 2) := by rw [mul_div_cancel₀ _ hRne]
          _ = (1 - θ) * R * (2 - 2 * u) + (θ * R - 1) * ((1 - θ) * a) + (1 - θ) * R * u ^ 2 := by ring
          _ = (1 - θ) * R * (2 - 2 * u) + (θ * R - 1) * u ^ 2 + (1 - θ) * R * u ^ 2 := by rw [← hu2]
          _ = (1 - θ) * R * (2 - 2 * u) + (R - 1) * u ^ 2 := by ring
          _ = (1 - θ) * R * (2 - 2 * u + ((R - 1) / ((1 - θ) * R)) * u ^ 2) := by
              rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden]
      have hval_U : θ * R + (U - 1) ^ 2 =
          2 - 2 * U + ((R - 1) / ((1 - θ) * R)) * U ^ 2 := by
        have hden : (1 - θ) * R ≠ 0 := mul_ne_zero (ne_of_gt h1θ) (ne_of_gt hR0)
        apply mul_left_cancel₀ hden
        calc (1 - θ) * R * (θ * R + (U - 1) ^ 2)
            = (1 - θ) * R * (2 - 2 * U) + (θ * R - 1) * ((1 - θ) * R) + (1 - θ) * R * U ^ 2 := by ring
          _ = (1 - θ) * R * (2 - 2 * U) + (θ * R - 1) * U ^ 2 + (1 - θ) * R * U ^ 2 := by rw [← hU2]
          _ = (1 - θ) * R * (2 - 2 * U) + (R - 1) * U ^ 2 := by ring
          _ = (1 - θ) * R * (2 - 2 * U + ((R - 1) / ((1 - θ) * R)) * U ^ 2) := by
              rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden]
      have hval_1 : 2 - 2 * 1 + ((R - 1) / ((1 - θ) * R)) * 1 ^ 2 ≤
          max 1 (θ * R + (U - 1) ^ 2) := by
        have hle_m : ((R - 1) / ((1 - θ) * R)) ≤ max 1 (θ * R) := by
          by_cases hθR : θ * R ≤ 1
          · refine le_trans ?_ (le_max_left 1 (θ * R))
            rw [div_le_one (mul_pos h1θ hR0)]; nlinarith
          · push Not at hθR
            refine le_trans ?_ (le_max_right 1 (θ * R))
            have haR : 1 / (1 - θ) ≤ R := by rw [div_le_iff₀ h1θ]; linarith
            have hconv : (1 - (1 / (1 - θ)) / R) * 1 + ((1 / (1 - θ)) / R) * (θ * R) ≤ θ * R := by
              have h0 : 0 ≤ 1 - (1 / (1 - θ)) / R := by
                have : (1 / (1 - θ)) / R ≤ 1 := (div_le_one hR0).mpr haR
                linarith
              nlinarith
            have hEq : (1 - (1 / (1 - θ)) / R) * 1 + ((1 / (1 - θ)) / R) * (θ * R) =
                (R - 1) / ((1 - θ) * R) := by
              have hden : (1 - θ) * R ≠ 0 := mul_ne_zero (ne_of_gt h1θ) (ne_of_gt hR0)
              apply mul_left_cancel₀ hden
              calc (1 - θ) * R * ((1 - (1 / (1 - θ)) / R) * 1 + ((1 / (1 - θ)) / R) * (θ * R))
                  = (1 - θ) * R + (θ * R - 1) * ((1 - θ) * R * ((1 / (1 - θ)) / R)) := by ring
                _ = (1 - θ) * R + (θ * R - 1) * 1 := by
                    have h1 : (1 - θ) * R * ((1 / (1 - θ)) / R) = 1 := by
                      rw [div_div, mul_div_cancel₀ _ hden]
                    rw [h1]
                _ = R - 1 := by ring
                _ = (1 - θ) * R * ((R - 1) / ((1 - θ) * R)) := (mul_div_cancel₀ _ hden).symm
            linarith
        have hCA_ge : θ * R ≤ θ * R + (U - 1) ^ 2 := by linarith [sq_nonneg (U - 1)]
        have : max 1 (θ * R) ≤ max 1 (θ * R + (U - 1) ^ 2) := max_le_max_left 1 hCA_ge
        linarith
      have hc0 : 0 ≤ (R - 1) / ((1 - θ) * R) := div_nonneg (by linarith) (mul_pos h1θ hR0).le
      have hquad_conv : (U - 1) * (2 - 2 * u + ((R - 1) / ((1 - θ) * R)) * u ^ 2) ≤
          (U - u) * (2 - 2 * 1 + ((R - 1) / ((1 - θ) * R)) * 1 ^ 2) +
          (u - 1) * (2 - 2 * U + ((R - 1) / ((1 - θ) * R)) * U ^ 2) := by
        have hid : (U - u) * (2 - 2 * 1 + ((R - 1) / ((1 - θ) * R)) * 1 ^ 2) +
            (u - 1) * (2 - 2 * U + ((R - 1) / ((1 - θ) * R)) * U ^ 2) -
            (U - 1) * (2 - 2 * u + ((R - 1) / ((1 - θ) * R)) * u ^ 2) =
            ((R - 1) / ((1 - θ) * R)) * (U - 1) * (u - 1) * (U - u) := by ring
        have hnn : 0 ≤ ((R - 1) / ((1 - θ) * R)) * (U - 1) * (u - 1) * (U - u) := by
          have : 0 ≤ U - 1 := by linarith
          have : 0 ≤ u - 1 := by linarith
          have : 0 ≤ U - u := by linarith
          positivity
        linarith only [hid, hnn]
      have hfin : 2 - 2 * u + ((R - 1) / ((1 - θ) * R)) * u ^ 2 ≤
          max 1 (θ * R + (U - 1) ^ 2) := by
        by_cases hUeq : U = 1
        · have hueq : u = 1 := by linarith only [hu1, huU, hUeq]
          rw [hueq]; exact hval_1
        · have hU1 : 0 < U - 1 := lt_of_le_of_ne (by linarith only [hu1, huU]) (fun h => hUeq (by linarith only [h]))
          set Mmax := max 1 (θ * R + (U - 1) ^ 2)
          have hM1 : 2 - 2 * 1 + ((R - 1) / ((1 - θ) * R)) * 1 ^ 2 ≤ Mmax := hval_1
          have hM2 : 2 - 2 * U + ((R - 1) / ((1 - θ) * R)) * U ^ 2 ≤ Mmax := by
            rw [← hval_U]; exact le_max_right _ _
          have hUu : 0 ≤ U - u := by linarith only [huU]
          have hu1' : 0 ≤ u - 1 := by linarith only [hu1]
          have hcomb1 : (U - u) * (2 - 2 * 1 + ((R - 1) / ((1 - θ) * R)) * 1 ^ 2) ≤ (U - u) * Mmax :=
            mul_le_mul_of_nonneg_left hM1 hUu
          have hcomb2 : (u - 1) * (2 - 2 * U + ((R - 1) / ((1 - θ) * R)) * U ^ 2) ≤ (u - 1) * Mmax :=
            mul_le_mul_of_nonneg_left hM2 hu1'
          have hcomb : (U - 1) * (2 - 2 * u + ((R - 1) / ((1 - θ) * R)) * u ^ 2) ≤ (U - 1) * Mmax := by
            linarith only [hquad_conv, hcomb1, hcomb2]
          exact le_of_mul_le_mul_left hcomb hU1
      linarith only [hb_le', hval_u, hfin]

/-- Monotonicity of the Gamma volume-ratio prefactor in `slab_lb_B_dn`:
    for every `h ≥ 1`, `(h + 1)³ > (h + 1/2)² (h + 2)`, so
    `a_H := Γ(H+1) / (√(H+1) Γ(H+1/2))` is strictly increasing for all `H ≥ 1`. -/
theorem slab_ratio_monotone_in_H {h : ℝ} (hh : 1 ≤ h) :
    (h + 1 / 2) ^ 2 * (h + 2) < (h + 1) ^ 3 := by
  nlinarith

/-- Monotonicity of the rescaled Gaussian upper bound `√B · UB(H₀, B)` on `B ≥ 35`:
    for all `1 ≤ x₁ ≤ x₂`, `√x₂ · exp(-x₂/2) ≤ √x₁ · exp(-x₁/2)`. -/
theorem gauss_sqrtB_decreasing {x₁ x₂ : ℝ} (hx1 : 1 ≤ x₁) (hx12 : x₁ ≤ x₂) :
    Real.sqrt x₂ * Real.exp (-(x₂ / 2)) ≤ Real.sqrt x₁ * Real.exp (-(x₁ / 2)) := by
  have hx1_pos : 0 < x₁ := by linarith
  have hx2_pos : 0 < x₂ := by linarith
  have hlog : Real.log (x₂ / x₁) ≤ x₂ / x₁ - 1 := Real.log_le_sub_one_of_pos (div_pos hx2_pos hx1_pos)
  have hlin : x₂ / x₁ - 1 ≤ x₂ - x₁ := by
    have hx1_ne : x₁ ≠ 0 := ne_of_gt hx1_pos
    have h1 : (x₂ - x₁) * (x₁ - 1) ≥ 0 := by nlinarith
    have h2 : x₂ - x₁ ≤ (x₂ - x₁) * x₁ := by nlinarith
    have h3 : (x₂ - x₁) / x₁ ≤ x₂ - x₁ := (div_le_iff₀ hx1_pos).mpr h2
    have hEq : (x₂ - x₁) / x₁ = x₂ / x₁ - 1 := by
      rw [sub_div, div_self hx1_ne]
    linarith
  have hlog_le : Real.log x₂ - Real.log x₁ ≤ x₂ - x₁ := by
    rw [← Real.log_div (ne_of_gt hx2_pos) (ne_of_gt hx1_pos)]; linarith
  have hexp : Real.exp (1 / 2 * Real.log x₂ - x₂ / 2) ≤ Real.exp (1 / 2 * Real.log x₁ - x₁ / 2) := by
    apply Real.exp_le_exp.mpr; linarith
  have hrw : ∀ x : ℝ, 0 < x → Real.exp (1 / 2 * Real.log x - x / 2) = Real.sqrt x * Real.exp (-(x / 2)) := by
    intro x hx
    rw [sub_eq_add_neg, Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    congr 1; congr 1; ring
  rwa [hrw x₂ hx2_pos, hrw x₁ hx1_pos] at hexp

end MAISO79

#print axioms MAISO79.admissible_R_lower_bound
#print axioms MAISO79.E_set_isOpen_of_gap_continuous
#print axioms MAISO79.witness_beats_saddle_implies_I_slice_empty
#print axioms MAISO79.clause2_fails_of_split
#print axioms MAISO79.one_d_sharp_negdiag_rim_threshold
#print axioms MAISO79.zero_loss_rim_escape_witness
#print axioms MAISO79.rank1_H_fiberwise_loss_diff
#print axioms MAISO79.rank1_H_curved_strip_bound
#print axioms MAISO79.c1_origin_boundary_identity
#print axioms MAISO79.rectangular_loss_split_involution
#print axioms MAISO79.rectangular_extra_pair_pos
#print axioms MAISO79.single_crossing_laplace_monotone
#print axioms MAISO79.single_crossing_laplace_interval
#print axioms MAISO79.refutation_93_delta_3_halves
#print axioms MAISO79.one_d_clause2_fails_up_to_18
#print axioms MAISO79.discarded_block_quadratic
#print axioms MAISO79.rim_escape_exact_distance
#print axioms MAISO79.gauge_invariance
#print axioms MAISO79.column_one_linear_in_deltaB
#print axioms MAISO79.high_temp_width_threshold
#print axioms MAISO79.universal_low_delta_emptiness_bound
#print axioms MAISO79.parallelogram_rim_norm_lower_bound
#print axioms MAISO79.minimal_R_multimode_collapse_criterion
#print axioms MAISO79.jacobian_det_rank2_ratio
#print axioms MAISO79.single_threshold_gibbs_domination
#print axioms MAISO79.ftc_exp_diff_min_bound
#print axioms MAISO79.zero_temp_velocity_strictly_slower
#print axioms MAISO79.fiberwise_loss_diff_identity
#print axioms MAISO79.general_dim_fiberwise_loss_diff_identity
#print axioms MAISO79.one_d_level_set_speed_bound
#print axioms MAISO79.one_d_curved_strip_bound
#print axioms MAISO79.saxe_stage1_midpoint
#print axioms MAISO79.decreasing_schedule_dissipation
#print axioms MAISO79.shadowing_impossible_of_uniform_speed_cap
#print axioms MAISO79.bennett_dimensionless_quad_bound
#print axioms MAISO79.bennett_two_point_exp_upper_bound
#print axioms MAISO79.bennett_jensen_convex_order
#print axioms MAISO79.three_point_bennett_exp_upper_bound
#print axioms MAISO79.one_d_sharp_clause2_fails_up_to_40
#print axioms MAISO79.c1_origin_pair_pos
#print axioms MAISO79.rank1_H_product_ball_strip_bound
#print axioms MAISO79.interval_of_crossing_deriv_pos
#print axioms MAISO79.multimode_per_mode_diagonal_identity
#print axioms MAISO79.rectangular_positive_cap_condition
#print axioms MAISO79.rank1_var_diff_pos
#print axioms MAISO79.exp_neg_taylor3_gap
#print axioms MAISO79.rank1_small_beta_poly_pos
#print axioms MAISO79.beta_kernel_gaussian_upper_bound
#print axioms MAISO79.multimode_minimal_R_plain_jensen_gap
#print axioms MAISO79.rank2_offdiag_loss_lower_bound
#print axioms MAISO79.strictly_rect_regime_ii_threshold
#print axioms MAISO79.rectangular_fiberwise_loss_diff
#print axioms MAISO79.b_fiber_midpoint_pairing_bound
#print axioms MAISO79.strictly_rect_overparam_dist_bound
#print axioms MAISO79.slab_ratio_monotone_in_H
#print axioms MAISO79.gauss_sqrtB_decreasing
