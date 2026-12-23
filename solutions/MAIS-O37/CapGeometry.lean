import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric and comparison certificates for the two-cap population problem. -/

open scoped RealInnerProductSpace
open Filter
namespace CapGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- An active unit atom touching a residual in the closed penalty ball
must be parallel to that residual. -/
theorem touch {u r : E} {l : ℝ} (hu : ‖u‖ = 1) (hl : 0 < l)
    (h : ⟪u,r⟫ = l) (hb : ‖r‖ ≤ l) : l • u = r := by
  apply norm_sub_eq_zero_iff.mp
  have hsq := norm_sub_sq_real (l • u) r
  rw [real_inner_smul_left, h, norm_smul, Real.norm_of_nonneg hl.le, hu] at hsq
  nlinarith [norm_nonneg r, norm_nonneg (l • u - r)]

/-- Outside a finite union of atom lines a datum above threshold has
residual strictly outside the penalty ball. `active` is the active KKT equality. -/
theorem residual_large (u : ι → E) (z : ι → ℝ) (r y : E) (l : ℝ)
    (hl : 0 < l) (hy : l < ‖y‖) (hu : ∀ i, ‖u i‖ = 1)
    (hz : ∀ i, 0 ≤ z i) (active : ∀ i, 0 < z i → ⟪u i,r⟫ = l)
    (decomp : y = r + ∑ i, z i • u i) (off : ∀ i (t : ℝ), y ≠ t • u i) : l < ‖r‖ := by
  by_contra! hb
  have pos : ∃ i, 0 < z i := by
    by_contra! hn
    have zero : ∀ i, z i = 0 := fun i => le_antisymm (hn i) (hz i)
    simp [zero] at decomp
    rw [decomp] at hy
    exact (not_lt_of_ge hb) hy
  obtain ⟨i, hi⟩ := pos
  have hri := touch (hu i) hl (active i hi) hb
  have eq : ∀ j, z j • u j = z j • u i := by
    intro j
    rcases (hz j).eq_or_lt with hj | hj
    · simp [← hj]
    · have hrj := touch (hu j) hl (active j hj) hb
      have e : u j = u i := smul_right_injective E hl.ne' (hrj.trans hri.symm)
      rw [e]
  apply off i (l + ∑ j, z j)
  rw [decomp, add_smul, hri, Finset.sum_smul]
  exact congrArg (r + ·) (Finset.sum_congr rfl (fun j _ => eq j))

/-- A single additional atom strictly improves the pointwise cost. -/
theorem add_atom (r : E) (l : ℝ) (hl : 0 < l) (hr : l < ‖r‖) :
    ∃ w : E, ‖w‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧
      ‖r - t • w‖^2 / 2 + l*t < ‖r‖^2 / 2 := by
  have hp : 0 < ‖r‖ := hl.trans hr
  let w := ‖r‖⁻¹ • r
  have hw : ‖w‖ = 1 := by
    unfold w; rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  have e : ⟪r,w⟫ = ‖r‖ := by
    unfold w; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨w, hw, ‖r‖-l, sub_pos.mpr hr, ?_⟩
  rw [norm_sub_sq_real, real_inner_smul_right, e, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hr.le), hw]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]

/-- The active columns have nonnegative mutual products in the high-penalty band. -/
theorem active_dot {u v r : E} {l : ℝ} (hl : 0 < l) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hr : ‖r‖^2 ≤ 2*l^2) (ha : ⟪u,r⟫ = l)
    (hb : ⟪v,r⟫ = l) : 0 ≤ ⟪u,v⟫ := by
  have e := norm_sub_sq_real (l • (u+v)) r
  rw [norm_smul, Real.norm_of_nonneg hl.le, mul_pow, norm_add_sq_real, hu, hv,
      real_inner_smul_left, inner_add_left, ha, hb] at e
  have h : 0 ≤ l^2 * ⟪u,v⟫ := by nlinarith [sq_nonneg ‖l • (u+v) - r‖]
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos hl)

theorem active_inside (u : ι → E) (z : ι → ℝ) (r y : E) (l : ℝ)
    (hl : 0 < l) (hr : ‖r‖^2 ≤ 2*l^2) (hu : ∀ i, ‖u i‖ = 1)
    (hz : ∀ i, 0 ≤ z i) (active : ∀ i, 0 < z i → ⟪u i,r⟫ = l)
    (decomp : y = r + ∑ i, z i • u i) (i : ι) (hi : 0 < z i) :
    l < ⟪u i,y⟫ := by
  rw [decomp, inner_add_right, active i hi, inner_sum]
  apply lt_add_of_pos_right
  apply Finset.sum_pos'
  · intro j _
    rw [real_inner_smul_right]
    rcases (hz j).eq_or_lt with hj | hj
    · simp [← hj]
    exact mul_nonneg hj.le (active_dot hl (hu i) (hu j) hr (active i hi) (active j hj))
  · exact ⟨i, Finset.mem_univ i, by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu]; simpa⟩

/-- After assigning an isolated response patch to each atom, any allocation
to the lower-weight cap is strictly suboptimal, including a partial allocation. -/
theorem heavier (a b g : ℝ) (m i : ℕ) (ha : b < a) (hg : 0 < g) (hi : i < m) :
    g*(a*i+b*(m-i : ℝ)) < g*(a*m) := by
  apply mul_lt_mul_of_pos_left _ hg
  have h : (i : ℝ) < m := Nat.cast_lt.mpr hi
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr h)]

/-- A numerical test with shrinking margin and a barrier. The hypotheses on
`h` are supplied by the analytic growth and compactness arguments in the note. -/
theorem eventual_test (present : Prop) (h approx barrier : ℕ → ℝ)
    (pos : ∀ j, 0 < barrier j)
    (err : ∀ j, |approx j - h j| ≤ barrier j / 4)
    (yes : present → ∀ᶠ j in atTop, h j = 0)
    (no : ¬ present → ∀ᶠ j in atTop, barrier j ≤ h j) :
    ∀ᶠ j in atTop, (approx j < barrier j / 2 ↔ present) := by
  by_cases hh : present
  · filter_upwards [yes hh] with j hj
    exact iff_of_true (by linarith [(abs_le.mp (err j)).2, pos j]) hh
  · filter_upwards [no hh] with j hj
    exact iff_of_false (by linarith [(abs_le.mp (err j)).1, pos j]) hh

/-- Exact pointwise excess over a continuum of available directions. -/
theorem excess (u : ι → E) (z : ι → ℝ) (w : E) (t l : ℝ) (hw : ‖w‖ = 1) :
    ‖t • w - ∑ i, z i • u i‖^2 / 2 + l * (∑ i, z i) -
      (t^2/2 - (t-l)^2/2) =
      ‖(t-l) • w - ∑ i, z i • u i‖^2 / 2 +
      l * ∑ i, z i * (1 - ⟪w, u i⟫) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, hw, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_left, inner_sum]
  simp_rw [real_inner_smul_right, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

/-- A lower bound for the angular part of the excess at any total mass. -/
theorem angular (u : ι → E) (z : ι → ℝ) (w : E) (d : ℝ) (hw : ‖w‖ = 1)
    (hu : ∀ i, ‖u i‖ = 1) (hz : ∀ i, 0 ≤ z i) (hd : ∀ i, d ≤ ‖w - u i‖^2) :
    d / 2 * (∑ i, z i) ≤ ∑ i, z i * (1 - ⟪w, u i⟫) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm (d / 2)]
  apply mul_le_mul_of_nonneg_left _ (hz i)
  have e := hd i
  rw [norm_sub_sq_real, hw, hu] at e
  linarith

/-- Six successive strict dimension drops, using dimension plus one for rank. -/
theorem six_steps {X : Type*} (D : Set X → Set X) (B : Set X) (C : Set X)
    (rank : Set X → ℕ) (start : rank C ≤ 6)
    (zero : ∀ E, rank E = 0 ↔ E ⊆ B)
    (keep : ∀ E, B ⊆ E → B ⊆ D E) (base : B ⊆ C)
    (dec : ∀ E, B ⊆ E → ¬ E ⊆ B → rank (D E) < rank E)
    (shrink : ∀ E, D E ⊆ E) : D^[6] C = B := by
  suffices h : ∀ n, B ⊆ D^[n] C ∧ rank (D^[n] C) ≤ 6 - n by
    have ⟨hb, hr⟩ := h 6
    exact Set.Subset.antisymm ((zero _).mp (by omega)) hb
  intro n
  induction n with
  | zero => exact ⟨base, start⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨keep _ ih.1, ?_⟩
    by_cases hs : D^[n] C ⊆ B
    · rw [(zero _).mpr ((shrink _).trans hs)]; exact Nat.zero_le _
    · have := dec _ ih.1 hs
      have := ih.2
      omega

#print axioms excess
#print axioms angular
#print axioms six_steps
#print axioms touch
#print axioms residual_large
#print axioms add_atom
#print axioms active_dot
#print axioms active_inside
#print axioms heavier
#print axioms eventual_test

end CapGeometry
