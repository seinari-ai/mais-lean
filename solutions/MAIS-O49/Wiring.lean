import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic and order-theoretic components of the wiring frontier calculation.
See PROOF_NOTE.md for the construction of the finite one-axis lists, the
population integrals and the geometrical recovery arguments. -/
namespace Wiring
open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section

def variance (q : ℝ) := q/3 - q^2/4

def saving (q r A B : ℝ) := A^2 / B - r*q^2/4

theorem ray (q r A B t : ℝ) (hb : 0 < B) :
    r*q/3 - 2*t*A + t^2*B =
      r*variance q - saving q r A B + B*(t-A/B)^2 := by
  unfold variance saving
  field_simp
  ring

/-- Finite convolution over the number of columns spent, retaining all tie values. -/
def table (g : ℕ → List ℝ) : ℕ → ℕ → List ℝ
  | 0, _ => [0]
  | n+1, m => (List.range (m+1)).flatMap fun r =>
      (g r).flatMap fun a => (table g n (m-r)).map (a + ·)

theorem table_exact (g : ℕ → List ℝ) (n m : ℕ) (v : ℝ) :
    v ∈ table g n m ↔ ∃ l : List (ℕ × ℝ), l.length = n ∧
      (l.map Prod.fst).sum ≤ m ∧ (∀ x ∈ l, x.2 ∈ g x.1) ∧ (l.map Prod.snd).sum = v := by
  induction n generalizing m v with
  | zero =>
    simp [table, List.length_eq_zero_iff, eq_comm]
  | succ n ih =>
    simp only [table, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨r, hr, a, ha, b, hb, rfl⟩
      obtain ⟨l, hl, hsum, hg, hval⟩ := (ih _ _).mp hb
      refine ⟨(r,a)::l, by simp [hl], ?_, ?_, by simp [hval]⟩
      · simp only [List.map_cons, List.sum_cons]
        omega
      · simpa using And.intro ha hg
    · rintro ⟨l, hl, hsum, hg, rfl⟩
      cases l with
      | nil => simp at hl
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        simp only [List.map_cons, List.sum_cons] at hsum ⊢
        refine ⟨x.1, by omega, x.2, hg x (by simp), (xs.map Prod.snd).sum, ?_, rfl⟩
        apply (ih _ _).mpr
        exact ⟨xs, hl, by omega, fun y hy => hg y (by simp [hy]), rfl⟩

/-- Strict sublevels distinguish the infima even when they are not attained. -/
theorem compare_frontiers (P Q : Set ℝ) (hp : P.Nonempty) (hq : Q.Nonempty)
    (bp : BddBelow P) (bq : BddBelow Q) :
    sInf P < sInf Q ↔ ∃ t, (∃ a ∈ P, a < t) ∧ ¬ ∃ b ∈ Q, b < t := by
  simp_rw [← csInf_lt_iff bp hp, ← csInf_lt_iff bq hq]
  exact ⟨fun h => ⟨sInf Q, h, lt_irrefl _⟩, fun ⟨_, h, k⟩ => h.trans_le (le_of_not_gt k)⟩

/-- A code with nonnegative residual slacks and complementary support is optimal.
`d` is the difference of the two synthesized vectors and `r` the candidate residual. -/
theorem code_certificate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (D : ι → E) (a b : ι → ℝ) (r : E) (τ : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, ⟪r, D i⟫ ≤ τ)
    (hc : ∀ i, a i * (τ - ⟪r, D i⟫) = 0) :
    ‖r‖^2 + 2*τ*(∑ i, a i) ≤
      ‖r - ∑ i, (b i - a i) • D i‖^2 + 2*τ*(∑ i, b i) := by
  have h : 0 ≤ ∑ i, (b i - a i)*(τ - ⟪r, D i⟫) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [sub_mul, hc, sub_zero]
    exact mul_nonneg (hb i) (sub_nonneg.mpr (hs i))
  simp_rw [mul_sub (b _ - a _), Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  rw [Finset.sum_sub_distrib] at h
  rw [norm_sub_sq_real, inner_sum]
  simp_rw [real_inner_smul_right]
  nlinarith [sq_nonneg ‖∑ i, (b i - a i) • D i‖]

/-- The integral on a uniform target for slope d and clipping point t in [0,1]. -/
def clipped (d t : ℝ) := t^3/3 + (1-d)^2*(1-t^3)/3 + d*(1-d)*t*(1-t^2) + d^2*t^2*(1-t)

theorem clip_identity (d t : ℝ) (hd : 1 ≤ d) :
    clipped d t - (d-1)^2/(3*(d+1)^2) =
      d*(d+2-(d+1)*t)*((d+1)*t-d+1)^2/(3*(d+1)^2) := by
  have hd' : d+1 > 0 := by linarith
  unfold clipped
  field_simp
  ring

theorem clip_floor (d t : ℝ) (hd : 1 ≤ d) (ht : t ≤ 1) :
    (d-1)^2/(3*(d+1)^2) ≤ clipped d t := by
  apply sub_nonneg.mp
  rw [clip_identity d t hd]
  have hd0 : 0 < d := by linarith
  have h : 0 < d+2-(d+1)*t := by nlinarith
  positivity

def f (x : ℝ) := (x/(2+x))^2

theorem tangent (t x : ℝ) (ht : 0 < t) (hlt : t ≤ 1/4) (hx : 0 ≤ x) (hlx : x ≤ 1/4) :
    f t + 4*t/(2+t)^3 * (x-t) ≤ f x := by
  have hp : 0 < 2 - t*x - t := by nlinarith
  have hid : f x - (f t + 4*t/(2+t)^3*(x-t)) =
      4*(x-t)^2*(2-t*x-t)/((2+t)^3*(2+x)^2) := by
    unfold f
    field_simp
    ring
  apply sub_nonneg.mp
  rw [hid]
  positivity

theorem orthogonal_bound (q η x y : ℝ) (hq : 0 < q) (he : 0 < η) (he' : η ≤ 1/4)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ η) (hy' : y ≤ η) (hs : η ≤ x+y) :
    2*q/3*(η/(4+η))^2 ≤ q/3*(f x + f y) := by
  have ht : 0 < η/2 := by positivity
  have hlt : η/2 ≤ 1/4 := by linarith
  have h := tangent (η/2) x ht hlt hx (hx'.trans he')
  have k := tangent (η/2) y ht hlt hy (hy'.trans he')
  have e : f (η/2) = (η/(4+η))^2 := by unfold f; field_simp; ring
  have hpos : 0 ≤ 4*(η/2)/(2+η/2)^3 := by positivity
  have hadd : 2*f (η/2) ≤ f x + f y := by
    linarith [mul_nonneg hpos (sub_nonneg.mpr hs)]
  rw [e] at hadd
  nlinarith [mul_le_mul_of_nonneg_left hadd hq.le]

/-- The collinear interference floor strictly exceeds the orthogonal infimum. -/
theorem collinear_gap (q η : ℝ) (hq : 0 < q) (he : 0 < η) (hs : 16*η^2 ≤ q) :
    2*q/3*(η/(4+η))^2 < q^2/256 := by
  field_simp
  nlinarith [mul_nonneg hq.le (sq_nonneg η), mul_pos hq he]

/-- Any negative right derivative gives strict improvement within any positive budget. -/
theorem improvement (L : ℝ → ℝ) (d c : ℝ) (hd : d < 0) (hc : 0 < c)
    (h : HasDerivAt L d 0) : ∃ x ∈ Ioo 0 c, L x < L 0 := by
  have hh := h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a := 0))
  obtain ⟨x, hx, hs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hc)).and
    (hh.eventually_lt_const hd)).exists
  refine ⟨x, hx, ?_⟩
  simp only [zero_add, smul_eq_mul] at hs
  have hx0 : 0 < x := hx.1
  have := mul_neg_of_pos_of_neg hx0 hs
  rw [← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul] at this
  exact sub_neg.mp this

#print axioms ray
#print axioms table_exact
#print axioms compare_frontiers
#print axioms code_certificate
#print axioms clip_floor
#print axioms orthogonal_bound
#print axioms collinear_gap
#print axioms improvement
end
end Wiring
