import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The selection law: atom extraction, dead-neuron correction and absolute
summability of the two series, including the summable quadrature errors. -/
namespace Frequency.Law
open Filter Topology Finset

noncomputable def atom (x : ℝ) : ℝ := if x = 0 then 1 else 0

theorem mass_limit {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Tendsto (fun n : ℕ => (1-x)^n) atTop (𝓝 (atom x)) := by
  by_cases h : x = 0
  · simp [h, atom]
  · rw [atom, if_neg h]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by
      have := lt_of_le_of_ne hx (Ne.symm h)
      linarith)

theorem active_pair (b x y : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    atom b - atom (b+x) - atom (b+y) + atom (b+x+y) =
      if b = 0 ∧ 0 < x ∧ 0 < y then 1 else 0 := by
  by_cases z : b = 0
  · subst b
    rcases hx.eq_or_lt with h | h <;> rcases hy.eq_or_lt with k | k
    · simp [← h, ← k, atom]
    · simp [← h, atom, k.ne']
    · simp [← k, atom, h.ne']
    · simp [atom, h, k, h.ne', k.ne', (add_pos h k).ne']
  · have hb' := lt_of_le_of_ne hb (Ne.symm z)
    have p : 0 < b+x := by linarith
    have q : 0 < b+y := by linarith
    have r : 0 < b+x+y := by linarith
    simp [atom, z, p.ne', q.ne', r.ne']

theorem detector_limit {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : b+x+y ≤ 1) :
    Tendsto (fun n : ℕ => (1-b)^n - (1-(b+x))^n - (1-(b+y))^n + (1-(b+x+y))^n)
      atTop (𝓝 (if b = 0 ∧ 0 < x ∧ 0 < y then 1 else 0 : ℝ)) := by
  rw [← active_pair b x y hb hx hy]
  exact (((mass_limit hb (by linarith)).sub
    (mass_limit (add_nonneg hb hx) (by linarith))).sub
    (mass_limit (add_nonneg hb hy) (by linarith))).add
    (mass_limit (by linarith) ht)

/-- An atom is one minus a nonnegative series. -/
theorem outer_series (a : ℕ → ℝ) {p : ℝ} (h : Tendsto a atTop (𝓝 p))
    (ha : Antitone a) (h0 : a 0 = 1) :
    HasSum (fun n => a n - a (n+1)) (1-p) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr
    (ha (Nat.le_succ n))) _).mpr
  have e : ∀ n, ∑ i ∈ range n, (a i - a (i+1)) = 1-a n := by
    intro n
    rw [← h0, ← neg_sub, ← sum_range_sub a n, ← sum_neg_distrib]
    simp only [neg_sub]
  simp_rw [e]
  exact tendsto_const_nhds.sub h

/-- The inner rule: absolutely summable increments recover the endpoint. -/
theorem inner_series (a : ℕ → ℝ) {p : ℝ} (h : Tendsto a atTop (𝓝 p))
    (hv : ∃ C, ∀ n, ∑ i ∈ range n, |a (i+1)-a i| ≤ C) :
    HasSum (fun i => a (i+1) - a i) (p - a 0) := by
  obtain ⟨C, hv⟩ := hv
  have hs : Summable fun i => ‖a (i+1) - a i‖ := by
    simp_rw [Real.norm_eq_abs]
    exact summable_of_sum_range_le (fun i => abs_nonneg _) hv
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  simp_rw [sum_range_sub]
  exact h.sub_const _

theorem perturbation (a f : ℕ → ℝ) {p : ℝ} (h : Tendsto f atTop (𝓝 p))
    (hv : ∃ C, ∀ n, ∑ i ∈ range n, |f (i+1)-f i| ≤ C)
    (he : ∀ i, |a i - f i| ≤ (1/2:ℝ)^i) :
    HasSum (fun i => a (i+1) - a i) (p - a 0) := by
  have he' : Summable (fun i => a i - f i) := by
    apply Summable.of_norm
    simp_rw [Real.norm_eq_abs]
    exact Summable.of_nonneg_of_le (fun i => abs_nonneg _) he
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have ha := he'.hasSum
  have htail := (hasSum_nat_add_iff' 1).mpr ha
  have hr := (inner_series f h hv).add (htail.sub ha)
  simp only [sum_range_one] at hr
  convert hr using 1
  · funext i; ring
  · ring

/-- Coefficient recurrence from (1-z²)Y'(z)=α V(Y(z)). -/
theorem recurrence (d : ℕ) (next prev α v : ℝ)
    (h : (d+1:ℝ)*next - prev = α*v) : next = (α*v+prev)/(d+1:ℝ) := by
  apply (eq_div_iff (by positivity : (d+1:ℝ) ≠ 0)).mpr
  linarith

/-- Coordinate checks for the bounded polynomial equations, with y=hθ and
    dot denoting the new clock d/ds=h⁴ d/dt. -/
theorem compactify (h θ y b g : ℝ) (hy : y = h*θ) :
    -h^4*g*θ + h*(h^2*b) = h^3*(b-y*g) := by
  rw [hy]; ring

theorem sphere_invariant (h g r : ℝ) (hr : h^2 + r = 1) :
    2*h*(-h^4*g) + 2*h^3*(g-r*g) = 0 := by
  rw [show r = 1-h^2 by linarith]; ring

theorem geometric_step (u : ℝ) (n : ℕ) :
    (1-u)^n - (1-u)^(n+1) = u*(1-u)^n := by rw [pow_succ]; ring

#print axioms compactify
#print axioms sphere_invariant
#print axioms geometric_step
#print axioms mass_limit
#print axioms active_pair
#print axioms detector_limit
#print axioms outer_series
#print axioms inner_series
#print axioms perturbation
#print axioms recurrence
end Frequency.Law
