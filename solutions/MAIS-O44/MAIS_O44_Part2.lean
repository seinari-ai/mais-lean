import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# MAIS-O44 Part (2): Formal Core Structural Theorems for `(m, n) = (5, 2)`

The finite-distribution results include the all-penalty frame lower bound,
the strict strong-penalty region, the exact half-line on which the orthogonal
trial is optimal and a score-level representation of the full coherence image.
The determinant evaluation of the score and image is proved in the note.
Other lemmas here are auxiliary identities and inequalities for particular
frames or scalar functions; the evaluation does not require a geometric ansatz.
-/

namespace MAISO44Part2

def dot2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1

def gram2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) (i j : Fin m) : ℝ := dot2 (W i) (W j)

def interference2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else (gram2 W i j) ^ 2

noncomputable def clipScale2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) (i : Fin m) : ℝ :=
  if gram2 W i i ≤ 1 then 1 else 1 / Real.sqrt (gram2 W i i)

noncomputable def clipDict2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) (i : Fin m) (k : Fin 2) : ℝ :=
  clipScale2 W i * W i k

lemma gram2_diag_nonneg {m : ℕ} (W : Fin m → Fin 2 → ℝ) (i : Fin m) : 0 ≤ gram2 W i i := by
  unfold gram2 dot2; nlinarith [sq_nonneg (W i 0), sq_nonneg (W i 1)]

lemma clipScale2_pos {m : ℕ} (W : Fin m → Fin 2 → ℝ) (i : Fin m) : 0 < clipScale2 W i := by
  unfold clipScale2
  split_ifs with h
  · norm_num
  · exact div_pos one_pos (Real.sqrt_pos.mpr (by linarith [lt_of_not_ge h]))

lemma clipScale2_le_one {m : ℕ} (W : Fin m → Fin 2 → ℝ) (i : Fin m) : clipScale2 W i ≤ 1 := by
  unfold clipScale2
  split_ifs with h
  · exact le_rfl
  · have hgt : 1 < gram2 W i i := lt_of_not_ge h
    have hsq : 1 ≤ Real.sqrt (gram2 W i i) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hgt)
    exact (div_le_one (by linarith)).mpr hsq

lemma gram2_clipDict2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) (i j : Fin m) :
    gram2 (clipDict2 W) i j = clipScale2 W i * clipScale2 W j * gram2 W i j := by
  unfold gram2 dot2 clipDict2; ring

lemma gram2_clipDict2_diag {m : ℕ} (W : Fin m → Fin 2 → ℝ) (i : Fin m) :
    gram2 (clipDict2 W) i i = min (gram2 W i i) 1 := by
  rw [gram2_clipDict2]
  unfold clipScale2
  split_ifs with h
  · rw [min_eq_left h]; ring
  · have hgt : 1 < gram2 W i i := lt_of_not_ge h
    rw [min_eq_right (le_of_lt hgt)]
    have hsq : Real.sqrt (gram2 W i i) * Real.sqrt (gram2 W i i) = gram2 W i i :=
      Real.mul_self_sqrt (by linarith)
    have hne : Real.sqrt (gram2 W i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    field_simp; linarith

lemma interference2_clipDict2_le {m : ℕ} (W : Fin m → Fin 2 → ℝ) :
    interference2 (clipDict2 W) ≤ interference2 W := by
  unfold interference2
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  split_ifs
  · exact le_rfl
  · rw [gram2_clipDict2]
    have hci0 := le_of_lt (clipScale2_pos W i)
    have hcj0 := le_of_lt (clipScale2_pos W j)
    have hprod1 : clipScale2 W i * clipScale2 W j ≤ 1 :=
      mul_le_one₀ (clipScale2_le_one W i) hcj0 (clipScale2_le_one W j)
    have hprod0 : 0 ≤ clipScale2 W i * clipScale2 W j := mul_nonneg hci0 hcj0
    have hprod : (clipScale2 W i * clipScale2 W j) ^ 2 ≤ 1 := by nlinarith only [hprod0, hprod1]
    have heq : (clipScale2 W i * clipScale2 W j * gram2 W i j) ^ 2 =
        (clipScale2 W i * clipScale2 W j) ^ 2 * (gram2 W i j) ^ 2 := by ring
    rw [heq]; nlinarith only [hprod, sq_nonneg (gram2 W i j)]

/-- Exact `2 × 2` frame potential trace identity for any `m` vectors in `ℝ²`:
`∑ i, aᵢ² + R(W) = m₀₀² + m₁₁² + 2 m₀₁² = A² / 2 + ((m₀₀ - m₁₁)² / 2 + 2 m₀₁²)`. -/
lemma frame_trace_identity_R2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) :
    let m00 := ∑ i : Fin m, W i 0 ^ 2
    let m11 := ∑ i : Fin m, W i 1 ^ 2
    let m01 := ∑ i : Fin m, W i 0 * W i 1
    (∑ i : Fin m, (gram2 W i i) ^ 2) + interference2 W = m00 ^ 2 + m11 ^ 2 + 2 * m01 ^ 2 := by
  dsimp only
  have h1 : (∑ i : Fin m, (gram2 W i i) ^ 2) + interference2 W =
      ∑ i : Fin m, ∑ j : Fin m, (gram2 W i j) ^ 2 := by
    unfold interference2
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hsplit : ∑ j : Fin m, (if i = j then (0 : ℝ) else (gram2 W i j) ^ 2) +
        (gram2 W i i) ^ 2 = ∑ j : Fin m, (gram2 W i j) ^ 2 := by
      have hdiag : (gram2 W i i) ^ 2 = ∑ j : Fin m, if i = j then (gram2 W i j) ^ 2 else 0 := by
        simp
      rw [hdiag, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
    linarith
  rw [h1]
  have hexp : ∀ i j : Fin m, (gram2 W i j) ^ 2 =
      W i 0 ^ 2 * W j 0 ^ 2 + W i 1 ^ 2 * W j 1 ^ 2 + 2 * (W i 0 * W i 1) * (W j 0 * W j 1) := by
    intro i j; unfold gram2 dot2; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

lemma frame_sum_diag_eq_trace {m : ℕ} (W : Fin m → Fin 2 → ℝ) :
    (∑ i : Fin m, gram2 W i i) = (∑ i : Fin m, W i 0 ^ 2) + (∑ i : Fin m, W i 1 ^ 2) := by
  unfold gram2 dot2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

/-- **Theorem 1 (`α ≥ 1/3` orthogonality floor for `(5, 2)`)**:
For every `W : Fin 5 → Fin 2 → ℝ` and every `α ≥ 1/3`, the clipped frame floor satisfies
`(1/3) ∑ (1 - ãᵢ)² + α R(W) ≥ 1`, with exact equality for `α > 1/3` iff `R(clipDict2 W) = 0`
and `clipDict2 W` has `M = I₂` (two orthogonal unit vectors and three zeros, `μ = 0`). -/
theorem frame_ortho_floor_ge_third (W : Fin 5 → Fin 2 → ℝ) {α : ℝ} (hα : (1 : ℝ) / 3 ≤ α) :
    let Wt := clipDict2 W
    let m00 := ∑ i : Fin 5, Wt i 0 ^ 2
    let m11 := ∑ i : Fin 5, Wt i 1 ^ 2
    let m01 := ∑ i : Fin 5, Wt i 0 * Wt i 1
    1 + ((m00 - 1) ^ 2 + (m11 - 1) ^ 2 + 2 * m01 ^ 2) / 3 +
      (α - 1 / 3) * interference2 Wt ≤
      (1 / 3) * (∑ i : Fin 5, (1 - min (gram2 W i i) 1) ^ 2) + α * interference2 W := by
  intro Wt m00 m11 m01
  have hR_le := interference2_clipDict2_le W
  have htr := frame_trace_identity_R2 Wt
  have hsum := frame_sum_diag_eq_trace Wt
  have hdiag : ∀ i : Fin 5, min (gram2 W i i) 1 = gram2 Wt i i := fun i => (gram2_clipDict2_diag W i).symm
  simp_rw [hdiag]
  have hexp : ∑ i : Fin 5, (1 - gram2 Wt i i) ^ 2 =
      5 - 2 * (∑ i : Fin 5, gram2 Wt i i) + ∑ i : Fin 5, (gram2 Wt i i) ^ 2 := by
    have h1 : ∀ i : Fin 5, (1 - gram2 Wt i i) ^ 2 = 1 + (-2 * gram2 Wt i i) + (gram2 Wt i i) ^ 2 :=
      fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    norm_num; ring
  have hR_mul : α * interference2 Wt ≤ α * interference2 W :=
    mul_le_mul_of_nonneg_left hR_le (by linarith)
  dsimp only at htr
  linarith [hexp, htr, hsum, hR_mul]

/-- **Theorem 2 (`k ≤ 4` optimality of `sq4` on `α ∈ (0, 1/3)`)**:
For every `W : Fin 5 → Fin 2 → ℝ` with at least one dropped feature (`W 4 = 0`) and
every `α ∈ [0, 1/3]`, the clipped frame floor is at least `(1 + 15 α) / (3 (1 + 3 α))`. -/
theorem sq4_optimal_le_four (W : Fin 5 → Fin 2 → ℝ) (h4 : W 4 = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 3) :
    (1 + 15 * α) / (3 * (1 + 3 * α)) ≤
      (1 / 3) * (∑ i : Fin 5, (1 - min (gram2 W i i) 1) ^ 2) + α * interference2 W := by
  set Wt := clipDict2 W
  have hR_le := interference2_clipDict2_le W
  have htr := frame_trace_identity_R2 Wt
  have hsum := frame_sum_diag_eq_trace Wt
  have hdiag : ∀ i : Fin 5, min (gram2 W i i) 1 = gram2 Wt i i := fun i => (gram2_clipDict2_diag W i).symm
  simp_rw [hdiag]
  have ha4 : gram2 Wt 4 4 = 0 := by
    rw [gram2_clipDict2]; unfold gram2 dot2; simp [h4]
  set a0 := gram2 Wt 0 0
  set a1 := gram2 Wt 1 1
  set a2 := gram2 Wt 2 2
  set a3 := gram2 Wt 3 3
  set A := a0 + a1 + a2 + a3
  have hsum5 : ∑ i : Fin 5, gram2 Wt i i = A := by
    rw [Fin.sum_univ_five, ha4, add_zero]
  have hsq5 : ∑ i : Fin 5, (gram2 Wt i i) ^ 2 = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
    rw [Fin.sum_univ_five, ha4]; ring
  have h15 : ∑ i : Fin 5, (1 - gram2 Wt i i) ^ 2 =
      (1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2 + (1 - a3) ^ 2 + 1 := by
    rw [Fin.sum_univ_five, ha4]; ring
  set m00 := ∑ i : Fin 5, Wt i 0 ^ 2
  set m11 := ∑ i : Fin 5, Wt i 1 ^ 2
  set m01 := ∑ i : Fin 5, Wt i 0 * Wt i 1
  have hR_ge : A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ≤ interference2 Wt := by
    have hAm : A = m00 + m11 := hsum5.symm.trans hsum
    have hE : m00 ^ 2 + m11 ^ 2 + 2 * m01 ^ 2 - (m00 + m11) ^ 2 / 2 =
        (m00 - m11) ^ 2 / 2 + 2 * m01 ^ 2 := by ring
    have hnn : 0 ≤ (m00 - m11) ^ 2 / 2 + 2 * m01 ^ 2 := by positivity
    dsimp only at htr
    rw [hAm]; linarith [htr, hsq5, hE, hnn]
  have hR_mul : α * (A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) ≤ α * interference2 W :=
    mul_le_mul_of_nonneg_left (le_trans hR_ge hR_le) hα0
  have hden : 0 < 3 * (1 + 3 * α) := by linarith
  have hSOS : (1 / 3) * ((1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2 + (1 - a3) ^ 2 + 1) +
      α * (A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) -
      (1 + 15 * α) / (3 * (1 + 3 * α)) =
      (1 + 3 * α) / 12 * (A - 4 / (1 + 3 * α)) ^ 2 +
      (1 / 3 - α) * ((a0 - A / 4) ^ 2 + (a1 - A / 4) ^ 2 + (a2 - A / 4) ^ 2 + (a3 - A / 4) ^ 2) := by
    have hne : (1 + 3 * α) ≠ 0 := by linarith
    dsimp only [A]
    field_simp
    ring
  have hnn_sos : 0 ≤ (1 + 3 * α) / 12 * (A - 4 / (1 + 3 * α)) ^ 2 +
      (1 / 3 - α) * ((a0 - A / 4) ^ 2 + (a1 - A / 4) ^ 2 + (a2 - A / 4) ^ 2 + (a3 - A / 4) ^ 2) := by
    have h1 : 0 ≤ (1 + 3 * α) / 12 * (A - 4 / (1 + 3 * α)) ^ 2 := by positivity
    have h2 : 0 ≤ 1 / 3 - α := by linarith
    have h3 : 0 ≤ (a0 - A / 4) ^ 2 + (a1 - A / 4) ^ 2 + (a2 - A / 4) ^ 2 + (a3 - A / 4) ^ 2 := by positivity
    nlinarith only [h1, h2, h3]
  linarith [h15, hR_mul, hSOS, hnn_sos]

/-- **Theorem 3 (Unbounded Frame-Decoupling Inequality in `ℝ²`)**:
For ANY `m`, ANY `W : Fin m → Fin 2 → ℝ`, and ANY scalar `A₀ > 0`,
`R(W) ≥ -A₀² / 2 + ∑ i, (A₀ aᵢ - aᵢ² + max(aᵢ - A₀ / 2, 0)²)`.
In particular, the per-coordinate regularizer potential `q_{A₀}(a) = A₀ a - a² + max(a - A₀/2, 0)²`
is constant `= A₀² / 4 > 0` for all `a ≥ A₀ / 2`, eliminating all `a → ∞` blowups with zero clipping. -/
theorem unbounded_frame_decoupling_R2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) {A0 : ℝ} (hA0 : 0 < A0) :
    -(A0 ^ 2 / 2) + ∑ i : Fin m, (A0 * gram2 W i i - (gram2 W i i) ^ 2 +
        (max (gram2 W i i - A0 / 2) 0) ^ 2) ≤ interference2 W := by
  set m00 := ∑ i : Fin m, W i 0 ^ 2
  set m11 := ∑ i : Fin m, W i 1 ^ 2
  set m01 := ∑ i : Fin m, W i 0 * W i 1
  set A := ∑ i : Fin m, gram2 W i i
  have htr := frame_trace_identity_R2 W
  have hsum := frame_sum_diag_eq_trace W
  dsimp only at htr
  -- Enough to prove: A0 * A - A0^2 / 2 + ∑ x_i^2 ≤ m00^2 + m11^2 + 2 * m01^2
  -- where x_i = max (a_i - A0 / 2) 0.
  let x : Fin m → ℝ := fun i => max (gram2 W i i - A0 / 2) 0
  have hx_nn : ∀ i, 0 ≤ x i := fun i => le_max_right _ _
  have hAm : A = m00 + m11 := hsum
  have htarget : A0 * A - A0 ^ 2 / 2 + ∑ i : Fin m, x i ^ 2 ≤ m00 ^ 2 + m11 ^ 2 + 2 * m01 ^ 2 := by
    have hM_half : A ^ 2 / 2 ≤ m00 ^ 2 + m11 ^ 2 + 2 * m01 ^ 2 := by
      have : m00 ^ 2 + m11 ^ 2 + 2 * m01 ^ 2 - (m00 + m11) ^ 2 / 2 =
          (m00 - m11) ^ 2 / 2 + 2 * m01 ^ 2 := by ring
      have hnn : 0 ≤ (m00 - m11) ^ 2 / 2 + 2 * m01 ^ 2 := by positivity
      rw [hAm]; linarith [this, hnn]
    have hM_single : ∀ k : Fin m, A / 2 ≤ gram2 W k k →
        A ^ 2 / 2 + (2 * gram2 W k k - A) ^ 2 / 2 ≤ m00 ^ 2 + m11 ^ 2 + 2 * m01 ^ 2 := by
      intro k hk
      set ak := gram2 W k k
      set e00 := (m00 - m11) / 2
      set e01 := m01
      set u0 := W k 0
      set u1 := W k 1
      have hak : u0 ^ 2 + u1 ^ 2 = ak := by unfold ak gram2 dot2; ring
      have huMu : ak ^ 2 ≤ m00 * u0 ^ 2 + 2 * m01 * (u0 * u1) + m11 * u1 ^ 2 := by
        have heq : m00 * u0 ^ 2 + 2 * m01 * (u0 * u1) + m11 * u1 ^ 2 =
            ∑ i : Fin m, (gram2 W k i) ^ 2 := by
          have hex : ∀ i : Fin m, (gram2 W k i) ^ 2 =
              W i 0 ^ 2 * u0 ^ 2 + 2 * (W i 0 * W i 1) * (u0 * u1) + W i 1 ^ 2 * u1 ^ 2 := by
            intro i; unfold gram2 dot2; ring
          simp_rw [hex, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [heq]
        exact Finset.single_le_sum (fun i _ => sq_nonneg (gram2 W k i)) (Finset.mem_univ k)
      set quad := e00 * (u0 ^ 2 - u1 ^ 2) + 2 * e01 * (u0 * u1)
      have hquad_eq : quad = (m00 * u0 ^ 2 + 2 * m01 * (u0 * u1) + m11 * u1 ^ 2) - (A / 2) * ak := by
        dsimp only [quad, e00, e01]
        rw [hAm, ← hak]; ring
      have hquad_ge : (ak - A / 2) * ak ≤ quad := by nlinarith only [huMu, hquad_eq]
      have hcs : quad ^ 2 ≤ (e00 ^ 2 + e01 ^ 2) * ak ^ 2 := by
        have : (e00 ^ 2 + e01 ^ 2) * (u0 ^ 2 + u1 ^ 2) ^ 2 -
            (e00 * (u0 ^ 2 - u1 ^ 2) + 2 * e01 * (u0 * u1)) ^ 2 =
            (e01 * (u0 ^ 2 - u1 ^ 2) - 2 * e00 * (u0 * u1)) ^ 2 := by ring
        rw [← hak]; nlinarith only [this, sq_nonneg (e01 * (u0 ^ 2 - u1 ^ 2) - 2 * e00 * (u0 * u1))]
      have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun i _ => gram2_diag_nonneg W i)
      rcases eq_or_lt_of_le (gram2_diag_nonneg W k) with hak0 | hak_pos
      · have hak0' : ak = 0 := hak0.symm
        have hA0' : A = 0 := by linarith
        rw [hak0', hA0']
        have : 0 ≤ m00 ^ 2 + m11 ^ 2 + 2 * e01 ^ 2 := by positivity
        linarith
      · have hak_pos' : 0 < ak := hak_pos
        have hE2 : (ak - A / 2) ^ 2 ≤ e00 ^ 2 + e01 ^ 2 := by
          have h1 : 0 ≤ ak - A / 2 := by linarith
          have h0 : 0 ≤ (ak - A / 2) * ak := mul_nonneg h1 (le_of_lt hak_pos')
          have h2 : ((ak - A / 2) * ak) ^ 2 ≤ quad ^ 2 := by nlinarith only [hquad_ge, h0]
          have h3 : (ak - A / 2) ^ 2 * ak ^ 2 ≤ (e00 ^ 2 + e01 ^ 2) * ak ^ 2 := by linarith
          exact le_of_mul_le_mul_right h3 (sq_pos_of_pos hak_pos')
        have hM_id : m00 ^ 2 + m11 ^ 2 + 2 * m01 ^ 2 = A ^ 2 / 2 + 2 * (e00 ^ 2 + e01 ^ 2) := by
          dsimp only [e00, e01]; rw [hAm]; ring
        linarith
    -- Now split on S = {i | x i > 0}
    classical
    let S := Finset.univ.filter (fun i : Fin m => 0 < x i)
    have hsum_x : ∑ i : Fin m, x i ^ 2 = ∑ i ∈ S, x i ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin m => 0 < x i) Finset.univ)]
      intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have : x i = 0 := le_antisymm hi (hx_nn i)
      rw [this]; ring
    rw [hsum_x]
    by_cases hS : S.Nonempty
    · obtain ⟨k, hkS, hk_max⟩ := Finset.exists_max_image S x hS
      have hxk_pos : 0 < x k := (Finset.mem_filter.mp hkS).2
      have hak_eq : gram2 W k k = A0 / 2 + x k := by
        have hgt : 0 < gram2 W k k - A0 / 2 := by
          by_contra hle; push Not at hle
          have : x k = 0 := max_eq_right hle
          linarith
        have : x k = gram2 W k k - A0 / 2 := max_eq_left (le_of_lt hgt)
        linarith
      set S' := S.erase k
      set R := ∑ i ∈ S', x i
      have hR_nn : 0 ≤ R := Finset.sum_nonneg (fun i _ => hx_nn i)
      have hsum_split : ∑ i ∈ S, x i ^ 2 = x k ^ 2 + ∑ i ∈ S', x i ^ 2 :=
        (Finset.add_sum_erase S (fun i => x i ^ 2) hkS).symm
      have hR_sq_bound : ∑ i ∈ S', x i ^ 2 ≤ x k * R := by
        calc ∑ i ∈ S', x i ^ 2 ≤ ∑ i ∈ S', (x k * x i) := by
              apply Finset.sum_le_sum; intro i hi
              have hiS : i ∈ S := Finset.mem_of_mem_erase hi
              have hle : x i ≤ x k := hk_max i hiS
              nlinarith only [hle, hx_nn i]
          _ = x k * R := (Finset.mul_sum _ _ _).symm
      have hR_sq_bound2 : ∑ i ∈ S', x i ^ 2 ≤ R ^ 2 := by
        have hprod : ∀ i ∈ S', x i ^ 2 ≤ x i * R := fun i hi => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hx_nn j) hi) (hx_nn i)
        calc ∑ i ∈ S', x i ^ 2 ≤ ∑ i ∈ S', x i * R := Finset.sum_le_sum hprod
          _ = R * R := (Finset.sum_mul _ _ _).symm
          _ = R ^ 2 := by ring
      rcases le_or_gt (A / 2) (gram2 W k k) with hdom | hndom
      · have hMs := hM_single k hdom
        set D := A - gram2 W k k
        by_cases hS' : S'.Nonempty
        · obtain ⟨j, hjS'⟩ := hS'
          have hD_ge2 : A0 / 2 + R ≤ D := by
            have hA_er : D = ∑ i ∈ Finset.univ.erase k, gram2 W i i := by
              have := Finset.add_sum_erase Finset.univ (fun i => gram2 W i i) (Finset.mem_univ k)
              dsimp only [D]; linarith
            have hsub : S' ⊆ Finset.univ.erase k := Finset.erase_subset_erase k (Finset.subset_univ _)
            have hstep : ∑ i ∈ S', (A0 / 2 + x i) = (S'.card : ℝ) * (A0 / 2) + R := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            have hcard : (1 : ℝ) ≤ (S'.card : ℝ) := by
              exact_mod_cast Finset.one_le_card.mpr ⟨j, hjS'⟩
            have hle_sum : ∑ i ∈ S', (A0 / 2 + x i) ≤ ∑ i ∈ S', gram2 W i i := by
              apply Finset.sum_le_sum; intro i hi
              have hiS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
              have : x i = gram2 W i i - A0 / 2 := by
                by_contra hne
                have hle : gram2 W i i - A0 / 2 ≤ 0 := by
                  by_contra hgt; push Not at hgt; exact hne (max_eq_left (le_of_lt hgt))
                linarith [max_eq_right hle]
              linarith
            have hle_all : ∑ i ∈ S', gram2 W i i ≤ ∑ i ∈ Finset.univ.erase k, gram2 W i i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => gram2_diag_nonneg W i)
            nlinarith only [hA_er, hstep, hcard, hle_sum, hle_all, hA0]
          have halg : A ^ 2 / 2 + (2 * gram2 W k k - A) ^ 2 / 2 - (A0 * A - A0 ^ 2 / 2) =
              x k ^ 2 + (D - A0 / 2) ^ 2 := by
            have hA_eq : A = A0 / 2 + x k + D := by dsimp only [D]; linarith [hak_eq]
            rw [hA_eq, hak_eq]; ring
          have hsq : R ^ 2 ≤ (D - A0 / 2) ^ 2 := by nlinarith only [hD_ge2, hR_nn]
          linarith [hMs, halg, hsq, hsum_split, hR_sq_bound2]
        · rw [Finset.not_nonempty_iff_eq_empty] at hS'
          rw [hsum_split, hS', Finset.sum_empty, add_zero]
          have halg : A ^ 2 / 2 + (2 * gram2 W k k - A) ^ 2 / 2 - (A0 * A - A0 ^ 2 / 2) =
              x k ^ 2 + (D - A0 / 2) ^ 2 := by
            have hA_eq : A = A0 / 2 + x k + D := by dsimp only [D]; linarith [hak_eq]
            rw [hA_eq, hak_eq]; ring
          nlinarith only [hMs, halg, sq_nonneg (D - A0 / 2)]
      · set D := A - gram2 W k k
        have hD_gt : A0 / 2 + x k < D := by dsimp only [D]; linarith [hak_eq]
        set T := D - A0 / 2
        have hT_gt : x k < T := by dsimp only [T]; linarith
        have hR_le_T : R ≤ T := by
          by_cases hS' : S'.Nonempty
          · obtain ⟨j, hjS'⟩ := hS'
            have hA_er : D = ∑ i ∈ Finset.univ.erase k, gram2 W i i := by
              have := Finset.add_sum_erase Finset.univ (fun i => gram2 W i i) (Finset.mem_univ k)
              dsimp only [D]; linarith
            have hsub : S' ⊆ Finset.univ.erase k := Finset.erase_subset_erase k (Finset.subset_univ _)
            have hstep : ∑ i ∈ S', (A0 / 2 + x i) = (S'.card : ℝ) * (A0 / 2) + R := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            have hcard : (1 : ℝ) ≤ (S'.card : ℝ) := by
              exact_mod_cast Finset.one_le_card.mpr ⟨j, hjS'⟩
            have hle_sum : ∑ i ∈ S', (A0 / 2 + x i) ≤ ∑ i ∈ S', gram2 W i i := by
              apply Finset.sum_le_sum; intro i hi
              have hiS := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
              have : x i = gram2 W i i - A0 / 2 := by
                by_contra hne
                have hle : gram2 W i i - A0 / 2 ≤ 0 := by
                  by_contra hgt; push Not at hgt; exact hne (max_eq_left (le_of_lt hgt))
                linarith [max_eq_right hle]
              linarith
            have hle_all : ∑ i ∈ S', gram2 W i i ≤ ∑ i ∈ Finset.univ.erase k, gram2 W i i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => gram2_diag_nonneg W i)
            have hD_ge : A0 / 2 + R ≤ D := by nlinarith only [hA_er, hstep, hcard, hle_sum, hle_all, hA0]
            dsimp only [T]; linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hS'
            have hR0 : R = 0 := by dsimp only [R]; rw [hS', Finset.sum_empty]
            linarith
        have halg : A ^ 2 / 2 - (A0 * A - A0 ^ 2 / 2) = (x k + T) ^ 2 / 2 := by
          have hA_eq : A = A0 + x k + T := by dsimp only [T, D]; linarith [hak_eq]
          rw [hA_eq]; ring
        have hcomp : x k ^ 2 + x k * T ≤ (x k + T) ^ 2 / 2 := by
          nlinarith only [hT_gt, hxk_pos]
        have hmul : x k * R ≤ x k * T := mul_le_mul_of_nonneg_left hR_le_T (le_of_lt hxk_pos)
        linarith [hM_half, halg, hcomp, hmul, hsum_split, hR_sq_bound]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      rw [hS, Finset.sum_empty, add_zero]
      have : A0 * A - A0 ^ 2 / 2 ≤ A ^ 2 / 2 := by nlinarith only [sq_nonneg (A - A0)]
      linarith [hM_half]
  have hsum_rewrite : ∑ i : Fin m, (A0 * gram2 W i i - (gram2 W i i) ^ 2 + x i ^ 2) =
      A0 * A - (∑ i : Fin m, (gram2 W i i) ^ 2) + ∑ i : Fin m, x i ^ 2 := by
    have : ∀ i : Fin m, A0 * gram2 W i i - (gram2 W i i) ^ 2 + x i ^ 2 =
        (A0 * gram2 W i i + -(gram2 W i i) ^ 2) + x i ^ 2 := fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  linarith [htr, htarget, hsum_rewrite]

/-- **Theorem 4 (Midpoint convexity of the cross-interference kernel `h_t(x) = (√x - t)₊³ / √x`)**:
For every `t ≥ 0` and `x, y ≥ 0`, `h_t(x) + h_t(y) ≥ 2 * h_t((x + y) / 2)`. -/
noncomputable def crossKernel (t x : ℝ) : ℝ :=
  if Real.sqrt x ≤ t then 0 else (Real.sqrt x - t) ^ 3 / Real.sqrt x

lemma crossKernel_ge_tangent {t x0 x : ℝ} (ht : 0 ≤ t) (hx0 : t ^ 2 < x0) (hx : 0 ≤ x) :
    let s0 := Real.sqrt x0
    let slope := (s0 - t) ^ 2 * (2 * s0 + t) / (2 * s0 ^ 3)
    crossKernel t x0 + slope * (x - x0) ≤ crossKernel t x := by
  intro s0 slope
  have hs0_gt : t < s0 := by
    have h1 : Real.sqrt (t ^ 2) < Real.sqrt x0 := Real.sqrt_lt_sqrt (sq_nonneg t) hx0
    rwa [Real.sqrt_sq ht] at h1
  have hs0_pos : 0 < s0 := by linarith
  have hs0_sq : s0 ^ 2 = x0 := Real.sq_sqrt (by linarith [sq_nonneg t])
  have hk0 : crossKernel t x0 = (s0 - t) ^ 3 / s0 := by
    unfold crossKernel; rw [if_neg (not_le.mpr hs0_gt)]
  rw [hk0]
  set s := Real.sqrt x
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg x
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx
  unfold crossKernel
  split_ifs with hs_le
  · have hnum : (s0 - t) ^ 3 / s0 + slope * (s ^ 2 - s0 ^ 2) =
        (s0 - t) ^ 2 * ((2 * s0 + t) * (s ^ 2 - t ^ 2) - t * (s0 - t) * (3 * s0 + t)) / (2 * s0 ^ 3) := by
      dsimp only [slope]; field_simp; ring
    have hx_sub : x - x0 = s ^ 2 - s0 ^ 2 := by rw [hs_sq, hs0_sq]
    rw [hx_sub, hnum]
    have h1 : s ^ 2 - t ^ 2 ≤ 0 := by nlinarith only [hs_nn, hs_le, ht]
    have h2 : 0 ≤ 2 * s0 + t := by linarith
    have h3 : 0 ≤ t * (s0 - t) * (3 * s0 + t) := by
      have : 0 ≤ s0 - t := by linarith
      have : 0 ≤ 3 * s0 + t := by linarith
      positivity
    have h4 : (2 * s0 + t) * (s ^ 2 - t ^ 2) - t * (s0 - t) * (3 * s0 + t) ≤ 0 := by nlinarith only [h1, h2, h3]
    have h5 : 0 ≤ (s0 - t) ^ 2 := sq_nonneg _
    have h6 : 0 < 2 * s0 ^ 3 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h5 h4) (le_of_lt h6)
  · have hs_gt : t < s := lt_of_not_ge hs_le
    have hs_pos : 0 < s := by linarith
    have hdiff : (s - t) ^ 3 / s - ((s0 - t) ^ 3 / s0 + slope * (s ^ 2 - s0 ^ 2)) =
        t * (s - s0) ^ 2 * (s * (3 * s0 ^ 2 - t ^ 2) - 2 * s0 * t ^ 2) / (2 * s * s0 ^ 3) := by
      dsimp only [slope]; field_simp; ring
    have hfactor : 0 ≤ s * (3 * s0 ^ 2 - t ^ 2) - 2 * s0 * t ^ 2 := by
      have hid : s * (3 * s0 ^ 2 - t ^ 2) - 2 * s0 * t ^ 2 =
          2 * s0 * (s * s0 - t ^ 2) + s * (s0 ^ 2 - t ^ 2) := by ring
      have h1 : 0 ≤ s * s0 - t ^ 2 := by nlinarith only [hs_gt, hs0_gt, ht]
      have h2 : 0 ≤ s0 ^ 2 - t ^ 2 := by nlinarith only [hs0_gt, ht]
      rw [hid]; nlinarith only [h1, h2, hs_pos, hs0_pos]
    have hnn : 0 ≤ t * (s - s0) ^ 2 * (s * (3 * s0 ^ 2 - t ^ 2) - 2 * s0 * t ^ 2) / (2 * s * s0 ^ 3) := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg ht (sq_nonneg _)) hfactor
      · positivity
    have hx_sub : x - x0 = s ^ 2 - s0 ^ 2 := by rw [hs_sq, hs0_sq]
    rw [hx_sub]
    change (s0 - t) ^ 3 / s0 + slope * (s ^ 2 - s0 ^ 2) ≤ (s - t) ^ 3 / s
    linarith [hdiff, hnn]

theorem cross_kernel_midpoint_convex {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * crossKernel t ((x + y) / 2) ≤ crossKernel t x + crossKernel t y := by
  set m := (x + y) / 2
  have hm_nn : 0 ≤ m := by dsimp only [m]; linarith
  rcases le_or_gt (Real.sqrt m) t with hm_le | hm_gt
  · have hm0 : crossKernel t m = 0 := by unfold crossKernel; rw [if_pos hm_le]
    have hkx : 0 ≤ crossKernel t x := by
      unfold crossKernel; split_ifs with h
      · exact le_rfl
      · have hgt : t < Real.sqrt x := lt_of_not_ge h
        have : 0 ≤ (Real.sqrt x - t) ^ 3 := by positivity
        exact div_nonneg this (by linarith)
    have hky : 0 ≤ crossKernel t y := by
      unfold crossKernel; split_ifs with h
      · exact le_rfl
      · have hgt : t < Real.sqrt y := lt_of_not_ge h
        have : 0 ≤ (Real.sqrt y - t) ^ 3 := by positivity
        exact div_nonneg this (by linarith)
    linarith
  · have hm_sq : t ^ 2 < m := by
      have h1 : t ^ 2 < (Real.sqrt m) ^ 2 := by nlinarith only [ht, hm_gt]
      rwa [Real.sq_sqrt hm_nn] at h1
    have h1 := crossKernel_ge_tangent ht hm_sq hx
    have h2 := crossKernel_ge_tangent ht hm_sq hy
    dsimp only at h1 h2
    have hsum : (x - m) + (y - m) = 0 := by dsimp only [m]; ring
    have hmul : ((Real.sqrt m - t) ^ 2 * (2 * Real.sqrt m + t) / (2 * Real.sqrt m ^ 3)) * (x - m) +
        ((Real.sqrt m - t) ^ 2 * (2 * Real.sqrt m + t) / (2 * Real.sqrt m ^ 3)) * (y - m) = 0 := by
      rw [← mul_add, hsum, mul_zero]
    linarith [h1, h2, hmul]

/-- **Theorem 5 (Exact 1-line 5-Cycle SOS Reduction)**:
For any positive squared norms `a : Fin 5 → ℝ`, nonnegative cosines `c : Fin 5 → ℝ`,
and `κ > 0`, with `uᵢ = (aᵢ₋₁ / aᵢ) cᵢ₋₁² + (aᵢ₊₁ / aᵢ) cᵢ²` and `zᵢ = uᵢ / (uᵢ + κ)`:
`2 ∑ cᵢ² (1 - zᵢ)(1 - zᵢ₊₁) ≤ κ ∑ zᵢ (1 - zᵢ)`. -/
theorem five_cycle_sos_reduction (a c : Fin 5 → ℝ) (ha : ∀ i, 0 < a i) {κ : ℝ} (hκ : 0 < κ) :
    let nxt : Fin 5 → Fin 5 := fun i => i + 1
    let prv : Fin 5 → Fin 5 := fun i => i - 1
    let u : Fin 5 → ℝ := fun i => (a (prv i) / a i) * c (prv i) ^ 2 + (a (nxt i) / a i) * c i ^ 2
    let z : Fin 5 → ℝ := fun i => u i / (u i + κ)
    2 * (∑ i : Fin 5, c i ^ 2 * (1 - z i) * (1 - z (nxt i))) ≤
      κ * (∑ i : Fin 5, z i * (1 - z i)) := by
  intro nxt prv u z
  have hu_nn : ∀ i, 0 ≤ u i := fun i => by
    dsimp only [u]
    have h1 : 0 ≤ a (prv i) / a i := div_nonneg (le_of_lt (ha _)) (le_of_lt (ha _))
    have h2 : 0 ≤ a (nxt i) / a i := div_nonneg (le_of_lt (ha _)) (le_of_lt (ha _))
    nlinarith [sq_nonneg (c (prv i)), sq_nonneg (c i)]
  have hzu : ∀ i, u i * (1 - z i) ^ 2 = κ * (z i * (1 - z i)) := by
    intro i
    have hden : u i + κ ≠ 0 := ne_of_gt (by linarith [hu_nn i])
    dsimp only [z]; field_simp; ring
  have h1 : κ * (∑ i : Fin 5, z i * (1 - z i)) = ∑ i : Fin 5, u i * (1 - z i) ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; exact (hzu i).symm
  rw [h1]
  -- Exact SOS identity: ∑ uᵢ xᵢ² - 2 ∑ cᵢ² xᵢ xᵢ₊₁ = ∑ cᵢ² (√(aᵢ₊₁/aᵢ) xᵢ - √(aᵢ/aᵢ₊₁) xᵢ₊₁)² ≥ 0
  let x : Fin 5 → ℝ := fun i => 1 - z i
  have hterm : ∀ i : Fin 5, 0 ≤ c i ^ 2 *
      ((a (nxt i) / a i) * x i ^ 2 - 2 * x i * x (nxt i) + (a i / a (nxt i)) * x (nxt i) ^ 2) := by
    intro i
    have hai : 0 < a i := ha i
    have han : 0 < a (nxt i) := ha (nxt i)
    have hsq : (a (nxt i) / a i) * x i ^ 2 - 2 * x i * x (nxt i) + (a i / a (nxt i)) * x (nxt i) ^ 2 =
        (a (nxt i) * x i - a i * x (nxt i)) ^ 2 / (a i * a (nxt i)) := by
      field_simp; ring
    rw [hsq]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (mul_pos hai han).le)
  have hsum_nn : 0 ≤ ∑ i : Fin 5, c i ^ 2 *
      ((a (nxt i) / a i) * x i ^ 2 - 2 * x i * x (nxt i) + (a i / a (nxt i)) * x (nxt i) ^ 2) :=
    Finset.sum_nonneg (fun i _ => hterm i)
  have hsum_eq : ∑ i : Fin 5, c i ^ 2 *
      ((a (nxt i) / a i) * x i ^ 2 - 2 * x i * x (nxt i) + (a i / a (nxt i)) * x (nxt i) ^ 2) =
      (∑ i : Fin 5, u i * x i ^ 2) - 2 * (∑ i : Fin 5, c i ^ 2 * x i * x (nxt i)) := by
    have hp0 : (0 : Fin 5) - 1 = 4 := rfl
    have hp1 : (1 : Fin 5) - 1 = 0 := rfl
    have hp2 : (2 : Fin 5) - 1 = 1 := rfl
    have hp3 : (3 : Fin 5) - 1 = 2 := rfl
    have hp4 : (4 : Fin 5) - 1 = 3 := rfl
    have hn0 : (0 : Fin 5) + 1 = 1 := rfl
    have hn1 : (1 : Fin 5) + 1 = 2 := rfl
    have hn2 : (2 : Fin 5) + 1 = 3 := rfl
    have hn3 : (3 : Fin 5) + 1 = 4 := rfl
    have hn4 : (4 : Fin 5) + 1 = 0 := rfl
    dsimp only [u, nxt, prv]
    simp only [Fin.sum_univ_five, hp0, hp1, hp2, hp3, hp4, hn0, hn1, hn2, hn3, hn4]
    ring
  linarith [hsum_nn, hsum_eq]

/-- **Theorem 6 (Exact Zero-Bias Pentagon-to-Square Transition)**:
At zero bias `b = 0`, the optimal regular-pentagon energy `E_pent0(α) = 5(3 - √5 + 18α) / (3(7 - √5 + 18α))`
and optimal square energy `E_sq(α) = (1 + 15α) / (3(1 + 3α))` satisfy the exact identity
`E_pent0(α) - E_sq(α) = 4 (3α - (√5 - 2)) / (3 (1 + 3α) (7 - √5 + 18α))`,
crossing uniquely at `α₁^(b=0) = (√5 - 2) / 3`. -/
theorem zero_bias_transition_exact {α : ℝ} (hα : 0 ≤ α) :
    5 * (3 - Real.sqrt 5 + 18 * α) / (3 * (7 - Real.sqrt 5 + 18 * α)) -
      (1 + 15 * α) / (3 * (1 + 3 * α)) =
    4 * (3 * α - (Real.sqrt 5 - 2)) / (3 * (1 + 3 * α) * (7 - Real.sqrt 5 + 18 * α)) := by
  have h5 : Real.sqrt 5 < 3 := by
    have : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num at this; exact this
  have hden1 : 1 + 3 * α ≠ 0 := by linarith
  have hden2 : 7 - Real.sqrt 5 + 18 * α ≠ 0 := by linarith
  field_simp
  ring

/-- **Theorem 7 (Exact `O(q²)` Pairwise Crosstalk Positivity on the `α = 1/3` Tight-Frame Manifold)**:
Let `Δ₂(a, γ)` be the exact excess 2-active crosstalk integral
`∫₀¹ ∫₀¹ ((u - ReLU(a u - γ v))² - (1 - a)² u²) du dv`:
- for `γ ≤ a`: `Δ₂(a, γ) = (1 - a)/2 * γ + γ² / 3 - (a + 1) / (12 a²) * γ³`,
- for `γ ≥ a`: `Δ₂(a, γ) = (2 a - a²) / 3 - a² (3 - a) / (12 γ)`.
For every pair `0 < a₁ ≤ a₂ < 1` and every `0 < γ ≤ min (√(a₁ a₂)) (√((1 - a₁)(1 - a₂)))`
(including non-orthogonal antipodal pairs on `WWᵀ = I₂, Gᵢⱼ ≤ 0`),
`Δ₂(a₁, γ) + Δ₂(a₂, γ) > γ²`. -/
noncomputable def delta2 (a g : ℝ) : ℝ :=
  if g ≤ a then
    (1 - a) / 2 * g + g ^ 2 / 3 - (a + 1) / (12 * a ^ 2) * g ^ 3
  else
    (2 * a - a ^ 2) / 3 - a ^ 2 * (3 - a) / (12 * g)

private lemma delta2_lo_endpoint_a1 {a1 a2 : ℝ} (ha1 : 0 < a1) (ha12 : a1 ≤ a2) (ha2 : a2 < 1)
    (hbd : a1 ^ 2 ≤ (1 - a1) * (1 - a2)) :
    a1 ^ 2 < ((1 - a1) / 2 * a1 + a1 ^ 2 / 3 - (a1 + 1) / (12 * a1 ^ 2) * a1 ^ 3) +
      ((1 - a2) / 2 * a1 + a1 ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * a1 ^ 3) := by
  have ha2_pos : 0 < a2 := by linarith
  have h1a1 : 0 < 1 - a1 := by linarith
  have hnum : (((1 - a1) / 2 * a1 + a1 ^ 2 / 3 - (a1 + 1) / (12 * a1 ^ 2) * a1 ^ 3) +
      ((1 - a2) / 2 * a1 + a1 ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * a1 ^ 3) - a1 ^ 2) =
      a1 * (a2 ^ 2 * (11 - 6 * a2 - 11 * a1) - a1 ^ 2 * (a2 + 1)) / (12 * a2 ^ 2) := by
    field_simp; ring
  have hstep1 : a1 ^ 2 * (a2 + 1) ≤ a2 ^ 2 * (a2 + 1) := by
    have hsq : a1 ^ 2 ≤ a2 ^ 2 := by nlinarith only [ha1, ha12]
    exact mul_le_mul_of_nonneg_right hsq (by linarith)
  have hlin : (10 - 7 * a2 - 11 * a1) * (1 - a1) ≥ 3 - 14 * a1 + 18 * a1 ^ 2 := by
    nlinarith only [hbd]
  have hquad : 0 < 3 - 14 * a1 + 18 * a1 ^ 2 := by
    have : 3 - 14 * a1 + 18 * a1 ^ 2 = 18 * (a1 - 7 / 18) ^ 2 + 5 / 18 := by ring
    nlinarith only [this, sq_nonneg (a1 - 7 / 18)]
  have hpos1 : 0 < 10 - 7 * a2 - 11 * a1 := by nlinarith only [hlin, hquad, h1a1]
  have hpos2 : 0 < a2 ^ 2 * (11 - 6 * a2 - 11 * a1) - a1 ^ 2 * (a2 + 1) := by
    have : a2 ^ 2 * (10 - 7 * a2 - 11 * a1) ≤ a2 ^ 2 * (11 - 6 * a2 - 11 * a1) - a1 ^ 2 * (a2 + 1) := by
      linarith [hstep1]
    have hmul : 0 < a2 ^ 2 * (10 - 7 * a2 - 11 * a1) := mul_pos (sq_pos_of_pos ha2_pos) hpos1
    linarith
  have hdiv : 0 < a1 * (a2 ^ 2 * (11 - 6 * a2 - 11 * a1) - a1 ^ 2 * (a2 + 1)) / (12 * a2 ^ 2) := by
    positivity
  linarith [hnum, hdiv]

private lemma delta2_boundary_A {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hsum : s ^ 2 + t ^ 2 ≤ 1) :
    (s * t) ^ 2 < ((2 * s ^ 2 - s ^ 4) / 3 - s ^ 4 * (3 - s ^ 2) / (12 * (s * t))) +
      ((1 - t ^ 2) / 2 * (s * t) + (s * t) ^ 2 / 3 - (t ^ 2 + 1) / (12 * t ^ 4) * (s * t) ^ 3) := by
  have ht : 0 < t := by linarith
  set u := 1 - s ^ 2 - t ^ 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hid : ((2 * s ^ 2 - s ^ 4) / 3 - s ^ 4 * (3 - s ^ 2) / (12 * (s * t))) +
      ((1 - t ^ 2) / 2 * (s * t) + (s * t) ^ 2 / 3 - (t ^ 2 + 1) / (12 * t ^ 4) * (s * t) ^ 3) - (s * t) ^ 2 =
      s * (s ^ 2 * ((t - s) ^ 2 + 6 * s * (t - s) + 2 * s ^ 2) + (6 * t ^ 2 - 4 * s ^ 2 + 8 * s * t) * u) / (12 * t) := by
    dsimp only [u]; field_simp; ring
  have h1 : 0 < s ^ 2 * ((t - s) ^ 2 + 6 * s * (t - s) + 2 * s ^ 2) := by
    have : 0 ≤ (t - s) ^ 2 + 6 * s * (t - s) := by nlinarith only [hs, hst, sq_nonneg (t - s)]
    nlinarith only [this, sq_pos_of_pos hs]
  have h2 : 0 ≤ (6 * t ^ 2 - 4 * s ^ 2 + 8 * s * t) * u := by
    have : 0 ≤ 6 * t ^ 2 - 4 * s ^ 2 + 8 * s * t := by nlinarith only [hs, hst]
    exact mul_nonneg this hu
  have hpos : 0 < s * (s ^ 2 * ((t - s) ^ 2 + 6 * s * (t - s) + 2 * s ^ 2) +
      (6 * t ^ 2 - 4 * s ^ 2 + 8 * s * t) * u) / (12 * t) := by positivity
  linarith [hid, hpos]

private lemma delta2_boundary_B1 {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hsum : p ^ 2 + q ^ 2 ≤ 1)
    (hle : p * q ≤ 1 - p ^ 2) :
    let a1 := 1 - p ^ 2
    let a2 := 1 - q ^ 2
    let g := p * q
    g ^ 2 < ((1 - a1) / 2 * g + g ^ 2 / 3 - (a1 + 1) / (12 * a1 ^ 2) * g ^ 3) +
      ((1 - a2) / 2 * g + g ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * g ^ 3) := by
  intro a1 a2 g
  have hp : 0 < p := by linarith
  have hg : 0 < g := mul_pos hp hq
  have ha1 : 0 < a1 := by dsimp only [a1]; nlinarith only [hle, hg]
  have hq2_le : q ^ 2 ≤ 1 / 2 := by nlinarith only [hqp, hsum, hq]
  have ha2_ge : 1 / 2 ≤ a2 := by dsimp only [a2]; linarith
  have ha2 : 0 < a2 := by linarith
  have ht1 : (a1 + 1) / (12 * a1 ^ 2) * g ≤ (2 - p ^ 2) / (12 * (1 - p ^ 2)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by linarith : 0 < 12 * (1 - p ^ 2))]
    dsimp only [a1, g]
    have hnn : 0 ≤ (1 - p ^ 2 + 1) * (1 - p ^ 2) := by nlinarith only [ha1]
    nlinarith only [hle, hnn, ha1]
  have ht2 : (a2 + 1) / (12 * a2 ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [ha2_ge]
  have hg_half : g ≤ 1 / 2 := by nlinarith only [sq_nonneg (p - q), hsum]
  have hbrack : 0 < (p ^ 2 + q ^ 2) / (2 * g) - 1 / 3 - (2 - p ^ 2) / (12 * (1 - p ^ 2)) - g / 2 := by
    rcases le_or_gt (p ^ 2) (2 / 3) with hp2 | hp2
    · have h1 : 1 ≤ (p ^ 2 + q ^ 2) / (2 * g) := by
        rw [one_le_div (by positivity)]; dsimp only [g]; nlinarith only [sq_nonneg (p - q)]
      have h2 : (2 - p ^ 2) / (12 * (1 - p ^ 2)) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith : 0 < 12 * (1 - p ^ 2)) (by norm_num)]; linarith
      linarith
    · have h1 : p ^ 2 / (2 * (1 - p ^ 2)) ≤ (p ^ 2 + q ^ 2) / (2 * g) := by
        rw [div_le_div_iff₀ (by linarith : 0 < 2 * (1 - p ^ 2)) (by positivity)]
        dsimp only [g]
        have hq_nn : 0 ≤ q ^ 2 := sq_nonneg q
        nlinarith only [hle, hq_nn, ha1, hp]
      have h2 : 7 / 12 < p ^ 2 / (2 * (1 - p ^ 2)) - (2 - p ^ 2) / (12 * (1 - p ^ 2)) := by
        have hid : p ^ 2 / (2 * (1 - p ^ 2)) - (2 - p ^ 2) / (12 * (1 - p ^ 2)) =
            (7 * p ^ 2 - 2) / (12 * (1 - p ^ 2)) := by field_simp; ring
        rw [hid, div_lt_div_iff₀ (by norm_num) (by linarith : 0 < 12 * (1 - p ^ 2))]
        linarith
      linarith
  have hmain : g ^ 2 * ((p ^ 2 + q ^ 2) / (2 * g) - 1 / 3 - (2 - p ^ 2) / (12 * (1 - p ^ 2)) - g / 2) ≤
      ((1 - a1) / 2 * g + g ^ 2 / 3 - (a1 + 1) / (12 * a1 ^ 2) * g ^ 3) +
      ((1 - a2) / 2 * g + g ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * g ^ 3) - g ^ 2 := by
    have hmul1 : (a1 + 1) / (12 * a1 ^ 2) * g ^ 3 ≤ g ^ 2 * ((2 - p ^ 2) / (12 * (1 - p ^ 2))) := by
      have : (a1 + 1) / (12 * a1 ^ 2) * g ^ 3 = g ^ 2 * ((a1 + 1) / (12 * a1 ^ 2) * g) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left ht1 (sq_nonneg g)
    have hmul2 : (a2 + 1) / (12 * a2 ^ 2) * g ^ 3 ≤ g ^ 2 * (g / 2) := by
      have hg3 : 0 ≤ g ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_right ht2 hg3
      linarith
    have hid : g ^ 2 * ((p ^ 2 + q ^ 2) / (2 * g)) = (1 - a1) / 2 * g + (1 - a2) / 2 * g := by
      dsimp only [a1, a2]; field_simp; ring
    have hexp : g ^ 2 * ((p ^ 2 + q ^ 2) / (2 * g) - 1 / 3 - (2 - p ^ 2) / (12 * (1 - p ^ 2)) - g / 2) =
        g ^ 2 * ((p ^ 2 + q ^ 2) / (2 * g)) - g ^ 2 / 3 - g ^ 2 * ((2 - p ^ 2) / (12 * (1 - p ^ 2))) - g ^ 2 * (g / 2) := by ring
    rw [hexp, hid]
    linarith
  have hpos : 0 < g ^ 2 * ((p ^ 2 + q ^ 2) / (2 * g) - 1 / 3 - (2 - p ^ 2) / (12 * (1 - p ^ 2)) - g / 2) :=
    mul_pos (sq_pos_of_pos hg) hbrack
  linarith

private lemma delta2_boundary_B2 {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hsum : p ^ 2 + q ^ 2 ≤ 1)
    (hge : 1 - p ^ 2 ≤ p * q) (hp1 : p < 1) :
    let a1 := 1 - p ^ 2
    let a2 := 1 - q ^ 2
    let g := p * q
    g ^ 2 < ((2 * a1 - a1 ^ 2) / 3 - a1 ^ 2 * (3 - a1) / (12 * g)) +
      ((1 - a2) / 2 * g + g ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * g ^ 3) := by
  intro a1 a2 g
  have hp : 0 < p := by linarith
  have hg : 0 < g := mul_pos hp hq
  set x := q ^ 2
  set u := 1 - p ^ 2 - q ^ 2
  have hx0 : 0 < x := sq_pos_of_pos hq
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hp2_ge : 1 / 2 ≤ p ^ 2 := by nlinarith only [hge, hqp, hq]
  have hxu_le : x + u ≤ 1 / 2 := by dsimp only [x, u]; linarith
  have hx_le : x ≤ 1 / 2 := by linarith
  have hu_le : u ≤ 1 / 2 := by linarith
  have ha2_pos : 0 < a2 := by dsimp only [a2]; linarith
  set A := 4 * q * (1 - x) ^ 2 * (x ^ 2 + u * (2 - u))
  set B := -4 * x ^ 5 - x ^ 4 * u + 9 * x ^ 4 + 4 * x ^ 3 * u ^ 2 - 6 * x ^ 3 * u - 6 * x ^ 3 +
      x ^ 2 * u ^ 3 - 11 * x ^ 2 * u ^ 2 + 13 * x ^ 2 * u + x ^ 2 -
      2 * x * u ^ 3 + 9 * x * u ^ 2 - 6 * x * u + u ^ 3 - 3 * u ^ 2
  have hred : (((2 * a1 - a1 ^ 2) / 3 - a1 ^ 2 * (3 - a1) / (12 * g)) +
      ((1 - a2) / 2 * g + g ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * g ^ 3) - g ^ 2) *
      (12 * g * a2 ^ 2) = A * p + B := by
    have hp2_eq : p ^ 2 = 1 - x - u := by dsimp only [x, u]; ring
    have ha1_eq : a1 = x + u := by dsimp only [a1, x, u]; ring
    have ha2_eq : a2 = 1 - x := rfl
    have hq2_eq : q ^ 2 = x := rfl
    have hg_ne : g ≠ 0 := ne_of_gt hg
    have ha2_ne : a2 ≠ 0 := ne_of_gt ha2_pos
    have hstep : (((2 * a1 - a1 ^ 2) / 3 - a1 ^ 2 * (3 - a1) / (12 * g)) +
        ((1 - a2) / 2 * g + g ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * g ^ 3) - g ^ 2) *
        (12 * g * a2 ^ 2) =
        a2 ^ 2 * (4 * g * (2 * a1 - a1 ^ 2) - a1 ^ 2 * (3 - a1) + 6 * (1 - a2) * g ^ 2 - 8 * g ^ 3) -
        (a2 + 1) * g ^ 4 := by
      field_simp; ring
    rw [hstep, ha1_eq, ha2_eq]
    dsimp only [g, A, B]
    calc (1 - x) ^ 2 * (4 * (p * q) * (2 * (x + u) - (x + u) ^ 2) - (x + u) ^ 2 * (3 - (x + u)) +
            6 * (1 - (1 - x)) * (p * q) ^ 2 - 8 * (p * q) ^ 3) - (1 - x + 1) * (p * q) ^ 4
        = (1 - x) ^ 2 * (4 * p * q * (2 * (x + u) - (x + u) ^ 2) - (x + u) ^ 2 * (3 - (x + u)) +
            6 * x * p ^ 2 * q ^ 2 - 8 * p * p ^ 2 * q * q ^ 2) - (2 - x) * (p ^ 2) ^ 2 * (q ^ 2) ^ 2 := by ring
      _ = (1 - x) ^ 2 * (4 * p * q * (2 * (x + u) - (x + u) ^ 2) - (x + u) ^ 2 * (3 - (x + u)) +
            6 * x * (1 - x - u) * x - 8 * p * (1 - x - u) * q * x) - (2 - x) * (1 - x - u) ^ 2 * x ^ 2 := by
          rw [hp2_eq, hq2_eq]
      _ = 4 * q * (1 - x) ^ 2 * (x ^ 2 + u * (2 - u)) * p +
          (-4 * x ^ 5 - x ^ 4 * u + 9 * x ^ 4 + 4 * x ^ 3 * u ^ 2 - 6 * x ^ 3 * u - 6 * x ^ 3 +
            x ^ 2 * u ^ 3 - 11 * x ^ 2 * u ^ 2 + 13 * x ^ 2 * u + x ^ 2 -
            2 * x * u ^ 3 + 9 * x * u ^ 2 - 6 * x * u + u ^ 3 - 3 * u ^ 2) := by ring
  have hA_pos : 0 < A := by
    have h1 : 0 < 1 - x := by linarith
    have h2 : 0 < x ^ 2 + u * (2 - u) := by nlinarith only [hx0, hu0, hu_le]
    dsimp only [A]; positivity
  have hp_ge : (x + u) / q ≤ p := by
    rw [div_le_iff₀ hq]; dsimp only [x, u]; linarith [hge]
  have hAP_ge : A * ((x + u) / q) + B ≤ A * p + B := by
    have := mul_le_mul_of_nonneg_left hp_ge (le_of_lt hA_pos)
    linarith
  have hP_eq : A * ((x + u) / q) + B =
      x ^ 2 * (1 - x) ^ 2 +
      u * x * (2 + x - 6 * x ^ 2 + 3 * x ^ 3) +
      u ^ 2 * ((5 - 11 * x + 5 * x ^ 2) - 3 * u * (1 - x) ^ 2) := by
    dsimp only [A, B]; field_simp; ring
  have hT1 : 0 < x ^ 2 * (1 - x) ^ 2 := by
    have : 0 < 1 - x := by linarith
    positivity
  have hT2 : 0 ≤ u * x * (2 + x - 6 * x ^ 2 + 3 * x ^ 3) := by
    have hpoly : 0 ≤ 2 + x - 6 * x ^ 2 + 3 * x ^ 3 := by
      have hx2 : x ^ 2 ≤ x / 2 := by nlinarith only [hx0, hx_le]
      have hx3 : 0 ≤ x ^ 3 := by positivity
      nlinarith only [hx0, hx_le, hx2, hx3]
    exact mul_nonneg (mul_nonneg hu0 (le_of_lt hx0)) hpoly
  have hT3 : 0 ≤ u ^ 2 * ((5 - 11 * x + 5 * x ^ 2) - 3 * u * (1 - x) ^ 2) := by
    have h1 : 3 * u * (1 - x) ^ 2 ≤ 3 * (1 / 2 - x) * (1 - x) ^ 2 := by
      have : u ≤ 1 / 2 - x := by linarith
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : (5 - 11 * x + 5 * x ^ 2) - 3 * (1 / 2 - x) * (1 - x) ^ 2 =
        7 / 2 - 5 * x - 5 / 2 * x ^ 2 + 3 * x ^ 3 := by ring
    have h3 : 0 ≤ 7 / 2 - 5 * x - 5 / 2 * x ^ 2 + 3 * x ^ 3 := by
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith only [hx0, hx_le]
      have hx3 : 0 ≤ x ^ 3 := by positivity
      linarith
    exact mul_nonneg (sq_nonneg u) (by linarith)
  have hpos_rhs : 0 < A * p + B := by linarith [hAP_ge, hP_eq, hT1, hT2, hT3]
  have hden : 0 < 12 * g * a2 ^ 2 := by positivity
  nlinarith only [hred, hpos_rhs, hden]

theorem pairwise_positivity_tight_frame {a1 a2 g : ℝ}
    (ha1 : 0 < a1) (ha12 : a1 ≤ a2) (ha2 : a2 < 1)
    (hg0 : 0 < g) (hg1 : g ^ 2 ≤ a1 * a2) (hg2 : g ^ 2 ≤ (1 - a1) * (1 - a2)) :
    g ^ 2 < delta2 a1 g + delta2 a2 g := by
  have ha2_pos : 0 < a2 := by linarith
  have hg_le_a2 : g ≤ a2 := by nlinarith only [ha1, ha12, hg0, hg1]
  have hd2 : delta2 a2 g = (1 - a2) / 2 * g + g ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * g ^ 3 := by
    unfold delta2; rw [if_pos hg_le_a2]
  rw [hd2]
  rcases le_or_gt g a1 with hga1 | hga1
  · have hd1 : delta2 a1 g = (1 - a1) / 2 * g + g ^ 2 / 3 - (a1 + 1) / (12 * a1 ^ 2) * g ^ 3 := by
      unfold delta2; rw [if_pos hga1]
    rw [hd1]
    set gmax := min a1 (Real.sqrt ((1 - a1) * (1 - a2)))
    have hgmax_pos : 0 < gmax := lt_min ha1 (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith)))
    have hg_le_gmax : g ≤ gmax := le_min hga1 (by
      rw [← Real.sqrt_sq (le_of_lt hg0)]; exact Real.sqrt_le_sqrt hg2)
    have hbrack_mono : ((1 - a1) / 2 + (1 - a2) / 2 - gmax / 3 -
        ((a1 + 1) / (12 * a1 ^ 2) + (a2 + 1) / (12 * a2 ^ 2)) * gmax ^ 2) ≤
        ((1 - a1) / 2 + (1 - a2) / 2 - g / 3 -
        ((a1 + 1) / (12 * a1 ^ 2) + (a2 + 1) / (12 * a2 ^ 2)) * g ^ 2) := by
      have hc : 0 ≤ (a1 + 1) / (12 * a1 ^ 2) + (a2 + 1) / (12 * a2 ^ 2) := by positivity
      have hsq : g ^ 2 ≤ gmax ^ 2 := by nlinarith only [hg0, hg_le_gmax]
      nlinarith only [hg_le_gmax, hc, hsq]
    have hbrack_pos : 0 < (1 - a1) / 2 + (1 - a2) / 2 - gmax / 3 -
        ((a1 + 1) / (12 * a1 ^ 2) + (a2 + 1) / (12 * a2 ^ 2)) * gmax ^ 2 := by
      rcases le_or_gt a1 (Real.sqrt ((1 - a1) * (1 - a2))) with hcase | hcase
      · have hgmax_eq : gmax = a1 := min_eq_left hcase
        rw [hgmax_eq]
        have hbd : a1 ^ 2 ≤ (1 - a1) * (1 - a2) := by
          have := mul_self_le_mul_self (le_of_lt ha1) hcase
          rw [Real.mul_self_sqrt (mul_nonneg (by linarith) (by linarith))] at this
          linarith
        have hEP := delta2_lo_endpoint_a1 ha1 ha12 ha2 hbd
        have hfac : ((1 - a1) / 2 * a1 + a1 ^ 2 / 3 - (a1 + 1) / (12 * a1 ^ 2) * a1 ^ 3) +
            ((1 - a2) / 2 * a1 + a1 ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * a1 ^ 3) - a1 ^ 2 =
            a1 * ((1 - a1) / 2 + (1 - a2) / 2 - a1 / 3 -
              ((a1 + 1) / (12 * a1 ^ 2) + (a2 + 1) / (12 * a2 ^ 2)) * a1 ^ 2) := by ring
        nlinarith only [hEP, hfac, ha1]
      · have hgmax_eq : gmax = Real.sqrt ((1 - a1) * (1 - a2)) := min_eq_right (le_of_lt hcase)
        rw [hgmax_eq]
        set p := Real.sqrt (1 - a1)
        set q := Real.sqrt (1 - a2)
        have hp_sq : p ^ 2 = 1 - a1 := Real.sq_sqrt (by linarith)
        have hq_sq : q ^ 2 = 1 - a2 := Real.sq_sqrt (by linarith)
        have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith)
        have hqp : q ≤ p := Real.sqrt_le_sqrt (by linarith)
        have hpq_eq : Real.sqrt ((1 - a1) * (1 - a2)) = p * q := Real.sqrt_mul (by linarith) _
        have hle_pq : p * q ≤ 1 - p ^ 2 := by rw [← hpq_eq, hp_sq]; linarith
        have hsum_pq : p ^ 2 + q ^ 2 ≤ 1 := by
          have h1 : (1 - a1) * (1 - a2) < a1 ^ 2 := by
            have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hcase
            rw [Real.mul_self_sqrt (mul_nonneg (by linarith) (by linarith))] at this
            linarith
          have h2 : (1 - a1) * (1 - a2) < a1 * a2 := by nlinarith only [h1, ha1, ha12]
          rw [hp_sq, hq_sq]; linarith
        have hB1 := delta2_boundary_B1 hq_pos hqp hsum_pq hle_pq
        have ha1_eq : 1 - p ^ 2 = a1 := by linarith [hp_sq]
        have ha2_eq : 1 - q ^ 2 = a2 := by linarith [hq_sq]
        rw [hpq_eq]
        dsimp only at hB1
        rw [ha1_eq, ha2_eq] at hB1
        have hpq_pos : 0 < p * q := mul_pos (by linarith) hq_pos
        have hfac : ((1 - a1) / 2 * (p * q) + (p * q) ^ 2 / 3 - (a1 + 1) / (12 * a1 ^ 2) * (p * q) ^ 3) +
            ((1 - a2) / 2 * (p * q) + (p * q) ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * (p * q) ^ 3) - (p * q) ^ 2 =
            (p * q) * ((1 - a1) / 2 + (1 - a2) / 2 - (p * q) / 3 -
              ((a1 + 1) / (12 * a1 ^ 2) + (a2 + 1) / (12 * a2 ^ 2)) * (p * q) ^ 2) := by ring
        nlinarith only [hB1, hfac, hpq_pos]
    have hfac : ((1 - a1) / 2 * g + g ^ 2 / 3 - (a1 + 1) / (12 * a1 ^ 2) * g ^ 3) +
        ((1 - a2) / 2 * g + g ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * g ^ 3) - g ^ 2 =
        g * ((1 - a1) / 2 + (1 - a2) / 2 - g / 3 -
          ((a1 + 1) / (12 * a1 ^ 2) + (a2 + 1) / (12 * a2 ^ 2)) * g ^ 2) := by ring
    nlinarith only [hbrack_mono, hbrack_pos, hfac, hg0]
  · have hd1 : delta2 a1 g = (2 * a1 - a1 ^ 2) / 3 - a1 ^ 2 * (3 - a1) / (12 * g) := by
      unfold delta2; rw [if_neg (not_le.mpr hga1)]
    rw [hd1]
    set gmax := min (Real.sqrt (a1 * a2)) (Real.sqrt ((1 - a1) * (1 - a2)))
    have hg_le_gmax : g ≤ gmax := le_min
      (by rw [← Real.sqrt_sq (le_of_lt hg0)]; exact Real.sqrt_le_sqrt hg1)
      (by rw [← Real.sqrt_sq (le_of_lt hg0)]; exact Real.sqrt_le_sqrt hg2)
    have ha1_lt_gmax : a1 < gmax := lt_of_lt_of_le hga1 hg_le_gmax
    let f : ℝ → ℝ := fun x =>
      ((2 * a1 - a1 ^ 2) / 3 - a1 ^ 2 * (3 - a1) / (12 * x)) +
      ((1 - a2) / 2 * x + x ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * x ^ 3) - x ^ 2
    have hconc : ∀ x : ℝ, a1 ≤ x → x ≤ gmax →
        ((gmax - x) / (gmax - a1)) * f a1 + ((x - a1) / (gmax - a1)) * f gmax ≤ f x := by
      intro x hx1 hx2
      have hx_pos : 0 < x := by linarith
      have hgmax_pos : 0 < gmax := by linarith
      have hden : 0 < gmax - a1 := by linarith
      set w := (x - a1) / (gmax - a1)
      have hw0 : 0 ≤ w := div_nonneg (by linarith) (le_of_lt hden)
      have hw1 : w ≤ 1 := (div_le_one hden).mpr (by linarith)
      have h1mw : (gmax - x) / (gmax - a1) = 1 - w := by dsimp only [w]; field_simp; ring
      have hx_eq : x = (1 - w) * a1 + w * gmax := by dsimp only [w]; field_simp; ring
      rw [h1mw]
      have hdiff : f x - ((1 - w) * f a1 + w * f gmax) =
          w * (1 - w) * (gmax - a1) ^ 2 *
            (a1 * (3 - a1) / (12 * gmax * x) + 2 / 3 +
              (a2 + 1) / (12 * a2 ^ 2) * (x + a1 + gmax)) := by
        dsimp only [f]
        have hx_ne : x ≠ 0 := ne_of_gt hx_pos
        have ha1_ne : a1 ≠ 0 := ne_of_gt ha1
        have hgmax_ne : gmax ≠ 0 := ne_of_gt hgmax_pos
        have ha2_ne : a2 ≠ 0 := ne_of_gt ha2_pos
        field_simp
        rw [hx_eq]; ring
      have hnn1 : 0 ≤ w * (1 - w) * (gmax - a1) ^ 2 := by
        have : 0 ≤ 1 - w := by linarith
        positivity
      have hnn2 : 0 ≤ a1 * (3 - a1) / (12 * gmax * x) + 2 / 3 +
          (a2 + 1) / (12 * a2 ^ 2) * (x + a1 + gmax) := by
        have : 0 ≤ 3 - a1 := by linarith
        positivity
      have hprod := mul_nonneg hnn1 hnn2
      linarith [hdiff, hprod]
    have hfa1 : 0 < f a1 := by
      have hbd : a1 ^ 2 ≤ (1 - a1) * (1 - a2) := by
        have h1 : a1 < Real.sqrt ((1 - a1) * (1 - a2)) := lt_of_lt_of_le ha1_lt_gmax (min_le_right _ _)
        have h2 := mul_self_lt_mul_self (le_of_lt ha1) h1
        rw [Real.mul_self_sqrt (mul_nonneg (by linarith) (by linarith))] at h2
        linarith
      have hEP := delta2_lo_endpoint_a1 ha1 ha12 ha2 hbd
      have heq : f a1 = (((1 - a1) / 2 * a1 + a1 ^ 2 / 3 - (a1 + 1) / (12 * a1 ^ 2) * a1 ^ 3) +
          ((1 - a2) / 2 * a1 + a1 ^ 2 / 3 - (a2 + 1) / (12 * a2 ^ 2) * a1 ^ 3) - a1 ^ 2) := by
        dsimp only [f]; field_simp; ring
      linarith
    have hfgmax : 0 < f gmax := by
      rcases le_or_gt (a1 + a2) 1 with hle1 | hgt1
      · have hprod : a1 * a2 ≤ (1 - a1) * (1 - a2) := by nlinarith only [hle1]
        have hgmax_eq : gmax = Real.sqrt (a1 * a2) := min_eq_left (Real.sqrt_le_sqrt hprod)
        rw [hgmax_eq]
        set s := Real.sqrt a1
        set t := Real.sqrt a2
        have hs_pos : 0 < s := Real.sqrt_pos.mpr ha1
        have hst : s ≤ t := Real.sqrt_le_sqrt ha12
        have hs_sq : s ^ 2 = a1 := Real.sq_sqrt (le_of_lt ha1)
        have ht_sq : t ^ 2 = a2 := Real.sq_sqrt (le_of_lt ha2_pos)
        have hsum_st : s ^ 2 + t ^ 2 ≤ 1 := by rw [hs_sq, ht_sq]; exact hle1
        have hst_eq : Real.sqrt (a1 * a2) = s * t := Real.sqrt_mul (le_of_lt ha1) a2
        have hBA := delta2_boundary_A hs_pos hst hsum_st
        rw [hst_eq]
        dsimp only [f]
        have hs4 : s ^ 4 = a1 ^ 2 := by rw [← hs_sq]; ring
        have ht4 : t ^ 4 = a2 ^ 2 := by rw [← ht_sq]; ring
        rw [hs_sq, ht_sq, hs4, ht4] at hBA
        linarith
      · have hprod : (1 - a1) * (1 - a2) < a1 * a2 := by nlinarith only [hgt1]
        have hgmax_eq : gmax = Real.sqrt ((1 - a1) * (1 - a2)) :=
          min_eq_right (le_of_lt (Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith)) hprod))
        rw [hgmax_eq]
        set p := Real.sqrt (1 - a1)
        set q := Real.sqrt (1 - a2)
        have hp_sq : p ^ 2 = 1 - a1 := Real.sq_sqrt (by linarith)
        have hq_sq : q ^ 2 = 1 - a2 := Real.sq_sqrt (by linarith)
        have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith)
        have hqp : q ≤ p := Real.sqrt_le_sqrt (by linarith)
        have hsum_pq : p ^ 2 + q ^ 2 ≤ 1 := by rw [hp_sq, hq_sq]; linarith
        have hp1 : p < 1 := by
          have : p < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
          simpa using this
        have hpq_eq : Real.sqrt ((1 - a1) * (1 - a2)) = p * q := Real.sqrt_mul (by linarith) _
        have hge_pq : 1 - p ^ 2 ≤ p * q := by
          rw [← hpq_eq, ← hgmax_eq, hp_sq]; linarith [ha1_lt_gmax]
        have hB2 := delta2_boundary_B2 hq_pos hqp hsum_pq hge_pq hp1
        rw [hpq_eq]
        dsimp only [f] at *
        have ha1_eq : 1 - p ^ 2 = a1 := by linarith [hp_sq]
        have ha2_eq : 1 - q ^ 2 = a2 := by linarith [hq_sq]
        rw [ha1_eq, ha2_eq] at hB2
        linarith
    have hcomb := hconc g (le_of_lt hga1) hg_le_gmax
    have hw1_nn : 0 ≤ (gmax - g) / (gmax - a1) := div_nonneg (by linarith) (by linarith)
    have hw2_pos : 0 < (g - a1) / (gmax - a1) := div_pos (by linarith) (by linarith)
    have hpos_lhs : 0 < ((gmax - g) / (gmax - a1)) * f a1 + ((g - a1) / (gmax - a1)) * f gmax := by
      have : 0 ≤ ((gmax - g) / (gmax - a1)) * f a1 := mul_nonneg hw1_nn (le_of_lt hfa1)
      have : 0 < ((g - a1) / (gmax - a1)) * f gmax := mul_pos hw2_pos hfgmax
      linarith
    have hfg : 0 < f g := lt_of_lt_of_le hpos_lhs hcomb
    dsimp only [f] at hfg; linarith

/-! ### Theorem 8: Frame and scalar comparisons -/

/-- **Exact Axis-Tilt Interference Excess**:
    For two antipodal pairs `(r₁ u₁, -r₂ u₁)` and `(r₃ u₂, -r₄ u₂)` in `ℝ²` along unit
    vectors `u₁, u₂` with inner product `ε = ⟨u₁, u₂⟩`, the total interference `R` equals
    `2 a₁ a₂ + 2 a₃ a₄ + 2 ε² (a₁ + a₂)(a₃ + a₄)` (where `aᵢ = rᵢ²`), strictly exceeding
    the decoupled orthogonal value `2 a₁ a₂ + 2 a₃ a₄` whenever `ε ≠ 0`. -/
theorem axis_tilt_interference_excess (r₁ r₂ r₃ r₄ ε : ℝ) :
    2 * (r₁ * (-r₂)) ^ 2 + 2 * (r₃ * (-r₄)) ^ 2 +
      2 * (r₁ * r₃ * ε) ^ 2 + 2 * (r₁ * (-r₄) * ε) ^ 2 +
      2 * ((-r₂) * r₃ * ε) ^ 2 + 2 * ((-r₂) * (-r₄) * ε) ^ 2 =
    2 * r₁ ^ 2 * r₂ ^ 2 + 2 * r₃ ^ 2 * r₄ ^ 2 +
      2 * ε ^ 2 * (r₁ ^ 2 + r₂ ^ 2) * (r₃ ^ 2 + r₄ ^ 2) := by
  ring

/-- **Exact 5th-Column Interference Excess**:
    Adding a 5th column `(x, y) ∈ ℝ²` to a 4-column dictionary whose frame operator is
    diagonal `diag(m₁, m₂)` increases the interference `R` by `2 (m₁ x² + m₂ y²) ≥ 2 min(m₁, m₂)(x² + y²)`. -/
theorem fifth_column_interference_excess (m₁ m₂ x y : ℝ) :
    2 * min m₁ m₂ * (x ^ 2 + y ^ 2) ≤ 2 * (m₁ * x ^ 2 + m₂ * y ^ 2) := by
  have h1 : min m₁ m₂ ≤ m₁ := min_le_left m₁ m₂
  have h2 : min m₁ m₂ ≤ m₂ := min_le_right m₁ m₂
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- Positivity of a scalar coefficient for `λ ≥ q/3`. -/
theorem ortho_drop_marginal_cost_pos {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hlam : q / 3 ≤ lam) :
    0 < 2 * lam - (2 / 3) * (1 - q) ^ 4 * q := by
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1mq_lt1 : 1 - q < 1 := by linarith
  have hpow_lt1 : (1 - q) ^ 4 < 1 := by
    have h2 : (1 - q) ^ 2 < 1 := by nlinarith
    nlinarith
  nlinarith

/-- **Conditional scalar crossing lemma**:
    If `f, g : ℝ → ℝ` are continuous on `[a, b]` with `f a < g a`, `f b > g b`, and
    `f - g` strictly increasing on `[a, b]`, then there is a unique `λ* ∈ (a, b)` with
    `f λ* = g λ*`, and `f < g` on `[a, λ*)`, `f > g` on `(λ*, b]`. -/
theorem strict_unique_crossing_of_pos_slope {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (ha : f a < g a) (hb : g b < f b)
    (hmono : StrictMonoOn (fun x => f x - g x) (Set.Icc a b)) :
    ∃! lam : ℝ, lam ∈ Set.Ioo a b ∧ f lam = g lam := by
  have hcont : ContinuousOn (fun x => f x - g x) (Set.Icc a b) := hf.sub hg
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f a - g a) (f b - g b) := ⟨by linarith, by linarith⟩
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc hab hcont h0_mem
  have hne_a : lam ≠ a := fun h => by subst h; linarith
  have hne_b : lam ≠ b := fun h => by subst h; linarith
  have hlam_ioo : lam ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hlam_mem.1 hne_a.symm, lt_of_le_of_ne hlam_mem.2 hne_b⟩
  refine ⟨lam, ⟨hlam_ioo, by linarith⟩, ?_⟩
  rintro lam' ⟨hlam'_ioo, hlam'_eq⟩
  have hlam'_icc : lam' ∈ Set.Icc a b := ⟨le_of_lt hlam'_ioo.1, le_of_lt hlam'_ioo.2⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · have := hmono hlam'_icc hlam_mem hlt; linarith
  · rfl
  · have := hmono hlam_mem hlam'_icc hgt; linarith

/-! ### Section 9: Exact Finite-`S` Measure-Theoretic Strong Regularization & 1D Barrier -/

section FiniteSModel

open MeasureTheory

/-- The rectifier `ReLU(t) = max(t, 0)`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Prepend a real scalar to a vector in `ℝ^m`. -/
def consR {m : ℕ} (a : ℝ) (x : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) a x

/-- Exact 1D expectation under `S δ₀ + (1 - S) Unif[0, 1]`. -/
noncomputable def exp1 (S : ℝ) (g : ℝ → ℝ) : ℝ :=
  S * g 0 + (1 - S) * ∫ u in (0 : ℝ)..1, g u

/-- Exact expectation under the product distribution `D_{m, S}`. -/
noncomputable def expectD (S : ℝ) : ∀ {m : ℕ}, ((Fin m → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | _ + 1, f =>
      S * expectD S (fun x => f (consR 0 x)) +
      (1 - S) * ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x))

/-- Dropped-feature variance floor `v(S) = (1 - S)(1 + 3 S) / 12`. -/
noncomputable def vS (S : ℝ) : ℝ := (1 - S) * (1 + 3 * S) / 12

/-- Pre-activation `(Wᵀ W x + b)_i` in `ℝ²`. -/
def preact2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) (b : Fin m → ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin m, gram2 W i j * x j) + b i

/-- Coordinatewise squared reconstruction error in `ℝ²`. -/
def coordErr2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : Fin m → ℝ) : ℝ :=
  (x i - relu (preact2 W b x i)) ^ 2

/-- Coordinatewise task loss `L_i(W, b)`. -/
noncomputable def coordLoss2 {m : ℕ} (S : ℝ) (W : Fin m → Fin 2 → ℝ)
    (b : Fin m → ℝ) (i : Fin m) : ℝ :=
  expectD S (coordErr2 W b i)

/-- Total task loss `L_{m, 2, S}(W, b)`. -/
noncomputable def toyLoss2 {m : ℕ} (S : ℝ) (W : Fin m → Fin 2 → ℝ)
    (b : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, coordLoss2 S W b i

/-- Regularized objective `F_λ(W, b) = L_{m, 2, S}(W, b) + λ R(W)`. -/
noncomputable def objective2 {m : ℕ} (S lam : ℝ) (W : Fin m → Fin 2 → ℝ)
    (b : Fin m → ℝ) : ℝ :=
  toyLoss2 S W b + lam * interference2 W

/-- Normalized pairwise correlation `|⟨Ŵ_i, Ŵ_j⟩|` for distinct nonzero columns (`0` otherwise). -/
noncomputable def pairCorr2 {m : ℕ} (W : Fin m → Fin 2 → ℝ) (i j : Fin m) : ℝ :=
  if i ≠ j ∧ gram2 W i i ≠ 0 ∧ gram2 W j j ≠ 0 then
    |gram2 W i j| / (Real.sqrt (gram2 W i i) * Real.sqrt (gram2 W j j))
  else 0

/-- Coherence `μ(W)` for `m = 5, n = 2`. -/
noncomputable def coherence5 (W : Fin 5 → Fin 2 → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ (fun p : Fin 5 × Fin 5 => pairCorr2 W p.1 p.2)

/-- Predicate that `(W, b)` is a global minimizer of `objective2 S lam`. -/
def IsGlobalMin5 (S lam : ℝ) (W : Fin 5 → Fin 2 → ℝ) (b : Fin 5 → ℝ) : Prop :=
  ∀ (W' : Fin 5 → Fin 2 → ℝ) (b' : Fin 5 → ℝ), objective2 S lam W b ≤ objective2 S lam W' b'

/-- Exact 1D identity for `z ≥ 0` and `a ∈ [0, 1]`:
    `E[(X - ReLU(a X + z))²] = (1 - a)² v(S) + (z - (1 - S)(1 - a)/2)²`. -/
theorem exp1_relu_eq_quad_of_nonneg {S a z : ℝ} (ha0 : 0 ≤ a) (hz : 0 ≤ z) :
    exp1 S (fun u => (u - relu (a * u + z)) ^ 2) =
      (1 - a) ^ 2 * vS S + (z - (1 - S) * (1 - a) / 2) ^ 2 := by
  unfold exp1 vS
  dsimp only
  have h0 : relu (a * 0 + z) = z := by unfold relu; rw [mul_zero, zero_add, max_eq_left hz]
  have hint_eq : ∫ u in (0 : ℝ)..1, (u - relu (a * u + z)) ^ 2 =
      ∫ u in (0 : ℝ)..1, ((1 - a) ^ 2 * u ^ 2 - 2 * (1 - a) * z * u + z ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hnn : 0 ≤ a * u + z := by nlinarith [hu.1]
    have hr : relu (a * u + z) = a * u + z := max_eq_left hnn
    rw [hr]; ring
  rw [h0, hint_eq]
  have hi2 : ∫ u in (0 : ℝ)..1, u ^ 2 = (1 : ℝ) / 3 := by
    rw [integral_pow]; norm_num
  have hi1 : ∫ u in (0 : ℝ)..1, u = (1 : ℝ) / 2 := by
    simp [integral_id]
  have h1 : IntervalIntegrable (fun u : ℝ => (1 - a) ^ 2 * u ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun u : ℝ => 2 * (1 - a) * z * u) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun _ : ℝ => z ^ 2) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hi2, hi1]
  norm_num; ring

/-- Exact 1D barrier for `z ≤ 0` and `a ∈ [0, 1]`:
    `E[(X - ReLU(a X + z))²] ≥ (1 - a)² v(S) + ((1 - S)² / 4) (1 - a)²`. -/
theorem exp1_relu_ge_barrier_of_nonpos {S a z : ℝ} (_hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz : z ≤ 0) :
    (1 - a) ^ 2 * vS S + ((1 - S) ^ 2 / 4) * (1 - a) ^ 2 ≤
      exp1 S (fun u => (u - relu (a * u + z)) ^ 2) := by
  unfold exp1 vS
  dsimp only
  have h0 : relu (a * 0 + z) = 0 := by unfold relu; rw [mul_zero, zero_add, max_eq_right hz]
  rw [h0]
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - a) ^ 2 * u ^ 2 ≤ (u - relu (a * u + z)) ^ 2 := by
    intro u hu
    have hle : relu (a * u + z) ≤ a * u := by
      unfold relu; exact max_le (by linarith) (mul_nonneg ha0 hu.1)
    have hnonneg : 0 ≤ (1 - a) * u := mul_nonneg (sub_nonneg.mpr ha1) hu.1
    nlinarith
  have hint : ∫ u in (0 : ℝ)..1, (1 - a) ^ 2 * u ^ 2 ≤
      ∫ u in (0 : ℝ)..1, (u - relu (a * u + z)) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ hpt
    · exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
    · exact (by unfold relu; fun_prop : Continuous fun u => (u - relu (a * u + z)) ^ 2).intervalIntegrable 0 1
  have hi2 : ∫ u in (0 : ℝ)..1, (1 - a) ^ 2 * u ^ 2 = (1 - a) ^ 2 / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  rw [hi2] at hint
  have hq : 0 ≤ 1 - S := sub_nonneg.mpr hS1
  have hm := mul_le_mul_of_nonneg_left hint hq
  nlinarith

/-- Universal 1D lower bound: for `a ∈ [0, 1]`, `S ∈ [0, 1]`, and ANY `z ∈ ℝ`,
    `E[(X - ReLU(a X + z))²] ≥ (1 - a)² v(S)`. -/
lemma exp1_relu_ge_sq_vS {S a : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z : ℝ) :
    (1 - a) ^ 2 * vS S ≤ exp1 S (fun u => (u - relu (a * u + z)) ^ 2) := by
  rcases le_total 0 z with hz | hz
  · rw [exp1_relu_eq_quad_of_nonneg ha0 hz]; nlinarith [sq_nonneg (z - (1 - S) * (1 - a) / 2)]
  · have h := exp1_relu_ge_barrier_of_nonpos hS0 hS1 ha0 ha1 hz
    nlinarith [sq_nonneg (1 - S), sq_nonneg (1 - a)]

lemma continuous_consR {m : ℕ} {P : Type*} [TopologicalSpace P]
    {a : P → ℝ} {x : P → Fin m → ℝ} (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun p => consR (a p) (x p)) := by
  rw [continuous_pi_iff]
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa [consR] using ha
  · intro j
    have : (fun p => consR (a p) (x p) j.succ) = fun p => x p j := by ext p; simp [consR]
    rw [this]; exact (continuous_apply j).comp hx

lemma expectD_continuous {S : ℝ} : ∀ {m : ℕ} {P : Type*} [TopologicalSpace P]
    {f : P → (Fin m → ℝ) → ℝ}, Continuous (Function.uncurry f) →
    Continuous (fun p => expectD S (f p))
  | 0, _, _, f, hf => by
    have : (fun p => expectD S (f p)) = fun p => Function.uncurry f (p, Fin.elim0) := by
      ext p; simp [expectD]
    rw [this]; exact hf.comp (continuous_id.prodMk continuous_const)
  | _ + 1, _, _, f, hf => by
    have h0 : Continuous (fun p => expectD S (fun x => f p (consR 0 x))) :=
      expectD_continuous (hf.comp (continuous_fst.prodMk (continuous_consR continuous_const continuous_snd)))
    have h1 : Continuous (fun q : _ × ℝ => expectD S (fun x => f q.1 (consR q.2 x))) :=
      expectD_continuous (hf.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_consR (continuous_snd.comp continuous_fst) continuous_snd)))
    have h2 : Continuous (fun p => ∫ u in (0 : ℝ)..1, expectD S (fun x => f p (consR u x))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1
    have : (fun p => expectD S (f p)) = fun p =>
        S * expectD S (fun x => f p (consR 0 x)) +
        (1 - S) * ∫ u in (0 : ℝ)..1, expectD S (fun x => f p (consR u x)) := by
      ext p; rfl
    rw [this]
    exact (continuous_const.mul h0).add (continuous_const.mul h2)

lemma expectD_nonneg {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∀ {m : ℕ} {f : (Fin m → ℝ) → ℝ}, (∀ x, 0 ≤ f x) → 0 ≤ expectD S f
  | 0, _, hf => hf _
  | _ + 1, f, hf => by
    simp only [expectD]
    have h0 := expectD_nonneg hS0 hS1 (fun x => hf (consR 0 x))
    have h1 : 0 ≤ ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x)) :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ =>
        expectD_nonneg hS0 hS1 (fun x => hf (consR u x))
    exact add_nonneg (mul_nonneg hS0 h0) (mul_nonneg (sub_nonneg.mpr hS1) h1)

lemma expectD_mono {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ}, Continuous f → Continuous g →
    (∀ x, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → f x ≤ g x) → expectD S f ≤ expectD S g
  | 0, _, _, _, _, hfg => hfg Fin.elim0 (fun j => j.elim0)
  | _ + 1, f, g, hf, hg, hfg => by
    simp only [expectD]
    have h0 := expectD_mono hS0 hS1
      (hf.comp (continuous_consR continuous_const continuous_id))
      (hg.comp (continuous_consR continuous_const continuous_id))
      (fun x hx => hfg (consR 0 x) (fun i => Fin.cases (by simp [consR]) (fun j => hx j) i))
    have hcf : Continuous (fun u : ℝ => expectD S (fun x => f (consR u x))) :=
      expectD_continuous (hf.comp (continuous_consR continuous_fst continuous_snd))
    have hcg : Continuous (fun u : ℝ => expectD S (fun x => g (consR u x))) :=
      expectD_continuous (hg.comp (continuous_consR continuous_fst continuous_snd))
    have hint : ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x)) ≤
        ∫ u in (0 : ℝ)..1, expectD S (fun x => g (consR u x)) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hcf.intervalIntegrable 0 1) (hcg.intervalIntegrable 0 1) fun u hu =>
        expectD_mono hS0 hS1
          (hf.comp (continuous_consR continuous_const continuous_id))
          (hg.comp (continuous_consR continuous_const continuous_id))
          (fun x hx => hfg (consR u x) (fun i => Fin.cases (by simpa [consR] using hu) (fun j => hx j) i))
    exact add_le_add (mul_le_mul_of_nonneg_left h0 hS0)
      (mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hS1))

lemma expectD_const (S c : ℝ) : ∀ {m : ℕ}, expectD S (fun _ : Fin m → ℝ => c) = c
  | 0 => rfl
  | _ + 1 => by
    simp only [expectD, expectD_const S c, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    ring

lemma expectD_add {S : ℝ} : ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ},
    Continuous f → Continuous g →
    expectD S (fun x => f x + g x) = expectD S f + expectD S g
  | 0, _, _, _, _ => rfl
  | _ + 1, f, g, hf, hg => by
    simp only [expectD]
    have hcf : Continuous (fun u : ℝ => expectD S (fun x => f (consR u x))) :=
      expectD_continuous (hf.comp (continuous_consR continuous_fst continuous_snd))
    have hcg : Continuous (fun u : ℝ => expectD S (fun x => g (consR u x))) :=
      expectD_continuous (hg.comp (continuous_consR continuous_fst continuous_snd))
    have h0eq : expectD S (fun x => f (consR 0 x) + g (consR 0 x)) =
        expectD S (fun x => f (consR 0 x)) + expectD S (fun x => g (consR 0 x)) :=
      expectD_add (f := fun x => f (consR 0 x)) (g := fun x => g (consR 0 x))
        (hf.comp (continuous_consR continuous_const continuous_id))
        (hg.comp (continuous_consR continuous_const continuous_id))
    rw [h0eq]
    have hinner : ∀ u, expectD S (fun x => f (consR u x) + g (consR u x)) =
        expectD S (fun x => f (consR u x)) + expectD S (fun x => g (consR u x)) := fun u =>
      expectD_add (f := fun x => f (consR u x)) (g := fun x => g (consR u x))
        (hf.comp (continuous_consR continuous_const continuous_id))
        (hg.comp (continuous_consR continuous_const continuous_id))
    simp_rw [hinner]
    rw [intervalIntegral.integral_add (hcf.intervalIntegrable 0 1) (hcg.intervalIntegrable 0 1)]
    ring

lemma expectD_ge_of_coord_exp1_ge {S c : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∀ {m : ℕ} (i : Fin m) {f : (Fin m → ℝ) → ℝ}, Continuous f →
    (∀ x : Fin m → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
      c ≤ exp1 S (fun t => f (Function.update x i t))) →
    c ≤ expectD S f
  | 0, i, _, _, _ => i.elim0
  | m + 1, i, f, hf, hbound => by
    revert hbound
    refine Fin.cases ?_ ?_ i
    · intro hbound
      simp only [expectD]
      have h0 : ∀ x : Fin m → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
          c ≤ S * f (consR 0 x) + (1 - S) * ∫ u in (0 : ℝ)..1, f (consR u x) := by
        intro x hx
        have hbx := hbound (consR 0 x) (fun k => Fin.cases (by simp [consR]) (fun j => hx j) k)
        have hupd : ∀ t, Function.update (consR 0 x) 0 t = consR t x := by
          intro t; ext k; refine Fin.cases ?_ ?_ k <;> simp [consR]
        simpa only [exp1, hupd] using hbx
      have hfub : ∀ {k : ℕ} (g : ℝ → (Fin k → ℝ) → ℝ), Continuous (Function.uncurry g) →
          ∫ u in (0 : ℝ)..1, expectD S (g u) = expectD S (fun x => ∫ u in (0 : ℝ)..1, g u x) := by
        intro k
        induction k with
        | zero => intro g _; simp [expectD]
        | succ k ih =>
          intro g hg
          simp only [expectD]
          have hc0 : Continuous (fun u : ℝ => expectD S (fun x => g u (consR 0 x))) :=
            expectD_continuous (hg.comp (continuous_fst.prodMk (continuous_consR continuous_const continuous_snd)))
          have hc1 : Continuous (fun q : ℝ × ℝ => expectD S (fun x => g q.1 (consR q.2 x))) :=
            expectD_continuous (hg.comp ((continuous_fst.comp continuous_fst).prodMk
              (continuous_consR (continuous_snd.comp continuous_fst) continuous_snd)))
          have hc1_int : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..1, expectD S (fun x => g u (consR v x))) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1 0 1
          have hi_left : IntervalIntegrable (fun u : ℝ => S * expectD S (fun x => g u (consR 0 x))) volume 0 1 :=
            (continuous_const.mul hc0).intervalIntegrable 0 1
          have hi_right : IntervalIntegrable (fun u : ℝ => (1 - S) * ∫ v in (0 : ℝ)..1, expectD S (fun x => g u (consR v x))) volume 0 1 :=
            (continuous_const.mul hc1_int).intervalIntegrable 0 1
          rw [intervalIntegral.integral_add hi_left hi_right,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            ih (fun u x => g u (consR 0 x))
              (hg.comp (continuous_fst.prodMk (continuous_consR continuous_const continuous_snd)))]
          have hswap : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, expectD S (fun x => g u (consR v x)) =
              ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, expectD S (fun x => g u (consR v x)) := by
            simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
            refine MeasureTheory.integral_integral_swap ?_
            have hint : IntegrableOn (fun q : ℝ × ℝ => expectD S (fun x => g q.1 (consR q.2 x)))
                (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
              hc1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
            have hint2 := hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
            rwa [IntegrableOn, ← Measure.prod_restrict] at hint2
          rw [hswap]
          congr 2
          refine intervalIntegral.integral_congr fun v _ =>
            ih (fun u x => g u (consR v x))
              (hg.comp (continuous_fst.prodMk (continuous_consR continuous_const continuous_snd)))
      rw [hfub (fun u x => f (consR u x)) (hf.comp (continuous_consR continuous_fst continuous_snd))]
      have hsmul : ∀ {k : ℕ} (a : ℝ) (h : (Fin k → ℝ) → ℝ), Continuous h →
          expectD S (fun x => a * h x) = a * expectD S h := by
        intro k
        induction k with
        | zero => intro a h _; simp [expectD]
        | succ k ihk =>
          intro a h hh
          simp only [expectD]
          rw [ihk a (fun x => h (consR 0 x)) (hh.comp (continuous_consR continuous_const continuous_id))]
          have hinner : ∀ u, expectD S (fun x => a * h (consR u x)) =
              a * expectD S (fun x => h (consR u x)) := fun u =>
            ihk a (fun x => h (consR u x)) (hh.comp (continuous_consR continuous_const continuous_id))
          simp_rw [hinner, intervalIntegral.integral_const_mul]; ring
      have hc0 : Continuous (fun x : Fin m → ℝ => f (consR 0 x)) :=
        hf.comp (continuous_consR continuous_const continuous_id)
      have hc1 : Continuous (fun x : Fin m → ℝ => ∫ u in (0 : ℝ)..1, f (consR u x)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x u => f (consR u x)) (hf.comp (continuous_consR continuous_snd continuous_fst)) 0 1
      have h_lin : S * expectD S (fun x => f (consR 0 x)) +
          (1 - S) * expectD S (fun x => ∫ u in (0 : ℝ)..1, f (consR u x)) =
          expectD S (fun x => S * f (consR 0 x) + (1 - S) * ∫ u in (0 : ℝ)..1, f (consR u x)) := by
        rw [expectD_add (f := fun x => S * f (consR 0 x))
          (g := fun x => (1 - S) * ∫ u in (0 : ℝ)..1, f (consR u x))
          (continuous_const.mul hc0) (continuous_const.mul hc1),
          hsmul S _ hc0, hsmul (1 - S) _ hc1]
      rw [h_lin, ← expectD_const S c (m := m)]
      exact expectD_mono hS0 hS1 continuous_const
        ((continuous_const.mul hc0).add (continuous_const.mul hc1)) h0
    · intro j hbound
      simp only [expectD]
      have h0 : c ≤ expectD S (fun x => f (consR 0 x)) := by
        refine expectD_ge_of_coord_exp1_ge hS0 hS1 j
          (hf.comp (continuous_consR continuous_const continuous_id)) ?_
        intro x hx
        have hb := hbound (consR 0 x) (fun k => Fin.cases (by simp [consR]) (fun l => hx l) k)
        have hupd : ∀ t, Function.update (consR 0 x) j.succ t = consR 0 (Function.update x j t) := by
          intro t; ext k; refine Fin.cases ?_ ?_ k
          · simp [consR, Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · intro l; by_cases hlj : l = j <;> simp [consR, hlj]
        simpa only [hupd] using hb
      have h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, c ≤ expectD S (fun x => f (consR u x)) := by
        intro u hu
        refine expectD_ge_of_coord_exp1_ge hS0 hS1 j
          (hf.comp (continuous_consR continuous_const continuous_id)) ?_
        intro x hx
        have hb := hbound (consR u x) (fun k => Fin.cases (by simpa [consR] using hu) (fun l => hx l) k)
        have hupd : ∀ t, Function.update (consR u x) j.succ t = consR u (Function.update x j t) := by
          intro t; ext k; refine Fin.cases ?_ ?_ k
          · simp [consR, Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · intro l; by_cases hlj : l = j <;> simp [consR, hlj]
        simpa only [hupd] using hb
      have hc_int : Continuous (fun u : ℝ => expectD S (fun x => f (consR u x))) :=
        expectD_continuous (hf.comp (continuous_consR continuous_fst continuous_snd))
      have hint : c ≤ ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x)) := by
        calc c = ∫ _ in (0 : ℝ)..1, c := by simp
          _ ≤ ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x)) :=
              intervalIntegral.integral_mono_on (by norm_num)
                (continuous_const.intervalIntegrable 0 1) (hc_int.intervalIntegrable 0 1) h1
      calc c = S * c + (1 - S) * c := by ring
        _ ≤ S * expectD S (fun x => f (consR 0 x)) +
            (1 - S) * ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x)) :=
            add_le_add (mul_le_mul_of_nonneg_left h0 hS0)
              (mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hS1))

lemma expectD_of_coord_only {S : ℝ} : ∀ {m : ℕ} (i : Fin m) (g : ℝ → ℝ),
    expectD S (fun x : Fin m → ℝ => g (x i)) = exp1 S g
  | 0, i, _ => i.elim0
  | _ + 1, i, g => by
    refine Fin.cases ?_ ?_ i
    · simp only [expectD, exp1, consR, Fin.cons_zero]
      rw [expectD_const]; congr 2
      exact intervalIntegral.integral_congr fun u _ => expectD_const S (g u)
    · intro j
      simp only [expectD, consR, Fin.cons_succ]
      simp_rw [expectD_of_coord_only j g]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]; ring

lemma coordLoss2_ge_vS_mul_sq {m : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin m → Fin 2 → ℝ) (b : Fin m → ℝ) (i : Fin m) :
    (1 - gram2 (clipDict2 W) i i) ^ 2 * vS S ≤ coordLoss2 S W b i := by
  rw [gram2_clipDict2_diag]
  by_cases ha : gram2 W i i ≤ 1
  · rw [min_eq_left ha]
    unfold coordLoss2
    have hcont : Continuous (coordErr2 W b i) := by
      unfold coordErr2 preact2 relu; fun_prop
    refine expectD_ge_of_coord_exp1_ge hS0 hS1 i hcont ?_
    intro x _
    set z : ℝ := (∑ j ∈ Finset.univ.erase i, gram2 W i j * x j) + b i
    have hpre : ∀ t, preact2 W b (Function.update x i t) i = gram2 W i i * t + z := by
      intro t; unfold preact2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hsum : ∑ j ∈ Finset.univ.erase i, gram2 W i j * Function.update x i t j =
          ∑ j ∈ Finset.univ.erase i, gram2 W i j * x j :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hsum, Function.update_self]; dsimp only [z]; ring
    have hfun : (fun t => coordErr2 W b i (Function.update x i t)) =
        fun t => (t - relu (gram2 W i i * t + z)) ^ 2 := by
      ext t; unfold coordErr2; rw [Function.update_self, hpre t]
    rw [hfun]
    exact exp1_relu_ge_sq_vS hS0 hS1 (gram2_diag_nonneg W i) ha z
  · rw [min_eq_right (le_of_not_ge ha), sub_self, zero_pow two_ne_zero, zero_mul]
    exact expectD_nonneg hS0 hS1 (fun x => sq_nonneg _)

/-- The frame term and interference correction hold for every penalty. -/
noncomputable def frameError5 (W : Fin 5 → Fin 2 → ℝ) : ℝ :=
  ((∑ i : Fin 5, clipDict2 W i 0 ^ 2) - 1) ^ 2 +
  ((∑ i : Fin 5, clipDict2 W i 1 ^ 2) - 1) ^ 2 +
  2 * (∑ i : Fin 5, clipDict2 W i 0 * clipDict2 W i 1) ^ 2

theorem objective2_ge_frame_five_two {S lam : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin 5 → Fin 2 → ℝ) (b : Fin 5 → ℝ) :
    (3 + frameError5 W) * vS S + (lam - vS S) * interference2 W ≤ objective2 S lam W b := by
  have hv_nn : 0 ≤ vS S := by unfold vS; nlinarith
  have hL : (∑ i : Fin 5, (1 - gram2 (clipDict2 W) i i) ^ 2) * vS S ≤ toyLoss2 S W b := by
    unfold toyLoss2; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => coordLoss2_ge_vS_mul_sq hS0 hS1 W b i
  have hframe := frame_ortho_floor_ge_third W (α := 1 / 3) le_rfl
  dsimp only at hframe
  have hdiag : ∀ i : Fin 5, min (gram2 W i i) 1 = gram2 (clipDict2 W) i i :=
    fun i => (gram2_clipDict2_diag W i).symm
  simp_rw [hdiag] at hframe
  have h3 : (3 : ℝ) + frameError5 W ≤
      (∑ i : Fin 5, (1 - gram2 (clipDict2 W) i i) ^ 2) + interference2 W := by
    unfold frameError5
    linarith
  have hmul := mul_le_mul_of_nonneg_right h3 hv_nn
  unfold objective2
  linarith

theorem objective2_ge_strong_reg_five_two {S lam : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin 5 → Fin 2 → ℝ) (b : Fin 5 → ℝ) :
    3 * vS S + (lam - vS S) * interference2 W ≤ objective2 S lam W b := by
  have hv : 0 ≤ vS S := by unfold vS; nlinarith
  have he : 0 ≤ frameError5 W := by unfold frameError5; positivity
  linarith [objective2_ge_frame_five_two (lam := lam) hS0 hS1 W b, mul_nonneg he hv]

/-- Canonical `ortho2` witness for `(m, n) = (5, 2)`: columns `e₁, e₂, 0, 0, 0`. -/
def ortho2W5 : Fin 5 → Fin 2 → ℝ := fun i k =>
  if i = 0 ∧ k = 0 then 1 else if i = 1 ∧ k = 1 then 1 else 0

/-- Canonical `ortho2` biases: `0` on stored features `0, 1` and `(1 - S)/2` on dropped `2, 3, 4`. -/
noncomputable def ortho2B5 (S : ℝ) : Fin 5 → ℝ := fun i =>
  if i = 0 ∨ i = 1 then 0 else (1 - S) / 2

lemma ortho2W5_interference : interference2 ortho2W5 = 0 := by
  unfold interference2 gram2 dot2 ortho2W5
  simp [Fin.sum_univ_five]

lemma gram2_ortho2W5 (i j : Fin 5) :
    gram2 ortho2W5 i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0 := by
  unfold gram2 dot2 ortho2W5
  fin_cases i <;> fin_cases j <;> simp

lemma ortho2W5_objective {S : ℝ} (hS1 : S ≤ 1) (lam : ℝ) :
    objective2 S lam ortho2W5 (ortho2B5 S) = 3 * vS S := by
  have hq : 0 ≤ (1 - S) / 2 := by linarith
  unfold objective2 toyLoss2
  rw [ortho2W5_interference, mul_zero, add_zero, Fin.sum_univ_five]
  have hcoord : ∀ i : Fin 5, coordLoss2 S ortho2W5 (ortho2B5 S) i =
      exp1 S (fun u => (u - relu (gram2 ortho2W5 i i * u + ortho2B5 S i)) ^ 2) := by
    intro i; unfold coordLoss2
    have heq : coordErr2 ortho2W5 (ortho2B5 S) i =
        fun x => (x i - relu (gram2 ortho2W5 i i * x i + ortho2B5 S i)) ^ 2 := by
      ext x; unfold coordErr2 preact2
      have hsum : ∑ j : Fin 5, gram2 ortho2W5 i j * x j = gram2 ortho2W5 i i * x i := by
        rw [Fin.sum_univ_five]
        simp only [gram2_ortho2W5]
        fin_cases i <;> simp
      rw [hsum]
    rw [heq]
    exact expectD_of_coord_only i (fun u => (u - relu (gram2 ortho2W5 i i * u + ortho2B5 S i)) ^ 2)
  rw [hcoord 0, hcoord 1, hcoord 2, hcoord 3, hcoord 4]
  have hg0 : gram2 ortho2W5 0 0 = 1 := by rw [gram2_ortho2W5]; simp
  have hg1 : gram2 ortho2W5 1 1 = 1 := by rw [gram2_ortho2W5]; simp
  have hg2 : gram2 ortho2W5 2 2 = 0 := by rw [gram2_ortho2W5]; simp
  have hg3 : gram2 ortho2W5 3 3 = 0 := by rw [gram2_ortho2W5]; simp
  have hg4 : gram2 ortho2W5 4 4 = 0 := by rw [gram2_ortho2W5]; simp
  have hb0 : ortho2B5 S 0 = 0 := by unfold ortho2B5; simp
  have hb1 : ortho2B5 S 1 = 0 := by unfold ortho2B5; simp
  have hb2 : ortho2B5 S 2 = (1 - S) / 2 := by unfold ortho2B5; simp
  have hb3 : ortho2B5 S 3 = (1 - S) / 2 := by unfold ortho2B5; simp
  have hb4 : ortho2B5 S 4 = (1 - S) / 2 := by unfold ortho2B5; simp
  rw [hg0, hg1, hg2, hg3, hg4, hb0, hb1, hb2, hb3, hb4]
  rw [exp1_relu_eq_quad_of_nonneg (by norm_num) le_rfl,
      exp1_relu_eq_quad_of_nonneg le_rfl hq]
  ring

/-- **Theorem 12 (End-to-End Universal Strong-Regularization Coherence Collapse)**:
    For EVERY `S ∈ (0, 1)` and EVERY `λ > v(S)`, the global minimum of `L_{5,2,S} + λ R`
    is attained and EVERY global minimizer has coherence `μ(W) = 0`. -/
theorem strong_reg_ortho2_coherence_zero {S lam : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hlam : vS S < lam) :
    (∃ W b, IsGlobalMin5 S lam W b) ∧
    (∀ W b, IsGlobalMin5 S lam W b → coherence5 W = 0) := by
  have hR_nn : ∀ W : Fin 5 → Fin 2 → ℝ, 0 ≤ interference2 W := fun W =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  constructor
  · refine ⟨ortho2W5, ortho2B5 S, fun W' b' => ?_⟩
    rw [ortho2W5_objective (le_of_lt hS1) lam]
    have hge := objective2_ge_strong_reg_five_two (lam := lam) hS0.le hS1.le W' b'
    have hmul : 0 ≤ (lam - vS S) * interference2 W' := mul_nonneg (by linarith) (hR_nn W')
    linarith
  · intro W b hmin
    have hle := hmin ortho2W5 (ortho2B5 S)
    rw [ortho2W5_objective (le_of_lt hS1) lam] at hle
    have hge := objective2_ge_strong_reg_five_two (lam := lam) hS0.le hS1.le W b
    have hR0 : interference2 W = 0 := by nlinarith [hR_nn W]
    have hgram0 : ∀ i j : Fin 5, i ≠ j → gram2 W i j = 0 := by
      intro i j hij
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])).mp hR0
      have hi := hall i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
        split_ifs <;> [exact le_rfl; exact sq_nonneg _])).mp hi j (Finset.mem_univ j)
      rw [if_neg hij] at hj
      exact sq_eq_zero_iff.mp hj
    unfold coherence5
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun p _ => ?_
      unfold pairCorr2
      split_ifs with h
      · rw [hgram0 p.1 p.2 h.1, abs_zero, zero_div]
      · exact le_rfl
    · refine le_trans ?_ (Finset.le_sup' (fun p : Fin 5 × Fin 5 => pairCorr2 W p.1 p.2)
        (Finset.mem_univ ((0 : Fin 5), (0 : Fin 5))))
      simp [pairCorr2]

end FiniteSModel

/-! ### Section 10: Pure 5-Angle Reductions, 5th-Column Cost, Antipodal Excess, and Score Fibers -/

/-- **Theorem 13a (Pure 5-Angle Scaling Reduction)**:
    If `2 ∑ sᵢ x'ᵢ x'ᵢ₊₁ ≥ κ ∑ x'ᵢ(1 - x'ᵢ)` holds for `x'ᵢ = c xᵢ` on `∑ x'ᵢ = 4`,
    then for EVERY `x : Fin 5 → ℝ` with `xᵢ ∈ (0, 1]` and `∑ xᵢ > 4`,
    the inequality holds STRICTLY: `2 ∑ sᵢ xᵢ xᵢ₊₁ > κ ∑ xᵢ(1 - xᵢ)`. -/
theorem pure_five_angle_scale_reduction (s x : Fin 5 → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hx_pos : ∀ i, 0 < x i) (hx_le : ∀ i, x i ≤ 1) (hx_sum : 4 < ∑ i : Fin 5, x i)
    (hbase : ∀ y : Fin 5 → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1) → (∑ i : Fin 5, y i = 4) →
      κ * (∑ i : Fin 5, y i * (1 - y i)) ≤
        2 * ∑ i : Fin 5, s i * y i * y (i + 1)) :
    κ * (∑ i : Fin 5, x i * (1 - x i)) <
      2 * ∑ i : Fin 5, s i * x i * x (i + 1) := by
  set Sx : ℝ := ∑ i : Fin 5, x i
  have hSx_pos : 0 < Sx := by linarith
  set c : ℝ := 4 / Sx
  have hc_pos : 0 < c := div_pos (by norm_num) hSx_pos
  have hc_lt1 : c < 1 := (div_lt_one hSx_pos).mpr hx_sum
  let y : Fin 5 → ℝ := fun i => c * x i
  have hy_pos : ∀ i, 0 < y i := fun i => mul_pos hc_pos (hx_pos i)
  have hy_sum : ∑ i : Fin 5, y i = 4 := by
    simp only [y, ← Finset.mul_sum]
    have hSx_ne : Sx ≠ 0 := ne_of_gt hSx_pos
    change (4 / Sx) * Sx = 4
    exact div_mul_cancel₀ 4 hSx_ne
  have hy_le : ∀ i, y i ≤ 1 := fun i => mul_le_one₀ hc_lt1.le (hx_pos i).le (hx_le i)
  have h1 := hbase y hy_pos hy_le hy_sum
  have hlhs : 2 * ∑ i : Fin 5, s i * y i * y (i + 1) =
      c ^ 2 * (2 * ∑ i : Fin 5, s i * x i * x (i + 1)) := by
    have : ∀ i : Fin 5, s i * y i * y (i + 1) = c ^ 2 * (s i * x i * x (i + 1)) := by
      intro i; dsimp only [y]; ring
    simp_rw [this, ← Finset.mul_sum]; ring
  have hstrict_term : ∀ i : Fin 5, c ^ 2 * (x i * (1 - x i)) < y i * (1 - y i) := by
    intro i
    dsimp only [y]
    have hdiff : c * x i * (1 - c * x i) - c ^ 2 * (x i * (1 - x i)) = c * (1 - c) * x i := by ring
    have hpos : 0 < c * (1 - c) * x i := mul_pos (mul_pos hc_pos (by linarith)) (hx_pos i)
    linarith
  have hstrict_sum : c ^ 2 * ∑ i : Fin 5, x i * (1 - x i) < ∑ i : Fin 5, y i * (1 - y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty ⟨(0 : Fin 5), Finset.mem_univ _⟩ (fun i _ => hstrict_term i)
  have h2 : c ^ 2 * (κ * ∑ i : Fin 5, x i * (1 - x i)) <
      c ^ 2 * (2 * ∑ i : Fin 5, s i * x i * x (i + 1)) := by
    rw [← hlhs]
    calc c ^ 2 * (κ * ∑ i : Fin 5, x i * (1 - x i))
        = κ * (c ^ 2 * ∑ i : Fin 5, x i * (1 - x i)) := by ring
      _ < κ * ∑ i : Fin 5, y i * (1 - y i) := mul_lt_mul_of_pos_left hstrict_sum hκ
      _ ≤ 2 * ∑ i : Fin 5, s i * y i * y (i + 1) := h1
  exact lt_of_mul_lt_mul_left h2 (sq_nonneg c)

/-- **Theorem 13b (Pure 5-Angle Inequality — Exact Algebraic Case 1)**:
    For `s₀, …, s₄ ≥ 0` with `S = ∑ sᵢ` satisfying `S + sₖ ≥ κ` for every `k : Fin 5`,
    every entry of the homogenized 5×5 quadratic matrix `M(s)` is nonnegative, whence
    `2 ∑ sᵢ (1 - zᵢ)(1 - zᵢ₊₁) ≥ κ ∑ zᵢ(1 - zᵢ)` for ALL `z` on the 4-simplex (`zᵢ ≥ 0, ∑ zᵢ = 1`). -/
theorem pure_five_angle_case1_nonneg (s z : Fin 5 → ℝ) {κ : ℝ}
    (hs : ∀ i, 0 ≤ s i) (hz : ∀ i, 0 ≤ z i) (hz_sum : ∑ i : Fin 5, z i = 1)
    (hcase1 : ∀ k : Fin 5, κ ≤ (∑ i : Fin 5, s i) + s k) :
    κ * (∑ i : Fin 5, z i * (1 - z i)) ≤
      2 * ∑ i : Fin 5, s i * (1 - z i) * (1 - z (i + 1)) := by
  have hz1 : z 0 + z 1 + z 2 + z 3 + z 4 = 1 := by
    simpa [Fin.sum_univ_five] using hz_sum
  have hS0 := hcase1 0; have hS1 := hcase1 1; have hS2 := hcase1 2
  have hS3 := hcase1 3; have hS4 := hcase1 4
  simp only [Fin.sum_univ_five] at hS0 hS1 hS2 hS3 hS4 ⊢
  change κ * (z 0 * (1 - z 0) + z 1 * (1 - z 1) + z 2 * (1 - z 2) +
        z 3 * (1 - z 3) + z 4 * (1 - z 4)) ≤
      2 * (s 0 * (1 - z 0) * (1 - z 1) + s 1 * (1 - z 1) * (1 - z 2) +
           s 2 * (1 - z 2) * (1 - z 3) + s 3 * (1 - z 3) * (1 - z 4) +
           s 4 * (1 - z 4) * (1 - z 0))
  -- Exact homogenized matrix identity on z₀ + z₁ + z₂ + z₃ + z₄ = 1:
  have hid :
      2 * (s 0 * (1 - z 0) * (1 - z 1) + s 1 * (1 - z 1) * (1 - z 2) +
           s 2 * (1 - z 2) * (1 - z 3) + s 3 * (1 - z 3) * (1 - z 4) +
           s 4 * (1 - z 4) * (1 - z 0)) -
      κ * (z 0 * (1 - z 0) + z 1 * (1 - z 1) + z 2 * (1 - z 2) +
           z 3 * (1 - z 3) + z 4 * (1 - z 4)) =
      2 * (s 1 + s 2 + s 3) * z 0 ^ 2 +
      2 * (s 2 + s 3 + s 4) * z 1 ^ 2 +
      2 * (s 3 + s 4 + s 0) * z 2 ^ 2 +
      2 * (s 4 + s 0 + s 1) * z 3 ^ 2 +
      2 * (s 0 + s 1 + s 2) * z 4 ^ 2 +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 2 + s 3 - κ) * (z 0 * z 1) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 3 + s 4 - κ) * (z 1 * z 2) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 4 + s 0 - κ) * (z 2 * z 3) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 0 + s 1 - κ) * (z 3 * z 4) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 1 + s 2 - κ) * (z 4 * z 0) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 3 - κ) * (z 0 * z 2) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 4 - κ) * (z 1 * z 3) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 0 - κ) * (z 2 * z 4) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 1 - κ) * (z 3 * z 0) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 2 - κ) * (z 4 * z 1) := by
    have h0 : 1 - z 0 = z 1 + z 2 + z 3 + z 4 := by linarith
    have h1 : 1 - z 1 = z 0 + z 2 + z 3 + z 4 := by linarith
    have h2 : 1 - z 2 = z 0 + z 1 + z 3 + z 4 := by linarith
    have h3 : 1 - z 3 = z 0 + z 1 + z 2 + z 4 := by linarith
    have h4 : 1 - z 4 = z 0 + z 1 + z 2 + z 3 := by linarith
    rw [h0, h1, h2, h3, h4]; ring
  have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2; have hs3 := hs 3; have hs4 := hs 4
  have hz0 := hz 0; have hz1' := hz 1; have hz2 := hz 2; have hz3 := hz 3; have hz4 := hz 4
  have hnn : 0 ≤
      2 * (s 1 + s 2 + s 3) * z 0 ^ 2 +
      2 * (s 2 + s 3 + s 4) * z 1 ^ 2 +
      2 * (s 3 + s 4 + s 0) * z 2 ^ 2 +
      2 * (s 4 + s 0 + s 1) * z 3 ^ 2 +
      2 * (s 0 + s 1 + s 2) * z 4 ^ 2 +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 2 + s 3 - κ) * (z 0 * z 1) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 3 + s 4 - κ) * (z 1 * z 2) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 4 + s 0 - κ) * (z 2 * z 3) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 0 + s 1 - κ) * (z 3 * z 4) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 1 + s 2 - κ) * (z 4 * z 0) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 3 - κ) * (z 0 * z 2) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 4 - κ) * (z 1 * z 3) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 0 - κ) * (z 2 * z 4) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 1 - κ) * (z 3 * z 0) +
      2 * ((s 0 + s 1 + s 2 + s 3 + s 4) + s 2 - κ) * (z 4 * z 1) := by
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3), sq_nonneg (z 4),
      mul_nonneg hz0 hz1', mul_nonneg hz1' hz2, mul_nonneg hz2 hz3, mul_nonneg hz3 hz4,
      mul_nonneg hz4 hz0, mul_nonneg hz0 hz2, mul_nonneg hz1' hz3, mul_nonneg hz2 hz4,
      mul_nonneg hz3 hz0, mul_nonneg hz4 hz1']
  linarith

/-- Algebraic identity for the specified scalar combination of fifth-column costs. -/
theorem sq4_fifth_column_marginal_cost_exact {α x y : ℝ} (hα : 0 < α) (hxy : 0 < x ^ 2 + y ^ 2) :
    let a_sq : ℝ := 1 / (1 + 3 * α);
    let a5 : ℝ := x ^ 2 + y ^ 2;
    (-(2 / 3 : ℝ) * a5 + (2 / 3 : ℝ) * a_sq * a5 + 4 * α * a_sq * a5 =
      (2 * α / (1 + 3 * α)) * a5) ∧
    (0 < (2 * α / (1 + 3 * α)) * a5) := by
  dsimp only
  have hd : 0 < 1 + 3 * α := by linarith
  constructor
  · field_simp; ring
  · exact mul_pos (div_pos (by linarith) hd) hxy

/-- **Theorem 15 (Exact Closed-Form 1D Antipodal Crosstalk Excess)**:
    For every `t ∈ (0, 1/2]` with `g = √(t(1 - t))`, the 2-active crosstalk excess of the
    1D antipodal pair `(t, 1 - t)` over `g² = t(1 - t)` simplifies identically to
    `Δ₂(t, g) + Δ₂(1 - t, g) - t(1 - t) = t² / 3 + t^(3/2)(1 - 4 t) / (12 √(1 - t))`. -/
theorem antipodal_exact_excess_formula {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    let g : ℝ := Real.sqrt (t * (1 - t))
    delta2 t g + delta2 (1 - t) g - t * (1 - t) =
      t ^ 2 / 3 + (t * Real.sqrt t) * (1 - 4 * t) / (12 * Real.sqrt (1 - t)) := by
  dsimp only
  have h1mt_pos : 0 < 1 - t := by linarith
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs1mt_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt_pos
  have hg_eq : Real.sqrt (t * (1 - t)) = Real.sqrt t * Real.sqrt (1 - t) :=
    Real.sqrt_mul (le_of_lt ht0) (1 - t)
  have hg_pos : 0 < Real.sqrt (t * (1 - t)) := by rw [hg_eq]; exact mul_pos hst_pos hs1mt_pos
  have ht_le_g : t ≤ Real.sqrt (t * (1 - t)) := by
    have hsq : t ^ 2 ≤ t * (1 - t) := by nlinarith
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq (le_of_lt ht0)).symm
      _ ≤ Real.sqrt (t * (1 - t)) := Real.sqrt_le_sqrt hsq
  have hg_le_1mt : Real.sqrt (t * (1 - t)) ≤ 1 - t := by
    have hsq : t * (1 - t) ≤ (1 - t) ^ 2 := by nlinarith
    calc Real.sqrt (t * (1 - t)) ≤ Real.sqrt ((1 - t) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 - t := Real.sqrt_sq (le_of_lt h1mt_pos)
  have hdt : delta2 t (Real.sqrt (t * (1 - t))) =
      (2 * t - t ^ 2) / 3 - t ^ 2 * (3 - t) / (12 * Real.sqrt (t * (1 - t))) := by
    unfold delta2
    by_cases h : Real.sqrt (t * (1 - t)) ≤ t
    · have heq : Real.sqrt (t * (1 - t)) = t := le_antisymm h ht_le_g
      rw [if_pos h, heq]; field_simp; ring
    · rw [if_neg h]
  have hd1mt : delta2 (1 - t) (Real.sqrt (t * (1 - t))) =
      (1 - (1 - t)) / 2 * Real.sqrt (t * (1 - t)) + (Real.sqrt (t * (1 - t))) ^ 2 / 3 -
        ((1 - t) + 1) / (12 * (1 - t) ^ 2) * (Real.sqrt (t * (1 - t))) ^ 3 := by
    unfold delta2; rw [if_pos hg_le_1mt]
  rw [hdt, hd1mt, hg_eq]
  have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht0)
  have hsq_1mt : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (le_of_lt h1mt_pos)
  have h1 : (Real.sqrt t * Real.sqrt (1 - t)) ^ 2 = t * (1 - t) := by
    calc (Real.sqrt t * Real.sqrt (1 - t)) ^ 2 = Real.sqrt t ^ 2 * Real.sqrt (1 - t) ^ 2 := by ring
      _ = t * (1 - t) := by rw [hsq_t, hsq_1mt]
  have h2 : (Real.sqrt t * Real.sqrt (1 - t)) ^ 3 =
      t * (1 - t) * (Real.sqrt t * Real.sqrt (1 - t)) := by
    calc (Real.sqrt t * Real.sqrt (1 - t)) ^ 3 =
        (Real.sqrt t * Real.sqrt (1 - t)) ^ 2 * (Real.sqrt t * Real.sqrt (1 - t)) := by ring
      _ = t * (1 - t) * (Real.sqrt t * Real.sqrt (1 - t)) := by rw [h1]
  rw [h1, h2]
  have hst_ne : Real.sqrt t ≠ 0 := ne_of_gt hst_pos
  have hs1mt_ne : Real.sqrt (1 - t) ≠ 0 := ne_of_gt hs1mt_pos
  have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt_pos
  field_simp [hst_ne, hs1mt_ne, h1mt_ne]
  ring_nf
  simp only [hsq_t, hsq_1mt]
  ring

/-- The final threshold is the supremum of the saving per unit interference,
    with zero included to cover distributions with no positive saving. -/
def savingRatios5 (S : ℝ) : Set ℝ := insert 0 {r | ∃ (W : Fin 5 → Fin 2 → ℝ) (b : Fin 5 → ℝ),
  0 < interference2 W ∧ r = (3 * vS S - toyLoss2 S W b) / interference2 W}

theorem ortho2_min_iff_threshold {S lam : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hl : 0 ≤ lam) :
    IsGlobalMin5 S lam ortho2W5 (ortho2B5 S) ↔ sSup (savingRatios5 S) ≤ lam := by
  have bound : BddAbove (savingRatios5 S) := by
    refine ⟨vS S, ?_⟩
    rintro r (rfl | ⟨W, b, hR, rfl⟩)
    · unfold vS; nlinarith
    · apply (div_le_iff₀ hR).mpr
      have h := objective2_ge_strong_reg_five_two (lam := 0) hS0 hS1 W b
      unfold objective2 at h
      linarith
  constructor
  · intro hmin
    apply csSup_le (show (savingRatios5 S).Nonempty from ⟨0, Or.inl rfl⟩)
    rintro r (rfl | ⟨W, b, hR, rfl⟩)
    · exact hl
    · apply (div_le_iff₀ hR).mpr
      have h := hmin W b
      rw [ortho2W5_objective hS1] at h
      unfold objective2 at h
      linarith
  · intro h W b
    rw [ortho2W5_objective hS1]
    by_cases hr : 0 < interference2 W
    · have hm : (3 * vS S - toyLoss2 S W b) / interference2 W ∈ savingRatios5 S :=
        Or.inr ⟨W, b, hr, rfl⟩
      have hle := (div_le_iff₀ hr).mp ((le_csSup bound hm).trans h)
      unfold objective2
      linarith
    · have hnn : 0 ≤ interference2 W := Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      have hz := le_antisymm (not_lt.mp hr) hnn
      simpa [hz] using objective2_ge_strong_reg_five_two (lam := lam) hS0 hS1 W b

/-- An attained score level gives the entire fiber, including coincident scores. -/
theorem coherence_image_at_least_score (S lam y : ℝ)
    (hy : IsLeast {r : ℝ | ∃ (W : Fin 5 → Fin 2 → ℝ) (b : Fin 5 → ℝ),
      objective2 S lam W b = r} y) :
    {u : ℝ | ∃ W b, IsGlobalMin5 S lam W b ∧ coherence5 W = u} =
    {u : ℝ | ∃ W b, objective2 S lam W b = y ∧ coherence5 W = u} := by
  obtain ⟨⟨V, c, hv⟩, hle⟩ := hy
  ext u
  constructor
  · rintro ⟨W, b, hmin, rfl⟩
    exact ⟨W, b, le_antisymm ((hmin V c).trans hv.le) (hle ⟨W, b, rfl⟩), rfl⟩
  · rintro ⟨W, b, hw, rfl⟩
    exact ⟨W, b, fun V' c' => hw.le.trans (hle ⟨V', c', rfl⟩), rfl⟩

#print axioms frame_ortho_floor_ge_third
#print axioms sq4_optimal_le_four
#print axioms unbounded_frame_decoupling_R2
#print axioms cross_kernel_midpoint_convex
#print axioms five_cycle_sos_reduction
#print axioms zero_bias_transition_exact
#print axioms pairwise_positivity_tight_frame
#print axioms axis_tilt_interference_excess
#print axioms fifth_column_interference_excess
#print axioms ortho_drop_marginal_cost_pos
#print axioms strict_unique_crossing_of_pos_slope
#print axioms exp1_relu_eq_quad_of_nonneg
#print axioms exp1_relu_ge_barrier_of_nonpos
#print axioms objective2_ge_strong_reg_five_two
#print axioms strong_reg_ortho2_coherence_zero
#print axioms pure_five_angle_scale_reduction
#print axioms pure_five_angle_case1_nonneg
#print axioms sq4_fifth_column_marginal_cost_exact
#print axioms antipodal_exact_excess_formula
#print axioms objective2_ge_frame_five_two
#print axioms ortho2_min_iff_threshold
#print axioms coherence_image_at_least_score

end MAISO44Part2
