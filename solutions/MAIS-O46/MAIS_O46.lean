import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# MAIS-O46: End-to-End Formalization of Coherence vs. Dictionary Recovery

This file formalizes the exact definitions from MAIS-A4 (Definitions 2.1, 2.3, 2.4, 2.5 and
Question 5.6 / MAIS-O46) — including the literal sparse feature product probability measure
`D_{m,S}`, the exact nonnegative L1 sparse-coding minimization `f_α(y; D)`, the population
objective `J_{W,S,α}(D)`, the coherence `μ(W)` and signed coherence `μ_+(W)`, and the
all-minimizers recovery predicate `REC_S(W; d, α, ε)` — and proves end-to-end theorems with
zero `sorry` and only the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

open MeasureTheory Set Finset

namespace MaisO46

/-! ## Section 1: Exact Problem Definitions (MAIS-A4 Definitions 2.1, 2.3, 2.4, 2.5) -/

/-- Standard Euclidean inner product on `ℝ^n`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ k : Fin n, u k * v k

/-- Squared Euclidean norm on `ℝ^n`. -/
def normSq {n : ℕ} (u : Fin n → ℝ) : ℝ := dot u u

/-- Euclidean norm on `ℝ^n`. -/
def vecNorm {n : ℕ} (u : Fin n → ℝ) : ℝ := Real.sqrt (normSq u)

/-- Matrix-vector product `W x = ∑_i x_i W_i` for columns `W : Fin m → (Fin n → ℝ)`. -/
def matVec {n m : ℕ} (W : Fin m → (Fin n → ℝ)) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun k => ∑ i : Fin m, W i k * x i

/-- Every column of `W` has unit Euclidean norm. -/
def UnitNormCols {n m : ℕ} (W : Fin m → (Fin n → ℝ)) : Prop :=
  ∀ i : Fin m, normSq (W i) = 1

/-- Every column of `D` lies in the closed unit Euclidean ball. -/
def FeasibleDict {n d : ℕ} (D : Fin d → (Fin n → ℝ)) : Prop :=
  ∀ j : Fin d, normSq (D j) ≤ 1

/-- Unit direction `v / ‖v‖_2` of a vector `v ∈ ℝ^n`. -/
def unitDir {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun k => v k / vecNorm v

/-- Coherence `μ(W) = max_{i ≠ j ∈ N(W)} |⟨Ŵ_i, Ŵ_j⟩|` (0 when `|N(W)| ≤ 1`). -/
def coherence {n m : ℕ} (W : Fin m → (Fin n → ℝ)) : ℝ :=
  sSup ({ r : ℝ | ∃ i j : Fin m, i ≠ j ∧ W i ≠ 0 ∧ W j ≠ 0 ∧
      r = |dot (unitDir (W i)) (unitDir (W j))| } ∪ {0})

/-- Signed coherence `μ_+(W) = max_{i ≠ j ∈ N(W)} ⟨Ŵ_i, Ŵ_j⟩` (0 when `|N(W)| ≤ 1`). -/
def signedCoherence {n m : ℕ} (W : Fin m → (Fin n → ℝ)) : ℝ :=
  if _ : ∃ i j : Fin m, i ≠ j ∧ W i ≠ 0 ∧ W j ≠ 0 then
    sSup { r : ℝ | ∃ i j : Fin m, i ≠ j ∧ W i ≠ 0 ∧ W j ≠ 0 ∧
      r = dot (unitDir (W i)) (unitDir (W j)) }
  else 0

/-- Sparse coding primal objective `‖y - D a‖_2^2 + α ∑_j a_j`. -/
def codeObj {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) (α : ℝ)
    (a : Fin d → ℝ) : ℝ :=
  normSq (fun k => y k - ∑ j : Fin d, D j k * a j) + α * ∑ j : Fin d, a j

/-- Per-sample sparse coding loss `f_α(y; D) = min_{a ≥ 0} (‖y - D a‖_2^2 + α ‖a‖_1)`. -/
def sparseLoss {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) (α : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ a : Fin d → ℝ, (∀ j, 0 ≤ a j) ∧ v = codeObj y D α a }

/-- Coordinate law of `D_{m,S}`: `S δ_0 + (1 - S) Unif[0, 1]`. -/
def coordMeasure (S : ℝ) : Measure ℝ :=
  ENNReal.ofReal S • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 - S) • volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Sparse feature distribution `D_{m,S}` on `ℝ^m` (MAIS-A4 Definition 2.1). -/
def sparseFeatureLaw (m : ℕ) (S : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => coordMeasure S)

/-- Population sparse-coding objective `J_{W,S,α}(D) = E_{x ~ D_{m,S}}[f_α(W x; D)]`. -/
def popObj {n m d : ℕ} (W : Fin m → (Fin n → ℝ)) (S α : ℝ)
    (D : Fin d → (Fin n → ℝ)) : ℝ :=
  ∫ x, sparseLoss (matVec W x) D α ∂(sparseFeatureLaw m S)

/-- `D` is a global minimizer of `J_{W,S,α}` over `{D : ‖D_j‖_2 ≤ 1}`. -/
def IsGlobalMinimizer {n m d : ℕ} (W : Fin m → (Fin n → ℝ)) (S α : ℝ)
    (D : Fin d → (Fin n → ℝ)) : Prop :=
  FeasibleDict D ∧ ∀ D' : Fin d → (Fin n → ℝ), FeasibleDict D' →
    popObj W S α D ≤ popObj W S α D'

/-- `D` `ε`-recovers `W` (MAIS-A4 Definition 2.5). -/
def EpsRecovers {n m d : ℕ} (W : Fin m → (Fin n → ℝ)) (D : Fin d → (Fin n → ℝ))
    (ε : ℝ) : Prop :=
  ∃ π : Fin m → Fin d, Function.Injective π ∧
    ∀ i : Fin m, W i ≠ 0 → D (π i) ≠ 0 ∧ 1 - ε ≤ dot (unitDir (W i)) (unitDir (D (π i)))

/-- Recovery predicate `REC_S(W; d, α, ε) = 1`: every global minimizer `ε`-recovers `W`. -/
def REC {n m : ℕ} (S : ℝ) (W : Fin m → (Fin n → ℝ)) (d : ℕ) (α ε : ℝ) : Prop :=
  ∀ D : Fin d → (Fin n → ℝ), IsGlobalMinimizer W S α D → EpsRecovers W D ε

/-! ## Section 2: Elementary Inner-Product and Norm Lemmas -/

lemma dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  unfold dot; apply Finset.sum_congr rfl; intro k _; ring

lemma normSq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg (u k))

lemma vecNorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

lemma vecNorm_sq {n : ℕ} (u : Fin n → ℝ) : (vecNorm u) ^ 2 = normSq u :=
  Real.sq_sqrt (normSq_nonneg u)

lemma normSq_eq_zero_iff {n : ℕ} (u : Fin n → ℝ) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold normSq dot at h
    ext k
    have hk : u k * u k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (u i))).mp h k (Finset.mem_univ k)
    exact mul_self_eq_zero.mp hk
  · rintro rfl
    simp [normSq, dot]

lemma vecNorm_pos_iff {n : ℕ} (u : Fin n → ℝ) : 0 < vecNorm u ↔ u ≠ 0 := by
  unfold vecNorm
  rw [Real.sqrt_pos]
  constructor
  · intro h hu; rw [hu, (normSq_eq_zero_iff 0).mpr rfl] at h; exact lt_irrefl 0 h
  · intro h
    exact lt_of_le_of_ne (normSq_nonneg u) (Ne.symm (mt (normSq_eq_zero_iff u).mp h))

lemma unitDir_of_unit {n : ℕ} {v : Fin n → ℝ} (hv : normSq v = 1) : unitDir v = v := by
  ext k
  simp [unitDir, vecNorm, hv]

lemma dot_smul_left {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) :
    dot (fun k => c * u k) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

lemma dot_smul_right {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) :
    dot u (fun k => c * v k) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma normSq_smul {n : ℕ} (c : ℝ) (u : Fin n → ℝ) :
    normSq (fun k => c * u k) = c ^ 2 * normSq u := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right]; ring

/-- Cauchy-Schwarz inequality for `dot` and `normSq`. -/
lemma dot_sq_le {n : ℕ} (u v : Fin n → ℝ) : (dot u v) ^ 2 ≤ normSq u * normSq v := by
  have h : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hid : ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
      2 * (normSq u * normSq v - (dot u v) ^ 2) := by
    unfold normSq dot
    simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, (u i * v j) ^ 2 =
        (∑ i : Fin n, u i * u i) * (∑ j : Fin n, v j * v j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, (u j * v i) ^ 2 =
        (∑ i : Fin n, u i * u i) * (∑ j : Fin n, v j * v j) := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : ∑ i : Fin n, ∑ j : Fin n, 2 * (u i * v j) * (u j * v i) =
        2 * (∑ i : Fin n, u i * v i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, h2, h3]; ring
  linarith

lemma abs_dot_le {n : ℕ} (u v : Fin n → ℝ) : |dot u v| ≤ vecNorm u * vecNorm v := by
  have h1 : (dot u v) ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]
    exact dot_sq_le u v
  have h2 : 0 ≤ vecNorm u * vecNorm v := mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  nlinarith [sq_abs (dot u v), abs_nonneg (dot u v)]

lemma dot_le_vecNorm_mul {n : ℕ} (u v : Fin n → ℝ) : dot u v ≤ vecNorm u * vecNorm v :=
  le_trans (le_abs_self _) (abs_dot_le u v)

lemma dot_le_of_feasible {n : ℕ} {u v : Fin n → ℝ} (hv : normSq v ≤ 1) :
    dot u v ≤ vecNorm u := by
  have hvn : vecNorm v ≤ 1 := by
    unfold vecNorm
    calc Real.sqrt (normSq v) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hv
      _ = 1 := Real.sqrt_one
  calc dot u v ≤ vecNorm u * vecNorm v := dot_le_vecNorm_mul u v
    _ ≤ vecNorm u * 1 := mul_le_mul_of_nonneg_left hvn (vecNorm_nonneg u)
    _ = vecNorm u := mul_one _

/-! ## Section 3: Sparse Coding Loss, Exact Fenchel Quadratic Identity, and Universal Bounds -/

lemma codeObj_nonneg {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) {α : ℝ}
    (hα : 0 ≤ α) {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) : 0 ≤ codeObj y D α a := by
  unfold codeObj
  exact add_nonneg (normSq_nonneg _) (mul_nonneg hα (Finset.sum_nonneg (fun j _ => ha j)))

lemma sparseLoss_bddBelow {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) {α : ℝ}
    (hα : 0 ≤ α) :
    BddBelow { v : ℝ | ∃ a : Fin d → ℝ, (∀ j, 0 ≤ a j) ∧ v = codeObj y D α a } :=
  ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact codeObj_nonneg y D hα ha⟩

lemma sparseLoss_nonempty {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) (α : ℝ) :
    { v : ℝ | ∃ a : Fin d → ℝ, (∀ j, 0 ≤ a j) ∧ v = codeObj y D α a }.Nonempty :=
  ⟨codeObj y D α 0, 0, fun _ => le_refl 0, rfl⟩

lemma sparseLoss_le_codeObj {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) {α : ℝ}
    (hα : 0 ≤ α) {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) :
    sparseLoss y D α ≤ codeObj y D α a :=
  csInf_le (sparseLoss_bddBelow y D hα) ⟨a, ha, rfl⟩

lemma sparseLoss_nonneg {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) {α : ℝ}
    (hα : 0 ≤ α) : 0 ≤ sparseLoss y D α :=
  le_csInf (sparseLoss_nonempty y D α) (by rintro _ ⟨a, ha, rfl⟩; exact codeObj_nonneg y D hα ha)

lemma sparseLoss_le_normSq {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) {α : ℝ}
    (hα : 0 ≤ α) : sparseLoss y D α ≤ normSq y := by
  calc sparseLoss y D α ≤ codeObj y D α 0 := sparseLoss_le_codeObj y D hα (fun _ => le_refl 0)
    _ = normSq y := by simp [codeObj]

/-- **Exact Fenchel Quadratic Identity**: for any dual vector `u ∈ C_α(D)` (i.e. `⟨u, D_j⟩ ≤ α/2`
for all `j`) and any nonnegative code `a ≥ 0`,
`codeObj y D α a - (‖y‖^2 - ‖y - u‖^2) = ‖(y - D a) - u‖^2 + 2 ∑_j a_j (α/2 - ⟨u, D_j⟩) ≥ 0`. -/
lemma fenchel_identity {n d : ℕ} (y u : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) (α : ℝ)
    (a : Fin d → ℝ) :
    codeObj y D α a - (normSq y - normSq (fun k => y k - u k)) =
      normSq (fun k => (y k - ∑ j : Fin d, D j k * a j) - u k) +
      2 * ∑ j : Fin d, a j * (α / 2 - dot u (D j)) := by
  unfold codeObj normSq dot
  have hcross : ∑ j : Fin d, a j * (α / 2 - ∑ k : Fin n, u k * D j k) =
      (α / 2) * (∑ j : Fin d, a j) - ∑ k : Fin n, u k * (∑ j : Fin d, D j k * a j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _; ring
  rw [hcross]
  have hsum : ∑ k : Fin n, ((y k - ∑ j : Fin d, D j k * a j) - u k) *
      ((y k - ∑ j : Fin d, D j k * a j) - u k) =
      (∑ k : Fin n, (y k - ∑ j : Fin d, D j k * a j) * (y k - ∑ j : Fin d, D j k * a j)) -
      2 * (∑ k : Fin n, y k * u k) +
      2 * (∑ k : Fin n, u k * (∑ j : Fin d, D j k * a j)) +
      (∑ k : Fin n, u k * u k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hdiff : (∑ k : Fin n, y k * y k) - (∑ k : Fin n, (y k - u k) * (y k - u k)) =
      2 * (∑ k : Fin n, y k * u k) - (∑ k : Fin n, u k * u k) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hsum, hdiff]
  ring

/-- Dual lower bound on `sparseLoss`: any `u` with `⟨u, D_j⟩ ≤ α/2` for all `j` certifies
`‖y‖^2 - ‖y - u‖^2 ≤ sparseLoss y D α`. -/
lemma fenchel_lower_bound {n d : ℕ} (y u : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) (α : ℝ)
    (hu : ∀ j : Fin d, dot u (D j) ≤ α / 2) :
    normSq y - normSq (fun k => y k - u k) ≤ sparseLoss y D α := by
  apply le_csInf (sparseLoss_nonempty y D α)
  rintro _ ⟨a, ha, rfl⟩
  have hid := fenchel_identity y u D α a
  have h1 : 0 ≤ normSq (fun k => (y k - ∑ j : Fin d, D j k * a j) - u k) := normSq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin d, a j * (α / 2 - dot u (D j)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (ha j) (sub_nonneg.mpr (hu j)))
  linarith

/-- Universal ball lower bound function `ℓ_ball(α, r)`. -/
def lBall (α r : ℝ) : ℝ :=
  if r ≤ α / 2 then r ^ 2 else α * r - α ^ 2 / 4

lemma lBall_eq_sub_sq (α r : ℝ) :
    lBall α r = r ^ 2 - (max 0 (r - α / 2)) ^ 2 := by
  unfold lBall
  split_ifs with h
  · have : max 0 (r - α / 2) = 0 := max_eq_left (by linarith)
    rw [this]; ring
  · have : max 0 (r - α / 2) = r - α / 2 := max_eq_right (by linarith)
    rw [this]; ring

/-- Every feasible dictionary `D` satisfies the universal pointwise lower bound
`ℓ_ball(α, ‖y‖_2) ≤ f_α(y; D)`. -/
lemma ball_lower_bound {n d : ℕ} (y : Fin n → ℝ) {D : Fin d → (Fin n → ℝ)}
    (hD : FeasibleDict D) {α : ℝ} (hα : 0 < α) :
    lBall α (vecNorm y) ≤ sparseLoss y D α := by
  by_cases hy : vecNorm y ≤ α / 2
  · have hu : ∀ j, dot y (D j) ≤ α / 2 := fun j => le_trans (dot_le_of_feasible (hD j)) hy
    have hlb := fenchel_lower_bound y y D α hu
    have hz : normSq (fun k => y k - y k) = 0 := by simp [normSq, dot]
    rw [hz, sub_zero, ← vecNorm_sq] at hlb
    simpa [lBall, hy] using hlb
  · push Not at hy
    have hypos : 0 < vecNorm y := lt_trans (by linarith) hy
    set c : ℝ := (α / 2) / vecNorm y
    have hcpos : 0 < c := div_pos (by linarith) hypos
    let u : Fin n → ℝ := fun k => c * y k
    have hun : vecNorm u = α / 2 := by
      unfold vecNorm
      rw [normSq_smul, ← vecNorm_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg (le_of_lt hcpos) (le_of_lt hypos))]
      simp only [c]
      field_simp [ne_of_gt hypos]
    have hu : ∀ j, dot u (D j) ≤ α / 2 := fun j => by
      rw [← hun]; exact dot_le_of_feasible (hD j)
    have hlb := fenchel_lower_bound y u D α hu
    have hsub : normSq (fun k => y k - u k) = (vecNorm y - α / 2) ^ 2 := by
      have heq : (fun k => y k - u k) = (fun k => (1 - c) * y k) := by ext k; simp [u]; ring
      rw [heq, normSq_smul, ← vecNorm_sq]
      have h1 : (1 - c) * vecNorm y = vecNorm y - α / 2 := by
        simp only [c]; field_simp [ne_of_gt hypos]
      nlinarith
    rw [hsub, ← vecNorm_sq] at hlb
    have : lBall α (vecNorm y) = α * vecNorm y - α ^ 2 / 4 := if_neg (not_le.mpr hy)
    rw [this]; linarith

/-- **1D Ray Exact Attainment**: if `D` contains unit atom `v` at index `j₀`, then along the
positive ray `t • v` (`t ≥ 0`), `sparseLoss (t • v) D α = lBall α t`. -/
lemma sparseLoss_ray_eq_lBall {n d : ℕ} {D : Fin d → (Fin n → ℝ)} (hD : FeasibleDict D)
    {v : Fin n → ℝ} (hv : normSq v = 1) {j₀ : Fin d} (hj₀ : D j₀ = v)
    {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    sparseLoss (fun k => t * v k) D α = lBall α t := by
  have hvn : vecNorm (fun k => t * v k) = t := by
    unfold vecNorm; rw [normSq_smul, hv, mul_one, Real.sqrt_sq ht]
  apply le_antisymm
  · by_cases h : t ≤ α / 2
    · calc sparseLoss (fun k => t * v k) D α
          ≤ normSq (fun k => t * v k) := sparseLoss_le_normSq _ D (le_of_lt hα)
        _ = t ^ 2 := by rw [normSq_smul, hv, mul_one]
        _ = lBall α t := by simp [lBall, h]
    · push Not at h
      let a : Fin d → ℝ := fun j => if j = j₀ then t - α / 2 else 0
      have ha : ∀ j, 0 ≤ a j := fun j => by
        dsimp [a]; split_ifs; linarith; exact le_refl 0
      have hsum_a : ∑ j : Fin d, a j = t - α / 2 := by
        simp [a]
      have hDa : ∀ k, (∑ j : Fin d, D j k * a j) = (t - α / 2) * v k := by
        intro k
        have : (fun j : Fin d => D j k * a j) =
            (fun j : Fin d => if j = j₀ then D j k * (t - α / 2) else 0) := by
          ext j; dsimp [a]; split_ifs <;> ring
        rw [this, Finset.sum_ite_eq' Finset.univ j₀, if_pos (Finset.mem_univ j₀), hj₀]; ring
      have hco : codeObj (fun k => t * v k) D α a = α * t - α ^ 2 / 4 := by
        unfold codeObj
        simp only [hDa, hsum_a]
        have hdiff : (fun k => t * v k - (t - α / 2) * v k) = (fun k => (α / 2) * v k) := by
          ext k; ring
        rw [hdiff, normSq_smul, hv, mul_one]; ring
      calc sparseLoss (fun k => t * v k) D α
          ≤ codeObj (fun k => t * v k) D α a := sparseLoss_le_codeObj _ D (le_of_lt hα) ha
        _ = α * t - α ^ 2 / 4 := hco
        _ = lBall α t := by simp [lBall, not_le.mpr h]
  · simpa [hvn] using ball_lower_bound (fun k => t * v k) hD hα

/-- **1D Ray Strict Deficit Bound**: if `∀ j, ⟨D_j, v⟩ ≤ c` with `0 < c ≤ 1` and `normSq v = 1`,
then for `t ≥ α/2`, `sparseLoss (t • v) D α ≥ lBall α t + (t - α/2)^2 - (max 0 (t - α/(2c)))^2`. -/
lemma ray_deficit_pos_c {n d : ℕ} {D : Fin d → (Fin n → ℝ)} {v : Fin n → ℝ} (hv : normSq v = 1)
    {α c t : ℝ} (hα : 0 < α) (hc : 0 < c) (ht : α / 2 ≤ t)
    (hcap : ∀ j : Fin d, dot (D j) v ≤ c) :
    lBall α t + (t - α / 2) ^ 2 - (max 0 (t - α / (2 * c))) ^ 2 ≤
      sparseLoss (fun k => t * v k) D α := by
  set r₁ : ℝ := α / (2 * c)
  set s : ℝ := min t r₁
  have hs_nonneg : 0 ≤ s := le_min (by linarith) (div_nonneg (le_of_lt hα) (by linarith))
  let u : Fin n → ℝ := fun k => s * v k
  have hu : ∀ j, dot u (D j) ≤ α / 2 := fun j => by
    dsimp [u]
    rw [dot_smul_left, dot_comm]
    have hs_le : s ≤ r₁ := min_le_right t r₁
    by_cases hdj : 0 ≤ dot (D j) v
    · calc s * dot (D j) v ≤ r₁ * c := mul_le_mul hs_le (hcap j) hdj (div_nonneg (le_of_lt hα) (by linarith))
        _ = α / 2 := by simp [r₁]; field_simp [ne_of_gt hc]
    · push Not at hdj
      have : s * dot (D j) v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_nonneg (le_of_lt hdj)
      linarith
  have hlb := fenchel_lower_bound (fun k => t * v k) u D α hu
  have hts : t - s = max 0 (t - r₁) := by
    simp only [s, r₁]
    by_cases h : t ≤ α / (2 * c)
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · push Not at h; rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]
  have hsub : normSq (fun k => t * v k - u k) = (max 0 (t - r₁)) ^ 2 := by
    have heq : (fun k => t * v k - u k) = (fun k => (t - s) * v k) := by ext k; simp [u]; ring
    rw [heq, normSq_smul, hv, mul_one, hts]
  have hy : normSq (fun k => t * v k) = t ^ 2 := by rw [normSq_smul, hv, mul_one]
  rw [hy, hsub] at hlb
  have hlb_eq : lBall α t = t ^ 2 - (t - α / 2) ^ 2 := by
    rw [lBall_eq_sub_sq α t, max_eq_right (by linarith)]
  linarith

/-- If `∀ j, ⟨D_j, v⟩ ≤ 0` and `t ≥ 0`, then `sparseLoss (t • v) D α = t^2`. -/
lemma ray_deficit_nonpos_c {n d : ℕ} {D : Fin d → (Fin n → ℝ)} {v : Fin n → ℝ} (hv : normSq v = 1)
    {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hcap : ∀ j : Fin d, dot (D j) v ≤ 0) :
    t ^ 2 ≤ sparseLoss (fun k => t * v k) D α := by
  have hu : ∀ j, dot (fun k => t * v k) (D j) ≤ α / 2 := fun j => by
    rw [dot_smul_left, dot_comm]
    have : t * dot (D j) v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hcap j)
    linarith
  have hlb := fenchel_lower_bound (fun k => t * v k) (fun k => t * v k) D α hu
  have hz : normSq (fun k => t * v k - t * v k) = 0 := by simp [normSq, dot]
  rw [hz, sub_zero, normSq_smul, hv, mul_one] at hlb
  exact hlb

/-! ## Section 4: Attainment, Continuity, and Existence of Global Minimizers -/

/-- The inner sparse-coding minimization is attained by some `a ≥ 0` with `∑ a_j ≤ ‖y‖^2 / α`. -/
lemma sparseLoss_attained {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ)) {α : ℝ}
    (hα : 0 < α) :
    ∃ a : Fin d → ℝ, (∀ j, 0 ≤ a j) ∧ (∑ j, a j ≤ normSq y / α) ∧
      codeObj y D α a = sparseLoss y D α := by
  let K : Set (Fin d → ℝ) := { a | (∀ j, 0 ≤ a j) ∧ ∑ j, a j ≤ normSq y / α }
  have hK_ne : K.Nonempty := ⟨0, fun _ => le_refl 0, by simp [div_nonneg (normSq_nonneg y) (le_of_lt hα)]⟩
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) (normSq y / α))) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    refine hbox.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed { a : Fin d → ℝ | ∀ j, 0 ≤ a j } := by
        simpa [Set.ofPred_forall] using isClosed_iInter (fun j : Fin d => isClosed_le continuous_const (continuous_apply j))
      have h2 : IsClosed { a : Fin d → ℝ | ∑ j, a j ≤ normSq y / α } :=
        isClosed_le (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const
      exact h1.inter h2
    · intro a ⟨ha0, hasum⟩ j _
      refine ⟨ha0 j, ?_⟩
      exact le_trans (Finset.single_le_sum (fun i _ => ha0 i) (Finset.mem_univ j)) hasum
  have hcont : Continuous (codeObj y D α) := by
    unfold codeObj normSq dot
    fun_prop
  obtain ⟨a₀, ha₀K, ha₀min⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
  refine ⟨a₀, ha₀K.1, ha₀K.2, ?_⟩
  apply le_antisymm
  · apply le_csInf (sparseLoss_nonempty y D α)
    rintro _ ⟨a, ha, rfl⟩
    by_cases hsum : ∑ j, a j ≤ normSq y / α
    · exact ha₀min ⟨ha, hsum⟩
    · push Not at hsum
      have h0 : codeObj y D α a₀ ≤ normSq y := by
        have hzero : (0 : Fin d → ℝ) ∈ K := ⟨fun _ => le_refl 0, by simp [div_nonneg (normSq_nonneg y) (le_of_lt hα)]⟩
        calc codeObj y D α a₀ ≤ codeObj y D α 0 := ha₀min hzero
          _ = normSq y := by simp [codeObj]
      have ha_gt : normSq y < codeObj y D α a := by
        unfold codeObj
        have h1 : 0 ≤ normSq (fun k => y k - ∑ j, D j k * a j) := normSq_nonneg _
        have h2 : normSq y < α * ∑ j, a j := by
          have := (div_lt_iff₀ hα).mp hsum; linarith
        linarith
      linarith
  · exact sparseLoss_le_codeObj y D (le_of_lt hα) ha₀K.1

/-- `y ↦ sparseLoss y D α` is continuous (locally Lipschitz via attained codes). -/
lemma sparseLoss_continuous {n d : ℕ} (D : Fin d → (Fin n → ℝ)) {α : ℝ} (hα : 0 < α) :
    Continuous (fun y : Fin n → ℝ => sparseLoss y D α) := by
  -- Use `Metric.continuous_iff` with a uniform bound on each ball around `y`.
  rw [Metric.continuous_iff]
  intro y ε hε
  -- Bound `‖D_j‖` uniformly across `j`.
  set M_D : ℝ := ∑ j : Fin d, vecNorm (D j)
  have hMD : 0 ≤ M_D := Finset.sum_nonneg (fun j _ => vecNorm_nonneg _)
  -- On `dist y' y < 1`, bound `normSq y' ≤ B` and `vecNorm (y' - y) ≤ √n * dist y' y`.
  set B : ℝ := 2 * normSq y + 2 * (n : ℝ)
  have hB : 0 ≤ B := by positivity [normSq_nonneg y]
  set C : ℝ := 2 * (Real.sqrt B + M_D * (B / α)) + 1
  have hC : 0 < C := by positivity [Real.sqrt_nonneg B, hMD, div_nonneg hB (le_of_lt hα)]
  refine ⟨min 1 (ε / (C * (Real.sqrt n + 1))), ?_, ?_⟩
  · exact lt_min zero_lt_one (div_pos hε (mul_pos hC (by positivity)))
  · intro y' hy'
    have hd1 : dist y' y < 1 := lt_of_lt_of_le hy' (min_le_left _ _)
    have hd2 : dist y' y < ε / (C * (Real.sqrt n + 1)) := lt_of_lt_of_le hy' (min_le_right _ _)
    have hcoord : ∀ k : Fin n, |y' k - y k| ≤ dist y' y := fun k => by
      simpa [Real.dist_eq] using dist_le_pi_dist y' y k
    have hdiff_sq : normSq (fun k => y' k - y k) ≤ (n : ℝ) * (dist y' y) ^ 2 := by
      unfold normSq dot
      calc ∑ k : Fin n, (y' k - y k) * (y' k - y k)
          ≤ ∑ _k : Fin n, (dist y' y) ^ 2 := by
            apply Finset.sum_le_sum; intro k _
            have := hcoord k
            nlinarith [sq_abs (y' k - y k), abs_nonneg (y' k - y k)]
        _ = (n : ℝ) * (dist y' y) ^ 2 := by simp
    have hdiff_n : vecNorm (fun k => y' k - y k) ≤ Real.sqrt n * dist y' y := by
      unfold vecNorm
      calc Real.sqrt (normSq (fun k => y' k - y k))
          ≤ Real.sqrt ((n : ℝ) * (dist y' y) ^ 2) := Real.sqrt_le_sqrt hdiff_sq
        _ = Real.sqrt n * dist y' y := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq dist_nonneg]
    have hny' : normSq y' ≤ B := by
      unfold normSq dot at *
      have hsum : ∑ k : Fin n, y' k * y' k ≤ ∑ k : Fin n, (2 * (y k * y k) + 2 * ((y' k - y k) * (y' k - y k))) := by
        apply Finset.sum_le_sum; intro k _; nlinarith [sq_nonneg (y' k - 2 * y k)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hd1sq : (dist y' y) ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := y') (y := y)]
      have hdiff_le : normSq (fun k => y' k - y k) ≤ (n : ℝ) := by
        calc normSq (fun k => y' k - y k) ≤ (n : ℝ) * (dist y' y) ^ 2 := hdiff_sq
          _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hd1sq (Nat.cast_nonneg n)
          _ = (n : ℝ) := mul_one _
      change ∑ k : Fin n, y' k * y' k ≤ B
      dsimp [B, normSq, dot] at hdiff_le ⊢
      linarith
    have hny : normSq y ≤ B := by dsimp [B]; linarith [normSq_nonneg y, Nat.cast_nonneg (α := ℝ) n]
    -- Helper: for any `z1, z2` with `normSq z1, normSq z2 ≤ B`, `sparseLoss z2 - sparseLoss z1 ≤ ...`
    have step : ∀ z₁ z₂ : Fin n → ℝ, normSq z₁ ≤ B → normSq z₂ ≤ B →
        vecNorm (fun k => z₂ k - z₁ k) ≤ Real.sqrt n * dist y' y →
        sparseLoss z₂ D α - sparseLoss z₁ D α ≤ C * (Real.sqrt n + 1) * dist y' y := by
      intro z₁ z₂ hz₁ hz₂ hdz
      obtain ⟨a, ha0, hasum, haeq⟩ := sparseLoss_attained z₁ D hα
      have hle : sparseLoss z₂ D α ≤ codeObj z₂ D α a := sparseLoss_le_codeObj z₂ D (le_of_lt hα) ha0
      have hDa_norm : vecNorm (fun k => ∑ j, D j k * a j) ≤ M_D * (B / α) := by
        -- Triangle inequality via Cauchy-Schwarz on squared norm
        have hsq : normSq (fun k => ∑ j, D j k * a j) ≤ (∑ j : Fin d, vecNorm (D j) * a j) ^ 2 := by
          unfold normSq dot
          have hexp : ∑ k : Fin n, (∑ j : Fin d, D j k * a j) * (∑ j : Fin d, D j k * a j) =
              ∑ i : Fin d, ∑ j : Fin d, (a i * a j) * dot (D i) (D j) := by
            simp only [Finset.sum_mul, Finset.mul_sum, dot]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k _; ring
          rw [hexp, sq, Finset.sum_mul]
          apply Finset.sum_le_sum; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro j _
          have hcs := dot_le_vecNorm_mul (D i) (D j)
          have haij : 0 ≤ a i * a j := mul_nonneg (ha0 i) (ha0 j)
          nlinarith
        have hsum_le : ∑ j : Fin d, vecNorm (D j) * a j ≤ M_D * (B / α) := by
          have ha_le : ∀ j, a j ≤ B / α := fun j =>
            le_trans (Finset.single_le_sum (fun i _ => ha0 i) (Finset.mem_univ j))
              (le_trans hasum (div_le_div_of_nonneg_right hz₁ (le_of_lt hα)))
          calc ∑ j : Fin d, vecNorm (D j) * a j
              ≤ ∑ j : Fin d, vecNorm (D j) * (B / α) :=
                Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ha_le j) (vecNorm_nonneg _))
            _ = M_D * (B / α) := by rw [← Finset.sum_mul]
        calc vecNorm (fun k => ∑ j, D j k * a j)
            ≤ Real.sqrt ((∑ j : Fin d, vecNorm (D j) * a j) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ∑ j : Fin d, vecNorm (D j) * a j :=
            Real.sqrt_sq (Finset.sum_nonneg (fun j _ => mul_nonneg (vecNorm_nonneg _) (ha0 j)))
          _ ≤ M_D * (B / α) := hsum_le
      -- Expand `codeObj z₂ - codeObj z₁ = ‖z₂ - Da‖^2 - ‖z₁ - Da‖^2 = ⟨z₂ - z₁, z₂ + z₁ - 2 Da⟩`
      have hdiff_co : codeObj z₂ D α a - codeObj z₁ D α a =
          dot (fun k => z₂ k - z₁ k) (fun k => z₂ k + z₁ k - 2 * ∑ j, D j k * a j) := by
        unfold codeObj normSq dot
        have : (∑ k : Fin n, (z₂ k - ∑ j, D j k * a j) * (z₂ k - ∑ j, D j k * a j)) -
            (∑ k : Fin n, (z₁ k - ∑ j, D j k * a j) * (z₁ k - ∑ j, D j k * a j)) =
            ∑ k : Fin n, (z₂ k - z₁ k) * (z₂ k + z₁ k - 2 * ∑ j, D j k * a j) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
        linarith
      -- Bound `vecNorm (z₂ + z₁ - 2 Da) ≤ 2 √B + 2 M_D (B / α)`
      have hv_tri : ∀ u v : Fin n → ℝ, vecNorm (fun k => u k + v k) ≤ vecNorm u + vecNorm v := by
        intro u v
        have hsq : normSq (fun k => u k + v k) ≤ (vecNorm u + vecNorm v) ^ 2 := by
          have hexp : normSq (fun k => u k + v k) = normSq u + 2 * dot u v + normSq v := by
            unfold normSq dot
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _; ring
          rw [hexp, add_sq, vecNorm_sq, vecNorm_sq]
          linarith [dot_le_vecNorm_mul u v]
        calc vecNorm (fun k => u k + v k)
            ≤ Real.sqrt ((vecNorm u + vecNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = vecNorm u + vecNorm v := Real.sqrt_sq (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))
      have hneg_norm : ∀ u : Fin n → ℝ, vecNorm (fun k => -u k) = vecNorm u := by
        intro u; unfold vecNorm normSq dot; congr 1; apply Finset.sum_congr rfl; intro k _; ring
      have hscale_norm : ∀ (c : ℝ) (hc : 0 ≤ c) (u : Fin n → ℝ),
          vecNorm (fun k => c * u k) = c * vecNorm u := by
        intro c hc u; unfold vecNorm; rw [normSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
      have hnz₁ : vecNorm z₁ ≤ Real.sqrt B := Real.sqrt_le_sqrt hz₁
      have hnz₂ : vecNorm z₂ ≤ Real.sqrt B := Real.sqrt_le_sqrt hz₂
      have hsum_norm : vecNorm (fun k => z₂ k + z₁ k - 2 * ∑ j, D j k * a j) ≤ C := by
        have heq : (fun k => z₂ k + z₁ k - 2 * ∑ j, D j k * a j) =
            (fun k => (z₂ k + z₁ k) + (-(2 * ∑ j, D j k * a j))) := by ext k; ring
        rw [heq]
        have h1 := hv_tri (fun k => z₂ k + z₁ k) (fun k => -(2 * ∑ j, D j k * a j))
        have h2 := hv_tri z₂ z₁
        rw [hneg_norm, hscale_norm 2 (by norm_num)] at h1
        dsimp [C]; linarith
      have hbound : sparseLoss z₂ D α - sparseLoss z₁ D α ≤ C * (Real.sqrt n * dist y' y) := by
        calc sparseLoss z₂ D α - sparseLoss z₁ D α
            ≤ codeObj z₂ D α a - codeObj z₁ D α a := by rw [haeq]; linarith
          _ = dot (fun k => z₂ k - z₁ k) (fun k => z₂ k + z₁ k - 2 * ∑ j, D j k * a j) := hdiff_co
          _ ≤ vecNorm (fun k => z₂ k - z₁ k) * vecNorm (fun k => z₂ k + z₁ k - 2 * ∑ j, D j k * a j) :=
              dot_le_vecNorm_mul _ _
          _ ≤ (Real.sqrt n * dist y' y) * C :=
              mul_le_mul hdz hsum_norm (vecNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          _ = C * (Real.sqrt n * dist y' y) := by ring
      have hdist_nn : 0 ≤ dist y' y := dist_nonneg
      nlinarith
    have hdiff_n' : vecNorm (fun k => y k - y' k) ≤ Real.sqrt n * dist y' y := by
      have : normSq (fun k => y k - y' k) = normSq (fun k => y' k - y k) := by
        unfold normSq dot; apply Finset.sum_congr rfl; intro k _; ring
      unfold vecNorm at *; rw [this]; exact hdiff_n
    have hup := step y y' hny hny' hdiff_n
    have hlo := step y' y hny' hny hdiff_n'
    rw [Real.dist_eq, abs_lt]
    have hmul : C * (Real.sqrt n + 1) * dist y' y < ε := by
      have hpos : 0 < C * (Real.sqrt n + 1) := mul_pos hC (by positivity)
      exact (lt_div_iff₀' hpos).mp hd2
    constructor <;> linarith

/-! ## Section 5: Exact Measure-Theoretic Expansion of `popObj` -/

lemma coordMeasure_isProbability {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    IsProbabilityMeasure (coordMeasure S) := by
  constructor
  unfold coordMeasure
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, mul_one]
  rw [← ENNReal.ofReal_add hS0 (by linarith)]
  simp

lemma coordMeasure_isFinite {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    IsFiniteMeasure (coordMeasure S) := by
  have : IsProbabilityMeasure (coordMeasure S) := coordMeasure_isProbability hS0 hS1
  infer_instance

lemma integral_coordMeasure {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ t, f t ∂(coordMeasure S) = S * f 0 + (1 - S) * ∫ t in (0 : ℝ)..1, f t := by
  unfold coordMeasure
  have h1 : Integrable f (ENNReal.ofReal S • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 - S) • volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hci : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hf.continuousOn.integrableOn_Icc
    exact (hci.mono_set Set.Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac]
  rw [ENNReal.toReal_ofReal hS0, ENNReal.toReal_ofReal (by linarith)]
  rw [smul_eq_mul, smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

/-- Helper: `sparseFeatureLaw 2 S` integrates any continuous `g : (Fin 2 → ℝ) → ℝ` via the exact
4-term support decomposition! -/
lemma integral_sparseFeatureLaw_two {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂(sparseFeatureLaw 2 S) =
      S ^ 2 * g ![0, 0] +
      S * (1 - S) * (∫ t in (0 : ℝ)..1, g ![t, 0]) +
      S * (1 - S) * (∫ t in (0 : ℝ)..1, g ![0, t]) +
      (1 - S) ^ 2 * (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g ![t, s]) := by
  have : IsProbabilityMeasure (coordMeasure S) := coordMeasure_isProbability hS0 hS1
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => coordMeasure S)
  let G : ℝ × ℝ → ℝ := fun p => g ![p.1, p.2]
  have hGcont : Continuous G := by
    refine hg.comp (continuous_pi ?_)
    intro i; fin_cases i
    · simpa using continuous_fst
    · simpa using continuous_snd
  have hcomp : g = G ∘ (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) := by
    ext x; dsimp [G, MeasurableEquiv.piFinTwo]
    congr 1; ext i; fin_cases i <;> rfl
  -- Compact support of `coordMeasure S` lies in `[0, 1]`, so `G` is integrable on the product!
  have hsupp : ∀ᵐ p ∂((coordMeasure S).prod (coordMeasure S)),
      p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    have h1 : ∀ᵐ t ∂(coordMeasure S), t ∈ Set.Icc (0 : ℝ) 1 := by
      unfold coordMeasure
      rw [ae_add_measure_iff]
      refine ⟨?_, ?_⟩
      · exact Measure.ae_smul_measure
          ((ae_dirac_iff (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1) isClosed_Icc.measurableSet).mpr
            ⟨le_refl 0, zero_le_one⟩) _
      · exact Measure.ae_smul_measure (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact Set.Ioc_subset_Icc_self ht) _
    have h1null : (coordMeasure S) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp h1
    have hp : ((coordMeasure S).prod (coordMeasure S)) ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
      have hsub : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ ⊆
          ((Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) := by
        rintro ⟨a, b⟩ h
        simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or, Set.mem_union, Set.mem_univ,
          and_true, true_and] at h ⊢
        exact h
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff]
      constructor
      · rw [Measure.prod_prod, h1null, zero_mul]
      · rw [Measure.prod_prod, h1null, mul_zero]
    exact ae_iff.mpr hp
  have hGint : Integrable G ((coordMeasure S).prod (coordMeasure S)) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hGcont.continuousOn
    refine Integrable.of_bound hGcont.aestronglyMeasurable M ?_
    filter_upwards [hsupp] with p hp
    exact hM p hp
  have h1 : ∫ x, g x ∂(sparseFeatureLaw 2 S) = ∫ p, G p ∂((coordMeasure S).prod (coordMeasure S)) := by
    rw [hcomp]
    exact hmp.integral_comp (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).measurableEmbedding G
  rw [h1, integral_prod G hGint]
  -- Evaluate inner integral for each `t`
  have hinner : ∀ t : ℝ, (∫ s, G (t, s) ∂(coordMeasure S)) =
      S * g ![t, 0] + (1 - S) * ∫ s in (0 : ℝ)..1, g ![t, s] := fun t =>
    integral_coordMeasure hS0 hS1 (hGcont.comp (continuous_const.prodMk continuous_id))
  simp_rw [hinner]
  -- Continuity of outer integrand
  have hcont_outer : Continuous (fun t : ℝ => S * g ![t, 0] + (1 - S) * ∫ s in (0 : ℝ)..1, g ![t, s]) := by
    refine Continuous.add (continuous_const.mul (hGcont.comp (continuous_id.prodMk continuous_const))) ?_
    refine continuous_const.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGcont 0 1
  rw [integral_coordMeasure hS0 hS1 hcont_outer]
  -- Split the interval integral of the sum
  have hi1 : IntervalIntegrable (fun t => S * g ![t, 0]) volume 0 1 :=
    (continuous_const.mul (hGcont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => (1 - S) * ∫ s in (0 : ℝ)..1, g ![t, s]) volume 0 1 :=
    (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGcont 0 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-! ## Section 6: Continuity of `popObj` in `D` and Existence of Global Minimizers -/

lemma coordMeasure_ae_Icc {S : ℝ} :
    ∀ᵐ t ∂(coordMeasure S), t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coordMeasure
  rw [ae_add_measure_iff]
  refine ⟨?_, ?_⟩
  · exact Measure.ae_smul_measure
      ((ae_dirac_iff (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1) isClosed_Icc.measurableSet).mpr
        ⟨le_refl 0, zero_le_one⟩) _
  · exact Measure.ae_smul_measure (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Set.Ioc_subset_Icc_self ht) _

lemma sparseFeatureLaw_isProbability (m : ℕ) {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    IsProbabilityMeasure (sparseFeatureLaw m S) := by
  have : IsProbabilityMeasure (coordMeasure S) := coordMeasure_isProbability hS0 hS1
  unfold sparseFeatureLaw
  infer_instance

lemma sparseFeatureLaw_ae_Icc (m : ℕ) {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∀ᵐ x ∂(sparseFeatureLaw m S), ∀ i : Fin m, x i ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (coordMeasure S) := coordMeasure_isProbability hS0 hS1
  have h1 : ∀ᵐ t ∂(coordMeasure S), t ∈ Set.Icc (0 : ℝ) 1 := coordMeasure_ae_Icc
  have h1null : (coordMeasure S) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := ae_iff.mp h1
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have heq : { x : Fin m → ℝ | ¬ x i ∈ Set.Icc (0 : ℝ) 1 } =
      Set.univ.pi (fun j : Fin m => if j = i then (Set.Icc (0 : ℝ) 1)ᶜ else Set.univ) := by
    ext x; simp
  rw [heq]
  unfold sparseFeatureLaw
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h1null])

lemma matVec_continuous {n m : ℕ} (W : Fin m → (Fin n → ℝ)) :
    Continuous (matVec W) := by
  refine continuous_pi (fun k => ?_)
  unfold matVec
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

lemma sparseLoss_integrable {n m d : ℕ} (W : Fin m → (Fin n → ℝ)) (D : Fin d → (Fin n → ℝ))
    {S α : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hα : 0 < α) :
    Integrable (fun x => sparseLoss (matVec W x) D α) (sparseFeatureLaw m S) := by
  have : IsProbabilityMeasure (sparseFeatureLaw m S) := sparseFeatureLaw_isProbability m hS0 hS1
  have hcont : Continuous (fun x => sparseLoss (matVec W x) D α) :=
    (sparseLoss_continuous D hα).comp (matVec_continuous W)
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
  filter_upwards [sparseFeatureLaw_ae_Icc m hS0 hS1] with x hx
  exact hM x (fun i _ => hx i)

/-- `D ↦ popObj W S α D` is continuous on `FeasibleDict` (in fact globally Lipschitz on it). -/
lemma popObj_continuousOn_feasible {n m d : ℕ} (W : Fin m → (Fin n → ℝ))
    {S α : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hα : 0 < α) :
    ContinuousOn (popObj W S α) { D : Fin d → (Fin n → ℝ) | FeasibleDict D } := by
  have : IsProbabilityMeasure (sparseFeatureLaw m S) := sparseFeatureLaw_isProbability m hS0 hS1
  -- Uniform bound `M` on `normSq (matVec W x)` for `x ∈ [0, 1]^m`.
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hns_cont : Continuous (fun x : Fin m → ℝ => normSq (matVec W x)) := by
    unfold normSq dot
    exact continuous_finsetSum _ (fun k _ =>
      ((continuous_apply k).comp (matVec_continuous W)).mul
        ((continuous_apply k).comp (matVec_continuous W)))
  obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn hns_cont.continuousOn
  set M : ℝ := max M0 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMbd : ∀ x : Fin m → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → normSq (matVec W x) ≤ M := by
    intro x hx
    have := hM0 x (fun i _ => hx i)
    rw [Real.norm_eq_abs, abs_of_nonneg (normSq_nonneg _)] at this
    exact le_trans this (le_max_left _ _)
  -- Lipschitz constant `L` on `FeasibleDict`
  set L : ℝ := (2 * (Real.sqrt M + (M / α)) + (M / α) * (Real.sqrt n + 1)) * (M / α) * (Real.sqrt n + 1) + 1
  have hLpos : 0 < L := by positivity
  rw [Metric.continuousOn_iff]
  intro D hD ε hε
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hLpos), ?_⟩
  intro D' hD' hdist
  have hd1 : dist D' D < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : dist D' D < ε / L := lt_of_lt_of_le hdist (min_le_right _ _)
  -- Pointwise Lipschitz estimate for `y` with `normSq y ≤ M` and feasible `D1, D2`
  have hpt : ∀ (D₁ D₂ : Fin d → (Fin n → ℝ)), FeasibleDict D₁ → FeasibleDict D₂ →
      dist D₁ D₂ ≤ 1 →
      ∀ y : Fin n → ℝ, normSq y ≤ M →
      sparseLoss y D₂ α - sparseLoss y D₁ α ≤ L * dist D₁ D₂ := by
    intro D₁ D₂ hD₁ _hD₂ hd12 y hy
    obtain ⟨a, ha0, hasum, haeq⟩ := sparseLoss_attained y D₁ hα
    have hasumM : ∑ j, a j ≤ M / α := le_trans hasum (div_le_div_of_nonneg_right hy (le_of_lt hα))
    have hle : sparseLoss y D₂ α ≤ codeObj y D₂ α a := sparseLoss_le_codeObj y D₂ (le_of_lt hα) ha0
    -- Let `δ k = ∑ j, (D₁ j k - D₂ j k) * a j`, `r k = y k - ∑ j, D₁ j k * a j`
    let δ : Fin n → ℝ := fun k => ∑ j : Fin d, (D₁ j k - D₂ j k) * a j
    let r : Fin n → ℝ := fun k => y k - ∑ j : Fin d, D₁ j k * a j
    have hdiff : codeObj y D₂ α a - codeObj y D₁ α a = 2 * dot r δ + normSq δ := by
      unfold codeObj normSq dot
      dsimp [r, δ]
      have : (∑ k : Fin n, (y k - ∑ j : Fin d, D₂ j k * a j) * (y k - ∑ j : Fin d, D₂ j k * a j)) -
          (∑ k : Fin n, (y k - ∑ j : Fin d, D₁ j k * a j) * (y k - ∑ j : Fin d, D₁ j k * a j)) =
          2 * (∑ k : Fin n, (y k - ∑ j : Fin d, D₁ j k * a j) * (∑ j : Fin d, (D₁ j k - D₂ j k) * a j)) +
          (∑ k : Fin n, (∑ j : Fin d, (D₁ j k - D₂ j k) * a j) * (∑ j : Fin d, (D₁ j k - D₂ j k) * a j)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _
        have hsum_eq : ∑ j : Fin d, (D₁ j k - D₂ j k) * a j =
            (∑ j : Fin d, D₁ j k * a j) - (∑ j : Fin d, D₂ j k * a j) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hsum_eq]; ring
      linarith
    -- Bound `|δ k| ≤ dist D₁ D₂ * (M / α)`
    have hδk : ∀ k : Fin n, |δ k| ≤ dist D₁ D₂ * (M / α) := fun k => by
      dsimp [δ]
      calc |∑ j : Fin d, (D₁ j k - D₂ j k) * a j|
          ≤ ∑ j : Fin d, |(D₁ j k - D₂ j k) * a j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |D₁ j k - D₂ j k| * a j := by
            apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_of_nonneg (ha0 j)]
        _ ≤ ∑ j : Fin d, dist D₁ D₂ * a j := by
            apply Finset.sum_le_sum; intro j _
            have h1 : |D₁ j k - D₂ j k| ≤ dist (D₁ j) (D₂ j) := by
              simpa [Real.dist_eq] using dist_le_pi_dist (D₁ j) (D₂ j) k
            have h2 : dist (D₁ j) (D₂ j) ≤ dist D₁ D₂ := dist_le_pi_dist D₁ D₂ j
            exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (ha0 j)
        _ = dist D₁ D₂ * ∑ j : Fin d, a j := by rw [← Finset.mul_sum]
        _ ≤ dist D₁ D₂ * (M / α) := mul_le_mul_of_nonneg_left hasumM dist_nonneg
    have hδ_norm : vecNorm δ ≤ (Real.sqrt n + 1) * (M / α) * dist D₁ D₂ := by
      have hsq : normSq δ ≤ ((Real.sqrt n) * ((M / α) * dist D₁ D₂)) ^ 2 := by
        unfold normSq dot
        have h1 : ∑ k : Fin n, δ k * δ k ≤ ∑ _k : Fin n, (dist D₁ D₂ * (M / α)) ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have := hδk k
          nlinarith [sq_abs (δ k), abs_nonneg (δ k)]
        calc ∑ k : Fin n, δ k * δ k ≤ (n : ℝ) * (dist D₁ D₂ * (M / α)) ^ 2 := by simpa using h1
          _ = (Real.sqrt n * ((M / α) * dist D₁ D₂)) ^ 2 := by
              symm; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      have hnn : 0 ≤ Real.sqrt n * ((M / α) * dist D₁ D₂) := by positivity
      calc vecNorm δ ≤ Real.sqrt ((Real.sqrt n * ((M / α) * dist D₁ D₂)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt n * ((M / α) * dist D₁ D₂) := Real.sqrt_sq hnn
        _ ≤ (Real.sqrt n + 1) * (M / α) * dist D₁ D₂ := by nlinarith [div_nonneg (le_of_lt hMpos) (le_of_lt hα), dist_nonneg (x := D₁) (y := D₂)]
    -- Bound `vecNorm r ≤ √M + M / α`
    have hr_norm : vecNorm r ≤ Real.sqrt M + M / α := by
      have hDa_sq : normSq (fun k => ∑ j : Fin d, D₁ j k * a j) ≤ (∑ j : Fin d, a j) ^ 2 := by
        unfold normSq dot
        have hexp : ∑ k : Fin n, (∑ j : Fin d, D₁ j k * a j) * (∑ j : Fin d, D₁ j k * a j) =
            ∑ i : Fin d, ∑ j : Fin d, (a i * a j) * dot (D₁ i) (D₁ j) := by
          simp only [Finset.sum_mul, Finset.mul_sum, dot]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; ring
        rw [hexp, sq, Finset.sum_mul]
        apply Finset.sum_le_sum; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro j _
        have hdot : dot (D₁ i) (D₁ j) ≤ 1 := by
          have h1 := dot_le_of_feasible (u := D₁ i) (hD₁ j)
          have h2 : vecNorm (D₁ i) ≤ 1 := by
            unfold vecNorm; calc Real.sqrt (normSq (D₁ i)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hD₁ i)
              _ = 1 := Real.sqrt_one
          linarith
        nlinarith [mul_nonneg (ha0 i) (ha0 j)]
      have hDa_n : vecNorm (fun k => ∑ j : Fin d, D₁ j k * a j) ≤ M / α := by
        calc vecNorm (fun k => ∑ j : Fin d, D₁ j k * a j)
            ≤ Real.sqrt ((∑ j : Fin d, a j) ^ 2) := Real.sqrt_le_sqrt hDa_sq
          _ = ∑ j : Fin d, a j := Real.sqrt_sq (Finset.sum_nonneg (fun j _ => ha0 j))
          _ ≤ M / α := hasumM
      have hny : vecNorm y ≤ Real.sqrt M := Real.sqrt_le_sqrt hy
      have hr_sq : normSq r ≤ (vecNorm y + vecNorm (fun k => ∑ j : Fin d, D₁ j k * a j)) ^ 2 := by
        have hexp : normSq r = normSq y - 2 * dot y (fun k => ∑ j : Fin d, D₁ j k * a j) +
            normSq (fun k => ∑ j : Fin d, D₁ j k * a j) := by
          unfold normSq dot; dsimp [r]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
        rw [hexp, add_sq, vecNorm_sq, vecNorm_sq]
        have hcs := abs_dot_le y (fun k => ∑ j : Fin d, D₁ j k * a j)
        linarith [(abs_le.mp hcs).1]
      calc vecNorm r ≤ Real.sqrt ((vecNorm y + vecNorm (fun k => ∑ j : Fin d, D₁ j k * a j)) ^ 2) :=
            Real.sqrt_le_sqrt hr_sq
        _ = vecNorm y + vecNorm (fun k => ∑ j : Fin d, D₁ j k * a j) :=
            Real.sqrt_sq (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
        _ ≤ Real.sqrt M + M / α := add_le_add hny hDa_n
    have hdot_bd : dot r δ ≤ (Real.sqrt M + M / α) * ((Real.sqrt n + 1) * (M / α) * dist D₁ D₂) :=
      le_trans (dot_le_vecNorm_mul r δ)
        (mul_le_mul hr_norm hδ_norm (vecNorm_nonneg δ) (by positivity))
    have hδsq_bd : normSq δ ≤ ((Real.sqrt n + 1) * (M / α)) ^ 2 * dist D₁ D₂ := by
      rw [← vecNorm_sq]
      have h1 : (vecNorm δ) ^ 2 ≤ ((Real.sqrt n + 1) * (M / α) * dist D₁ D₂) ^ 2 :=
        pow_le_pow_left₀ (vecNorm_nonneg δ) hδ_norm 2
      have h2 : (dist D₁ D₂) ^ 2 ≤ dist D₁ D₂ := by nlinarith [dist_nonneg (x := D₁) (y := D₂)]
      nlinarith [sq_nonneg ((Real.sqrt n + 1) * (M / α))]
    have hsub_le : sparseLoss y D₂ α - sparseLoss y D₁ α ≤ 2 * dot r δ + normSq δ := by
      rw [← haeq, ← hdiff]; linarith
    have hL_ge : 2 * ((Real.sqrt M + M / α) * ((Real.sqrt n + 1) * (M / α) * dist D₁ D₂)) +
        ((Real.sqrt n + 1) * (M / α)) ^ 2 * dist D₁ D₂ ≤ L * dist D₁ D₂ := by
      dsimp [L]
      nlinarith [dist_nonneg (x := D₁) (y := D₂)]
    linarith
  -- Integrate the pointwise bound over `sparseFeatureLaw m S`
  have hintD := sparseLoss_integrable W D hS0 hS1 hα
  have hintD' := sparseLoss_integrable W D' hS0 hS1 hα
  have h1 : popObj W S α D' - popObj W S α D ≤ L * dist D' D := by
    unfold popObj
    rw [← integral_sub hintD' hintD]
    have hle : ∫ x, (sparseLoss (matVec W x) D' α - sparseLoss (matVec W x) D α) ∂(sparseFeatureLaw m S) ≤
        ∫ _x, (L * dist D' D) ∂(sparseFeatureLaw m S) := by
      refine integral_mono_ae (hintD'.sub hintD) (integrable_const _) ?_
      filter_upwards [sparseFeatureLaw_ae_Icc m hS0 hS1] with x hx
      rw [dist_comm]
      exact hpt D D' hD hD' (by rw [dist_comm]; exact le_of_lt hd1) (matVec W x) (hMbd x hx)
    simpa [integral_const] using hle
  have h2 : popObj W S α D - popObj W S α D' ≤ L * dist D' D := by
    unfold popObj
    rw [← integral_sub hintD hintD']
    have hle : ∫ x, (sparseLoss (matVec W x) D α - sparseLoss (matVec W x) D' α) ∂(sparseFeatureLaw m S) ≤
        ∫ _x, (L * dist D' D) ∂(sparseFeatureLaw m S) := by
      refine integral_mono_ae (hintD.sub hintD') (integrable_const _) ?_
      filter_upwards [sparseFeatureLaw_ae_Icc m hS0 hS1] with x hx
      exact hpt D' D hD' hD (le_of_lt hd1) (matVec W x) (hMbd x hx)
    simpa [integral_const] using hle
  rw [Real.dist_eq, abs_lt]
  have hlt : L * dist D' D < ε := (lt_div_iff₀' hLpos).mp hd2
  constructor <;> linarith

/-- **Compactness & Existence of Global Minimizers** (MAIS-A4 Definition 2.4):
for every `W`, `S ∈ [0, 1]`, and `α > 0`, `J_{W,S,α}` attains a global minimum on `FeasibleDict`. -/
theorem exists_globalMinimizer {n m d : ℕ} (W : Fin m → (Fin n → ℝ))
    {S α : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hα : 0 < α) :
    ∃ D : Fin d → (Fin n → ℝ), IsGlobalMinimizer W S α D := by
  let B : Set (Fin d → (Fin n → ℝ)) := { D | FeasibleDict D }
  have hB_ne : B.Nonempty := ⟨0, fun j => by simp [normSq, dot]⟩
  have hB_compact : IsCompact B := by
    have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin d =>
        Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 1))) :=
      isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
    refine hbox.of_isClosed_subset ?_ ?_
    · have hclosed : ∀ j : Fin d, IsClosed { D : Fin d → (Fin n → ℝ) | normSq (D j) ≤ 1 } := fun j =>
        isClosed_le (by
          unfold normSq dot
          fun_prop) continuous_const
      simpa [B, FeasibleDict, Set.ofPred_forall] using isClosed_iInter hclosed
    · intro D hD j _ k _
      have hkj : D j k * D j k ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun i : Fin n => D j i * D j i)
          (fun i _ => mul_self_nonneg (D j i)) (Finset.mem_univ k)
        exact le_trans hle (hD j)
      exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨D₀, hD₀B, hD₀min⟩ :=
    hB_compact.exists_isMinOn hB_ne (popObj_continuousOn_feasible W hS0 hS1 hα)
  exact ⟨D₀, hD₀B, fun D' hD' => hD₀min hD'⟩

/-- Convenience criterion for `¬ REC`: if EVERY `ε`-recovering feasible dictionary is strictly
beaten by some feasible dictionary, then `¬ REC S W d α ε`. -/
lemma not_REC_of_strict_improvement {n m d : ℕ} {W : Fin m → (Fin n → ℝ)}
    {S α ε : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hα : 0 < α)
    (himp : ∀ D : Fin d → (Fin n → ℝ), FeasibleDict D → EpsRecovers W D ε →
      ∃ D' : Fin d → (Fin n → ℝ), FeasibleDict D' ∧ popObj W S α D' < popObj W S α D) :
    ¬ REC S W d α ε := by
  intro hrec
  obtain ⟨D₀, hD₀⟩ := exists_globalMinimizer (d := d) W hS0 hS1 hα
  obtain ⟨D', hD'feas, hlt⟩ := himp D₀ hD₀.1 (hrec D₀ hD₀)
  exact not_lt_of_ge (hD₀.2 D' hD'feas) hlt

/-! ## Section 7: Theorem 1 — Universal Exact 0-Recovery of the Antipodal Pair -/

/-- Standard basis vector `e_k` in `ℝ^n`. -/
def stdBasis {n : ℕ} (k : Fin n) : Fin n → ℝ := fun i => if i = k then 1 else 0

lemma normSq_stdBasis {n : ℕ} (k : Fin n) : normSq (stdBasis k) = 1 := by
  unfold normSq dot stdBasis
  simp

lemma dot_stdBasis {n : ℕ} (u : Fin n → ℝ) (k : Fin n) : dot u (stdBasis k) = u k := by
  unfold dot stdBasis
  simp

/-- The antipodal pair `W' = [e_0, -e_0] ∈ ℝ^{n × 2}` (for any `n ≥ 1`). -/
def W_anti (n : ℕ) [NeZero n] : Fin 2 → (Fin n → ℝ) :=
  ![stdBasis 0, fun k => -stdBasis 0 k]

lemma unitNormCols_W_anti (n : ℕ) [NeZero n] : UnitNormCols (W_anti n) := by
  intro i; fin_cases i
  · exact normSq_stdBasis 0
  · unfold W_anti normSq dot stdBasis; simp

lemma coherence_W_anti (n : ℕ) [NeZero n] : coherence (W_anti n) = 1 := by
  have hu := unitNormCols_W_anti n
  have hne : ∀ i : Fin 2, W_anti n i ≠ 0 := fun i h => by
    have := hu i; rw [h, (normSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this
  have hdot01 : dot (W_anti n 0) (W_anti n 1) = -1 := by
    unfold W_anti dot stdBasis; simp
  have hdot10 : dot (W_anti n 1) (W_anti n 0) = -1 := by
    rw [dot_comm]; exact hdot01
  unfold coherence
  apply le_antisymm
  · apply csSup_le (by exact ⟨0, Or.inr rfl⟩)
    rintro r (⟨i, j, hij, _, _, rfl⟩ | rfl)
    · rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
      fin_cases i <;> fin_cases j <;> dsimp
      · exact absurd rfl hij
      · rw [hdot01]; norm_num
      · rw [hdot10]; norm_num
      · exact absurd rfl hij
    · norm_num
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r (⟨i, j, hij, _, _, rfl⟩ | rfl)
      · rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
        fin_cases i <;> fin_cases j <;> dsimp
        · exact absurd rfl hij
        · rw [hdot01]; norm_num
        · rw [hdot10]; norm_num
        · exact absurd rfl hij
      · norm_num
    · left
      refine ⟨0, 1, by decide, hne 0, hne 1, ?_⟩
      rw [unitDir_of_unit (hu 0), unitDir_of_unit (hu 1), hdot01]; norm_num

/-- **Theorem 1 (Universal Exact 0-Recovery of the Antipodal Pair)**:
For EVERY `n ≥ 1`, EVERY `d ≥ 2`, EVERY `S ∈ (0, 1)`, EVERY `α ∈ (0, 2)`, and EVERY `ε ∈ (0, 1)`,
every global minimizer `D ∈ B_{n, d}` of `J_{W_anti, S, α}` contains BOTH `e_0` AND `-e_0`
exactly as columns — hence `REC S (W_anti n) d α ε` holds with exact 0-recovery! -/
theorem globalMinimizer_W_anti_contains_both (n : ℕ) [NeZero n] {d : ℕ} (hd : 2 ≤ d)
    {S α : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hα0 : 0 < α) (hα2 : α < 2)
    {D : Fin d → (Fin n → ℝ)} (hD : IsGlobalMinimizer (W_anti n) S α D) :
    (∃ j₁ : Fin d, D j₁ = stdBasis 0) ∧ (∃ j₂ : Fin d, D j₂ = fun k => -stdBasis 0 k) := by
  -- Construct feasible competitor `D* = [e_0, -e_0, 0, ..., 0]`
  let j0 : Fin d := ⟨0, by omega⟩
  let j1 : Fin d := ⟨1, by omega⟩
  let Dstar : Fin d → (Fin n → ℝ) := fun j =>
    if j = j0 then stdBasis 0 else if j = j1 then (fun k => -stdBasis 0 k) else 0
  have hDstar_feas : FeasibleDict Dstar := by
    intro j; dsimp [Dstar]
    split_ifs
    · rw [normSq_stdBasis]
    · unfold normSq dot stdBasis; simp
    · simp [normSq, dot]
  have hDstar_j0 : Dstar j0 = stdBasis 0 := by simp [Dstar]
  have hDstar_j1 : Dstar j1 = fun k => -stdBasis 0 k := by
    have hne : j1 ≠ j0 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    simp [Dstar, hne]
  -- Pointwise: `matVec (W_anti n) x = (x 0 - x 1) • e_0`
  have hmv : ∀ x : Fin 2 → ℝ, matVec (W_anti n) x = fun k => (x 0 - x 1) * stdBasis 0 k := by
    intro x; ext k; unfold matVec W_anti; rw [Fin.sum_univ_two]; simp; ring
  have hneg_unit : normSq (fun k : Fin n => -stdBasis 0 k) = 1 := by
    unfold normSq dot stdBasis; simp
  -- `Dstar` attains `lBall α |x 0 - x 1|` pointwise everywhere!
  have hDstar_eq : ∀ x : Fin 2 → ℝ,
      sparseLoss (matVec (W_anti n) x) Dstar α = lBall α |x 0 - x 1| := by
    intro x
    rw [hmv x]
    by_cases hx : 0 ≤ x 0 - x 1
    · rw [abs_of_nonneg hx]
      exact sparseLoss_ray_eq_lBall hDstar_feas (normSq_stdBasis 0) hDstar_j0 hα0 hx
    · push Not at hx
      rw [abs_of_neg hx]
      have heq : (fun k : Fin n => (x 0 - x 1) * stdBasis 0 k) =
          (fun k => (-(x 0 - x 1)) * (-stdBasis 0 k)) := by ext k; ring
      rw [heq]
      exact sparseLoss_ray_eq_lBall hDstar_feas hneg_unit hDstar_j1 hα0 (by linarith)
  -- `D` is pointwise `≥ lBall α |x 0 - x 1|` everywhere!
  have hD_ge : ∀ x : Fin 2 → ℝ,
      lBall α |x 0 - x 1| ≤ sparseLoss (matVec (W_anti n) x) D α := by
    intro x
    have hvn : vecNorm (matVec (W_anti n) x) = |x 0 - x 1| := by
      rw [hmv x]; unfold vecNorm
      rw [normSq_smul, normSq_stdBasis 0, mul_one, Real.sqrt_sq_eq_abs]
    simpa [hvn] using ball_lower_bound (matVec (W_anti n) x) hD.1 hα0
  -- Helper: if `∀ j, dot (D j) v < 1` for a unit vector `v` that equals `W_anti n i`,
  -- then `popObj (W_anti n) S α Dstar < popObj (W_anti n) S α D`, contradiction!
  have h_must_hit : ∀ (v : Fin n → ℝ) (hv : normSq v = 1),
      ((∀ t : ℝ, matVec (W_anti n) ![t, 0] = fun k => t * v k) ∨
       (∀ t : ℝ, matVec (W_anti n) ![0, t] = fun k => t * v k)) →
      ∃ j : Fin d, D j = v := by
    intro v hv hray
    -- Suppose no `j` satisfies `D j = v`; since `FeasibleDict D` and `normSq v = 1`, `dot (D j) v < 1` for all `j`!
    by_contra hno
    push Not at hno
    have hlt1 : ∀ j : Fin d, dot (D j) v < 1 := by
      intro j
      have hle1 : dot (D j) v ≤ 1 := by
        have h1 := dot_le_vecNorm_mul (D j) v
        have h2 : vecNorm (D j) ≤ 1 := by
          unfold vecNorm; calc Real.sqrt (normSq (D j)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hD.1 j)
            _ = 1 := Real.sqrt_one
        have h3 : vecNorm v = 1 := by unfold vecNorm; rw [hv, Real.sqrt_one]
        nlinarith [vecNorm_nonneg (D j)]
      refine lt_of_le_of_ne hle1 ?_
      intro heq
      -- `normSq (D j - v) = normSq (D j) - 2 dot (D j) v + normSq v ≤ 1 - 2 + 1 = 0`, so `D j = v`!
      have hdiff0 : normSq (fun k => D j k - v k) ≤ 0 := by
        have hexp : normSq (fun k => D j k - v k) = normSq (D j) - 2 * dot (D j) v + normSq v := by
          unfold normSq dot
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
        linarith [hD.1 j]
      have hzero : (fun k => D j k - v k) = 0 :=
        (normSq_eq_zero_iff _).mp (le_antisymm hdiff0 (normSq_nonneg _))
      apply hno j
      ext k
      have hk := congrFun hzero k
      dsimp at hk; linarith
    -- Take `c = max (1/2) (max_j dot (D j) v) ∈ (0, 1)`
    have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨j0, Finset.mem_univ _⟩
    set cmax : ℝ := Finset.univ.sup' hne_fin (fun j => dot (D j) v)
    have hcmax_lt : cmax < 1 := (Finset.sup'_lt_iff hne_fin).mpr (fun j _ => hlt1 j)
    set c : ℝ := max (1 / 2) cmax
    have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hc1 : c < 1 := max_lt (by norm_num) hcmax_lt
    have hcap : ∀ j : Fin d, dot (D j) v ≤ c := fun j =>
      le_trans (Finset.le_sup' (fun j => dot (D j) v) (Finset.mem_univ j)) (le_max_right _ _)
    -- Pointwise deficit on `t ∈ [(1 + α/2)/2, 1]` is strictly positive!
    set m : ℝ := (1 + α / 2) / 2
    have hm_gt : α / 2 < m := by dsimp [m]; linarith
    have hm_lt : m < 1 := by dsimp [m]; linarith
    have hgap_pt : ∀ t ∈ Set.Icc m 1,
        (m - α / 2) ^ 2 - (max 0 (m - α / (2 * c))) ^ 2 ≤
          sparseLoss (fun k => t * v k) D α - lBall α t := by
      intro t ⟨hmt, _ht1⟩
      have hdef := ray_deficit_pos_c hv hα0 hc0 (le_of_lt (lt_of_lt_of_le hm_gt hmt)) hcap
      -- Note `t ↦ (t - α/2)^2 - (max 0 (t - α/(2c)))^2` is nondecreasing on `t ≥ α/2`!
      have hmono : (m - α / 2) ^ 2 - (max 0 (m - α / (2 * c))) ^ 2 ≤
          (t - α / 2) ^ 2 - (max 0 (t - α / (2 * c))) ^ 2 := by
        set r₁ : ℝ := α / (2 * c)
        have hr_lt : α / 2 < r₁ := by
          dsimp [r₁]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
        by_cases h1 : t ≤ r₁
        · have h1m : m ≤ r₁ := le_trans hmt h1
          rw [max_eq_left (a := 0) (b := m - r₁) (by linarith),
            max_eq_left (a := 0) (b := t - r₁) (by linarith)]
          nlinarith
        · push Not at h1
          rw [max_eq_right (a := 0) (b := t - r₁) (by linarith)]
          by_cases h2 : m ≤ r₁
          · rw [max_eq_left (a := 0) (b := m - r₁) (by linarith)]
            have hstep1 : (m - α / 2) ^ 2 ≤ (r₁ - α / 2) ^ 2 := by nlinarith
            have hstep2 : (r₁ - α / 2) ^ 2 ≤ (t - α / 2) ^ 2 - (t - r₁) ^ 2 := by nlinarith
            linarith
          · push Not at h2
            rw [max_eq_right (a := 0) (b := m - r₁) (by linarith)]
            nlinarith
      linarith
    set δ₀ : ℝ := (m - α / 2) ^ 2 - (max 0 (m - α / (2 * c))) ^ 2
    have hδ₀_pos : 0 < δ₀ := by
      have hr_lt : α / 2 < α / (2 * c) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      dsimp [δ₀]
      by_cases h2 : m ≤ α / (2 * c)
      · rw [max_eq_left (by linarith)]; nlinarith
      · push Not at h2
        rw [max_eq_right (by linarith)]; nlinarith
    -- Now integrate the nonnegative difference `f(x; D) - f(x; Dstar)` using `integral_sparseFeatureLaw_two`!
    have hcontD : Continuous (fun x : Fin 2 → ℝ => sparseLoss (matVec (W_anti n) x) D α) :=
      (sparseLoss_continuous D hα0).comp (matVec_continuous (W_anti n))
    have hcontS : Continuous (fun x : Fin 2 → ℝ => sparseLoss (matVec (W_anti n) x) Dstar α) :=
      (sparseLoss_continuous Dstar hα0).comp (matVec_continuous (W_anti n))
    have hdiff_nn : ∀ x : Fin 2 → ℝ,
        0 ≤ sparseLoss (matVec (W_anti n) x) D α - sparseLoss (matVec (W_anti n) x) Dstar α := by
      intro x; rw [hDstar_eq x]; linarith [hD_ge x]
    have hpop_diff : popObj (W_anti n) S α D - popObj (W_anti n) S α Dstar =
        ∫ x, (sparseLoss (matVec (W_anti n) x) D α - sparseLoss (matVec (W_anti n) x) Dstar α)
          ∂(sparseFeatureLaw 2 S) := by
      unfold popObj
      rw [integral_sub (sparseLoss_integrable (W_anti n) D (le_of_lt hS0) (le_of_lt hS1) hα0)
        (sparseLoss_integrable (W_anti n) Dstar (le_of_lt hS0) (le_of_lt hS1) hα0)]
    have hcont_sub : Continuous (fun x : Fin 2 → ℝ =>
        sparseLoss (matVec (W_anti n) x) D α - sparseLoss (matVec (W_anti n) x) Dstar α) :=
      hcontD.sub hcontS
    rw [integral_sparseFeatureLaw_two (le_of_lt hS0) (le_of_lt hS1) hcont_sub] at hpop_diff
    -- Every term in the 4-term expansion is `≥ 0`, and the active solo integral is `≥ (1 - m) * δ₀ > 0`!
    have ht0 : 0 ≤ S ^ 2 * (sparseLoss (matVec (W_anti n) ![0, 0]) D α -
        sparseLoss (matVec (W_anti n) ![0, 0]) Dstar α) :=
      mul_nonneg (sq_nonneg S) (hdiff_nn _)
    have ht1 : 0 ≤ ∫ t in (0 : ℝ)..1, (sparseLoss (matVec (W_anti n) ![t, 0]) D α -
        sparseLoss (matVec (W_anti n) ![t, 0]) Dstar α) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ => hdiff_nn _)
    have ht2 : 0 ≤ ∫ t in (0 : ℝ)..1, (sparseLoss (matVec (W_anti n) ![0, t]) D α -
        sparseLoss (matVec (W_anti n) ![0, t]) Dstar α) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ => hdiff_nn _)
    have ht3 : 0 ≤ ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        (sparseLoss (matVec (W_anti n) ![t, s]) D α -
          sparseLoss (matVec (W_anti n) ![t, s]) Dstar α) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ =>
        intervalIntegral.integral_nonneg (by norm_num) (fun s _ => hdiff_nn _))
    -- Lower bound the 1D integral on `[0, 1]` by the subinterval `[m, 1]`
    have h1d_pos : ∀ (φ : ℝ → Fin 2 → ℝ), Continuous φ →
        (∀ t, matVec (W_anti n) (φ t) = fun k => t * v k) →
        (∀ t ≥ 0, sparseLoss (matVec (W_anti n) (φ t)) Dstar α = lBall α t) →
        (1 - m) * δ₀ ≤ ∫ t in (0 : ℝ)..1, (sparseLoss (matVec (W_anti n) (φ t)) D α -
          sparseLoss (matVec (W_anti n) (φ t)) Dstar α) := by
      intro φ hφ_cont hφ_mv hφ_star
      let ψ : ℝ → ℝ := fun t => sparseLoss (matVec (W_anti n) (φ t)) D α -
        sparseLoss (matVec (W_anti n) (φ t)) Dstar α
      have hψ_cont : Continuous ψ := (hcontD.sub hcontS).comp hφ_cont
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable (μ := volume) 0 m) (hψ_cont.intervalIntegrable (μ := volume) m 1)
      have hpart1 : 0 ≤ ∫ t in (0 : ℝ)..m, ψ t :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => hdiff_nn _)
      have hpart2 : (1 - m) * δ₀ ≤ ∫ t in m..1, ψ t := by
        have hle : (∫ _t in m..1, δ₀) ≤ ∫ t in m..1, ψ t :=
          intervalIntegral.integral_mono_on (le_of_lt hm_lt)
            ((continuous_const : Continuous (fun _ : ℝ => δ₀)).intervalIntegrable m 1)
            (hψ_cont.intervalIntegrable m 1) (fun t ht => by
              dsimp [ψ]
              rw [hφ_star t (by linarith [ht.1]), hφ_mv t]
              exact hgap_pt t ht)
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
      linarith
    have hstrict : 0 < popObj (W_anti n) S α D - popObj (W_anti n) S α Dstar := by
      rcases hray with hray0 | hray1
      · have hpos1 := h1d_pos (fun t => ![t, 0])
          (continuous_pi (fun i => by fin_cases i; exact continuous_id; exact continuous_const))
          hray0 (fun t ht => by rw [hDstar_eq]; simp [abs_of_nonneg ht])
        have hS1S : 0 < S * (1 - S) := mul_pos hS0 (by linarith)
        have hprod_pos : 0 < S * (1 - S) * ((1 - m) * δ₀) :=
          mul_pos hS1S (mul_pos (by linarith) hδ₀_pos)
        nlinarith [sq_nonneg (1 - S)]
      · have hpos2 := h1d_pos (fun t => ![0, t])
          (continuous_pi (fun i => by fin_cases i; exact continuous_const; exact continuous_id))
          hray1 (fun t ht => by rw [hDstar_eq]; simp [abs_of_nonneg ht])
        have hS1S : 0 < S * (1 - S) := mul_pos hS0 (by linarith)
        have hprod_pos : 0 < S * (1 - S) * ((1 - m) * δ₀) :=
          mul_pos hS1S (mul_pos (by linarith) hδ₀_pos)
        nlinarith [sq_nonneg (1 - S)]
    have hmin := hD.2 Dstar hDstar_feas
    linarith
  constructor
  · exact h_must_hit (stdBasis 0) (normSq_stdBasis 0)
      (Or.inl (fun t => by rw [hmv]; ext k; simp))
  · exact h_must_hit (fun k => -stdBasis 0 k) hneg_unit
      (Or.inr (fun t => by rw [hmv]; ext k; simp))

/-- Corollary: `REC S (W_anti n) d α ε` holds for ALL `n ≥ 1`, `d ≥ 2`, `S ∈ (0, 1)`, `α ∈ (0, 2)`,
`ε ∈ (0, 1)`. -/
theorem REC_antipodal_pair (n : ℕ) [NeZero n] {d : ℕ} (hd : 2 ≤ d)
    {S α ε : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hα0 : 0 < α) (hα2 : α < 2) (hε0 : 0 < ε) :
    REC S (W_anti n) d α ε := by
  intro D hD
  obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ :=
    globalMinimizer_W_anti_contains_both n hd hS0 hS1 hα0 hα2 hD
  have hjne : j₁ ≠ j₂ := by
    intro heq
    rw [heq] at hj₁
    have h0 := congrFun (hj₁.symm.trans hj₂) 0
    simp [stdBasis] at h0
    linarith
  refine ⟨![j₁, j₂], ?_, ?_⟩
  · intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exact absurd h hjne
    · exact absurd h.symm hjne
    · rfl
  · intro i _
    have hu := unitNormCols_W_anti n i
    have hmatch : D (![j₁, j₂] i) = W_anti n i := by
      fin_cases i
      · simpa [W_anti] using hj₁
      · simpa [W_anti] using hj₂
    rw [hmatch]
    refine ⟨fun h0 => by
      have := hu; rw [h0, (normSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this, ?_⟩
    rw [unitDir_of_unit hu]
    change 1 - ε ≤ normSq (W_anti n i)
    rw [hu]; linarith

/-! ## Section 8: Theorem 2 — Minimal `(2, 2, 2)` Macroscopic Reversal (`ε = 1/25`, ALL `S ∈ (0, 1)`) -/

/-- The orthogonal dictionary `W_orth = [e_0, e_1] ∈ ℝ^{2 × 2}` with coherence `μ(W_orth) = 0`. -/
def W_orth : Fin 2 → (Fin 2 → ℝ) := ![stdBasis 0, stdBasis 1]

lemma unitNormCols_W_orth : UnitNormCols W_orth := by
  intro i; fin_cases i
  · exact normSq_stdBasis 0
  · exact normSq_stdBasis 1

lemma coherence_W_orth : coherence W_orth = 0 := by
  have hu := unitNormCols_W_orth
  have hdot01 : dot (W_orth 0) (W_orth 1) = 0 := by
    unfold W_orth dot stdBasis; simp
  have hdot10 : dot (W_orth 1) (W_orth 0) = 0 := by rw [dot_comm]; exact hdot01
  unfold coherence
  apply le_antisymm
  · apply csSup_le ⟨0, Set.mem_union_right _ (Set.mem_singleton 0)⟩
    rintro r (⟨i, j, hij, _, _, rfl⟩ | rfl)
    · rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
      fin_cases i <;> fin_cases j <;> dsimp
      · exact absurd rfl hij
      · rw [hdot01]; norm_num
      · rw [hdot10]; norm_num
      · exact absurd rfl hij
    · exact le_refl 0
  · apply le_csSup
    · refine ⟨0, ?_⟩
      rintro r (⟨i, j, hij, _, _, rfl⟩ | rfl)
      · rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
        fin_cases i <;> fin_cases j <;> dsimp
        · exact absurd rfl hij
        · rw [hdot01]; norm_num
        · rw [hdot10]; norm_num
        · exact absurd rfl hij
      · exact le_refl 0
    · exact Set.mem_union_right _ rfl

/-- Purely algebraic cap bound (zero trig): if `a^2 + b^2 ≤ 1` and `a ≥ (24/25) √(a^2 + b^2)`,
then `a + b ≤ 31/25` (and likewise `max a 0 + max b 0 ≤ 31/25`). -/
lemma cap_sum_le_31_25 {a b : ℝ} (hnorm : a ^ 2 + b ^ 2 ≤ 1)
    (halign : (24 / 25 : ℝ) * Real.sqrt (a ^ 2 + b ^ 2) ≤ a) :
    max a 0 + max b 0 ≤ 31 / 25 := by
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    calc r ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hnorm
      _ = 1 := Real.sqrt_one
  have hrsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := le_trans (mul_nonneg (by norm_num) hr0) halign
  rw [max_eq_left ha0]
  by_cases hb : b ≤ 0
  · rw [max_eq_right hb]; nlinarith
  · push Not at hb
    rw [max_eq_left (le_of_lt hb)]
    -- From `a ≥ (24/25) r` and `a^2 + b^2 = r^2`, `b^2 ≤ (7/25 r)^2` and `a^2 b^2 ≤ (168/625 r^2)^2`!
    have ha2 : (576 / 625 : ℝ) * r ^ 2 ≤ a ^ 2 := by nlinarith
    have hprod2 : (a * b) ^ 2 ≤ ((168 / 625 : ℝ) * r ^ 2) ^ 2 := by
      have hid : (a * b) ^ 2 = r ^ 4 / 4 - (a ^ 2 - r ^ 2 / 2) ^ 2 := by
        have : b ^ 2 = r ^ 2 - a ^ 2 := by linarith
        calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
          _ = a ^ 2 * (r ^ 2 - a ^ 2) := by rw [this]
          _ = r ^ 4 / 4 - (a ^ 2 - r ^ 2 / 2) ^ 2 := by ring
      have hge : (263.5 / 625 : ℝ) * r ^ 2 ≤ a ^ 2 - r ^ 2 / 2 := by linarith
      nlinarith [sq_nonneg r]
    have hab : a * b ≤ (168 / 625 : ℝ) * r ^ 2 := by
      nlinarith [mul_nonneg ha0 (le_of_lt hb), sq_nonneg r]
    have hsum2 : (a + b) ^ 2 ≤ ((31 / 25 : ℝ) * r) ^ 2 := by nlinarith
    nlinarith

/-- Explicit 1D polynomial integral: `∫_0^1 (max 0 (t - r))^2 dt = (1 - r)^3 / 3` for `r ∈ [0, 1]`. -/
lemma integral_posPart_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ t in (0 : ℝ)..1, (max 0 (t - r)) ^ 2 = (1 - r) ^ 3 / 3 := by
  have hcont : Continuous (fun t : ℝ => (max 0 (t - r)) ^ 2) :=
    (continuous_const.max (continuous_id.sub continuous_const)).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r 1)]
  have h1 : ∫ t in (0 : ℝ)..r, (max 0 (t - r)) ^ 2 = 0 := by
    have heq : EqOn (fun t : ℝ => (max 0 (t - r)) ^ 2) (fun _ => 0) (Set.uIcc 0 r) := by
      intro t ht
      rw [Set.uIcc_of_le hr0] at ht
      simp [max_eq_left (by linarith [ht.2] : t - r ≤ 0)]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have h2 : ∫ t in r..1, (max 0 (t - r)) ^ 2 = (1 - r) ^ 3 / 3 := by
    have heq : EqOn (fun t : ℝ => (max 0 (t - r)) ^ 2) (fun t => (t - r) ^ 2) (Set.uIcc r 1) := by
      intro t ht
      rw [Set.uIcc_of_le hr1] at ht
      simp [max_eq_right (by linarith [ht.1] : 0 ≤ t - r)]
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2) r,
      integral_pow]
    ring
  rw [h1, h2, zero_add]

/-- Explicit 2D rational triangle integral for the 1-atom competitor `v = (70/99, 70/99)`:
`∫_0^1 ∫_0^1 (max 0 (t + s - 99/70))^2 ds dt = (41/70)^4 / 12`. -/
lemma integral_diag_triangle :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (max 0 (t + s - 99 / 70)) ^ 2 =
      (41 / 70 : ℝ) ^ 4 / 12 := by
  -- For each `t ∈ [0, 1]`, the inner integral is `0` for `t ≤ 29/70` and `(t - 29/70)^3 / 3` for `t ≥ 29/70`!
  have hinner : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..1, (max 0 (t + s - 99 / 70)) ^ 2) =
        (max 0 (t - 29 / 70)) ^ 3 / 3 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    by_cases h : t ≤ 29 / 70
    · have h0 : EqOn (fun s : ℝ => (max 0 (t + s - 99 / 70)) ^ 2) (fun _ => 0) (Set.uIcc 0 1) := by
        intro s hs; rw [Set.uIcc_of_le (by norm_num)] at hs
        simp [max_eq_left (by linarith [hs.2] : t + s - 99 / 70 ≤ 0)]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero,
        max_eq_left (by linarith : t - 29 / 70 ≤ 0)]; ring
    · push Not at h
      have hr0 : 0 ≤ 99 / 70 - t := by linarith [ht.2]
      have hr1 : 99 / 70 - t ≤ 1 := by linarith
      have hrew : (fun s : ℝ => (max 0 (t + s - 99 / 70)) ^ 2) =
          (fun s : ℝ => (max 0 (s - (99 / 70 - t))) ^ 2) := by
        ext s; congr 2; ring
      rw [hrew, integral_posPart_sq hr0 hr1, max_eq_right (by linarith : 0 ≤ t - 29 / 70)]
      ring
  rw [intervalIntegral.integral_congr hinner]
  have hcont : Continuous (fun t : ℝ => (max 0 (t - 29 / 70)) ^ 3 / 3) :=
    ((continuous_const.max (continuous_id.sub continuous_const)).pow 3).div_const 3
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (29 / 70)) (hcont.intervalIntegrable (29 / 70) 1)]
  have h1 : ∫ t in (0 : ℝ)..(29 / 70), (max 0 (t - 29 / 70)) ^ 3 / 3 = 0 := by
    have heq : EqOn (fun t : ℝ => (max 0 (t - 29 / 70)) ^ 3 / 3) (fun _ => 0) (Set.uIcc 0 (29 / 70)) := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
      simp [max_eq_left (by linarith [ht.2] : t - 29 / 70 ≤ 0)]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have h2 : ∫ t in (29 / 70 : ℝ)..1, (max 0 (t - 29 / 70)) ^ 3 / 3 = (41 / 70 : ℝ) ^ 4 / 12 := by
    have heq : EqOn (fun t : ℝ => (max 0 (t - 29 / 70)) ^ 3 / 3)
        (fun t => (t - 29 / 70) ^ 3 / 3) (Set.uIcc (29 / 70) 1) := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
      simp [max_eq_right (by linarith [ht.1] : 0 ≤ t - 29 / 70)]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 3) (29 / 70 : ℝ),
      integral_pow]
    ring
  rw [h1, h2, zero_add]

/-- **Theorem 2 (Minimal `(2, 2, 2)` Macroscopic Reversal — ALL `S ∈ (0, 1)`, `ε = 1/25`)**:
For EVERY `S ∈ (0, 1)`, let `δ = min (1 / 1000) ((1 - S) / 100)` and `α = 2 - δ ∈ (0, 2)`.
Then `W_orth = [e_0, e_1]` (`μ = 0`) and `W_anti 2 = [e_0, -e_0]` (`μ = 1`) satisfy:
- `UnitNormCols W_orth ∧ UnitNormCols (W_anti 2)`
- `coherence W_orth < coherence (W_anti 2)`
- `¬ REC S W_orth 2 α (1 / 25)` AND `REC S (W_anti 2) 2 α (1 / 25)`. -/
theorem mais_o46_minimal_macroscopic {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    let δ : ℝ := min (1 / 1000) ((1 - S) / 100)
    let α : ℝ := 2 - δ
    UnitNormCols W_orth ∧ UnitNormCols (W_anti 2) ∧
    0 < α ∧ α < 2 ∧
    coherence W_orth < coherence (W_anti 2) ∧
    ¬ REC S W_orth 2 α (1 / 25) ∧
    REC S (W_anti 2) 2 α (1 / 25) := by
  intro δ α
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδle1 : δ ≤ 1 / 1000 := min_le_left _ _
  have hδle2 : δ ≤ (1 - S) / 100 := min_le_right _ _
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα2 : α < 2 := by dsimp [α]; linarith
  refine ⟨unitNormCols_W_orth, unitNormCols_W_anti 2, hα0, hα2, ?_, ?_,
    REC_antipodal_pair 2 (le_refl 2) hS0 hS1 hα0 hα2 (by norm_num)⟩
  · rw [coherence_W_orth, coherence_W_anti 2]; norm_num
  · -- Prove `¬ REC S W_orth 2 α (1 / 25)` using rational competitor `C = [(70/99, 70/99), 0]`!
    apply not_REC_of_strict_improvement (le_of_lt hS0) (le_of_lt hS1) hα0
    intro D hDfeas hDrec
    let vC : Fin 2 → ℝ := ![70 / 99, 70 / 99]
    let C : Fin 2 → (Fin 2 → ℝ) := ![vC, 0]
    have hvC_sq : normSq vC = 9800 / 9801 := by
      unfold normSq dot vC; simp [Fin.sum_univ_two]; norm_num
    have hCfeas : FeasibleDict C := by
      intro j; fin_cases j
      · dsimp [C]; rw [hvC_sq]; norm_num
      · simp [C, normSq, dot]
    refine ⟨C, hCfeas, ?_⟩
    -- Notice `matVec W_orth x = x`!
    have hmv_orth : ∀ x : Fin 2 → ℝ, matVec W_orth x = x := by
      intro x; ext k; unfold matVec W_orth stdBasis
      fin_cases k <;> simp [Fin.sum_univ_two]
    -- Compare via `E[‖x‖^2 - f_α(x; D)] < E[‖x‖^2 - f_α(x; C)]`!
    -- Step 1: Upper bound `‖x‖^2 - f_α(x; D)` on all 4 events using `hDrec`.
    obtain ⟨π, hπinj, hπrec⟩ := hDrec
    have hW0ne : W_orth 0 ≠ 0 := fun h => by
      have := unitNormCols_W_orth 0; rw [h, (normSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this
    have hW1ne : W_orth 1 ≠ 0 := fun h => by
      have := unitNormCols_W_orth 1; rw [h, (normSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this
    have hrec0 := (hπrec 0 hW0ne).2
    have hrec1 := (hπrec 1 hW1ne).2
    have hD0_ne := (hπrec 0 hW0ne).1
    have hD1_ne := (hπrec 1 hW1ne).1
    have hsum_bd : ∀ j : Fin 2, max (D j 0) 0 + max (D j 1) 0 ≤ 31 / 25 := by
      -- Since `π : Fin 2 → Fin 2` is injective, it is surjective: every `j` is `π 0` or `π 1`!
      have hsurj : Function.Surjective π := Finite.injective_iff_surjective.mp hπinj
      intro j
      obtain ⟨i, rfl⟩ := hsurj j
      have hns : D (π i) 0 ^ 2 + D (π i) 1 ^ 2 ≤ 1 := by
        have := hDfeas (π i); unfold normSq dot at this; rw [Fin.sum_univ_two] at this; nlinarith
      have hvn_eq : vecNorm (D (π i)) = Real.sqrt (D (π i) 0 ^ 2 + D (π i) 1 ^ 2) := by
        unfold vecNorm normSq dot; rw [Fin.sum_univ_two]; congr 1; ring
      have hvn_pos : 0 < vecNorm (D (π i)) := (vecNorm_pos_iff _).mpr (by
        fin_cases i; exact hD0_ne; exact hD1_ne)
      fin_cases i <;> dsimp at hvn_pos hvn_eq hns ⊢
      · have hdot0 : dot (unitDir (W_orth 0)) (unitDir (D (π 0))) = D (π 0) 0 / vecNorm (D (π 0)) := by
          rw [unitDir_of_unit (unitNormCols_W_orth 0)]
          unfold W_orth dot stdBasis unitDir; simp
        rw [hdot0, le_div_iff₀ hvn_pos, hvn_eq] at hrec0
        exact cap_sum_le_31_25 hns (by linarith)
      · have hdot1 : dot (unitDir (W_orth 1)) (unitDir (D (π 1))) = D (π 1) 1 / vecNorm (D (π 1)) := by
          rw [unitDir_of_unit (unitNormCols_W_orth 1)]
          unfold W_orth dot stdBasis unitDir; simp
        rw [hdot1, le_div_iff₀ hvn_pos, hvn_eq] at hrec1
        have hswap := cap_sum_le_31_25 (a := D (π 1) 1) (b := D (π 1) 0)
          (by linarith) (by rw [add_comm]; linarith)
        linarith
    -- Explicit box dual witness `u(x) = (min x₀ r*, min x₁ r*)` with `r* = 25 α / 62`!
    set rstar : ℝ := 25 * α / 62
    have hr0 : 0 ≤ rstar := by dsimp [rstar]; linarith
    have hr1 : rstar ≤ 1 := by dsimp [rstar, α]; linarith
    have hD_2d : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
        normSq ![t, s] - ((max 0 (t - rstar)) ^ 2 + (max 0 (s - rstar)) ^ 2) ≤
          sparseLoss ![t, s] D α := by
      intro t s ht hs
      let u : Fin 2 → ℝ := ![min t rstar, min s rstar]
      have hu : ∀ j : Fin 2, dot u (D j) ≤ α / 2 := fun j => by
        unfold dot u
        rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hu0 : 0 ≤ min t rstar := le_min ht hr0
        have hu1 : 0 ≤ min s rstar := le_min hs hr0
        have h1 : min t rstar * D j 0 ≤ rstar * max (D j 0) 0 := by
          calc min t rstar * D j 0 ≤ min t rstar * max (D j 0) 0 :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) hu0
            _ ≤ rstar * max (D j 0) 0 :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (le_max_right _ _)
        have h2 : min s rstar * D j 1 ≤ rstar * max (D j 1) 0 := by
          calc min s rstar * D j 1 ≤ min s rstar * max (D j 1) 0 :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) hu1
            _ ≤ rstar * max (D j 1) 0 :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (le_max_right _ _)
        have hsum := hsum_bd j
        calc min t rstar * D j 0 + min s rstar * D j 1
            ≤ rstar * (max (D j 0) 0 + max (D j 1) 0) := by linarith
          _ ≤ rstar * (31 / 25) := mul_le_mul_of_nonneg_left hsum hr0
          _ = α / 2 := by dsimp [rstar]; ring
      have hlb := fenchel_lower_bound ![t, s] u D α hu
      have hsub : normSq (fun k => ![t, s] k - u k) =
          (max 0 (t - rstar)) ^ 2 + (max 0 (s - rstar)) ^ 2 := by
        unfold normSq dot u
        rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hm1 : t - min t rstar = max 0 (t - rstar) := by
          by_cases h : t ≤ rstar
          · rw [min_eq_left h, max_eq_left (by linarith)]; ring
          · push Not at h; rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]
        have hm2 : s - min s rstar = max 0 (s - rstar) := by
          by_cases h : s ≤ rstar
          · rw [min_eq_left h, max_eq_left (by linarith)]; ring
          · push Not at h; rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]
        rw [hm1, hm2]; ring
      rw [hsub] at hlb; exact hlb
    -- Step 2: Pointwise upper bound on `sparseLoss ![t, s] C α` using 1-sparse code on `vC`!
    have hC_2d : ∀ t s : ℝ,
        sparseLoss ![t, s] C α ≤
          normSq ![t, s] - (1 / 2 : ℝ) * (max 0 (t + s - 99 / 70)) ^ 2 := by
      intro t s
      set g : ℝ := max 0 (t + s - 99 / 70)
      have hg0 : 0 ≤ g := le_max_left _ _
      set a0 : ℝ := (99 / 140 : ℝ) * g
      have ha0 : 0 ≤ a0 := mul_nonneg (by norm_num) hg0
      let a : Fin 2 → ℝ := ![a0, 0]
      have ha : ∀ j : Fin 2, 0 ≤ a j := fun j => by fin_cases j <;> simp [a, ha0]
      have hle := sparseLoss_le_codeObj ![t, s] C (le_of_lt hα0) ha
      have hco : codeObj ![t, s] C α a ≤ normSq ![t, s] - (1 / 2 : ℝ) * g ^ 2 := by
        unfold codeObj normSq dot C vC a
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.zero_apply, zero_mul, add_zero]
        -- Note `α ≤ 2` and `a0 ≥ 0`, so `α * a0 ≤ 2 * a0`, and `(t+s) ≥ 99/70 + g` when `g > 0`!
        by_cases h : t + s ≤ 99 / 70
        · have hg_eq : g = 0 := max_eq_left (by linarith)
          simp only [a0, hg_eq]; ring_nf; exact le_refl _
        · push Not at h
          have hg_eq : g = t + s - 99 / 70 := max_eq_right (by linarith)
          dsimp [a0] at ha0 ⊢
          rw [hg_eq] at ha0 ⊢
          nlinarith [hα2]
      exact le_trans hle hco
    -- Step 3: Expand `popObj W_orth S α D` and `popObj W_orth S α C` via `integral_sparseFeatureLaw_two`!
    have hcontD : Continuous (fun x : Fin 2 → ℝ => sparseLoss (matVec W_orth x) D α) :=
      (sparseLoss_continuous D hα0).comp (matVec_continuous W_orth)
    have hcontC : Continuous (fun x : Fin 2 → ℝ => sparseLoss (matVec W_orth x) C α) :=
      (sparseLoss_continuous C hα0).comp (matVec_continuous W_orth)
    have hcontN : Continuous (fun x : Fin 2 → ℝ => normSq x) := by
      unfold normSq dot
      exact continuous_finsetSum _ (fun k _ => (continuous_apply k).mul (continuous_apply k))
    have hdiff_eq : popObj W_orth S α D - popObj W_orth S α C =
        ∫ x, (sparseLoss (matVec W_orth x) D α - sparseLoss (matVec W_orth x) C α)
          ∂(sparseFeatureLaw 2 S) := by
      unfold popObj
      rw [integral_sub (sparseLoss_integrable W_orth D (le_of_lt hS0) (le_of_lt hS1) hα0)
        (sparseLoss_integrable W_orth C (le_of_lt hS0) (le_of_lt hS1) hα0)]
    have hcont_sub : Continuous (fun x : Fin 2 → ℝ =>
        sparseLoss (matVec W_orth x) D α - sparseLoss (matVec W_orth x) C α) :=
      hcontD.sub hcontC
    rw [integral_sparseFeatureLaw_two (le_of_lt hS0) (le_of_lt hS1) hcont_sub] at hdiff_eq
    -- Bound each of the 4 terms!
    -- Term 0 (`x = 0`): `sparseLoss 0 D α = 0 = sparseLoss 0 C α`
    have hterm0 : sparseLoss (matVec W_orth ![0, 0]) D α -
        sparseLoss (matVec W_orth ![0, 0]) C α = 0 := by
      have h0 : matVec W_orth ![0, 0] = 0 := by rw [hmv_orth]; ext k; fin_cases k <;> rfl
      rw [h0]
      have hD0 : sparseLoss (0 : Fin 2 → ℝ) D α = 0 := le_antisymm
        (by simpa [normSq, dot] using sparseLoss_le_normSq (0 : Fin 2 → ℝ) D (le_of_lt hα0))
        (sparseLoss_nonneg _ D (le_of_lt hα0))
      have hC0 : sparseLoss (0 : Fin 2 → ℝ) C α = 0 := le_antisymm
        (by simpa [normSq, dot] using sparseLoss_le_normSq (0 : Fin 2 → ℝ) C (le_of_lt hα0))
        (sparseLoss_nonneg _ C (le_of_lt hα0))
      rw [hD0, hC0, sub_self]
    -- Term 1 (`x = ![t, 0]`): `f(x; D) - f(x; C) ≥ lBall α t - t^2 = -(max 0 (t - α/2))^2`!
    have hterm1 : -(δ ^ 3 / 24) ≤ ∫ t in (0 : ℝ)..1,
        (sparseLoss (matVec W_orth ![t, 0]) D α - sparseLoss (matVec W_orth ![t, 0]) C α) := by
      have hle : ∫ t in (0 : ℝ)..1, (-(max 0 (t - α / 2)) ^ 2) ≤
          ∫ t in (0 : ℝ)..1, (sparseLoss (matVec W_orth ![t, 0]) D α -
            sparseLoss (matVec W_orth ![t, 0]) C α) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ (fun t ht => ?_)
        · exact (((continuous_const.max (continuous_id.sub continuous_const)).pow 2).neg).intervalIntegrable 0 1
        · exact ((hcontD.sub hcontC).comp
            (continuous_pi (fun i => by fin_cases i; exact continuous_id; exact continuous_const))).intervalIntegrable 0 1
        · rw [hmv_orth]
          have hvn : vecNorm ![t, 0] = t := by
            unfold vecNorm normSq dot; rw [Fin.sum_univ_two]; simp; rw [← sq]; exact Real.sqrt_sq ht.1
          have hns : normSq ![t, 0] = t ^ 2 := by
            unfold normSq dot; rw [Fin.sum_univ_two]; simp; ring
          have hlb := ball_lower_bound ![t, 0] hDfeas hα0
          rw [hvn, lBall_eq_sub_sq] at hlb
          have hub := sparseLoss_le_normSq ![t, 0] C (le_of_lt hα0)
          rw [hns] at hub
          linarith
      rw [intervalIntegral.integral_neg, integral_posPart_sq (by linarith) (by linarith)] at hle
      have hval : (1 - α / 2) ^ 3 / 3 = δ ^ 3 / 24 := by dsimp [α]; ring
      rw [hval] at hle; exact hle
    -- Term 2 (`x = ![0, t]`): identical bound `≥ -(δ ^ 3 / 24)`!
    have hterm2 : -(δ ^ 3 / 24) ≤ ∫ t in (0 : ℝ)..1,
        (sparseLoss (matVec W_orth ![0, t]) D α - sparseLoss (matVec W_orth ![0, t]) C α) := by
      have hle : ∫ t in (0 : ℝ)..1, (-(max 0 (t - α / 2)) ^ 2) ≤
          ∫ t in (0 : ℝ)..1, (sparseLoss (matVec W_orth ![0, t]) D α -
            sparseLoss (matVec W_orth ![0, t]) C α) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ (fun t ht => ?_)
        · exact (((continuous_const.max (continuous_id.sub continuous_const)).pow 2).neg).intervalIntegrable 0 1
        · exact ((hcontD.sub hcontC).comp
            (continuous_pi (fun i => by fin_cases i; exact continuous_const; exact continuous_id))).intervalIntegrable 0 1
        · rw [hmv_orth]
          have hvn : vecNorm ![0, t] = t := by
            unfold vecNorm normSq dot; rw [Fin.sum_univ_two]; simp; rw [← sq]; exact Real.sqrt_sq ht.1
          have hns : normSq ![0, t] = t ^ 2 := by
            unfold normSq dot; rw [Fin.sum_univ_two]; simp; ring
          have hlb := ball_lower_bound ![0, t] hDfeas hα0
          rw [hvn, lBall_eq_sub_sq] at hlb
          have hub := sparseLoss_le_normSq ![0, t] C (le_of_lt hα0)
          rw [hns] at hub
          linarith
      rw [intervalIntegral.integral_neg, integral_posPart_sq (by linarith) (by linarith)] at hle
      have hval : (1 - α / 2) ^ 3 / 3 = δ ^ 3 / 24 := by dsimp [α]; ring
      rw [hval] at hle; exact hle
    -- Term 3 (`(t, s) ∈ [0, 1]^2`): `f(![t,s]; D) - f(![t,s]; C) ≥ (1/2) (max 0 (t+s-99/70))^2 - (max 0 (t-r*))^2 - (max 0 (s-r*))^2`!
    have hterm3 : (41 / 70 : ℝ) ^ 4 / 24 - 2 / 3 * (1 - rstar) ^ 3 ≤
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          (sparseLoss (matVec W_orth ![t, s]) D α - sparseLoss (matVec W_orth ![t, s]) C α) := by
      let lb2 : ℝ → ℝ → ℝ := fun t s =>
        (1 / 2 : ℝ) * (max 0 (t + s - 99 / 70)) ^ 2 -
        (max 0 (t - rstar)) ^ 2 - (max 0 (s - rstar)) ^ 2
      have hlb2_cont : Continuous (fun p : ℝ × ℝ => lb2 p.1 p.2) := by
        dsimp [lb2]; fun_prop
      have hact_cont : Continuous (fun p : ℝ × ℝ =>
          sparseLoss (matVec W_orth ![p.1, p.2]) D α - sparseLoss (matVec W_orth ![p.1, p.2]) C α) := by
        refine (hcontD.sub hcontC).comp (continuous_pi ?_)
        intro i; fin_cases i
        · simpa using continuous_fst
        · simpa using continuous_snd
      have hmono2 : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, lb2 t s) ≤
          ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            (sparseLoss (matVec W_orth ![t, s]) D α - sparseLoss (matVec W_orth ![t, s]) C α) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := lb2) hlb2_cont 0 1).intervalIntegrable 0 1)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun t s : ℝ => sparseLoss (matVec W_orth ![t, s]) D α -
              sparseLoss (matVec W_orth ![t, s]) C α) hact_cont 0 1).intervalIntegrable 0 1)
          (fun t ht => ?_)
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((hlb2_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
          ((hact_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
          (fun s hs => ?_)
        rw [hmv_orth]
        have h1 := hD_2d t s ht.1 hs.1
        have h2 := hC_2d t s
        dsimp [lb2]; linarith
      -- Evaluate `∫_0^1 ∫_0^1 lb2 t s ds dt = (41/70)^4 / 24 - (2/3) * (1 - rstar)^3`!
      have heval : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, lb2 t s) =
          (41 / 70 : ℝ) ^ 4 / 24 - 2 / 3 * (1 - rstar) ^ 3 := by
        have hinner_eq : ∀ t : ℝ, (∫ s in (0 : ℝ)..1, lb2 t s) =
            (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, (max 0 (t + s - 99 / 70)) ^ 2) -
            (max 0 (t - rstar)) ^ 2 - (1 - rstar) ^ 3 / 3 := by
          intro t
          dsimp [lb2]
          have hc1 : Continuous (fun s : ℝ => (1 / 2 : ℝ) * (max 0 (t + s - 99 / 70)) ^ 2) := by fun_prop
          have hc2 : Continuous (fun _s : ℝ => (max 0 (t - rstar)) ^ 2) := continuous_const
          have hc12 : Continuous (fun s : ℝ => (1 / 2 : ℝ) * (max 0 (t + s - 99 / 70)) ^ 2 -
              (max 0 (t - rstar)) ^ 2) := hc1.sub hc2
          have hc3 : Continuous (fun s : ℝ => (max 0 (s - rstar)) ^ 2) := by fun_prop
          rw [intervalIntegral.integral_sub (hc12.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1),
            intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
            integral_posPart_sq hr0 hr1]
          simp [smul_eq_mul]
        simp_rw [hinner_eq]
        have hca : Continuous (fun t : ℝ => (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (max 0 (t + s - 99 / 70)) ^ 2) := by
          refine continuous_const.mul ?_
          have htri_cont : Continuous (fun p : ℝ × ℝ => (max 0 (p.1 + p.2 - 99 / 70)) ^ 2) := by fun_prop
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun t s : ℝ => (max 0 (t + s - 99 / 70)) ^ 2) htri_cont 0 1
        have hcb : Continuous (fun t : ℝ => (max 0 (t - rstar)) ^ 2) := by fun_prop
        have hcab : Continuous (fun t : ℝ =>
            (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, (max 0 (t + s - 99 / 70)) ^ 2) -
            (max 0 (t - rstar)) ^ 2) := hca.sub hcb
        have hcc : Continuous (fun _t : ℝ => (1 - rstar) ^ 3 / 3) := continuous_const
        rw [intervalIntegral.integral_sub (hcab.intervalIntegrable 0 1) (hcc.intervalIntegrable 0 1),
          intervalIntegral.integral_sub (hca.intervalIntegrable 0 1) (hcb.intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul, integral_diag_triangle,
          integral_posPart_sq hr0 hr1, intervalIntegral.integral_const]
        simp [smul_eq_mul]; ring
      linarith
    -- Step 4: Pure rational arithmetic closes `0 < popObj W_orth S α D - popObj W_orth S α C`!
    have hmain_gap : (1 / 30000 : ℝ) ≤ (41 / 70 : ℝ) ^ 4 / 24 - 2 / 3 * (1 - rstar) ^ 3 := by
      have h1mr : 1 - rstar ≤ 6 / 31 + 25 / 62000 := by dsimp [rstar, α]; linarith
      have h1mr_nn : 0 ≤ 1 - rstar := by linarith
      have hcube : (1 - rstar) ^ 3 ≤ (6 / 31 + 25 / 62000 : ℝ) ^ 3 :=
        pow_le_pow_left₀ h1mr_nn h1mr 3
      norm_num at hcube ⊢; linarith
    have hsolo_bd : S * (1 - S) * (δ ^ 3 / 12) ≤ (1 - S) ^ 2 / 1000000 := by
      have hδ2 : δ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by nlinarith
      have hδ3 : δ ^ 3 ≤ ((1 - S) / 100) * (1 / 1000 : ℝ) ^ 2 := by nlinarith
      have hS1S : S * (1 - S) ≤ 1 - S := by nlinarith
      have hstep : S * (1 - S) * (δ ^ 3 / 12) ≤ (1 - S) * (((1 - S) / 100 * (1 / 1000 : ℝ) ^ 2) / 12) := by
        apply mul_le_mul hS1S (by linarith) (by positivity) (by linarith)
      have hstep2 : (1 - S) * (((1 - S) / 100 * (1 / 1000 : ℝ) ^ 2) / 12) ≤ (1 - S) ^ 2 / 1000000 := by
        nlinarith [sq_nonneg (1 - S)]
      linarith
    have hpos : 0 < popObj W_orth S α D - popObj W_orth S α C := by
      rw [hdiff_eq, hterm0, mul_zero, zero_add]
      have h1S : 0 < (1 - S) ^ 2 := sq_pos_of_pos (by linarith)
      have hS1S : 0 < S * (1 - S) := mul_pos hS0 (by linarith)
      nlinarith
    linarith

/-- Direct affirmative answer to MAIS-O46 (Question 5.6 of MAIS-A4), completely kernel-checked! -/
theorem mais_o46_affirmative :
    ∃ (n m d : ℕ) (S α ε : ℝ) (W W' : Fin m → (Fin n → ℝ)),
      0 < S ∧ S < 1 ∧ 0 < α ∧ 0 < ε ∧ ε < 1 ∧
      UnitNormCols W ∧ UnitNormCols W' ∧
      coherence W < coherence W' ∧
      ¬ REC S W d α ε ∧ REC S W' d α ε := by
  have h := mais_o46_minimal_macroscopic (S := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨2, 2, 2, 1 / 2, 2 - min (1 / 1000) ((1 - 1 / 2 : ℝ) / 100), 1 / 25,
    W_orth, W_anti 2, by norm_num, by norm_num, h.2.2.1, by norm_num, by norm_num,
    h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

#print axioms mais_o46_affirmative
#print axioms mais_o46_minimal_macroscopic
#print axioms REC_antipodal_pair

/-! ## Section 9: Theorem 3 — Overparameterized Reversal for ALL `d ≥ 2` and ALL `S ∈ (0, 1)` -/

/-- First-order KKT optimality condition for an attained sparse code `a`:
1. For every `j`, `⟨y - D a, D_j⟩ ≤ α / 2`.
2. Whenever `a_j > 0`, `⟨y - D a, D_j⟩ = α / 2`. -/
lemma kkt_of_attained {n d : ℕ} {y : Fin n → ℝ} {D : Fin d → (Fin n → ℝ)} {α : ℝ}
    (hα : 0 < α) {a : Fin d → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (hopt : codeObj y D α a = sparseLoss y D α) :
    let r : Fin n → ℝ := fun k => y k - ∑ j : Fin d, D j k * a j
    (∀ j : Fin d, dot r (D j) ≤ α / 2) ∧ (∀ j : Fin d, 0 < a j → dot r (D j) = α / 2) := by
  intro r
  -- Helper: change in `codeObj` when replacing `a j` by `a j + t`
  have hshift : ∀ (j₀ : Fin d) (t : ℝ),
      codeObj y D α (fun j => if j = j₀ then a j + t else a j) - codeObj y D α a =
        t ^ 2 * normSq (D j₀) + 2 * t * (α / 2 - dot r (D j₀)) := by
    intro j₀ t
    let a' : Fin d → ℝ := fun j => if j = j₀ then a j + t else a j
    have hsum_a : ∑ j : Fin d, a' j = (∑ j : Fin d, a j) + t := by
      have : (fun j : Fin d => a' j) = (fun j : Fin d => a j + if j = j₀ then t else 0) := by
        ext j; dsimp [a']; split_ifs <;> ring
      rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀, if_pos (Finset.mem_univ j₀)]
    have hDa : ∀ k : Fin n, y k - ∑ j : Fin d, D j k * a' j = r k - t * D j₀ k := by
      intro k
      have : (fun j : Fin d => D j k * a' j) =
          (fun j : Fin d => D j k * a j + if j = j₀ then t * D j₀ k else 0) := by
        ext j; dsimp [a']; split_ifs with hj
        · subst hj; ring
        · ring
      rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀, if_pos (Finset.mem_univ j₀)]
      dsimp [r]; ring
    unfold codeObj
    have hDa_fun : (fun k : Fin n => y k - ∑ j : Fin d, D j k * a' j) =
        (fun k : Fin n => r k - t * D j₀ k) := funext hDa
    rw [hDa_fun, hsum_a]
    have hns : normSq (fun k => r k - t * D j₀ k) - normSq r =
        t ^ 2 * normSq (D j₀) - 2 * t * dot r (D j₀) := by
      unfold normSq dot
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    linarith
  have hle : ∀ j₀ : Fin d, dot r (D j₀) ≤ α / 2 := by
    intro j₀
    by_contra hgt
    push Not at hgt
    set t : ℝ := (dot r (D j₀) - α / 2) / (normSq (D j₀) + 1)
    have htpos : 0 < t := div_pos (by linarith) (by linarith [normSq_nonneg (D j₀)])
    let a' : Fin d → ℝ := fun j => if j = j₀ then a j + t else a j
    have ha' : ∀ j, 0 ≤ a' j := fun j => by
      dsimp [a']; split_ifs; linarith [ha0 j]; exact ha0 j
    have hopt_le : codeObj y D α a ≤ codeObj y D α a' := by
      rw [hopt]; exact sparseLoss_le_codeObj y D (le_of_lt hα) ha'
    have hdiff := hshift j₀ t
    have hneg : t ^ 2 * normSq (D j₀) + 2 * t * (α / 2 - dot r (D j₀)) < 0 := by
      have hmul : t * (normSq (D j₀) + 1) = dot r (D j₀) - α / 2 := by
        dsimp [t]; field_simp [ne_of_gt (by linarith [normSq_nonneg (D j₀)] : 0 < normSq (D j₀) + 1)]
      nlinarith [normSq_nonneg (D j₀)]
    linarith
  refine ⟨hle, ?_⟩
  intro j₀ haj₀
  refine le_antisymm (hle j₀) ?_
  by_contra hlt
  push Not at hlt
  set t : ℝ := min (a j₀) ((α / 2 - dot r (D j₀)) / (normSq (D j₀) + 1))
  have htpos : 0 < t := lt_min haj₀ (div_pos (by linarith) (by linarith [normSq_nonneg (D j₀)]))
  have htle1 : t ≤ a j₀ := min_le_left _ _
  have htle2 : t ≤ (α / 2 - dot r (D j₀)) / (normSq (D j₀) + 1) := min_le_right _ _
  let a' : Fin d → ℝ := fun j => if j = j₀ then a j + (-t) else a j
  have ha' : ∀ j, 0 ≤ a' j := fun j => by
    dsimp [a']; split_ifs with hj
    · subst hj; linarith
    · exact ha0 j
  have hopt_le : codeObj y D α a ≤ codeObj y D α a' := by
    rw [hopt]; exact sparseLoss_le_codeObj y D (le_of_lt hα) ha'
  have hdiff := hshift j₀ (-t)
  have hneg : (-t) ^ 2 * normSq (D j₀) + 2 * (-t) * (α / 2 - dot r (D j₀)) < 0 := by
    have h1 : t * (normSq (D j₀) + 1) ≤ α / 2 - dot r (D j₀) :=
      (le_div_iff₀ (by linarith [normSq_nonneg (D j₀)])).mp htle2
    nlinarith [normSq_nonneg (D j₀)]
  linarith

/-- Filter a 2D dictionary to keep only columns strictly in the open first quadrant `(0, ∞)^2`. -/
def filterPosQuad {d : ℕ} (D : Fin d → (Fin 2 → ℝ)) : Fin d → (Fin 2 → ℝ) :=
  fun j => if 0 < D j 0 ∧ 0 < D j 1 then D j else 0

lemma feasible_filterPosQuad {d : ℕ} {D : Fin d → (Fin 2 → ℝ)} (hD : FeasibleDict D) :
    FeasibleDict (filterPosQuad D) := fun j => by
  unfold filterPosQuad; split_ifs
  · exact hD j
  · simp [normSq, dot]

/-- **Quadrant Reduction Lemma at `α = 2`**: for any `D ∈ B_{2, d}` and any `y ∈ [0, 1]^2`,
columns outside the open first quadrant `(0, ∞)^2` are completely dead (`f_2(y; D) = f_2(y; D^+)`). -/
lemma sparseLoss_quadrant_reduction {d : ℕ} {D : Fin d → (Fin 2 → ℝ)} (hD : FeasibleDict D)
    {y : Fin 2 → ℝ} (hy0 : 0 ≤ y 0) (hy0' : y 0 ≤ 1) (hy1 : 0 ≤ y 1) (hy1' : y 1 ≤ 1) :
    sparseLoss y D 2 = sparseLoss y (filterPosQuad D) 2 := by
  apply le_antisymm
  · obtain ⟨a, ha0, _, haeq⟩ := sparseLoss_attained y (filterPosQuad D) (by norm_num : (0 : ℝ) < 2)
    let a' : Fin d → ℝ := fun j => if 0 < D j 0 ∧ 0 < D j 1 then a j else 0
    have ha'0 : ∀ j, 0 ≤ a' j := fun j => by dsimp [a']; split_ifs; exact ha0 j; exact le_refl 0
    have hDa_eq : ∀ k : Fin 2, ∑ j : Fin d, D j k * a' j = ∑ j : Fin d, filterPosQuad D j k * a j := by
      intro k; apply Finset.sum_congr rfl; intro j _
      unfold filterPosQuad; dsimp [a']; split_ifs <;> simp
    have hsum_le : ∑ j : Fin d, a' j ≤ ∑ j : Fin d, a j :=
      Finset.sum_le_sum (fun j _ => by dsimp [a']; split_ifs; exact le_refl _; exact ha0 j)
    have hco_le : codeObj y D 2 a' ≤ codeObj y (filterPosQuad D) 2 a := by
      unfold codeObj; simp_rw [hDa_eq]; linarith
    calc sparseLoss y D 2 ≤ codeObj y D 2 a' := sparseLoss_le_codeObj y D (by norm_num) ha'0
      _ ≤ codeObj y (filterPosQuad D) 2 a := hco_le
      _ = sparseLoss y (filterPosQuad D) 2 := haeq
  · obtain ⟨a, ha0, _, haeq⟩ := sparseLoss_attained y (filterPosQuad D) (by norm_num : (0 : ℝ) < 2)
    -- Replace `a` by `a'` supported on active quadrant columns (still optimal!)
    let a' : Fin d → ℝ := fun j => if 0 < D j 0 ∧ 0 < D j 1 then a j else 0
    have ha'0 : ∀ j, 0 ≤ a' j := fun j => by dsimp [a']; split_ifs; exact ha0 j; exact le_refl 0
    have hDa_eq : ∀ k : Fin 2, ∑ j : Fin d, filterPosQuad D j k * a' j =
        ∑ j : Fin d, filterPosQuad D j k * a j := by
      intro k; apply Finset.sum_congr rfl; intro j _
      unfold filterPosQuad; dsimp [a']; split_ifs <;> simp
    have hopt' : codeObj y (filterPosQuad D) 2 a' = sparseLoss y (filterPosQuad D) 2 := by
      apply le_antisymm
      · rw [← haeq]; unfold codeObj; simp_rw [hDa_eq]
        have : ∑ j : Fin d, a' j ≤ ∑ j : Fin d, a j :=
          Finset.sum_le_sum (fun j _ => by dsimp [a']; split_ifs; exact le_refl _; exact ha0 j)
        linarith
      · exact sparseLoss_le_codeObj y (filterPosQuad D) (by norm_num) ha'0
    obtain ⟨hkkt_le, hkkt_eq⟩ := kkt_of_attained (by norm_num : (0 : ℝ) < 2) ha'0 hopt'
    let r : Fin 2 → ℝ := fun k => y k - ∑ j : Fin d, filterPosQuad D j k * a' j
    have hcoord_le1 : ∀ j : Fin d, ∀ k : Fin 2, D j k ≤ 1 := fun j k => by
      have hsq : D j k * D j k ≤ 1 := le_trans
        (Finset.single_le_sum (f := fun i : Fin 2 => D j i * D j i)
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ k)) (hD j)
      nlinarith
    have hr0_le1 : r 0 ≤ 1 := by
      have hnn : 0 ≤ ∑ j : Fin d, filterPosQuad D j 0 * a' j :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (by unfold filterPosQuad; split_ifs; linarith; exact le_refl 0) (ha'0 j))
      dsimp [r]; linarith
    have hr1_le1 : r 1 ≤ 1 := by
      have hnn : 0 ≤ ∑ j : Fin d, filterPosQuad D j 1 * a' j :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (by unfold filterPosQuad; split_ifs; linarith; exact le_refl 0) (ha'0 j))
      dsimp [r]; linarith
    have hr0_ge0 : 0 ≤ r 0 := by
      by_contra hr0neg
      push Not at hr0neg
      have hall0 : ∀ j : Fin d, a' j = 0 := by
        intro j
        by_cases hj : 0 < D j 0 ∧ 0 < D j 1
        · by_contra hne
          have hpos : 0 < a' j := lt_of_le_of_ne (ha'0 j) (Ne.symm hne)
          have heq1 := hkkt_eq j hpos
          have hdot_lt : dot r (filterPosQuad D j) < 1 := by
            unfold dot filterPosQuad
            rw [if_pos hj, Fin.sum_univ_two]
            have h1 : r 0 * D j 0 < 0 := mul_neg_of_neg_of_pos hr0neg hj.1
            have h2 : r 1 * D j 1 ≤ 1 := by nlinarith [hcoord_le1 j 1, hj.2]
            linarith
          linarith
        · dsimp [a']; simp [hj]
      have : r 0 = y 0 := by dsimp [r]; simp [hall0]
      linarith
    have hr1_ge0 : 0 ≤ r 1 := by
      by_contra hr1neg
      push Not at hr1neg
      have hall0 : ∀ j : Fin d, a' j = 0 := by
        intro j
        by_cases hj : 0 < D j 0 ∧ 0 < D j 1
        · by_contra hne
          have hpos : 0 < a' j := lt_of_le_of_ne (ha'0 j) (Ne.symm hne)
          have heq1 := hkkt_eq j hpos
          have hdot_lt : dot r (filterPosQuad D j) < 1 := by
            unfold dot filterPosQuad
            rw [if_pos hj, Fin.sum_univ_two]
            have h1 : r 1 * D j 1 < 0 := mul_neg_of_neg_of_pos hr1neg hj.2
            have h2 : r 0 * D j 0 ≤ 1 := by nlinarith [hcoord_le1 j 0, hj.1]
            linarith
          linarith
        · dsimp [a']; simp [hj]
      have : r 1 = y 1 := by dsimp [r]; simp [hall0]
      linarith
    -- Check `r ∈ C_2(D)` for ALL `j : Fin d`!
    have hr_dual : ∀ j : Fin d, dot r (D j) ≤ 2 / 2 := by
      intro j
      by_cases hj : 0 < D j 0 ∧ 0 < D j 1
      · have := hkkt_le j; unfold filterPosQuad at this; rw [if_pos hj] at this; exact this
      · unfold dot; rw [Fin.sum_univ_two]
        by_cases h0 : D j 0 ≤ 0
        · have h1 : r 0 * D j 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0_ge0 h0
          have h2 : r 1 * D j 1 ≤ 1 := by
            by_cases h1p : 0 ≤ D j 1
            · nlinarith [hcoord_le1 j 1]
            · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr1_ge0 (le_of_not_ge h1p)]
          linarith
        · push Not at h0
          have h1 : D j 1 ≤ 0 := by
            by_contra h1p; push Not at h1p; exact hj ⟨h0, h1p⟩
          have h2 : r 1 * D j 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr1_ge0 h1
          have h3 : r 0 * D j 0 ≤ 1 := by nlinarith [hcoord_le1 j 0]
          linarith
    -- Exact identity: `codeObj y (filterPosQuad D) 2 a' = normSq y - normSq (y - r)`!
    have hcomp_eq : codeObj y (filterPosQuad D) 2 a' = normSq y - normSq (fun k => y k - r k) := by
      have hid := fenchel_identity y r (filterPosQuad D) 2 a'
      have hterm1 : normSq (fun k => (y k - ∑ j : Fin d, filterPosQuad D j k * a' j) - r k) = 0 := by
        have : (fun k => (y k - ∑ j : Fin d, filterPosQuad D j k * a' j) - r k) = 0 := by
          ext k; dsimp [r]; ring
        rw [this]; exact (normSq_eq_zero_iff 0).mpr rfl
      have hterm2 : ∑ j : Fin d, a' j * (2 / 2 - dot r (filterPosQuad D j)) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        by_cases h0 : a' j = 0
        · rw [h0, zero_mul]
        · have hpos : 0 < a' j := lt_of_le_of_ne (ha'0 j) (Ne.symm h0)
          rw [hkkt_eq j hpos]; ring
      rw [hterm1, hterm2] at hid; linarith
    rw [← hopt', hcomp_eq]
    exact fenchel_lower_bound y r D 2 hr_dual

/-- **Boundary-Cap Drop Lemma at `α = 2`**: dropping column `j₁` from `filterPosQuad D` when
`⟨D̂_{j₁}, e_0⟩ ≥ 1 - ε` (`0 < ε ≤ 1/8`) costs `0` for `y 0 < 1 - √(2ε)` and at most `32 ε` everywhere! -/
lemma drop_boundary_atom_pointwise {d : ℕ} {D : Fin d → (Fin 2 → ℝ)} (hD : FeasibleDict D)
    {j₁ : Fin d} {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hD1_ne : D j₁ ≠ 0) (halign : 1 - ε ≤ dot (unitDir (W_orth 0)) (unitDir (D j₁)))
    {y : Fin 2 → ℝ} (hy0 : 0 ≤ y 0) (hy0' : y 0 ≤ 1) (hy1 : 0 ≤ y 1) (hy1' : y 1 ≤ 1) :
    let Ddrop : Fin d → (Fin 2 → ℝ) := fun j => if j = j₁ then 0 else filterPosQuad D j
    sparseLoss y Ddrop 2 - sparseLoss y D 2 ≤
      if y 0 < 1 - Real.sqrt (2 * ε) then 0 else 32 * ε := by
  intro Ddrop
  rw [sparseLoss_quadrant_reduction hD hy0 hy0' hy1 hy1']
  by_cases hj1 : 0 < D j₁ 0 ∧ 0 < D j₁ 1
  · -- Extract `D j₁ 1 ≤ √(2ε)` from `halign`
    have hvn_pos : 0 < vecNorm (D j₁) := (vecNorm_pos_iff _).mpr hD1_ne
    have hdot0 : dot (unitDir (W_orth 0)) (unitDir (D j₁)) = D j₁ 0 / vecNorm (D j₁) := by
      rw [unitDir_of_unit (unitNormCols_W_orth 0)]
      unfold W_orth dot stdBasis unitDir; simp
    rw [hdot0, le_div_iff₀ hvn_pos] at halign
    have hns1 : D j₁ 0 ^ 2 + D j₁ 1 ^ 2 = normSq (D j₁) := by
      unfold normSq dot; rw [Fin.sum_univ_two]; ring
    have hsq1 : D j₁ 1 ^ 2 ≤ 2 * ε := by
      have h1 : (1 - ε) ^ 2 * normSq (D j₁) ≤ D j₁ 0 ^ 2 := by
        have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (vecNorm_nonneg _)) halign 2
        rw [mul_pow, vecNorm_sq] at hsq
        exact hsq
      have h2 : (2 * ε - ε ^ 2) * normSq (D j₁) ≤ 2 * ε := by
        nlinarith only [hD j₁, normSq_nonneg (D j₁), hε0, hε8]
      nlinarith only [h1, hns1, h2]
    have hD1_1_le : D j₁ 1 ≤ Real.sqrt (2 * ε) := by
      calc D j₁ 1 = Real.sqrt (D j₁ 1 ^ 2) := (Real.sqrt_sq (le_of_lt hj1.2)).symm
        _ ≤ Real.sqrt (2 * ε) := Real.sqrt_le_sqrt hsq1
    have hsqrt_le : Real.sqrt (2 * ε) ≤ 1 / 2 := by
      calc Real.sqrt (2 * ε) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by linarith)
        _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hD1_0_le1 : D j₁ 0 ≤ 1 := by
      nlinarith only [hD j₁, hns1, sq_nonneg (D j₁ 1)]
    -- Take attained code `a` for `filterPosQuad D`
    obtain ⟨a, ha0, _, haeq⟩ := sparseLoss_attained y (filterPosQuad D) (by norm_num : (0 : ℝ) < 2)
    obtain ⟨hkkt_le, hkkt_eq⟩ := kkt_of_attained (by norm_num : (0 : ℝ) < 2) ha0 haeq
    let r : Fin 2 → ℝ := fun k => y k - ∑ j : Fin d, filterPosQuad D j k * a j
    let adrop : Fin d → ℝ := fun j => if j = j₁ then 0 else a j
    have hadrop0 : ∀ j, 0 ≤ adrop j := fun j => by dsimp [adrop]; split_ifs; exact le_refl 0; exact ha0 j
    -- Compare `codeObj y Ddrop 2 adrop - codeObj y (filterPosQuad D) 2 a ≤ (a j₁)^2 * normSq (D j₁)`!
    have hDa_drop : ∀ k : Fin 2, y k - ∑ j : Fin d, Ddrop j k * adrop j = r k + a j₁ * D j₁ k := by
      intro k
      have : (fun j : Fin d => filterPosQuad D j k * a j) =
          (fun j : Fin d => Ddrop j k * adrop j + if j = j₁ then a j₁ * D j₁ k else 0) := by
        ext j; dsimp [Ddrop, adrop]; split_ifs with h
        · subst h; unfold filterPosQuad; rw [if_pos hj1]; ring
        · ring
      dsimp [r]
      rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₁, if_pos (Finset.mem_univ j₁)]
      ring
    have hsum_drop : ∑ j : Fin d, adrop j = (∑ j : Fin d, a j) - a j₁ := by
      have : (fun j : Fin d => a j) = (fun j : Fin d => adrop j + if j = j₁ then a j₁ else 0) := by
        ext j; dsimp [adrop]; split_ifs with h
        · subst h; ring
        · ring
      have := congrArg (Finset.sum Finset.univ) this
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₁, if_pos (Finset.mem_univ j₁)] at this
      linarith
    have hgap_le : sparseLoss y Ddrop 2 - sparseLoss y (filterPosQuad D) 2 ≤ (a j₁) ^ 2 := by
      have h1 : sparseLoss y Ddrop 2 ≤ codeObj y Ddrop 2 adrop :=
        sparseLoss_le_codeObj y Ddrop (by norm_num) hadrop0
      have hdiff : codeObj y Ddrop 2 adrop - codeObj y (filterPosQuad D) 2 a =
          (a j₁) ^ 2 * normSq (D j₁) + 2 * a j₁ * (dot r (D j₁) - 1) := by
        unfold codeObj
        have hDa_fun : (fun k : Fin 2 => y k - ∑ j : Fin d, Ddrop j k * adrop j) =
            (fun k : Fin 2 => r k + a j₁ * D j₁ k) := funext hDa_drop
        rw [hDa_fun, hsum_drop]
        have hns : normSq (fun k => r k + a j₁ * D j₁ k) - normSq r =
            (a j₁) ^ 2 * normSq (D j₁) + 2 * a j₁ * dot r (D j₁) := by
          unfold normSq dot
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
        change normSq (fun k => r k + a j₁ * D j₁ k) + 2 * ((∑ j, a j) - a j₁) -
            (normSq r + 2 * ∑ j, a j) = _
        linarith
      have hle1 : dot r (D j₁) ≤ 1 := by
        have h := hkkt_le j₁
        change dot r (filterPosQuad D j₁) ≤ 2 / 2 at h
        unfold filterPosQuad at h; rw [if_pos hj1] at h; linarith
      have hterm1 : (a j₁) ^ 2 * normSq (D j₁) ≤ (a j₁) ^ 2 := by
        nlinarith only [sq_nonneg (a j₁), hD j₁]
      have hterm2 : 2 * a j₁ * (dot r (D j₁) - 1) ≤ 0 := by nlinarith only [ha0 j₁, hle1]
      rw [← haeq]; linarith
    -- Now bound `a j₁`: if `a j₁ = 0` we're done; if `a j₁ > 0` use `dot r (D j₁) = 1`!
    by_cases ha1_0 : a j₁ = 0
    · rw [ha1_0] at hgap_le
      split_ifs <;> linarith
    · have ha1_pos : 0 < a j₁ := lt_of_le_of_ne (ha0 j₁) (Ne.symm ha1_0)
      have hdot_eq1 : dot r (D j₁) = 1 := by
        have h := hkkt_eq j₁ ha1_pos
        change dot r (filterPosQuad D j₁) = 2 / 2 at h
        unfold filterPosQuad at h; rw [if_pos hj1] at h; linarith
      have hr0_ub : r 0 ≤ y 0 - a j₁ * D j₁ 0 := by
        dsimp [r]
        have hsum_ge : a j₁ * D j₁ 0 ≤ ∑ j : Fin d, filterPosQuad D j 0 * a j := by
          have hle := Finset.single_le_sum (f := fun j : Fin d => filterPosQuad D j 0 * a j)
            (fun j _ => mul_nonneg (by unfold filterPosQuad; split_ifs; linarith; exact le_refl 0) (ha0 j))
            (Finset.mem_univ j₁)
          have hfj : filterPosQuad D j₁ 0 = D j₁ 0 := by unfold filterPosQuad; rw [if_pos hj1]
          rw [hfj] at hle; linarith
        linarith
      have hr1_ub : r 1 ≤ 1 := by
        dsimp [r]
        have hnn : 0 ≤ ∑ j : Fin d, filterPosQuad D j 1 * a j :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (by unfold filterPosQuad; split_ifs; linarith; exact le_refl 0) (ha0 j))
        linarith
      have hdot_ub : 1 ≤ (y 0 - a j₁ * D j₁ 0) * D j₁ 0 + D j₁ 1 := by
        unfold dot at hdot_eq1; rw [Fin.sum_univ_two] at hdot_eq1
        have h1 : r 0 * D j₁ 0 ≤ (y 0 - a j₁ * D j₁ 0) * D j₁ 0 :=
          mul_le_mul_of_nonneg_right hr0_ub (le_of_lt hj1.1)
        have h2 : r 1 * D j₁ 1 ≤ 1 * D j₁ 1 :=
          mul_le_mul_of_nonneg_right hr1_ub (le_of_lt hj1.2)
        linarith
      have ha1D2 : 0 ≤ a j₁ * D j₁ 0 * D j₁ 0 :=
        mul_nonneg (mul_nonneg (le_of_lt ha1_pos) (le_of_lt hj1.1)) (le_of_lt hj1.1)
      have hy0_ge : 1 - Real.sqrt (2 * ε) ≤ y 0 := by
        have h1 : 1 ≤ y 0 * D j₁ 0 + D j₁ 1 := by linarith only [hdot_ub, ha1D2]
        have h2 : y 0 * D j₁ 0 ≤ y 0 := by nlinarith only [hy0, hD1_0_le1]
        linarith only [h1, h2, hD1_1_le]
      rw [if_neg (not_lt.mpr hy0_ge)]
      have hD1_0_ge : 1 / 2 ≤ D j₁ 0 := by
        have h1 : 1 ≤ D j₁ 0 + D j₁ 1 := by nlinarith only [hdot_ub, ha1D2, hy0', hj1.1]
        linarith only [h1, hD1_1_le, hsqrt_le]
      have ha1_bd : a j₁ * (D j₁ 0) ^ 2 ≤ Real.sqrt (2 * ε) := by
        have h1 : 1 ≤ (1 - a j₁ * D j₁ 0) * D j₁ 0 + D j₁ 1 := by nlinarith only [hdot_ub, hy0', hj1.1]
        nlinarith only [h1, hD1_0_le1, hD1_1_le]
      have ha1_le : a j₁ ≤ 4 * Real.sqrt (2 * ε) := by
        have hsq_ge : (1 / 4 : ℝ) ≤ (D j₁ 0) ^ 2 := by nlinarith only [hD1_0_ge]
        nlinarith only [ha1_bd, hsq_ge, ha0 j₁]
      have ha1_sq : (a j₁) ^ 2 ≤ 32 * ε := by
        have h1 : (a j₁) ^ 2 ≤ (4 * Real.sqrt (2 * ε)) ^ 2 :=
          pow_le_pow_left₀ (ha0 j₁) ha1_le 2
        rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
        linarith only [h1]
      linarith only [hgap_le, ha1_sq]
  · -- `D_pos j₁ = 0`, so `Ddrop = filterPosQuad D`!
    have heq : Ddrop = filterPosQuad D := by
      ext j k; dsimp [Ddrop]; split_ifs with h
      · subst h; unfold filterPosQuad; rw [if_neg hj1]
      · rfl
    rw [heq, sub_self]
    split_ifs <;> linarith

set_option maxHeartbeats 400000 in
/-- **Rational-Slope Pigeonhole Gap Lemma at `α = 2`**: given any `Ddrop` with `Ddrop j₁ = 0`,
there exists a unit vector `v_new ∈ ℝ²` such that inserting `v_new` at slot `j₁` decreases
`∫_0^1 ∫_0^1 f_2(![t, s]; ·) ds dt` by at least `1 / (256 * (24 * d)^8)`. -/
lemma pigeonhole_gap_gain {d : ℕ} (hd : 2 ≤ d) {Ddrop : Fin d → (Fin 2 → ℝ)}
    (hDfeas : FeasibleDict Ddrop) {j₁ : Fin d} (hj1 : Ddrop j₁ = 0)
    (hpos_quad : ∀ j : Fin d, Ddrop j = 0 ∨ (0 < Ddrop j 0 ∧ 0 < Ddrop j 1)) :
    ∃ v : Fin 2 → ℝ, normSq v = 1 ∧
      let Dnew : Fin d → (Fin 2 → ℝ) := fun j => if j = j₁ then v else Ddrop j
      (1 : ℝ) / (256 * (24 * (d : ℝ)) ^ 8) ≤
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set w : ℝ := 1 / (2 * (d : ℝ))
  have hw_pos : 0 < w := div_pos zero_lt_one (by linarith)
  -- For each `j ≠ j₁`, map `j` to the bin `k ∈ Fin d` containing `Ddrop j 1 / Ddrop j 0` if it falls in `[1/2, 1]`.
  let bin : { j : Fin d // j ≠ j₁ } → Fin d := fun ⟨j, _⟩ =>
    if h : 0 < Ddrop j 0 ∧ 1 / 2 ≤ Ddrop j 1 / Ddrop j 0 ∧ Ddrop j 1 / Ddrop j 0 ≤ 1 then
      let idx : ℕ := min (d - 1) (Nat.floor ((Ddrop j 1 / Ddrop j 0 - 1 / 2) / w))
      ⟨idx, by omega⟩
    else ⟨0, by omega⟩
  -- Since `card {j // j ≠ j₁} = d - 1 < d = card (Fin d)`, `bin` is NOT surjective!
  have hnot_surj : ¬ Function.Surjective bin := by
    intro hsurj
    have hle := Fintype.card_le_of_surjective bin hsurj
    have hcard : Fintype.card { j : Fin d // j ≠ j₁ } = d - 1 := by
      simp [Fintype.card_subtype_compl]
    rw [Fintype.card_fin, hcard] at hle
    omega
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨k₀, hk₀⟩ := hnot_surj
  -- Midpoint slope `m := 1/2 + (k₀ + 1/2) * w ∈ (1/2, 1)`
  set m : ℝ := 1 / 2 + ((k₀ : ℝ) + 1 / 2) * w
  have hm_lo : 1 / 2 < m := by
    have hk0 : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg _
    dsimp [m]; nlinarith
  have hm_hi : m < 1 := by
    have hk_le : (k₀ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast k₀.isLt
    have hdw : (d : ℝ) * w = 1 / 2 := by dsimp [w]; field_simp [ne_of_gt hd_pos]
    dsimp [m]; nlinarith
  -- Every nonzero `Ddrop j` has slope `q = Ddrop j 1 / Ddrop j 0` at distance `≥ w / 2` from `m`!
  have hslope_sep : ∀ j : Fin d, 0 < Ddrop j 0 → w / 2 ≤ |Ddrop j 1 / Ddrop j 0 - m| := by
    intro j hj0
    have hjne : j ≠ j₁ := fun heq => by rw [heq, hj1] at hj0; simp at hj0
    set q : ℝ := Ddrop j 1 / Ddrop j 0
    by_cases hq : 1 / 2 ≤ q ∧ q ≤ 1
    · -- Since `bin ⟨j, hjne⟩ ≠ k₀`, `q` is not in bin `k₀`!
      have hbin_ne : bin ⟨j, hjne⟩ ≠ k₀ := hk₀ ⟨j, hjne⟩
      have hcond : 0 < Ddrop j 0 ∧ 1 / 2 ≤ q ∧ q ≤ 1 := ⟨hj0, hq.1, hq.2⟩
      have hidx_ne : min (d - 1) (Nat.floor ((q - 1 / 2) / w)) ≠ k₀.val := by
        intro heq
        have hcond' : 0 < Ddrop j 0 ∧ 1 / 2 ≤ Ddrop j 1 / Ddrop j 0 ∧ Ddrop j 1 / Ddrop j 0 ≤ 1 := hcond
        have hbin_val : (bin ⟨j, hjne⟩).val = min (d - 1) (Nat.floor ((q - 1 / 2) / w)) := by
          dsimp only [bin]
          rw [dif_pos hcond']
        exact hbin_ne (Fin.ext (hbin_val.trans heq))
      set z : ℝ := (q - 1 / 2) / w
      have hz0 : 0 ≤ z := div_nonneg (by linarith [hq.1]) (le_of_lt hw_pos)
      have hq_eq : q - m = (z - ((k₀ : ℝ) + 1 / 2)) * w := by
        dsimp [m, z]; field_simp [ne_of_gt hw_pos]; ring
      -- Prove `1 / 2 ≤ |z - (k₀ + 1 / 2)|`!
      have hz_sep : (1 / 2 : ℝ) ≤ |z - ((k₀ : ℝ) + 1 / 2)| := by
        by_cases hfl : Nat.floor z < k₀.val
        · have hfl_le : (Nat.floor z : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hfl
          have hz_lt : z < (Nat.floor z : ℝ) + 1 := Nat.lt_floor_add_one z
          rw [abs_of_neg (by linarith)]; linarith
        · push Not at hfl
          by_cases hfl_eq : Nat.floor z = k₀.val
          · -- Then `Nat.floor z = k₀ < d`, so `Nat.floor z ≤ d - 1`, hence `min (d-1) (floor z) = k₀`, contradiction!
            have : min (d - 1) (Nat.floor z) = k₀.val := by
              rw [hfl_eq]; exact min_eq_right (by omega)
            exact absurd this hidx_ne
          · have hfl_gt : k₀.val + 1 ≤ Nat.floor z := by omega
            have hfl_r : (k₀ : ℝ) + 1 ≤ (Nat.floor z : ℝ) := by exact_mod_cast hfl_gt
            have hle_z : (Nat.floor z : ℝ) ≤ z := Nat.floor_le hz0
            rw [abs_of_nonneg (by linarith)]; linarith
      rw [hq_eq, abs_mul, abs_of_pos hw_pos]
      nlinarith
    · -- `q < 1/2` or `q > 1`; since `m ∈ [1/2 + w/2, 1 - w/2]`, `|q - m| ≥ w/2`!
      have hm_lo2 : 1 / 2 + w / 2 ≤ m := by
        have hk0 : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg _
        dsimp [m]; nlinarith
      have hm_hi2 : m + w / 2 ≤ 1 := by
        have hk_le : (k₀ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast k₀.isLt
        have hdw : (d : ℝ) * w = 1 / 2 := by dsimp [w]; field_simp [ne_of_gt hd_pos]
        dsimp [m]; nlinarith
      rw [not_and_or] at hq
      rcases hq with hlt | hgt
      · push Not at hlt; rw [abs_of_neg (by linarith)]; linarith
      · push Not at hgt; rw [abs_of_nonneg (by linarith)]; linarith
  -- Construct the unit vector `v = (1, m) / √(1 + m^2)`!
  set s0 : ℝ := Real.sqrt (1 + m ^ 2)
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  have hs0_sq : s0 ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  let v : Fin 2 → ℝ := ![1 / s0, m / s0]
  have hv_unit : normSq v = 1 := by
    unfold normSq dot v; rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (1 / s0) * (1 / s0) + (m / s0) * (m / s0) = (1 + m ^ 2) / s0 ^ 2 := by ring
    rw [this, hs0_sq, div_self (by positivity)]
  -- Set `η = 1 / (24 * d) = w / 12` and show `dot v (Ddrop j) ≤ 1 - η^2` for ALL `j`!
  set η : ℝ := 1 / (24 * (d : ℝ))
  have hη_pos : 0 < η := div_pos zero_lt_one (by linarith)
  have hη_eq : η = w / 12 := by dsimp [η, w]; ring
  have hη_le : η ≤ 1 / 48 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [η]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hdot_le : ∀ j : Fin d, dot v (Ddrop j) ≤ 1 - η ^ 2 := by
    intro j
    rcases hpos_quad j with h0 | ⟨hj0, hj1p⟩
    · have h1m : 0 ≤ 1 - η ^ 2 := by nlinarith only [hη_le, hη_pos]
      rw [h0]; unfold dot; simpa using h1m
    · set a : ℝ := Ddrop j 0
      set b : ℝ := Ddrop j 1
      have hns : a ^ 2 + b ^ 2 ≤ 1 := by
        have := hDfeas j; unfold normSq dot at this; rw [Fin.sum_univ_two] at this; nlinarith only [this]
      -- Lagrange identity: `(a + m b)^2 + (b - m a)^2 = (1 + m^2) (a^2 + b^2)`
      have hsep := hslope_sep j hj0
      have hba : (b - m * a) ^ 2 ≥ (w / 6) ^ 2 * (a ^ 2 + b ^ 2) := by
        set q : ℝ := b / a
        have hb_eq : b = q * a := by dsimp [q]; field_simp [ne_of_gt hj0]
        have hqm : w / 2 ≤ |q - m| := hsep
        have hratio : (w / 6) ^ 2 * (1 + q ^ 2) ≤ (q - m) ^ 2 := by
          have hw_le : w ≤ 1 / 4 := by
            have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            dsimp [w]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          by_cases hq2 : q ≤ 2
          · have hq0 : 0 ≤ q := div_nonneg (le_of_lt hj1p) (le_of_lt hj0)
            have h1q : 1 + q ^ 2 ≤ 5 := by nlinarith only [hq0, hq2]
            have hsq : (w / 2) ^ 2 ≤ (q - m) ^ 2 := by
              have := sq_abs (q - m); nlinarith only [this, hqm, hw_pos, abs_nonneg (q - m)]
            nlinarith only [h1q, hsq, hw_pos]
          · push Not at hq2
            have hqm_ge : q / 2 ≤ q - m := by linarith only [hq2, hm_hi]
            have h1q : 1 + q ^ 2 ≤ 2 * q ^ 2 := by nlinarith only [hq2]
            have hsq1 : (q / 2) ^ 2 ≤ (q - m) ^ 2 := by nlinarith only [hqm_ge, hq2]
            have hw2 : (w / 6) ^ 2 ≤ 1 / 8 := by nlinarith only [hw_pos, hw_le]
            nlinarith only [h1q, hsq1, hw2, sq_nonneg q]
        have h1 : (b - m * a) ^ 2 = (q - m) ^ 2 * a ^ 2 := by rw [hb_eq]; ring
        have h2 : a ^ 2 + b ^ 2 = (1 + q ^ 2) * a ^ 2 := by rw [hb_eq]; ring
        rw [h1, h2]; nlinarith only [hratio, sq_nonneg a]
      -- Now `(dot v (Ddrop j))^2 = (a + m b)^2 / (1 + m^2) ≤ (1 - (w/6)^2 / 2) ≤ (1 - η^2)^2`!
      have hdv : dot v (Ddrop j) = (a + m * b) / s0 := by
        unfold dot v; rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hdv_nn : 0 ≤ dot v (Ddrop j) := by
        rw [hdv]; exact div_nonneg (by nlinarith only [hj0, hj1p, hm_lo]) (le_of_lt hs0_pos)
      have hdv_sq : (dot v (Ddrop j)) ^ 2 ≤ (1 - η ^ 2) ^ 2 := by
        rw [hdv, div_pow, hs0_sq, div_le_iff₀ (by positivity)]
        have hlag : (a + m * b) ^ 2 = (1 + m ^ 2) * (a ^ 2 + b ^ 2) - (b - m * a) ^ 2 := by ring
        have hm2 : 1 + m ^ 2 ≤ 2 := by nlinarith only [hm_lo, hm_hi]
        have hw_η : (w / 6) ^ 2 = 4 * η ^ 2 := by rw [hη_eq]; ring
        have hstep1 : (a + m * b) ^ 2 ≤ (1 + m ^ 2 - 4 * η ^ 2) * (a ^ 2 + b ^ 2) := by
          nlinarith only [hlag, hba, hw_η]
        have hstep2 : (1 + m ^ 2 - 4 * η ^ 2) * (a ^ 2 + b ^ 2) ≤ 1 + m ^ 2 - 4 * η ^ 2 := by
          have hpos_coef : 0 ≤ 1 + m ^ 2 - 4 * η ^ 2 := by nlinarith only [hη_le, hη_pos, sq_nonneg m]
          nlinarith only [hpos_coef, hns]
        have hstep3 : 1 + m ^ 2 - 4 * η ^ 2 ≤ (1 - η ^ 2) ^ 2 * (1 + m ^ 2) := by
          have hid : (1 - η ^ 2) ^ 2 * (1 + m ^ 2) - (1 + m ^ 2 - 4 * η ^ 2) =
              η ^ 2 * (2 * (2 - (1 + m ^ 2)) + η ^ 2 * (1 + m ^ 2)) := by ring
          have hnn : 0 ≤ η ^ 2 * (2 * (2 - (1 + m ^ 2)) + η ^ 2 * (1 + m ^ 2)) :=
            mul_nonneg (sq_nonneg η) (by nlinarith only [hm2, sq_nonneg η, sq_nonneg m])
          linarith only [hid, hnn]
        linarith only [hstep1, hstep2, hstep3]
      have h1m : 0 ≤ 1 - η ^ 2 := by nlinarith only [hη_le, hη_pos]
      nlinarith only [hdv_sq, hdv_nn, h1m]
  -- Construct the axis-aligned square box `Q = [y0 - ρ, y0 + ρ] × [y1 - ρ, y1 + ρ] ⊆ [0, 1]^2`!
  let Dnew : Fin d → (Fin 2 → ℝ) := fun j => if j = j₁ then v else Ddrop j
  refine ⟨v, hv_unit, ?_⟩
  set y0 : ℝ := (1 + η ^ 2 / 2) * (1 / s0)
  set y1 : ℝ := (1 + η ^ 2 / 2) * (m / s0)
  set ρ : ℝ := η ^ 2 / 8
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hs0_lo : 11 / 10 ≤ s0 := by
    have : (11 / 10 : ℝ) ^ 2 ≤ 1 + m ^ 2 := by nlinarith
    calc (11 / 10 : ℝ) = Real.sqrt ((11 / 10) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ s0 := Real.sqrt_le_sqrt this
  have hs0_hi : s0 ≤ 3 / 2 := by
    have : 1 + m ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
    calc s0 ≤ Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_le_sqrt this
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  have hy0_lo : 1 / 2 ≤ y0 := by
    dsimp [y0]; rw [← mul_div_assoc, mul_one, le_div_iff₀ hs0_pos]; nlinarith only [hs0_hi, sq_nonneg η]
  have hy0_hi : y0 ≤ 19 / 20 := by
    dsimp [y0]; rw [← mul_div_assoc, mul_one, div_le_iff₀ hs0_pos]; nlinarith only [hs0_lo, hη_le, hη_pos]
  have hy1_lo : 1 / 4 ≤ y1 := by
    dsimp [y1]; rw [← mul_div_assoc, le_div_iff₀ hs0_pos]; nlinarith only [hs0_hi, hm_lo, sq_nonneg η]
  have hy1_hi : y1 ≤ 19 / 20 := by
    dsimp [y1]; rw [← mul_div_assoc, div_le_iff₀ hs0_pos]; nlinarith only [hs0_lo, hm_hi, hη_le, hη_pos]
  have hQ0_lo : 0 ≤ y0 - ρ := by dsimp [ρ]; nlinarith only [hy0_lo, hη_le, hη_pos]
  have hQ0_hi : y0 + ρ ≤ 1 := by dsimp [ρ]; nlinarith only [hy0_hi, hη_le, hη_pos]
  have hQ1_lo : 0 ≤ y1 - ρ := by dsimp [ρ]; nlinarith only [hy1_lo, hη_le, hη_pos]
  have hQ1_hi : y1 + ρ ≤ 1 := by dsimp [ρ]; nlinarith only [hy1_hi, hη_le, hη_pos]
  -- Pointwise nonnegativity everywhere: adding `v` at a zero slot never increases `sparseLoss`!
  have hdiff_nn : ∀ t s : ℝ, 0 ≤ sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2 := by
    intro t s
    obtain ⟨a, ha0, _, haeq⟩ := sparseLoss_attained ![t, s] Ddrop (by norm_num : (0 : ℝ) < 2)
    let a' : Fin d → ℝ := fun j => if j = j₁ then 0 else a j
    have ha'0 : ∀ j, 0 ≤ a' j := fun j => by dsimp [a']; split_ifs; exact le_refl 0; exact ha0 j
    have hDa : ∀ k : Fin 2, ∑ j : Fin d, Dnew j k * a' j = ∑ j : Fin d, Ddrop j k * a j := by
      intro k; apply Finset.sum_congr rfl; intro j _
      dsimp [Dnew, a']; split_ifs with h
      · subst h; rw [hj1]; simp
      · rfl
    have hsum : ∑ j : Fin d, a' j ≤ ∑ j : Fin d, a j :=
      Finset.sum_le_sum (fun j _ => by dsimp [a']; split_ifs; exact ha0 j; exact le_refl _)
    have hle : sparseLoss ![t, s] Dnew 2 ≤ sparseLoss ![t, s] Ddrop 2 := by
      rw [← haeq]
      calc sparseLoss ![t, s] Dnew 2 ≤ codeObj ![t, s] Dnew 2 a' :=
            sparseLoss_le_codeObj ![t, s] Dnew (by norm_num : (0 : ℝ) ≤ 2) ha'0
        _ ≤ codeObj ![t, s] Ddrop 2 a := by unfold codeObj; simp_rw [hDa]; linarith
    linarith
  -- On `Q`, `sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2 ≥ η^4 / 16`!
  have hQ_gap : ∀ t ∈ Set.Icc (y0 - ρ) (y0 + ρ), ∀ s ∈ Set.Icc (y1 - ρ) (y1 + ρ),
      η ^ 4 / 16 ≤ sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2 := by
    intro t ht s hs
    have hdt : |t - y0| ≤ ρ := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hds : |s - y1| ≤ ρ := abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hpert : ∀ u : Fin 2 → ℝ, normSq u ≤ 1 →
        |(t - y0) * u 0 + (s - y1) * u 1| ≤ 2 * ρ := by
      intro u hu
      have hu0 : |u 0| ≤ 1 := by
        have h0sq : u 0 * u 0 ≤ 1 := le_trans (Finset.single_le_sum (f := fun i : Fin 2 => u i * u i)
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ 0)) hu
        nlinarith only [h0sq, sq_abs (u 0), abs_nonneg (u 0)]
      have hu1 : |u 1| ≤ 1 := by
        have h1sq : u 1 * u 1 ≤ 1 := le_trans (Finset.single_le_sum (f := fun i : Fin 2 => u i * u i)
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ 1)) hu
        nlinarith only [h1sq, sq_abs (u 1), abs_nonneg (u 1)]
      calc |(t - y0) * u 0 + (s - y1) * u 1|
          ≤ |(t - y0) * u 0| + |(s - y1) * u 1| := abs_add_le _ _
        _ = |t - y0| * |u 0| + |s - y1| * |u 1| := by rw [abs_mul, abs_mul]
        _ ≤ ρ * 1 + ρ * 1 := add_le_add (mul_le_mul hdt hu0 (abs_nonneg _) (le_of_lt hρ_pos))
              (mul_le_mul hds hu1 (abs_nonneg _) (le_of_lt hρ_pos))
        _ = 2 * ρ := by ring
    -- Lower bound: `![t, s] ∈ C_2(Ddrop)`, so `sparseLoss ![t, s] Ddrop 2 ≥ normSq ![t, s]`!
    have hdrop_ge : normSq ![t, s] ≤ sparseLoss ![t, s] Ddrop 2 := by
      have hu : ∀ j : Fin d, dot ![t, s] (Ddrop j) ≤ 2 / 2 := by
        intro j
        have hdot_y : dot ![y0, y1] (Ddrop j) = (1 + η ^ 2 / 2) * dot v (Ddrop j) := by
          have hv0 : v 0 = 1 / s0 := rfl
          have hv1 : v 1 = m / s0 := rfl
          unfold dot; rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv0, hv1]; dsimp only [y0, y1]; ring
        have hdot_diff : dot ![t, s] (Ddrop j) - dot ![y0, y1] (Ddrop j) =
            (t - y0) * Ddrop j 0 + (s - y1) * Ddrop j 1 := by
          unfold dot; rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have h1 := hdot_le j
        have h2 := (abs_le.mp (hpert (Ddrop j) (hDfeas j))).2
        dsimp [ρ] at h2
        nlinarith [sq_nonneg η]
      have hlb := fenchel_lower_bound ![t, s] ![t, s] Ddrop 2 hu
      have hz : normSq (fun k => ![t, s] k - ![t, s] k) = 0 := by simp [normSq, dot]
      rw [hz, sub_zero] at hlb; exact hlb
    -- Upper bound: 1-sparse code `a_{j₁} = η^2 / 4` on `v`!
    have hnew_le : sparseLoss ![t, s] Dnew 2 ≤ normSq ![t, s] - η ^ 4 / 16 := by
      let a : Fin d → ℝ := fun j => if j = j₁ then η ^ 2 / 4 else 0
      have ha0 : ∀ j, 0 ≤ a j := fun j => by dsimp [a]; split_ifs; positivity; exact le_refl 0
      have hdot_v : 1 + η ^ 2 / 4 ≤ dot ![t, s] v := by
        have hdot_yv : dot ![y0, y1] v = 1 + η ^ 2 / 2 := by
          have : ![y0, y1] = fun k => (1 + η ^ 2 / 2) * v k := by
            ext k; fin_cases k <;> rfl
          rw [this, dot_smul_left]; change (1 + η ^ 2 / 2) * normSq v = 1 + η ^ 2 / 2
          rw [hv_unit, mul_one]
        have hdiff : dot ![t, s] v - dot ![y0, y1] v = (t - y0) * v 0 + (s - y1) * v 1 := by
          unfold dot; rw [Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have h2 := (abs_le.mp (hpert v (le_of_eq hv_unit))).1
        dsimp [ρ] at h2
        linarith
      have hDa : ∀ k : Fin 2, ∑ j : Fin d, Dnew j k * a j = (η ^ 2 / 4) * v k := by
        intro k
        have : (fun j : Fin d => Dnew j k * a j) =
            (fun j : Fin d => if j = j₁ then (η ^ 2 / 4) * v k else 0) := by
          ext j; dsimp [Dnew, a]; split_ifs with h
          · subst h; ring
          · ring
        rw [this, Finset.sum_ite_eq' Finset.univ j₁, if_pos (Finset.mem_univ j₁)]
      have hsum_a : ∑ j : Fin d, a j = η ^ 2 / 4 := by
        change ∑ j : Fin d, (if j = j₁ then η ^ 2 / 4 else 0) = η ^ 2 / 4
        rw [Finset.sum_ite_eq' Finset.univ j₁, if_pos (Finset.mem_univ j₁)]
      have hco : codeObj ![t, s] Dnew 2 a =
          normSq ![t, s] - 2 * (η ^ 2 / 4) * (dot ![t, s] v - 1) + (η ^ 2 / 4) ^ 2 * normSq v := by
        unfold codeObj
        have hDa_fun : (fun k : Fin 2 => ![t, s] k - ∑ j : Fin d, Dnew j k * a j) =
            (fun k : Fin 2 => ![t, s] k - (η ^ 2 / 4) * v k) := funext (fun k => by rw [hDa k])
        rw [hDa_fun, hsum_a]
        have hexp : normSq (fun k => ![t, s] k - (η ^ 2 / 4) * v k) =
            normSq ![t, s] - 2 * (η ^ 2 / 4) * dot ![t, s] v + (η ^ 2 / 4) ^ 2 * normSq v := by
          unfold normSq dot
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
        linarith
      have hle := sparseLoss_le_codeObj ![t, s] Dnew (by norm_num : (0 : ℝ) ≤ 2) ha0
      rw [hco, hv_unit] at hle
      nlinarith only [hle, hdot_v, sq_nonneg η]
    linarith only [hdrop_ge, hnew_le]
  -- Integrate `≥ η^4 / 16` over the sub-rectangle `Q ⊆ [0, 1]^2`!
  let g : ℝ → ℝ → ℝ := fun t s => sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2
  have hg_cont : Continuous (Function.uncurry g) := by
    have hpair : Continuous (fun p : ℝ × ℝ => ![p.1, p.2]) :=
      continuous_pi (fun i => by fin_cases i; simpa using continuous_fst; simpa using continuous_snd)
    exact ((sparseLoss_continuous Ddrop (by norm_num : (0 : ℝ) < 2)).comp hpair).sub
      ((sparseLoss_continuous Dnew (by norm_num : (0 : ℝ) < 2)).comp hpair)
  have hinner_ge : ∀ t ∈ Set.Icc (y0 - ρ) (y0 + ρ),
      (2 * ρ) * (η ^ 4 / 16) ≤ ∫ s in (0 : ℝ)..1, g t s := by
    intro t ht
    have hpair_t : Continuous (fun s : ℝ => ![t, s]) :=
      continuous_pi (fun i => by fin_cases i; exact continuous_const; exact continuous_id)
    have hgt_cont : Continuous (g t) :=
      ((sparseLoss_continuous Ddrop (by norm_num : (0 : ℝ) < 2)).comp hpair_t).sub
        ((sparseLoss_continuous Dnew (by norm_num : (0 : ℝ) < 2)).comp hpair_t)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hgt_cont.intervalIntegrable (μ := volume) 0 (y1 - ρ))
      (hgt_cont.intervalIntegrable (μ := volume) (y1 - ρ) (y1 + ρ))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hgt_cont.intervalIntegrable (μ := volume) 0 (y1 + ρ))
      (hgt_cont.intervalIntegrable (μ := volume) (y1 + ρ) 1)
    have hp1 : 0 ≤ ∫ s in (0 : ℝ)..(y1 - ρ), g t s :=
      intervalIntegral.integral_nonneg hQ1_lo (fun s _ => hdiff_nn t s)
    have hp3 : 0 ≤ ∫ s in (y1 + ρ)..1, g t s :=
      intervalIntegral.integral_nonneg hQ1_hi (fun s _ => hdiff_nn t s)
    have hp2 : (2 * ρ) * (η ^ 4 / 16) ≤ ∫ s in (y1 - ρ)..(y1 + ρ), g t s := by
      have hle : (∫ _s in (y1 - ρ)..(y1 + ρ), (η ^ 4 / 16)) ≤ ∫ s in (y1 - ρ)..(y1 + ρ), g t s :=
        intervalIntegral.integral_mono_on (by linarith)
          ((continuous_const : Continuous (fun _ : ℝ => η ^ 4 / 16)).intervalIntegrable _ _)
          (hgt_cont.intervalIntegrable _ _) (fun s hs => hQ_gap t ht s hs)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    linarith
  have hout_cont : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..1, g t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 1
  have hout_nn : ∀ t : ℝ, 0 ≤ ∫ s in (0 : ℝ)..1, g t s := fun t =>
    intervalIntegral.integral_nonneg (by norm_num) (fun s _ => hdiff_nn t s)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hout_cont.intervalIntegrable (μ := volume) 0 (y0 - ρ))
    (hout_cont.intervalIntegrable (μ := volume) (y0 - ρ) (y0 + ρ))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hout_cont.intervalIntegrable (μ := volume) 0 (y0 + ρ))
    (hout_cont.intervalIntegrable (μ := volume) (y0 + ρ) 1)
  have hp1 : 0 ≤ ∫ t in (0 : ℝ)..(y0 - ρ), ∫ s in (0 : ℝ)..1, g t s :=
    intervalIntegral.integral_nonneg hQ0_lo (fun t _ => hout_nn t)
  have hp3 : 0 ≤ ∫ t in (y0 + ρ)..1, ∫ s in (0 : ℝ)..1, g t s :=
    intervalIntegral.integral_nonneg hQ0_hi (fun t _ => hout_nn t)
  have hp2 : (2 * ρ) * ((2 * ρ) * (η ^ 4 / 16)) ≤
      ∫ t in (y0 - ρ)..(y0 + ρ), ∫ s in (0 : ℝ)..1, g t s := by
    have hle : (∫ _t in (y0 - ρ)..(y0 + ρ), ((2 * ρ) * (η ^ 4 / 16))) ≤
        ∫ t in (y0 - ρ)..(y0 + ρ), ∫ s in (0 : ℝ)..1, g t s :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const : Continuous (fun _ : ℝ => (2 * ρ) * (η ^ 4 / 16))).intervalIntegrable _ _)
        (hout_cont.intervalIntegrable _ _) (fun t ht => hinner_ge t ht)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hval : (2 * ρ) * ((2 * ρ) * (η ^ 4 / 16)) = (1 : ℝ) / (256 * (24 * (d : ℝ)) ^ 8) := by
    dsimp [ρ, η]; field_simp [ne_of_gt hd_pos]; ring
  change (1 : ℝ) / (256 * (24 * (d : ℝ)) ^ 8) ≤ ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, g t s
  linarith

/-- Perturbation bound in `α`: for `0 < δ ≤ 1` (`α = 2 - δ`), `0 ≤ f_2(y; D) - f_{2-δ}(y; D) ≤ δ * ‖y‖^2`! -/
lemma sparseLoss_alpha_lipschitz {n d : ℕ} (y : Fin n → ℝ) (D : Fin d → (Fin n → ℝ))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ sparseLoss y D 2 - sparseLoss y D (2 - δ) ∧
      sparseLoss y D 2 - sparseLoss y D (2 - δ) ≤ δ * normSq y := by
  have hα : 0 < 2 - δ := by linarith
  constructor
  · obtain ⟨a, ha0, _, haeq⟩ := sparseLoss_attained y D (by norm_num : (0 : ℝ) < 2)
    have hle : sparseLoss y D (2 - δ) ≤ codeObj y D (2 - δ) a :=
      sparseLoss_le_codeObj y D (le_of_lt hα) ha0
    have hco : codeObj y D (2 - δ) a ≤ codeObj y D 2 a := by
      unfold codeObj
      have : 0 ≤ δ * ∑ j, a j := mul_nonneg hδ0 (Finset.sum_nonneg (fun j _ => ha0 j))
      linarith
    linarith
  · obtain ⟨a, ha0, hasum, haeq⟩ := sparseLoss_attained y D hα
    have hle : sparseLoss y D 2 ≤ codeObj y D 2 a :=
      sparseLoss_le_codeObj y D (by norm_num) ha0
    have hco : codeObj y D 2 a - codeObj y D (2 - δ) a = δ * ∑ j, a j := by
      unfold codeObj; ring
    have hsum_le : ∑ j, a j ≤ normSq y := by
      calc ∑ j, a j ≤ normSq y / (2 - δ) := hasum
        _ ≤ normSq y / 1 := div_le_div_of_nonneg_left (normSq_nonneg y) zero_lt_one (by linarith)
        _ = normSq y := div_one _
    have : δ * ∑ j, a j ≤ δ * normSq y := mul_le_mul_of_nonneg_left hsum_le hδ0
    linarith

/-- **Theorem 3 (Overparameterized Reversal for ALL `d ≥ 2` and ALL `S ∈ (0, 1)`)**:
Resolves the overparameterized regime (`d > m`) end-to-end in Lean 4: for EVERY `d ≥ 2` and
EVERY `S ∈ (0, 1)`, there exist explicit `α ∈ (0, 2)` and `ε ∈ (0, 1)` such that
`W_orth = [e_0, e_1]` (`μ = 0`) fails `ε`-recovery while `W_anti 2 = [e_0, -e_0]` (`μ = 1`)
achieves exact `0`-recovery! -/
theorem mais_o46_all_overparameterized {d : ℕ} (hd : 2 ≤ d) {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    let c : ℝ := 1 / (256 * (24 * (d : ℝ)) ^ 8)
    let ε : ℝ := min (1 / 8) (c / 64)
    let δ : ℝ := min 1 ((1 - S) ^ 2 * c / 8)
    let α : ℝ := 2 - δ
    0 < α ∧ α < 2 ∧ 0 < ε ∧ ε < 1 ∧
    UnitNormCols W_orth ∧ UnitNormCols (W_anti 2) ∧
    coherence W_orth < coherence (W_anti 2) ∧
    ¬ REC S W_orth d α ε ∧ REC S (W_anti 2) d α ε := by
  intro c ε δ α
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε8 : ε ≤ 1 / 8 := min_le_left _ _
  have hεc : ε ≤ c / 64 := min_le_right _ _
  have h1S : 0 < (1 - S) ^ 2 := sq_pos_of_pos (by linarith)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδc : δ ≤ (1 - S) ^ 2 * c / 8 := min_le_right _ _
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα2 : α < 2 := by dsimp [α]; linarith
  refine ⟨hα0, hα2, hε0, by linarith, unitNormCols_W_orth, unitNormCols_W_anti 2, ?_, ?_,
    REC_antipodal_pair 2 hd hS0 hS1 hα0 hα2 hε0⟩
  · rw [coherence_W_orth, coherence_W_anti 2]; norm_num
  · apply not_REC_of_strict_improvement (le_of_lt hS0) (le_of_lt hS1) hα0
    intro D hDfeas hDrec
    obtain ⟨π, _hπinj, hπrec⟩ := hDrec
    have hW0ne : W_orth 0 ≠ 0 := fun h => by
      have := unitNormCols_W_orth 0; rw [h, (normSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this
    set j₁ : Fin d := π 0
    have hD1_ne : D j₁ ≠ 0 := (hπrec 0 hW0ne).1
    have halign : 1 - ε ≤ dot (unitDir (W_orth 0)) (unitDir (D j₁)) := (hπrec 0 hW0ne).2
    let Ddrop : Fin d → (Fin 2 → ℝ) := fun j => if j = j₁ then 0 else filterPosQuad D j
    have hDdrop_feas : FeasibleDict Ddrop := fun j => by
      dsimp [Ddrop]; split_ifs
      · simp [normSq, dot]
      · exact feasible_filterPosQuad hDfeas j
    have hDdrop_j1 : Ddrop j₁ = 0 := by simp [Ddrop]
    have hDdrop_pos : ∀ j : Fin d, Ddrop j = 0 ∨ (0 < Ddrop j 0 ∧ 0 < Ddrop j 1) := fun j => by
      dsimp [Ddrop]; split_ifs
      · exact Or.inl rfl
      · unfold filterPosQuad; split_ifs with h
        · exact Or.inr h
        · exact Or.inl rfl
    obtain ⟨v, hv_unit, hgain⟩ := pigeonhole_gap_gain hd hDdrop_feas hDdrop_j1 hDdrop_pos
    let Dnew : Fin d → (Fin 2 → ℝ) := fun j => if j = j₁ then v else Ddrop j
    have hDnew_feas : FeasibleDict Dnew := fun j => by
      dsimp [Dnew]; split_ifs
      · exact le_of_eq hv_unit
      · exact hDdrop_feas j
    refine ⟨Dnew, hDnew_feas, ?_⟩
    have hmv_orth : ∀ x : Fin 2 → ℝ, matVec W_orth x = x := by
      intro x; ext k; unfold matVec W_orth stdBasis
      fin_cases k <;> simp [Fin.sum_univ_two]
    -- Step 1: At `α = 2`, `popObj W_orth S 2 D - popObj W_orth S 2 Dnew ≥ (1 - S)^2 * (c / 2)`!
    have h2_gap : (1 - S) ^ 2 * (c / 2) ≤ popObj W_orth S 2 D - popObj W_orth S 2 Dnew := by
      have hcontD := (sparseLoss_continuous D (by norm_num : (0 : ℝ) < 2)).comp (matVec_continuous W_orth)
      have hcontN := (sparseLoss_continuous Dnew (by norm_num : (0 : ℝ) < 2)).comp (matVec_continuous W_orth)
      have hdiff_eq : popObj W_orth S 2 D - popObj W_orth S 2 Dnew =
          ∫ x, (sparseLoss (matVec W_orth x) D 2 - sparseLoss (matVec W_orth x) Dnew 2)
            ∂(sparseFeatureLaw 2 S) := by
        unfold popObj
        rw [integral_sub (sparseLoss_integrable W_orth D (le_of_lt hS0) (le_of_lt hS1) (by norm_num))
          (sparseLoss_integrable W_orth Dnew (le_of_lt hS0) (le_of_lt hS1) (by norm_num))]
      have hcs : Continuous (fun x : Fin 2 → ℝ =>
          sparseLoss (matVec W_orth x) D 2 - sparseLoss (matVec W_orth x) Dnew 2) := hcontD.sub hcontN
      rw [integral_sparseFeatureLaw_two (le_of_lt hS0) (le_of_lt hS1) hcs] at hdiff_eq
      -- On `‖x‖ ≤ 1`, `sparseLoss x · 2 = normSq x` for EVERY feasible dictionary!
      have hdead_unit : ∀ (D' : Fin d → (Fin 2 → ℝ)), FeasibleDict D' →
          ∀ x : Fin 2 → ℝ, normSq x ≤ 1 → sparseLoss x D' 2 = normSq x := by
        intro D' hD' x hx
        apply le_antisymm (sparseLoss_le_normSq x D' (by norm_num))
        have hvn : vecNorm x ≤ 1 := by
          unfold vecNorm; calc Real.sqrt (normSq x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx
            _ = 1 := Real.sqrt_one
        have hlb := ball_lower_bound x hD' (by norm_num : (0 : ℝ) < 2)
        have : lBall 2 (vecNorm x) = normSq x := by
          rw [lBall, if_pos (by linarith), vecNorm_sq]
        linarith
      have h0 : sparseLoss (matVec W_orth ![0, 0]) D 2 - sparseLoss (matVec W_orth ![0, 0]) Dnew 2 = 0 := by
        rw [hmv_orth, hdead_unit D hDfeas _ (by simp [normSq, dot]),
          hdead_unit Dnew hDnew_feas _ (by simp [normSq, dot]), sub_self]
      have h1 : ∫ t in (0 : ℝ)..1, (sparseLoss (matVec W_orth ![t, 0]) D 2 -
          sparseLoss (matVec W_orth ![t, 0]) Dnew 2) = 0 := by
        have heq : EqOn (fun t => sparseLoss (matVec W_orth ![t, 0]) D 2 -
            sparseLoss (matVec W_orth ![t, 0]) Dnew 2) (fun _ => 0) (Set.uIcc 0 1) := by
          intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
          have hns : normSq ![t, 0] ≤ 1 := by unfold normSq dot; rw [Fin.sum_univ_two]; simp; nlinarith [ht.1, ht.2]
          dsimp only
          rw [hmv_orth, hdead_unit D hDfeas _ hns, hdead_unit Dnew hDnew_feas _ hns, sub_self]
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      have h2 : ∫ t in (0 : ℝ)..1, (sparseLoss (matVec W_orth ![0, t]) D 2 -
          sparseLoss (matVec W_orth ![0, t]) Dnew 2) = 0 := by
        have heq : EqOn (fun t => sparseLoss (matVec W_orth ![0, t]) D 2 -
            sparseLoss (matVec W_orth ![0, t]) Dnew 2) (fun _ => 0) (Set.uIcc 0 1) := by
          intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
          have hns : normSq ![0, t] ≤ 1 := by unfold normSq dot; rw [Fin.sum_univ_two]; simp; nlinarith [ht.1, ht.2]
          dsimp only
          rw [hmv_orth, hdead_unit D hDfeas _ hns, hdead_unit Dnew hDnew_feas _ hns, sub_self]
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      -- On `[0, 1]^2`: split `(f(D) - f(Dnew)) = (f(Ddrop) - f(Dnew)) - (f(Ddrop) - f(D))`!
      have hdrop_cost : ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2) ≤ 32 * ε := by
        have hpair : Continuous (fun p : ℝ × ℝ => ![p.1, p.2]) :=
          continuous_pi (fun i => by fin_cases i; simpa using continuous_fst; simpa using continuous_snd)
        have hdc : Continuous (fun p : ℝ × ℝ => sparseLoss ![p.1, p.2] Ddrop 2 - sparseLoss ![p.1, p.2] D 2) :=
          ((sparseLoss_continuous Ddrop (by norm_num)).comp hpair).sub
            ((sparseLoss_continuous D (by norm_num)).comp hpair)
        have hle : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2)) ≤
            ∫ _t in (0 : ℝ)..1, (32 * ε) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun t s => sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2) hdc 0 1).intervalIntegrable 0 1)
            ((continuous_const : Continuous (fun _ : ℝ => 32 * ε)).intervalIntegrable 0 1)
            (fun t ht => ?_)
          have hle_s : (∫ s in (0 : ℝ)..1, (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2)) ≤
              ∫ _s in (0 : ℝ)..1, (32 * ε) :=
            intervalIntegral.integral_mono_on (by norm_num)
              ((hdc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
              ((continuous_const : Continuous (fun _ : ℝ => 32 * ε)).intervalIntegrable 0 1)
              (fun s hs => by
                have hpt := drop_boundary_atom_pointwise hDfeas hε0 hε8 hD1_ne halign
                  (y := ![t, s]) (by simpa using ht.1) (by simpa using ht.2)
                  (by simpa using hs.1) (by simpa using hs.2)
                change sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2 ≤
                  if t < 1 - Real.sqrt (2 * ε) then 0 else 32 * ε at hpt
                by_cases hlt : t < 1 - Real.sqrt (2 * ε)
                · rw [if_pos hlt] at hpt; linarith
                · rw [if_neg hlt] at hpt; exact hpt)
          simpa [intervalIntegral.integral_const, smul_eq_mul] using hle_s
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
      have h3 : c / 2 ≤ ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          (sparseLoss (matVec W_orth ![t, s]) D 2 - sparseLoss (matVec W_orth ![t, s]) Dnew 2) := by
        simp_rw [hmv_orth]
        have hpair : Continuous (fun p : ℝ × ℝ => ![p.1, p.2]) :=
          continuous_pi (fun i => by fin_cases i; simpa using continuous_fst; simpa using continuous_snd)
        have hc_dn : Continuous (fun p : ℝ × ℝ => sparseLoss ![p.1, p.2] Ddrop 2 - sparseLoss ![p.1, p.2] Dnew 2) :=
          ((sparseLoss_continuous Ddrop (by norm_num)).comp hpair).sub
            ((sparseLoss_continuous Dnew (by norm_num)).comp hpair)
        have hc_dd : Continuous (fun p : ℝ × ℝ => sparseLoss ![p.1, p.2] Ddrop 2 - sparseLoss ![p.1, p.2] D 2) :=
          ((sparseLoss_continuous Ddrop (by norm_num)).comp hpair).sub
            ((sparseLoss_continuous D (by norm_num)).comp hpair)
        have hsplit : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            (sparseLoss ![t, s] D 2 - sparseLoss ![t, s] Dnew 2)) =
            (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2)) -
            (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2)) := by
          have hinner : ∀ t : ℝ, (∫ s in (0 : ℝ)..1, (sparseLoss ![t, s] D 2 - sparseLoss ![t, s] Dnew 2)) =
              (∫ s in (0 : ℝ)..1, (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2)) -
              (∫ s in (0 : ℝ)..1, (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2)) := by
            intro t
            have hrew : (fun s => sparseLoss ![t, s] D 2 - sparseLoss ![t, s] Dnew 2) =
                (fun s => (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2) -
                  (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2)) := by ext s; ring
            have hpair_t : Continuous (fun s : ℝ => ![t, s]) :=
              continuous_pi (fun i => by fin_cases i; exact continuous_const; exact continuous_id)
            have hcdn_t : Continuous (fun s => sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2) :=
              ((sparseLoss_continuous Ddrop (by norm_num : (0 : ℝ) < 2)).comp hpair_t).sub
                ((sparseLoss_continuous Dnew (by norm_num : (0 : ℝ) < 2)).comp hpair_t)
            have hcdd_t : Continuous (fun s => sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2) :=
              ((sparseLoss_continuous Ddrop (by norm_num : (0 : ℝ) < 2)).comp hpair_t).sub
                ((sparseLoss_continuous D (by norm_num : (0 : ℝ) < 2)).comp hpair_t)
            rw [hrew, intervalIntegral.integral_sub (hcdn_t.intervalIntegrable 0 1) (hcdd_t.intervalIntegrable 0 1)]
          simp_rw [hinner]
          have hI1 : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..1,
              (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2)) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun t s => sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] Dnew 2) hc_dn 0 1
          have hI2 : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..1,
              (sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2)) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun t s => sparseLoss ![t, s] Ddrop 2 - sparseLoss ![t, s] D 2) hc_dd 0 1
          rw [intervalIntegral.integral_sub (hI1.intervalIntegrable 0 1) (hI2.intervalIntegrable 0 1)]
        rw [hsplit]
        dsimp [c] at hεc ⊢
        linarith
      rw [hdiff_eq, h0, h1, h2]
      nlinarith
    -- Step 2: Transfer from `α = 2` to `α = 2 - δ` via `sparseLoss_alpha_lipschitz`!
    have hDnew_mono : popObj W_orth S α Dnew ≤ popObj W_orth S 2 Dnew := by
      unfold popObj
      refine integral_mono_ae
        (sparseLoss_integrable W_orth Dnew (le_of_lt hS0) (le_of_lt hS1) hα0)
        (sparseLoss_integrable W_orth Dnew (le_of_lt hS0) (le_of_lt hS1) (by norm_num)) ?_
      filter_upwards with x
      linarith [(sparseLoss_alpha_lipschitz (matVec W_orth x) Dnew (le_of_lt hδ0) hδ1).1]
    have hD_pert : popObj W_orth S 2 D - popObj W_orth S α D ≤ 2 * δ := by
      have : IsProbabilityMeasure (sparseFeatureLaw 2 S) :=
        sparseFeatureLaw_isProbability 2 (le_of_lt hS0) (le_of_lt hS1)
      unfold popObj
      rw [← integral_sub
        (sparseLoss_integrable W_orth D (le_of_lt hS0) (le_of_lt hS1) (by norm_num))
        (sparseLoss_integrable W_orth D (le_of_lt hS0) (le_of_lt hS1) hα0)]
      have hle : ∫ x, (sparseLoss (matVec W_orth x) D 2 - sparseLoss (matVec W_orth x) D α)
          ∂(sparseFeatureLaw 2 S) ≤ ∫ _x, (2 * δ) ∂(sparseFeatureLaw 2 S) := by
        refine integral_mono_ae
          ((sparseLoss_integrable W_orth D (le_of_lt hS0) (le_of_lt hS1) (by norm_num)).sub
            (sparseLoss_integrable W_orth D (le_of_lt hS0) (le_of_lt hS1) hα0))
          (integrable_const _) ?_
        filter_upwards [sparseFeatureLaw_ae_Icc 2 (le_of_lt hS0) (le_of_lt hS1)] with x hx
        have hns : normSq (matVec W_orth x) ≤ 2 := by
          rw [hmv_orth]; unfold normSq dot; rw [Fin.sum_univ_two]
          have h0 := hx 0; have h1 := hx 1
          nlinarith [h0.1, h0.2, h1.1, h1.2]
        have hlip := (sparseLoss_alpha_lipschitz (matVec W_orth x) D (le_of_lt hδ0) hδ1).2
        dsimp [α]; nlinarith
      simpa [integral_const] using hle
    have hgap_final : 2 * δ < (1 - S) ^ 2 * (c / 2) := by nlinarith
    linarith

#print axioms mais_o46_all_overparameterized

/-! ## Section 10: Theorem 4(a) — Universal Strictly-Overcomplete Antipodal Recovery (`ALL d ≥ 4`) -/

/-- Antipodal cross `W_cross n = [e_0, -e_0, e_1, -e_1] ∈ ℝ^{n × 4}` for any `n ≥ 2`. -/
def W_cross (n : ℕ) (hn : 2 ≤ n) : Fin 4 → (Fin n → ℝ) :=
  let e0 : Fin n → ℝ := stdBasis ⟨0, by omega⟩
  let e1 : Fin n → ℝ := stdBasis ⟨1, by omega⟩
  ![e0, fun k => -e0 k, e1, fun k => -e1 k]

lemma unitNormCols_W_cross {n : ℕ} (hn : 2 ≤ n) : UnitNormCols (W_cross n hn) := by
  intro i; fin_cases i
  · exact normSq_stdBasis ⟨0, by omega⟩
  · unfold W_cross normSq dot stdBasis; simp
  · exact normSq_stdBasis ⟨1, by omega⟩
  · unfold W_cross normSq dot stdBasis; simp

lemma dot_W_cross_offdiag {n : ℕ} (hn : 2 ≤ n) {i j : Fin 4} (hij : i ≠ j) :
    dot (W_cross n hn i) (W_cross n hn j) ≤ 0 ∧
      |dot (W_cross n hn i) (W_cross n hn j)| ≤ 1 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp at h
  have hd01 : dot (stdBasis (⟨0, by omega⟩ : Fin n)) (stdBasis ⟨1, by omega⟩) = 0 := by
    rw [dot_stdBasis]; simp [stdBasis, h01.symm]
  have hd10 : dot (stdBasis (⟨1, by omega⟩ : Fin n)) (stdBasis ⟨0, by omega⟩) = 0 := by
    rw [dot_comm]; exact hd01
  have hd00 : dot (stdBasis (⟨0, by omega⟩ : Fin n)) (stdBasis ⟨0, by omega⟩) = 1 :=
    normSq_stdBasis ⟨0, by omega⟩
  have hd11 : dot (stdBasis (⟨1, by omega⟩ : Fin n)) (stdBasis ⟨1, by omega⟩) = 1 :=
    normSq_stdBasis ⟨1, by omega⟩
  have hneg_l : ∀ u v : Fin n → ℝ, dot (fun k => -u k) v = -dot u v := fun u v => by
    unfold dot; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; ring
  have hneg_r : ∀ u v : Fin n → ℝ, dot u (fun k => -v k) = -dot u v := fun u v => by
    rw [dot_comm, hneg_l, dot_comm]
  fin_cases i <;> fin_cases j <;> dsimp [W_cross]
  all_goals first
    | exact absurd rfl hij
    | (simp only [hneg_l, hneg_r, hd00, hd11, hd01, hd10]; constructor <;> norm_num)

lemma coherence_W_cross {n : ℕ} (hn : 2 ≤ n) : coherence (W_cross n hn) = 1 := by
  have hu := unitNormCols_W_cross hn
  have hne : ∀ i : Fin 4, W_cross n hn i ≠ 0 := fun i h => by
    have := hu i; rw [h, (normSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this
  have hd01 : dot (W_cross n hn 0) (W_cross n hn 1) = -1 := by
    unfold W_cross dot stdBasis; simp
  unfold coherence
  apply le_antisymm
  · apply csSup_le ⟨0, Set.mem_union_right _ (Set.mem_singleton 0)⟩
    rintro r (⟨i, j, hij, _, _, rfl⟩ | rfl)
    · rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
      exact (dot_W_cross_offdiag hn hij).2
    · norm_num
  · apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r (⟨i, j, hij, _, _, rfl⟩ | rfl)
      · rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
        exact (dot_W_cross_offdiag hn hij).2
      · norm_num
    · left
      refine ⟨0, 1, by decide, hne 0, hne 1, ?_⟩
      rw [unitDir_of_unit (hu 0), unitDir_of_unit (hu 1), hd01]; norm_num

lemma signedCoherence_W_cross {n : ℕ} (hn : 2 ≤ n) : signedCoherence (W_cross n hn) = 0 := by
  have hu := unitNormCols_W_cross hn
  have hne : ∀ i : Fin 4, W_cross n hn i ≠ 0 := fun i h => by
    have := hu i; rw [h, (normSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this
  have h01_fin : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp at h
  have hd02 : dot (W_cross n hn 0) (W_cross n hn 2) = 0 := by
    unfold W_cross; dsimp; rw [dot_stdBasis]; simp [stdBasis, h01_fin.symm]
  have hex : ∃ i j : Fin 4, i ≠ j ∧ W_cross n hn i ≠ 0 ∧ W_cross n hn j ≠ 0 :=
    ⟨0, 2, by decide, hne 0, hne 2⟩
  unfold signedCoherence
  rw [dif_pos hex]
  have hne_set : { r : ℝ | ∃ i j : Fin 4, i ≠ j ∧ W_cross n hn i ≠ 0 ∧ W_cross n hn j ≠ 0 ∧
      r = dot (unitDir (W_cross n hn i)) (unitDir (W_cross n hn j)) }.Nonempty :=
    ⟨0, 0, 2, by decide, hne 0, hne 2, by rw [unitDir_of_unit (hu 0), unitDir_of_unit (hu 2), hd02]⟩
  apply le_antisymm
  · apply csSup_le hne_set
    rintro r ⟨i, j, hij, _, _, rfl⟩
    rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
    exact (dot_W_cross_offdiag hn hij).1
  · apply le_csSup
    · refine ⟨0, ?_⟩
      rintro r ⟨i, j, hij, _, _, rfl⟩
      rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
      exact (dot_W_cross_offdiag hn hij).1
    · exact ⟨0, 2, by decide, hne 0, hne 2, by
        rw [unitDir_of_unit (hu 0), unitDir_of_unit (hu 2), hd02]⟩

/-- 1D cap-miss deficit integral `Δ_1D(α, ε) = (1 - α/2)^3 / 3 - (max 0 (1 - α/(2(1-ε))))^3 / 3`. -/
def delta1D (α ε : ℝ) : ℝ :=
  (1 - α / 2) ^ 3 / 3 - (max 0 (1 - α / (2 * (1 - ε)))) ^ 3 / 3

lemma delta1D_pos {α ε : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < delta1D α ε := by
  unfold delta1D
  have hlt : α / 2 < α / (2 * (1 - ε)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  by_cases h : 1 ≤ α / (2 * (1 - ε))
  · rw [max_eq_left (by linarith)]
    have h1 : 0 < 1 - α / 2 := by linarith
    have h2 : 0 < (1 - α / 2) ^ 3 := pow_pos h1 3
    linarith
  · push Not at h
    rw [max_eq_right (by linarith)]
    have h1 : 0 < 1 - α / (2 * (1 - ε)) := by linarith
    have h2 : 1 - α / (2 * (1 - ε)) < 1 - α / 2 := by linarith
    have h3 : (1 - α / (2 * (1 - ε))) ^ 3 < (1 - α / 2) ^ 3 :=
      pow_lt_pow_left₀ h2 (le_of_lt h1) (by norm_num)
    linarith

/-- Helper: `coordMeasure S {0} = ENNReal.ofReal S` and `coordMeasure S (Ioc 0 1) = ENNReal.ofReal (1 - S)`. -/
lemma coordMeasure_zero {S : ℝ} : coordMeasure S {(0 : ℝ)} = ENNReal.ofReal S := by
  unfold coordMeasure
  simp [Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]

lemma coordMeasure_Ioc {S : ℝ} : coordMeasure S (Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal (1 - S) := by
  unfold coordMeasure
  simp [Measure.dirac_apply' _ measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
    Real.volume_Ioc]

/-- **Theorem 4(a) (Universal Strictly-Overcomplete Antipodal Recovery for ALL `n ≥ 2` and ALL `d ≥ 4`)**:
For `W_cross n hn = [e_0, -e_0, e_1, -e_1] ∈ ℝ^{n × 4}`, EVERY `d ≥ 4`, EVERY `α ∈ (0, 2)`,
EVERY `ε ∈ (0, 1/4]`, and EVERY `S ∈ (0, 1)` satisfying `12 * (1 - S) < S ^ 3 * delta1D α ε`,
we have `REC S (W_cross n hn) d α ε`! -/
theorem REC_antipodal_cross_all_d {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 4 ≤ d)
    {S α ε : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hα0 : 0 < α) (hα2 : α < 2)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hSthresh : 12 * (1 - S) < S ^ 3 * delta1D α ε) :
    REC S (W_cross n hn) d α ε := by
  have : IsProbabilityMeasure (coordMeasure S) := coordMeasure_isProbability (le_of_lt hS0) (le_of_lt hS1)
  have : IsProbabilityMeasure (sparseFeatureLaw 4 S) :=
    sparseFeatureLaw_isProbability 4 (le_of_lt hS0) (le_of_lt hS1)
  intro D hD
  by_contra hnotrec
  -- Step 1: Because `ε ≤ 1/4`, the 4 recovery caps around `±e_0, ±e_1` are pairwise disjoint,
  -- so if `D` fails to `ε`-recover `W_cross`, SOME column `i₀ : Fin 4` has NO atom of `D` in its `ε`-cap!
  have hmiss : ∃ i₀ : Fin 4, ∀ j : Fin d, dot (D j) (W_cross n hn i₀) ≤ 1 - ε := by
    by_contra hall
    push Not at hall
    have hpick : ∀ i : Fin 4, ∃ j : Fin d, D j ≠ 0 ∧ 1 - ε ≤ dot (unitDir (W_cross n hn i)) (unitDir (D j)) := by
      intro i
      obtain ⟨j, hj⟩ := hall i
      have hjne : D j ≠ 0 := by
        intro h0; rw [h0] at hj; unfold dot at hj; simp at hj; linarith
      have hvn_pos : 0 < vecNorm (D j) := (vecNorm_pos_iff _).mpr hjne
      have hvn_le1 : vecNorm (D j) ≤ 1 := by
        unfold vecNorm; calc Real.sqrt (normSq (D j)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hD.1 j)
          _ = 1 := Real.sqrt_one
      refine ⟨j, hjne, ?_⟩
      rw [unitDir_of_unit (unitNormCols_W_cross hn i)]
      have hdiv : dot (W_cross n hn i) (unitDir (D j)) = dot (D j) (W_cross n hn i) / vecNorm (D j) := by
        rw [dot_comm]; unfold unitDir dot
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hdiv, le_div_iff₀ hvn_pos]
      nlinarith
    choose π hπ using hpick
    apply hnotrec
    refine ⟨π, ?_, fun i _ => hπ i⟩
    -- Injectivity from pairwise disjointness of `ε`-caps (`1 - ε ≥ 3/4 > 1/√2`)!
    intro i₁ i₂ hpi
    by_contra hne
    have hu1 := (hπ i₁).2
    have hu2 := (hπ i₂).2
    rw [hpi] at hu1
    set u : Fin n → ℝ := unitDir (D (π i₂))
    have hu_unit : normSq u = 1 := by
      have hne_d := (hπ i₂).1
      have hvn_pos : 0 < vecNorm (D (π i₂)) := (vecNorm_pos_iff _).mpr hne_d
      unfold normSq dot u unitDir
      have hsum : ∑ k : Fin n, (D (π i₂) k / vecNorm (D (π i₂))) * (D (π i₂) k / vecNorm (D (π i₂))) =
          normSq (D (π i₂)) / (vecNorm (D (π i₂))) ^ 2 := by
        unfold normSq dot; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hsum, vecNorm_sq, div_self (ne_of_gt (by rw [← vecNorm_sq]; positivity))]
    rw [unitDir_of_unit (unitNormCols_W_cross hn i₁)] at hu1
    rw [unitDir_of_unit (unitNormCols_W_cross hn i₂)] at hu2
    set v₁ := W_cross n hn i₁
    set v₂ := W_cross n hn i₂
    have hv1 : normSq v₁ = 1 := unitNormCols_W_cross hn i₁
    have hv2 : normSq v₂ = 1 := unitNormCols_W_cross hn i₂
    have hv12 : dot v₁ v₂ ≤ 0 := (dot_W_cross_offdiag hn hne).1
    -- `0 ≤ normSq (u - (3/4) v₁ - (3/4) v₂) = 1 - (3/2)(⟨u,v₁⟩ + ⟨u,v₂⟩) + (9/16)(2 + 2⟨v₁,v₂⟩) ≤ 1 - 9/4 + 9/8 = -1/8 < 0`!
    have hexp : 0 ≤ normSq (fun k => u k - (3 / 4 : ℝ) * v₁ k - (3 / 4 : ℝ) * v₂ k) := normSq_nonneg _
    have hcalc : normSq (fun k => u k - (3 / 4 : ℝ) * v₁ k - (3 / 4 : ℝ) * v₂ k) =
        normSq u - (3 / 2 : ℝ) * dot v₁ u - (3 / 2 : ℝ) * dot v₂ u +
        (9 / 16 : ℝ) * normSq v₁ + (9 / 16 : ℝ) * normSq v₂ + (9 / 8 : ℝ) * dot v₁ v₂ := by
      unfold normSq dot
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hcalc, hu_unit, hv1, hv2] at hexp
    linarith
  obtain ⟨i₀, hcap⟩ := hmiss
  -- Step 2: Build feasible competitor `Dstar = [W_cross 0, W_cross 1, W_cross 2, W_cross 3, 0, ...]`!
  let Dstar : Fin d → (Fin n → ℝ) := fun j =>
    if h : j.val < 4 then W_cross n hn ⟨j.val, h⟩ else 0
  have hDstar_feas : FeasibleDict Dstar := fun j => by
    dsimp [Dstar]; split_ifs with h
    · exact le_of_eq (unitNormCols_W_cross hn ⟨j.val, h⟩)
    · simp [normSq, dot]
  have hDstar_has : ∀ i : Fin 4, ∃ j : Fin d, Dstar j = W_cross n hn i := fun i =>
    ⟨⟨i.val, by omega⟩, by simp [Dstar, i.isLt]⟩
  -- Step 3: Split `popObj D - popObj Dstar = ∫ f_diff` across `E_zero`, `E_solo i`, and `E_multi`!
  let g : (Fin 4 → ℝ) → ℝ := fun x =>
    sparseLoss (matVec (W_cross n hn) x) D α - sparseLoss (matVec (W_cross n hn) x) Dstar α
  have hg_int : Integrable g (sparseFeatureLaw 4 S) :=
    (sparseLoss_integrable (W_cross n hn) D (le_of_lt hS0) (le_of_lt hS1) hα0).sub
      (sparseLoss_integrable (W_cross n hn) Dstar (le_of_lt hS0) (le_of_lt hS1) hα0)
  let E_solo : Fin 4 → Set (Fin 4 → ℝ) := fun i =>
    Set.univ.pi (fun j : Fin 4 => if j = i then Set.Ioc (0 : ℝ) 1 else {(0 : ℝ)})
  let E_zero : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ : Fin 4 => {(0 : ℝ)})
  let E_good : Set (Fin 4 → ℝ) := E_zero ∪ ⋃ i : Fin 4, E_solo i
  have hEsolo_meas : ∀ i : Fin 4, MeasurableSet (E_solo i) := fun i =>
    MeasurableSet.univ_pi (fun j => by split_ifs; exact measurableSet_Ioc; exact measurableSet_singleton 0)
  have hEzero_meas : MeasurableSet E_zero :=
    MeasurableSet.univ_pi (fun _ => measurableSet_singleton 0)
  have hEgood_meas : MeasurableSet E_good :=
    hEzero_meas.union (MeasurableSet.iUnion hEsolo_meas)
  -- Helper: on `E_solo i`, `matVec (W_cross n hn) x = (x i) • W_cross n hn i` and `g x ≥ 0`!
  have hmv_solo : ∀ (i : Fin 4) (x : Fin 4 → ℝ), x ∈ E_solo i →
      matVec (W_cross n hn) x = fun k => x i * W_cross n hn i k := by
    intro i x hx; ext k; unfold matVec
    have : (fun j : Fin 4 => W_cross n hn j k * x j) =
        (fun j : Fin 4 => if j = i then x i * W_cross n hn i k else 0) := by
      ext j; split_ifs with h
      · subst h; ring
      · have hj0 : x j = 0 := by simpa [E_solo, h] using hx j (Set.mem_univ j)
        rw [hj0, mul_zero]
    rw [this, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
  have hg_solo_nn : ∀ (i : Fin 4) (x : Fin 4 → ℝ), x ∈ E_solo i → 0 ≤ g x := by
    intro i x hx
    obtain ⟨j, hj⟩ := hDstar_has i
    have hxi0 : 0 ≤ x i := le_of_lt (by simpa [E_solo] using hx i (Set.mem_univ i) : 0 < x i ∧ x i ≤ 1).1
    have hDstar_eq : sparseLoss (matVec (W_cross n hn) x) Dstar α = lBall α (x i) := by
      rw [hmv_solo i x hx]
      exact sparseLoss_ray_eq_lBall hDstar_feas (unitNormCols_W_cross hn i) hj hα0 hxi0
    have hD_ge : lBall α (x i) ≤ sparseLoss (matVec (W_cross n hn) x) D α := by
      rw [hmv_solo i x hx]
      have hvn : vecNorm (fun k => x i * W_cross n hn i k) = x i := by
        unfold vecNorm; rw [normSq_smul, unitNormCols_W_cross hn i, mul_one, Real.sqrt_sq hxi0]
      simpa [hvn] using ball_lower_bound (fun k => x i * W_cross n hn i k) hD.1 hα0
    dsimp [g]; linarith
  -- Lower bound on `∫ x in E_solo i₀, g x`: equals `S^3 * (1 - S) * ∫ t in 0..1, ... ≥ S^3 * (1 - S) * delta1D α ε`!
  have hint_solo_i0 : S ^ 3 * (1 - S) * delta1D α ε ≤ ∫ x in E_solo i₀, g x ∂(sparseFeatureLaw 4 S) := by
    let φ : ℝ → ℝ := fun t =>
      if α / 2 ≤ t then (t - α / 2) ^ 2 - (max 0 (t - α / (2 * (1 - ε)))) ^ 2 else 0
    have hφ_le : ∀ x ∈ E_solo i₀, φ (x i₀) ≤ g x := by
      intro x hx
      dsimp [φ]
      split_ifs with ht
      · obtain ⟨j, hj⟩ := hDstar_has i₀
        have hDstar_eq : sparseLoss (matVec (W_cross n hn) x) Dstar α = lBall α (x i₀) := by
          rw [hmv_solo i₀ x hx]
          exact sparseLoss_ray_eq_lBall hDstar_feas (unitNormCols_W_cross hn i₀) hj hα0 (by linarith)
        have hdef := ray_deficit_pos_c (unitNormCols_W_cross hn i₀) hα0 (by linarith : 0 < 1 - ε) ht hcap
        dsimp [g]; rw [hDstar_eq, hmv_solo i₀ x hx]; linarith
      · exact hg_solo_nn i₀ x hx
    have hφ_eq : φ = fun t => (max 0 (t - α / 2)) ^ 2 - (max 0 (t - α / (2 * (1 - ε)))) ^ 2 := by
      ext t; dsimp [φ]
      have hlt : α / 2 < α / (2 * (1 - ε)) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      split_ifs with h
      · rw [max_eq_right (a := 0) (b := t - α / 2) (by linarith)]
      · push Not at h
        rw [max_eq_left (a := 0) (b := t - α / 2) (by linarith),
          max_eq_left (a := 0) (b := t - α / (2 * (1 - ε))) (by linarith)]; ring
    have hφ_cont : Continuous φ := by rw [hφ_eq]; fun_prop
    have hφ_int_eq : ∫ t in (0 : ℝ)..1, φ t = delta1D α ε := by
      have hc1 : Continuous (fun t : ℝ => (max 0 (t - α / 2)) ^ 2) := by fun_prop
      have hc2 : Continuous (fun t : ℝ => (max 0 (t - α / (2 * (1 - ε)))) ^ 2) := by fun_prop
      rw [hφ_eq, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
      rw [integral_posPart_sq (by linarith) (by linarith)]
      have hterm2 : ∫ t in (0 : ℝ)..1, (max 0 (t - α / (2 * (1 - ε)))) ^ 2 =
          (max 0 (1 - α / (2 * (1 - ε)))) ^ 3 / 3 := by
        by_cases h1 : α / (2 * (1 - ε)) ≤ 1
        · rw [integral_posPart_sq (div_nonneg (le_of_lt hα0) (by linarith)) h1,
            max_eq_right (by linarith)]
        · push Not at h1
          have hz : EqOn (fun t : ℝ => (max 0 (t - α / (2 * (1 - ε)))) ^ 2) (fun _ => 0) (Set.uIcc 0 1) := by
            intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
            simp [max_eq_left (by linarith [ht.2] : t - α / (2 * (1 - ε)) ≤ 0)]
          rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero,
            max_eq_left (by linarith)]; ring
      rw [hterm2]; rfl
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => coordMeasure S) i₀
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i₀
    let E_rest : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 => {(0 : ℝ)})
    have hE_img : E_solo i₀ = e ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ E_rest) := by
      ext x
      simp only [E_solo, E_rest, e, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ,
        true_implies, MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · intro hx
        refine ⟨by simpa using hx i₀, fun j => ?_⟩
        have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
        have hxj := hx (i₀.succAbove j)
        rw [if_neg hne] at hxj
        exact hxj
      · rintro ⟨h0, hrest⟩ j
        by_cases hj : j = i₀
        · subst hj; simpa using h0
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [if_neg hj]
          exact hrest k
    have hφ_int_solo : ∫ x in E_solo i₀, φ (x i₀) ∂(sparseFeatureLaw 4 S) =
        S ^ 3 * (1 - S) * delta1D α ε := by
      have hset : (∫ x in e ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ E_rest), (fun p : ℝ × (Fin 3 → ℝ) => φ p.1) (e x)
          ∂(sparseFeatureLaw 4 S)) =
          ∫ p in (Set.Ioc (0 : ℝ) 1 ×ˢ E_rest), φ p.1
            ∂((coordMeasure S).prod (Measure.pi fun _ : Fin 3 => coordMeasure S)) :=
        hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => φ p.1) (Set.Ioc (0 : ℝ) 1 ×ˢ E_rest)
      have hprod_mul : ∫ p in (Set.Ioc (0 : ℝ) 1 ×ˢ E_rest), φ p.1
          ∂((coordMeasure S).prod (Measure.pi fun _ : Fin 3 => coordMeasure S)) =
          (∫ t in Set.Ioc (0 : ℝ) 1, φ t ∂(coordMeasure S)) *
          (∫ _y in E_rest, (1 : ℝ) ∂(Measure.pi fun _ : Fin 3 => coordMeasure S)) := by
        simpa [mul_one] using setIntegral_prod_mul
          (μ := coordMeasure S) (ν := Measure.pi fun _ : Fin 3 => coordMeasure S)
          φ (fun _ : Fin 3 → ℝ => (1 : ℝ)) (Set.Ioc (0 : ℝ) 1) E_rest
      have hfac1 : ∫ t in Set.Ioc (0 : ℝ) 1, φ t ∂(coordMeasure S) = (1 - S) * delta1D α ε := by
        have hrest_eq : (coordMeasure S).restrict (Set.Ioc (0 : ℝ) 1) =
            ENNReal.ofReal (1 - S) • volume.restrict (Set.Ioc (0 : ℝ) 1) := by
          unfold coordMeasure
          rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
            Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]
          have hdir0 : (Measure.dirac (0 : ℝ)).restrict (Set.Ioc (0 : ℝ) 1) = 0 := by
            rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ measurableSet_Ioc]
            simp
          rw [hdir0, smul_zero, zero_add]
        rw [hrest_eq, integral_smul_measure, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), hφ_int_eq]
      have hfac2 : ∫ _y in E_rest, (1 : ℝ) ∂(Measure.pi fun _ : Fin 3 => coordMeasure S) = S ^ 3 := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        change ((Measure.pi fun _ : Fin 3 => coordMeasure S) E_rest).toReal = S ^ 3
        rw [Measure.pi_pi]
        simp only [coordMeasure_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (le_of_lt hS0), ENNReal.toReal_ofReal (by positivity)]
      rw [hE_img]
      change ∫ x in e ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ E_rest), (fun p : ℝ × (Fin 3 → ℝ) => φ p.1) (e x)
        ∂(sparseFeatureLaw 4 S) = S ^ 3 * (1 - S) * delta1D α ε
      rw [hset, hprod_mul, hfac1, hfac2]; ring
    have hφ_intOn : IntegrableOn (fun x : Fin 4 → ℝ => φ (x i₀)) (E_solo i₀) (sparseFeatureLaw 4 S) := by
      have hcont_x : Continuous (fun x : Fin 4 → ℝ => φ (x i₀)) := hφ_cont.comp (continuous_apply i₀)
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hφ_cont.continuousOn
      refine Integrable.of_bound hcont_x.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem (hEsolo_meas i₀)] with x hx
      have hxi : x i₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self (by simpa [E_solo] using hx i₀ (Set.mem_univ i₀))
      exact hM (x i₀) hxi
    rw [← hφ_int_solo]
    exact setIntegral_mono_on hφ_intOn hg_int.integrableOn (hEsolo_meas i₀) hφ_le
  -- Step 4: Disjointness of `E_zero` and `E_solo i` gives `∫_{E_good} g ≥ S^3 (1-S) delta1D α ε`!
  have hdisj_solo : Pairwise fun i j => Disjoint (E_solo i) (E_solo j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : 0 < x i := (by simpa [E_solo] using hxi i (Set.mem_univ i) : 0 < x i ∧ x i ≤ 1).1
    have h2 : x i = 0 := by simpa [E_solo, hij] using hxj i (Set.mem_univ i)
    linarith
  have hdisj_zero : Disjoint E_zero (⋃ i : Fin 4, E_solo i) := by
    rw [Set.disjoint_iUnion_right]
    intro i
    rw [Set.disjoint_left]
    intro x hx0 hxi
    have h1 : 0 < x i := (by simpa [E_solo] using hxi i (Set.mem_univ i) : 0 < x i ∧ x i ≤ 1).1
    have h2 : x i = 0 := by simpa [E_zero] using hx0 i (Set.mem_univ i)
    linarith
  have hg_zero : ∫ x in E_zero, g x ∂(sparseFeatureLaw 4 S) = 0 := by
    have hzero_on : Set.EqOn g (fun _ => 0) E_zero := by
      intro x hx
      have hx0 : x = 0 := funext (fun i => by simpa [E_zero] using hx i (Set.mem_univ i))
      have hmv0 : matVec (W_cross n hn) x = 0 := by rw [hx0]; ext k; simp [matVec]
      dsimp [g]; rw [hmv0]
      have hD0 : sparseLoss (0 : Fin n → ℝ) D α = 0 := le_antisymm
        (by simpa [normSq, dot] using sparseLoss_le_normSq (0 : Fin n → ℝ) D (le_of_lt hα0))
        (sparseLoss_nonneg _ D (le_of_lt hα0))
      have hS0' : sparseLoss (0 : Fin n → ℝ) Dstar α = 0 := le_antisymm
        (by simpa [normSq, dot] using sparseLoss_le_normSq (0 : Fin n → ℝ) Dstar (le_of_lt hα0))
        (sparseLoss_nonneg _ Dstar (le_of_lt hα0))
      rw [hD0, hS0', sub_self]
    rw [setIntegral_congr_fun hEzero_meas hzero_on, integral_zero]
  have hint_Egood : S ^ 3 * (1 - S) * delta1D α ε ≤ ∫ x in E_good, g x ∂(sparseFeatureLaw 4 S) := by
    dsimp [E_good]
    rw [setIntegral_union hdisj_zero (MeasurableSet.iUnion hEsolo_meas) hg_int.integrableOn hg_int.integrableOn,
      hg_zero, zero_add]
    rw [integral_iUnion hEsolo_meas hdisj_solo hg_int.integrableOn]
    rw [tsum_fintype]
    have hle : ∫ x in E_solo i₀, g x ∂(sparseFeatureLaw 4 S) ≤
        ∑ i : Fin 4, ∫ x in E_solo i, g x ∂(sparseFeatureLaw 4 S) :=
      Finset.single_le_sum (fun i _ => setIntegral_nonneg (hEsolo_meas i) (hg_solo_nn i)) (Finset.mem_univ i₀)
    linarith
  -- Step 5: Measure of `E_goodᶜ` is `≤ 6 (1 - S)^2`, and `g x ≥ -2` a.e. on `E_goodᶜ`!
  have hmeas_Egood : sparseFeatureLaw 4 S E_good = ENNReal.ofReal (S ^ 4 + 4 * S ^ 3 * (1 - S)) := by
    dsimp [E_good]
    rw [measure_union hdisj_zero (MeasurableSet.iUnion hEsolo_meas),
      measure_iUnion hdisj_solo hEsolo_meas, tsum_fintype]
    have hm0 : sparseFeatureLaw 4 S E_zero = ENNReal.ofReal (S ^ 4) := by
      unfold sparseFeatureLaw; rw [Measure.pi_pi]
      simp [coordMeasure_zero, ENNReal.ofReal_pow (le_of_lt hS0)]
    have hmi : ∀ i : Fin 4, sparseFeatureLaw 4 S (E_solo i) = ENNReal.ofReal (S ^ 3 * (1 - S)) := by
      intro i; unfold sparseFeatureLaw; rw [Measure.pi_pi]
      have hprod : ∏ j : Fin 4, coordMeasure S (if j = i then Set.Ioc 0 1 else {0}) =
          coordMeasure S (Set.Ioc 0 1) * ∏ j ∈ Finset.univ.erase i, coordMeasure S {0} := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
        congr 1; apply Finset.prod_congr rfl; intro j hj
        rw [if_neg (Finset.ne_of_mem_erase hj)]
      rw [hprod, coordMeasure_Ioc, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, coordMeasure_zero]
      rw [← ENNReal.ofReal_pow (le_of_lt hS0), ← ENNReal.ofReal_mul (by linarith)]
      ring_nf
    rw [hm0]
    simp_rw [hmi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4S : 0 ≤ 4 * (S ^ 3 * (1 - S)) :=
      mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (le_of_lt hS0) 3) (by linarith))
    rw [show ((4 : ℕ) : ENNReal) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (pow_nonneg (le_of_lt hS0) 4) h4S]
    ring_nf
  have hmeas_compl : (sparseFeatureLaw 4 S E_goodᶜ).toReal ≤ 6 * (1 - S) ^ 2 := by
    rw [measure_compl hEgood_meas (measure_ne_top _ _), measure_univ, hmeas_Egood]
    rw [show (1 : ENNReal) = ENNReal.ofReal 1 by norm_num,
      ← ENNReal.ofReal_sub 1 (by nlinarith [pow_nonneg (le_of_lt hS0) 3]),
      ENNReal.toReal_ofReal (by
        have : 1 - (S ^ 4 + 4 * S ^ 3 * (1 - S)) = (1 - S) ^ 2 * (1 + 2 * S + 3 * S ^ 2) := by ring
        rw [this]; positivity)]
    have : 1 - (S ^ 4 + 4 * S ^ 3 * (1 - S)) = (1 - S) ^ 2 * (1 + 2 * S + 3 * S ^ 2) := by ring
    have h6 : 1 + 2 * S + 3 * S ^ 2 ≤ 6 := by nlinarith [hS0, hS1]
    rw [this]; nlinarith [sq_nonneg (1 - S), h6]
  have hint_compl : -(12 * (1 - S) ^ 2) ≤ ∫ x in E_goodᶜ, g x ∂(sparseFeatureLaw 4 S) := by
    have hle : ∫ _x in E_goodᶜ, (-2 : ℝ) ∂(sparseFeatureLaw 4 S) ≤
        ∫ x in E_goodᶜ, g x ∂(sparseFeatureLaw 4 S) := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hg_int.integrableOn ?_
      filter_upwards [ae_restrict_of_ae (sparseFeatureLaw_ae_Icc 4 (le_of_lt hS0) (le_of_lt hS1))] with x hx
      have hns : normSq (matVec (W_cross n hn) x) ≤ 2 := by
        have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp at h
        have hmv_eq : ∀ k : Fin n, matVec (W_cross n hn) x k =
            (x 0 - x 1) * stdBasis (⟨0, by omega⟩ : Fin n) k +
            (x 2 - x 3) * stdBasis (⟨1, by omega⟩ : Fin n) k := by
          intro k; unfold matVec W_cross; rw [Fin.sum_univ_four]
          change stdBasis ⟨0, by omega⟩ k * x 0 + (-stdBasis ⟨0, by omega⟩ k) * x 1 +
            stdBasis ⟨1, by omega⟩ k * x 2 + (-stdBasis ⟨1, by omega⟩ k) * x 3 = _
          ring
        have hns_eq : normSq (matVec (W_cross n hn) x) = (x 0 - x 1) ^ 2 + (x 2 - x 3) ^ 2 := by
          unfold normSq dot
          simp_rw [hmv_eq]
          have hterm : ∀ k : Fin n,
              ((x 0 - x 1) * stdBasis (⟨0, by omega⟩ : Fin n) k + (x 2 - x 3) * stdBasis (⟨1, by omega⟩ : Fin n) k) *
              ((x 0 - x 1) * stdBasis (⟨0, by omega⟩ : Fin n) k + (x 2 - x 3) * stdBasis (⟨1, by omega⟩ : Fin n) k) =
              (x 0 - x 1) ^ 2 * (stdBasis (⟨0, by omega⟩ : Fin n) k * stdBasis ⟨0, by omega⟩ k) +
              (x 2 - x 3) ^ 2 * (stdBasis (⟨1, by omega⟩ : Fin n) k * stdBasis ⟨1, by omega⟩ k) := by
            intro k; unfold stdBasis
            by_cases hk0 : k = ⟨0, by omega⟩
            · subst hk0; simp [h01]; ring
            · by_cases hk1 : k = ⟨1, by omega⟩
              · subst hk1; simp [h01.symm]; ring
              · simp [hk0, hk1]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          change (x 0 - x 1) ^ 2 * normSq (stdBasis ⟨0, by omega⟩) +
            (x 2 - x 3) ^ 2 * normSq (stdBasis ⟨1, by omega⟩) = _
          rw [normSq_stdBasis, normSq_stdBasis]; ring
        rw [hns_eq]
        have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
        nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2]
      have hDnn : 0 ≤ sparseLoss (matVec (W_cross n hn) x) D α := sparseLoss_nonneg _ D (le_of_lt hα0)
      have hSub : sparseLoss (matVec (W_cross n hn) x) Dstar α ≤ 2 :=
        le_trans (sparseLoss_le_normSq _ Dstar (le_of_lt hα0)) hns
      dsimp [g]; linarith
    rw [setIntegral_const, smul_eq_mul] at hle
    change ((sparseFeatureLaw 4 S) E_goodᶜ).toReal * (-2) ≤ _ at hle
    linarith
  -- Step 6: Combine to obtain `popObj D > popObj Dstar`, contradicting global optimality of `D`!
  have hpop_diff : popObj (W_cross n hn) S α D - popObj (W_cross n hn) S α Dstar =
      ∫ x, g x ∂(sparseFeatureLaw 4 S) := by
    unfold popObj
    rw [integral_sub
      (sparseLoss_integrable (W_cross n hn) D (le_of_lt hS0) (le_of_lt hS1) hα0)
      (sparseLoss_integrable (W_cross n hn) Dstar (le_of_lt hS0) (le_of_lt hS1) hα0)]
  have htotal : (∫ x in E_good, g x ∂(sparseFeatureLaw 4 S)) +
      (∫ x in E_goodᶜ, g x ∂(sparseFeatureLaw 4 S)) = ∫ x, g x ∂(sparseFeatureLaw 4 S) :=
    integral_add_compl hEgood_meas hg_int
  have hgt : 0 < popObj (W_cross n hn) S α D - popObj (W_cross n hn) S α Dstar := by
    rw [hpop_diff, ← htotal]
    have hmul : 12 * (1 - S) ^ 2 < S ^ 3 * (1 - S) * delta1D α ε := by nlinarith
    linarith
  have hmin := hD.2 Dstar hDstar_feas
  linarith

#print axioms REC_antipodal_cross_all_d

/-! ## Section 11: Theorem 5 — Signed-Coherence Refutation Algebraic & Integral Core (`W_sim ∈ ℝ^{3 × 4}`) -/

/-- The 3-fold rotationally balanced deformed tetrahedron `W_sim ∈ ℝ^{3 × 4}` with
`μ(W_sim) = 1/2 < 1` and `μ_+(W_sim) = -1/8 < 0`. -/
def W_sim : Fin 4 → (Fin 3 → ℝ) :=
  ![ ![0, 0, 1],
     ![Real.sqrt 3 / 2, 0, -1 / 2],
     ![-Real.sqrt 3 / 4, 3 / 4, -1 / 2],
     ![-Real.sqrt 3 / 4, -3 / 4, -1 / 2] ]

lemma unitNormCols_W_sim : UnitNormCols W_sim := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  intro i; fin_cases i <;> unfold W_sim normSq dot <;>
    simp [Fin.sum_univ_three] <;> nlinarith [h3]

lemma dot_W_sim_offdiag {i j : Fin 4} (hij : i ≠ j) :
    dot (W_sim i) (W_sim j) = -1 / 2 ∨ dot (W_sim i) (W_sim j) = -1 / 8 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | exact absurd rfl hij
    | (left; unfold W_sim dot; simp [Fin.sum_univ_three]; done)
    | (right; unfold W_sim dot; simp [Fin.sum_univ_three]; nlinarith [h3])

theorem coherence_W_sim : coherence W_sim = 1 / 2 := by
  have hu := unitNormCols_W_sim
  have hne : ∀ i : Fin 4, W_sim i ≠ 0 := fun i h => by
    have := hu i; rw [h, (normSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this
  have hd01 : dot (W_sim 0) (W_sim 1) = -1 / 2 := by
    unfold W_sim dot; simp [Fin.sum_univ_three]
  unfold coherence
  apply le_antisymm
  · apply csSup_le ⟨0, Set.mem_union_right _ (Set.mem_singleton 0)⟩
    rintro r (⟨i, j, hij, _, _, rfl⟩ | rfl)
    · rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
      rcases dot_W_sim_offdiag hij with h | h <;> (rw [h]; norm_num)
    · norm_num
  · apply le_csSup
    · refine ⟨1 / 2, ?_⟩
      rintro r (⟨i, j, hij, _, _, rfl⟩ | rfl)
      · rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
        rcases dot_W_sim_offdiag hij with h | h <;> (rw [h]; norm_num)
      · norm_num
    · left
      refine ⟨0, 1, by decide, hne 0, hne 1, ?_⟩
      rw [unitDir_of_unit (hu 0), unitDir_of_unit (hu 1), hd01]; norm_num

theorem signedCoherence_W_sim : signedCoherence W_sim = -1 / 8 := by
  have hu := unitNormCols_W_sim
  have hne : ∀ i : Fin 4, W_sim i ≠ 0 := fun i h => by
    have := hu i; rw [h, (normSq_eq_zero_iff 0).mpr rfl] at this; norm_num at this
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hd12 : dot (W_sim 1) (W_sim 2) = -1 / 8 := by
    unfold W_sim dot; simp [Fin.sum_univ_three]; nlinarith [h3]
  have hex : ∃ i j : Fin 4, i ≠ j ∧ W_sim i ≠ 0 ∧ W_sim j ≠ 0 :=
    ⟨1, 2, by decide, hne 1, hne 2⟩
  unfold signedCoherence
  rw [dif_pos hex]
  have hne_s : { r : ℝ | ∃ i j : Fin 4, i ≠ j ∧ W_sim i ≠ 0 ∧ W_sim j ≠ 0 ∧
      r = dot (unitDir (W_sim i)) (unitDir (W_sim j)) }.Nonempty :=
    ⟨-1 / 8, 1, 2, by decide, hne 1, hne 2, by rw [unitDir_of_unit (hu 1), unitDir_of_unit (hu 2), hd12]⟩
  apply le_antisymm
  · apply csSup_le hne_s
    rintro r ⟨i, j, hij, _, _, rfl⟩
    rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
    rcases dot_W_sim_offdiag hij with h | h
    · rw [h]; norm_num
    · rw [h]
  · apply le_csSup
    · refine ⟨-1 / 8, ?_⟩
      rintro r ⟨i, j, hij, _, _, rfl⟩
      rw [unitDir_of_unit (hu i), unitDir_of_unit (hu j)]
      rcases dot_W_sim_offdiag hij with h | h
      · rw [h]; norm_num
      · rw [h]
    · exact ⟨1, 2, by decide, hne 1, hne 2, by
        rw [unitDir_of_unit (hu 1), unitDir_of_unit (hu 2), hd12]⟩

/-- Simultaneous strict improvement over `W_cross 3` in BOTH unsigned coherence `μ` AND signed
coherence `μ_+`! -/
theorem W_sim_strictly_lower_both_coherences :
    coherence W_sim < coherence (W_cross 3 (by norm_num)) ∧
      signedCoherence W_sim < signedCoherence (W_cross 3 (by norm_num)) := by
  rw [coherence_W_sim, coherence_W_cross, signedCoherence_W_sim, signedCoherence_W_cross]
  norm_num

/-- Exact polynomial identity for `‖W_sim x‖_2^2`. -/
theorem W_sim_normSq_identity (x : Fin 4 → ℝ) :
    normSq (matVec W_sim x) =
      (x 0 - (x 1 + x 2 + x 3) / 2) ^ 2 +
      (3 / 8 : ℝ) * ((x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 2 - x 3) ^ 2) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  unfold normSq dot matVec W_sim
  simp [Fin.sum_univ_three, Fin.sum_univ_four]
  nlinarith [h3]

/-- Exact box upper bound: `‖W_sim x‖_2^2 ≤ 9/4` on `[0, 1]^4`, and `≤ 1` whenever `y_3 ≥ 0`. -/
theorem W_sim_normSq_le_nine_fourths {x : Fin 4 → ℝ}
    (hx : ∀ i : Fin 4, 0 ≤ x i ∧ x i ≤ 1) :
    normSq (matVec W_sim x) ≤ 9 / 4 := by
  rw [W_sim_normSq_identity]
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  -- Expand as `x0^2 - x0(x1+x2+x3) + (x1^2+x2^2+x3^2) - (1/4)(x1 x2 + x1 x3 + x2 x3) ≤ 9/4`!
  have hid : (x 0 - (x 1 + x 2 + x 3) / 2) ^ 2 +
      (3 / 8 : ℝ) * ((x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 2 - x 3) ^ 2) =
      x 0 * (x 0 - (x 1 + x 2 + x 3)) +
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - (1 / 4 : ℝ) * (x 1 * x 2 + x 1 * x 3 + x 2 * x 3)) := by ring
  rw [hid]
  -- `x0 (x0 - s) ≤ max(0, 1 - s)` and `x1^2+x2^2+x3^2 - (1/4)(x1 x2+x1 x3+x2 x3) ≤ 9/4`!
  have hquad : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - (1 / 4 : ℝ) * (x 1 * x 2 + x 1 * x 3 + x 2 * x 3) ≤
      9 / 4 := by
    have h4 : 4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - (x 1 * x 2 + x 1 * x 3 + x 2 * x 3) ≤ 9 := by
      -- Convex in each variable: `4 a^2 - a(b+c) ≤ max(0, 4 - (b+c))`!
      have ha : x 1 ^ 2 ≤ x 1 := by nlinarith
      have hb : x 2 ^ 2 ≤ x 2 := by nlinarith
      have hc : x 3 ^ 2 ≤ x 3 := by nlinarith
      -- `4(a+b+c) - (ab+bc+ca) - 9 = -(1-a)(1-b) - (1-b)(1-c) - (1-c)(1-a) - 3(1-a) - ...`?
      -- Check: `9 - (4(a+b+c) - (ab+bc+ca)) = (1-a)(1-b) + (1-b)(1-c) + (1-c)(1-a) + 2((1-a)+(1-b)+(1-c))`!
      have hid2 : 9 - (4 * (x 1 + x 2 + x 3) - (x 1 * x 2 + x 1 * x 3 + x 2 * x 3)) =
          (1 - x 1) * (1 - x 2) + (1 - x 2) * (1 - x 3) + (1 - x 3) * (1 - x 1) +
          2 * ((1 - x 1) + (1 - x 2) + (1 - x 3)) - 3 * 0 := by ring
      -- Wait: check at (1, 1, 0): 4(2) - 1 = 7 <= 9; hid2: 0 + 0 + 0 + 2(1) = 2! YES!
      -- Check at (1, 0, 0): 4(1) - 0 = 4 <= 9; hid2: 0 + 1 + 0 + 2(2) = 5! YES!
      -- Check at (0, 0, 0): 0 <= 9; hid2: 1 + 1 + 1 + 2(3) = 9! YES!
      nlinarith [mul_nonneg (sub_nonneg.mpr h1.2) (sub_nonneg.mpr h2.2),
        mul_nonneg (sub_nonneg.mpr h2.2) (sub_nonneg.mpr h3.2),
        mul_nonneg (sub_nonneg.mpr h3.2) (sub_nonneg.mpr h1.2)]
    linarith
  by_cases hs : x 0 ≤ x 1 + x 2 + x 3
  · have : x 0 * (x 0 - (x 1 + x 2 + x 3)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.1 (by linarith)
    linarith
  · push Not at hs
    -- Here `x1 + x2 + x3 < x0 ≤ 1`, so `x1^2 + x2^2 + x3^2 ≤ (x1+x2+x3)^2 ≤ 1`, hence total `≤ 1 + 1 ≤ 9/4`!
    have hsum1 : x 1 + x 2 + x 3 ≤ 1 := by linarith
    have hsq1 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by nlinarith
    have hx0 : x 0 * (x 0 - (x 1 + x 2 + x 3)) ≤ 1 := by nlinarith
    have hprod_nn : 0 ≤ x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := by nlinarith
    linarith

/-- Exact 2-sparse force margin for `W_sim` at `S = 999 / 1000`, `α = 1`:
`S^2 (1 - S)^2 (11159 √3 / 460992) > (27 / 2) (1 - S)^3`. -/
theorem W_sim_force_margin_pos :
    let S : ℝ := 999 / 1000
    (27 / 2 : ℝ) * (1 - S) ^ 3 < S ^ 2 * (1 - S) ^ 2 * (11159 * Real.sqrt 3 / 460992) := by
  intro S
  have hsq3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
    have : (173 / 100 : ℝ) ^ 2 < 3 := by norm_num
    calc (173 / 100 : ℝ) = Real.sqrt ((173 / 100) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) this
  dsimp [S]
  nlinarith

#print axioms W_sim_strictly_lower_both_coherences
#print axioms W_sim_normSq_identity
#print axioms W_sim_normSq_le_nine_fourths
#print axioms W_sim_force_margin_pos

end MaisO46



