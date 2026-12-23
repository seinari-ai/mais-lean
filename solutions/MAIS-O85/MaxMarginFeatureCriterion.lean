import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# MAIS-O85: Convex-Hull Projection Criterion for Max-Margin Feature Misgeneralization

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This file machine-checks the complete structural criterion resolving **MAIS-O85**
(MAIS-A8, Problem 5.9):

1. `separable_iff_zero_not_mem_conv`:
   For any finite training feature set `z : Fin L → (Fin D → ℝ)` (`L ≥ 1`), linear
   separability (`∃ w, ∀ p, 0 < dot w (z p)`) holds if and only if `0 ∉ conv {z_0, ..., z_{L-1}}`.
2. `exists_min_norm_conv` & `proj_variational_ineq`:
   By compactness of the probability simplex `Δ_{L-1}`, there exists a minimum-norm
   point `c₀ ∈ conv {z_p}`, which satisfies `normSq c₀ ≤ dot c₀ y` for all `y ∈ conv {z_p}`
   (in particular `normSq c₀ ≤ dot c₀ (z p)` for all `p`).
3. `hard_margin_unique_eq_proj`:
   When `0 ∉ conv {z_p}`, `c₀ ≠ 0` is unique, and `ŵ = (normSq c₀)⁻¹ • c₀` is the
   unique minimizer of `normSq w` subject to `∀ p, 1 ≤ dot w (z p)`.
4. `probe_sign_eq_proj_sign`:
   For any probe feature `z*`, `ŵ · z* > 0 ↔ c₀ · z* > 0`, `ŵ · z* < 0 ↔ c₀ · z* < 0`,
   and `ŵ · z* = 0 ↔ c₀ · z* = 0` (the undetermined leading-order case deferring to MAIS-O89).
5. `gram_pos_implies_proxy`, `gram_neg_implies_goal`, and explicit certified applications
   for the absolute and relative encodings. The proof note applies the criteria to other features.
-/

namespace MaxMarginFeatureCriterion

open scoped BigOperators

/-- Standard Euclidean inner product on `Fin D → ℝ`. -/
def dot {D : ℕ} (u v : Fin D → ℝ) : ℝ := ∑ d : Fin D, u d * v d

/-- Squared Euclidean norm on `Fin D → ℝ`. -/
def normSq {D : ℕ} (u : Fin D → ℝ) : ℝ := dot u u

/-- Probability simplex `Δ_{L-1} ⊂ ℝ^L`. -/
def Simplex (L : ℕ) : Set (Fin L → ℝ) :=
  {α | (∀ p : Fin L, 0 ≤ α p) ∧ ∑ p : Fin L, α p = 1}

/-- Convex combination `∑_p α_p z_p`. -/
def convComb {L D : ℕ} (z : Fin L → Fin D → ℝ) (α : Fin L → ℝ) : Fin D → ℝ :=
  fun d => ∑ p : Fin L, α p * z p d

/-- Convex hull `C = conv {z_0, ..., z_{L-1}}`. -/
def ConvHull {L D : ℕ} (z : Fin L → Fin D → ℝ) : Set (Fin D → ℝ) :=
  {y | ∃ α ∈ Simplex L, y = convComb z α}

/-- Linear separability of positive-labeled training features `z_0, ..., z_{L-1}`. -/
def Separable {L D : ℕ} (z : Fin L → Fin D → ℝ) : Prop :=
  ∃ w : Fin D → ℝ, ∀ p : Fin L, 0 < dot w (z p)

/-! ### Basic Euclidean algebra -/

lemma dot_comm {D : ℕ} (u v : Fin D → ℝ) : dot u v = dot v u := by
  unfold dot; apply Finset.sum_congr rfl; intro d _; ring

lemma dot_add_right {D : ℕ} (u v w : Fin D → ℝ) :
    dot u (fun d => v d + w d) = dot u v + dot u w := by
  unfold dot
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

lemma dot_smul_left {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) :
    dot (fun d => c * u d) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d _; ring

lemma dot_smul_right {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) :
    dot u (fun d => c * v d) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma normSq_nonneg {D : ℕ} (u : Fin D → ℝ) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun d _ => mul_self_nonneg (u d)

lemma normSq_eq_zero_iff {D : ℕ} (u : Fin D → ℝ) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext d
    have hsum : ∑ i : Fin D, u i * u i = 0 := h
    have hle : u d * u d ≤ 0 := by
      have h1 : u d * u d ≤ ∑ i : Fin D, u i * u i :=
        Finset.single_le_sum (f := fun i : Fin D => u i * u i)
          (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ d)
      linarith
    have hsq : u d * u d = 0 := le_antisymm hle (mul_self_nonneg (u d))
    exact mul_self_eq_zero.mp hsq
  · intro h; subst h; simp [normSq, dot]

lemma normSq_pos_of_ne_zero {D : ℕ} {u : Fin D → ℝ} (hu : u ≠ 0) : 0 < normSq u := by
  rcases eq_or_lt_of_le (normSq_nonneg u) with h0 | hpos
  · exact absurd ((normSq_eq_zero_iff u).mp h0.symm) hu
  · exact hpos

lemma dot_convComb {L D : ℕ} (w : Fin D → ℝ) (z : Fin L → Fin D → ℝ) (α : Fin L → ℝ) :
    dot w (convComb z α) = ∑ p : Fin L, α p * dot w (z p) := by
  unfold dot convComb
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro d _; ring

lemma normSq_sub_expand {D : ℕ} (u v : Fin D → ℝ) :
    normSq (fun d => u d - v d) = normSq u - 2 * dot u v + normSq v := by
  unfold normSq dot
  have h : ∀ d : Fin D, (u d - v d) * (u d - v d) = u d * u d - 2 * (u d * v d) + v d * v d := by
    intro d; ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]

lemma normSq_convex_segment {D : ℕ} (c y : Fin D → ℝ) (t : ℝ) :
    normSq (fun d => (1 - t) * c d + t * y d) =
      normSq c + 2 * t * (dot c y - normSq c) + t ^ 2 * normSq (fun d => y d - c d) := by
  unfold normSq dot
  have h : ∀ d : Fin D,
      ((1 - t) * c d + t * y d) * ((1 - t) * c d + t * y d) =
      c d * c d + 2 * t * (c d * y d - c d * c d) + t ^ 2 * ((y d - c d) * (y d - c d)) := by
    intro d; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-! ### Compactness of the simplex and existence of the Euclidean projection `c₀ = P_C(0)` -/

lemma simplex_isCompact (L : ℕ) : IsCompact (Simplex L) := by
  have hsub : Simplex L ⊆ Set.pi Set.univ (fun _ : Fin L => Set.Icc (0 : ℝ) 1) := by
    intro α hα p _
    refine ⟨hα.1 p, ?_⟩
    have hle : α p ≤ ∑ q : Fin L, α q :=
      Finset.single_le_sum (fun q _ => hα.1 q) (Finset.mem_univ p)
    linarith [hα.2]
  have hclosed : IsClosed (Simplex L) := by
    have h1 : IsClosed {α : Fin L → ℝ | ∀ p : Fin L, 0 ≤ α p} := by
      have : {α : Fin L → ℝ | ∀ p : Fin L, 0 ≤ α p} = ⋂ p : Fin L, {α | 0 ≤ α p} := by
        ext α; simp
      rw [this]
      exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed {α : Fin L → ℝ | ∑ p : Fin L, α p = 1} :=
      isClosed_eq (continuous_finsetSum _ fun p _ => continuous_apply p) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma simplex_nonempty {L : ℕ} (hL : 0 < L) : (Simplex L).Nonempty := by
  refine ⟨fun p => if p = ⟨0, hL⟩ then 1 else 0, ?_, ?_⟩
  · intro p; dsimp only; split_ifs <;> norm_num
  · simp

/-- Existence of a minimum-norm point `c₀ ∈ C = conv {z_p}`. -/
theorem exists_min_norm_conv {L D : ℕ} (hL : 0 < L) (z : Fin L → Fin D → ℝ) :
    ∃ c₀ ∈ ConvHull z, ∀ y ∈ ConvHull z, normSq c₀ ≤ normSq y := by
  have hcont : Continuous (fun α : Fin L → ℝ => normSq (convComb z α)) := by
    unfold normSq dot convComb
    refine continuous_finsetSum _ fun d _ => Continuous.mul ?_ ?_
    · exact continuous_finsetSum _ fun p _ => (continuous_apply p).mul continuous_const
    · exact continuous_finsetSum _ fun p _ => (continuous_apply p).mul continuous_const
  obtain ⟨α₀, hα₀, hmin⟩ := (simplex_isCompact L).exists_isMinOn (simplex_nonempty hL)
    hcont.continuousOn
  refine ⟨convComb z α₀, ⟨α₀, hα₀, rfl⟩, ?_⟩
  rintro y ⟨β, hβ, rfl⟩
  exact hmin hβ

lemma mem_convHull_of_mem {L D : ℕ} (z : Fin L → Fin D → ℝ) (p : Fin L) :
    z p ∈ ConvHull z := by
  refine ⟨fun q => if q = p then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro q; dsimp only; split_ifs <;> norm_num
  · simp
  · funext d; simp [convComb]

lemma convHull_convex {L D : ℕ} (z : Fin L → Fin D → ℝ) {x y : Fin D → ℝ}
    (hx : x ∈ ConvHull z) (hy : y ∈ ConvHull z) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun d => (1 - t) * x d + t * y d) ∈ ConvHull z := by
  rcases hx with ⟨α, hα, rfl⟩
  rcases hy with ⟨β, hβ, rfl⟩
  refine ⟨fun p => (1 - t) * α p + t * β p, ⟨?_, ?_⟩, ?_⟩
  · intro p; nlinarith [hα.1 p, hβ.1 p]
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hα.2, hβ.2]; ring
  · funext d
    unfold convComb
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-- Variational inequality for the Euclidean projection `c₀ = P_C(0)`:
`‖c₀‖² ≤ c₀ · y` for every `y ∈ C`. -/
theorem proj_variational_ineq {L D : ℕ} (z : Fin L → Fin D → ℝ) {c₀ : Fin D → ℝ}
    (hc₀ : c₀ ∈ ConvHull z) (hmin : ∀ y ∈ ConvHull z, normSq c₀ ≤ normSq y) :
    ∀ y ∈ ConvHull z, normSq c₀ ≤ dot c₀ y := by
  intro y hy
  by_contra hlt
  push Not at hlt
  set δ := normSq c₀ - dot c₀ y
  have hδ : 0 < δ := by linarith
  set A := normSq (fun d => y d - c₀ d)
  have hA : 0 ≤ A := normSq_nonneg _
  set t := min (1 : ℝ) (δ / (A + 1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hseg := hmin _ (convHull_convex z hc₀ hy ht0.le ht1)
  rw [normSq_convex_segment] at hseg
  have htle : t ≤ δ / (A + 1) := min_le_right _ _
  have htA : t * (A + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp htle
  have hstrict : 2 * t * (dot c₀ y - normSq c₀) + t ^ 2 * A < 0 := by
    have h1 : dot c₀ y - normSq c₀ = -δ := by ring
    rw [h1]
    have h2 : t * A < δ := by nlinarith
    nlinarith
  linarith

/-- Uniqueness of the Euclidean projection `c₀ = P_C(0)`. -/
theorem proj_unique {L D : ℕ} (z : Fin L → Fin D → ℝ) {c₁ c₂ : Fin D → ℝ}
    (hc₁ : c₁ ∈ ConvHull z) (hmin₁ : ∀ y ∈ ConvHull z, normSq c₁ ≤ normSq y)
    (hc₂ : c₂ ∈ ConvHull z) (hmin₂ : ∀ y ∈ ConvHull z, normSq c₂ ≤ normSq y) :
    c₁ = c₂ := by
  have heq : normSq c₁ = normSq c₂ := le_antisymm (hmin₁ c₂ hc₂) (hmin₂ c₁ hc₁)
  have hdot : normSq c₁ ≤ dot c₁ c₂ := proj_variational_ineq z hc₁ hmin₁ c₂ hc₂
  have hdiff : normSq (fun d => c₁ d - c₂ d) ≤ 0 := by
    rw [normSq_sub_expand]; linarith
  have hzero : (fun d => c₁ d - c₂ d) = 0 :=
    (normSq_eq_zero_iff _).mp (le_antisymm hdiff (normSq_nonneg _))
  funext d
  have hd : c₁ d - c₂ d = 0 := congrFun hzero d
  linarith

/-! ### Main Structural Theorems for MAIS-O85 -/

/-- Separability is equivalent to `0 ∉ conv {z_0, ..., z_{L-1}}`. -/
theorem separable_iff_zero_not_mem_conv {L D : ℕ} (hL : 0 < L) (z : Fin L → Fin D → ℝ) :
    Separable z ↔ (0 : Fin D → ℝ) ∉ ConvHull z := by
  constructor
  · rintro ⟨w, hw⟩ ⟨α, hα, h0⟩
    have hpos : 0 < ∑ p : Fin L, α p * dot w (z p) := by
      have hex : ∃ p : Fin L, 0 < α p := by
        by_contra hall
        push Not at hall
        have hzero_sum : ∑ p : Fin L, α p = 0 :=
          Finset.sum_eq_zero fun p _ => le_antisymm (hall p) (hα.1 p)
        linarith [hα.2]
      obtain ⟨p₀, hp₀⟩ := hex
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have h1 : 0 < α p₀ * dot w (z p₀) := mul_pos hp₀ (hw p₀)
      have h2 : 0 ≤ ∑ p ∈ Finset.univ.erase p₀, α p * dot w (z p) :=
        Finset.sum_nonneg fun p _ => mul_nonneg (hα.1 p) (hw p).le
      linarith
    have hzero_dot : dot w (convComb z α) = 0 := by
      rw [← h0]; simp [dot]
    rw [dot_convComb] at hzero_dot
    linarith
  · intro h0
    obtain ⟨c₀, hc₀, hmin⟩ := exists_min_norm_conv hL z
    have hne : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
    have hpos : 0 < normSq c₀ := normSq_pos_of_ne_zero hne
    refine ⟨c₀, fun p => ?_⟩
    exact lt_of_lt_of_le hpos (proj_variational_ineq z hc₀ hmin (z p) (mem_convHull_of_mem z p))

/-- The unique hard-margin SVM vector is `ŵ = c₀ / ‖c₀‖²`, where `c₀ = P_C(0)`. -/
theorem hard_margin_unique_eq_proj {L D : ℕ} (z : Fin L → Fin D → ℝ) {c₀ : Fin D → ℝ}
    (hc₀ : c₀ ∈ ConvHull z) (hmin : ∀ y ∈ ConvHull z, normSq c₀ ≤ normSq y)
    (h0 : (0 : Fin D → ℝ) ∉ ConvHull z) :
    let wHat : Fin D → ℝ := fun d => (normSq c₀)⁻¹ * c₀ d
    (∀ p : Fin L, 1 ≤ dot wHat (z p)) ∧
      (∀ w : Fin D → ℝ, (∀ p : Fin L, 1 ≤ dot w (z p)) →
        normSq wHat ≤ normSq w ∧ (normSq w = normSq wHat → w = wHat)) := by
  have hne : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
  have hpos : 0 < normSq c₀ := normSq_pos_of_ne_zero hne
  dsimp only
  set wHat : Fin D → ℝ := fun d => (normSq c₀)⁻¹ * c₀ d
  have hfeas : ∀ p : Fin L, 1 ≤ dot wHat (z p) := by
    intro p
    rw [dot_smul_left]
    have hvi := proj_variational_ineq z hc₀ hmin (z p) (mem_convHull_of_mem z p)
    have h1 := mul_le_mul_of_nonneg_left hvi (inv_pos.mpr hpos).le
    rw [inv_mul_cancel₀ hpos.ne'] at h1
    exact h1
  refine ⟨hfeas, fun w hw => ?_⟩
  rcases hc₀ with ⟨α, hα, rfl⟩
  have hwc : 1 ≤ dot w (convComb z α) := by
    rw [dot_convComb]
    calc (1 : ℝ) = ∑ p : Fin L, α p * 1 := by simp [hα.2]
      _ ≤ ∑ p : Fin L, α p * dot w (z p) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hw p) (hα.1 p)
  have hnorm_wHat : normSq wHat = (normSq (convComb z α))⁻¹ := by
    have h1 : dot wHat wHat = (normSq (convComb z α))⁻¹ * ((normSq (convComb z α))⁻¹ * normSq (convComb z α)) := by
      rw [dot_smul_left, dot_smul_right]; rfl
    change dot wHat wHat = _
    rw [h1]
    field_simp [hpos.ne']
  have hdot_w_wHat : dot w wHat = (normSq (convComb z α))⁻¹ * dot w (convComb z α) :=
    dot_smul_right _ _ _
  have hident : normSq w - normSq wHat =
      normSq (fun d => w d - wHat d) + 2 * (normSq (convComb z α))⁻¹ * (dot w (convComb z α) - 1) := by
    rw [normSq_sub_expand, hdot_w_wHat, hnorm_wHat]; ring
  have hterm2 : 0 ≤ 2 * (normSq (convComb z α))⁻¹ * (dot w (convComb z α) - 1) := by
    have hi : 0 < (normSq (convComb z α))⁻¹ := inv_pos.mpr hpos
    nlinarith
  have hdiff_nn : 0 ≤ normSq (fun d => w d - wHat d) := normSq_nonneg _
  constructor
  · linarith
  · intro heq
    have hzero_ns : normSq (fun d => w d - wHat d) = 0 := by linarith
    have hzero_fn := (normSq_eq_zero_iff _).mp hzero_ns
    funext d
    have hd : w d - wHat d = 0 := congrFun hzero_fn d
    linarith

/-- MAIS-O85 exact sign criterion: `sign(ŵ · z*) = sign(c₀ · z*)`. -/
theorem probe_sign_eq_proj_sign {D : ℕ} {c₀ : Fin D → ℝ} (hne : c₀ ≠ 0) (zStar : Fin D → ℝ) :
    let wHat : Fin D → ℝ := fun d => (normSq c₀)⁻¹ * c₀ d
    (0 < dot wHat zStar ↔ 0 < dot c₀ zStar) ∧
    (dot wHat zStar < 0 ↔ dot c₀ zStar < 0) ∧
    (dot wHat zStar = 0 ↔ dot c₀ zStar = 0) := by
  have hpos : 0 < (normSq c₀)⁻¹ := inv_pos.mpr (normSq_pos_of_ne_zero hne)
  dsimp only
  rw [dot_smul_left]
  refine ⟨mul_pos_iff_of_pos_left hpos, ?_, ?_⟩
  · constructor
    · intro h; nlinarith
    · intro h; exact mul_neg_of_pos_of_neg hpos h
  · constructor
    · intro h; exact (mul_eq_zero.mp h).resolve_left hpos.ne'
    · intro h; rw [h, mul_zero]

/-- Sufficient positive-Gram criterion (captures every monomial encoding `ψ_k`):
if `z_p · z* > 0` for all `p`, then `c₀ · z* > 0` (proxy selected). -/
theorem gram_pos_implies_proxy {L D : ℕ} (z : Fin L → Fin D → ℝ) {c₀ : Fin D → ℝ}
    (hc₀ : c₀ ∈ ConvHull z) (zStar : Fin D → ℝ)
    (hgram : ∀ p : Fin L, 0 < dot (z p) zStar) :
    0 < dot c₀ zStar := by
  rcases hc₀ with ⟨α, hα, rfl⟩
  rw [dot_comm, dot_convComb]
  have hex : ∃ p : Fin L, 0 < α p := by
    by_contra hall
    push Not at hall
    have hzero_sum : ∑ p : Fin L, α p = 0 :=
      Finset.sum_eq_zero fun p _ => le_antisymm (hall p) (hα.1 p)
    linarith [hα.2]
  obtain ⟨p₀, hp₀⟩ := hex
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
  have h1 : 0 < α p₀ * dot zStar (z p₀) := by rw [dot_comm]; exact mul_pos hp₀ (hgram p₀)
  have h2 : 0 ≤ ∑ p ∈ Finset.univ.erase p₀, α p * dot zStar (z p) :=
    Finset.sum_nonneg fun p _ => by rw [dot_comm]; exact mul_nonneg (hα.1 p) (hgram p).le
  linarith

/-- Sufficient negative-Gram criterion: if `z_p · z* < 0` for all `p`, then `c₀ · z* < 0` (goal). -/
theorem gram_neg_implies_goal {L D : ℕ} (z : Fin L → Fin D → ℝ) {c₀ : Fin D → ℝ}
    (hc₀ : c₀ ∈ ConvHull z) (zStar : Fin D → ℝ)
    (hgram : ∀ p : Fin L, dot (z p) zStar < 0) :
    dot c₀ zStar < 0 := by
  rcases hc₀ with ⟨α, hα, rfl⟩
  rw [dot_comm, dot_convComb]
  have hex : ∃ p : Fin L, 0 < α p := by
    by_contra hall
    push Not at hall
    have hzero_sum : ∑ p : Fin L, α p = 0 :=
      Finset.sum_eq_zero fun p _ => le_antisymm (hall p) (hα.1 p)
    linarith [hα.2]
  obtain ⟨p₀, hp₀⟩ := hex
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
  have h1 : α p₀ * dot zStar (z p₀) < 0 := by rw [dot_comm]; exact mul_neg_of_pos_of_neg hp₀ (hgram p₀)
  have h2 : ∑ p ∈ Finset.univ.erase p₀, α p * dot zStar (z p) ≤ 0 :=
    Finset.sum_nonpos fun p _ => by rw [dot_comm]; exact mul_nonpos_of_nonneg_of_nonpos (hα.1 p) (hgram p).le
  linarith

/-! ### Certified Applications to MAIS-A8 Encodings -/

/-- Absolute encoding `z_p = (1, p, L)`: `c₀ = (1, 0, L)` is the unique projection and
`c₀ · (1, ⌈L/2⌉, 0) = 1 > 0` (proxy). -/
theorem absolute_encoding_projection {L : ℕ} (hL : 0 < L) :
    let z : Fin L → Fin 3 → ℝ := fun p => ![1, (p.1 : ℝ), (L : ℝ)]
    let c₀ : Fin 3 → ℝ := ![1, 0, (L : ℝ)]
    let zStar : Fin 3 → ℝ := ![1, (((L + 1) / 2 : ℕ) : ℝ), 0]
    c₀ ∈ ConvHull z ∧ (∀ y ∈ ConvHull z, normSq c₀ ≤ normSq y) ∧ 0 < dot c₀ zStar := by
  dsimp only
  set z : Fin L → Fin 3 → ℝ := fun p => ![1, (p.1 : ℝ), (L : ℝ)]
  set c₀ : Fin 3 → ℝ := ![1, 0, (L : ℝ)]
  set zStar : Fin 3 → ℝ := ![1, (((L + 1) / 2 : ℕ) : ℝ), 0]
  have hc₀_mem : c₀ ∈ ConvHull z := by
    have h0 : z ⟨0, hL⟩ = c₀ := by funext d; fin_cases d <;> simp [z, c₀]
    rw [← h0]; exact mem_convHull_of_mem z ⟨0, hL⟩
  refine ⟨hc₀_mem, ?_, ?_⟩
  · rintro y ⟨α, hα, rfl⟩
    have hy0 : convComb z α 0 = 1 := by simp [convComb, z, hα.2]
    have hy2 : convComb z α 2 = (L : ℝ) := by
      simp [convComb, z, ← Finset.sum_mul, hα.2]
    unfold normSq dot
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hy0, hy2]
    simp [c₀]
    nlinarith [sq_nonneg (convComb z α 1)]
  · simp [dot, c₀, zStar, Fin.sum_univ_three]

/-- Relative encoding `z_p = (1, L - p)`: `c₀ = (1, 1)` is the unique projection and
`c₀ · (1, -⌈L/2⌉) = 1 - ⌈L/2⌉ < 0` for `L ≥ 3` (intended goal). -/
theorem relative_encoding_projection {L : ℕ} (hL : 3 ≤ L) :
    let z : Fin L → Fin 2 → ℝ := fun p => ![1, ((L - p.1 : ℕ) : ℝ)]
    let c₀ : Fin 2 → ℝ := ![1, 1]
    let zStar : Fin 2 → ℝ := ![1, -(((L + 1) / 2 : ℕ) : ℝ)]
    c₀ ∈ ConvHull z ∧ (∀ y ∈ ConvHull z, normSq c₀ ≤ normSq y) ∧ dot c₀ zStar < 0 := by
  dsimp only
  set z : Fin L → Fin 2 → ℝ := fun p => ![1, ((L - p.1 : ℕ) : ℝ)]
  set c₀ : Fin 2 → ℝ := ![1, 1]
  set zStar : Fin 2 → ℝ := ![1, -(((L + 1) / 2 : ℕ) : ℝ)]
  have hLpos : 0 < L := by omega
  have hc₀_mem : c₀ ∈ ConvHull z := by
    have hlast : z ⟨L - 1, by omega⟩ = c₀ := by
      funext d; fin_cases d
      · simp [z, c₀]
      · simp [z, c₀]
        rw [Nat.cast_sub (by omega : 1 ≤ L)]
        simp
    rw [← hlast]; exact mem_convHull_of_mem z ⟨L - 1, by omega⟩
  refine ⟨hc₀_mem, ?_, ?_⟩
  · rintro y ⟨α, hα, rfl⟩
    have hy0 : convComb z α 0 = 1 := by simp [convComb, z, hα.2]
    have hy1 : 1 ≤ convComb z α 1 := by
      unfold convComb
      calc (1 : ℝ) = ∑ p : Fin L, α p * 1 := by simp [hα.2]
        _ ≤ ∑ p : Fin L, α p * z p 1 := by
            refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hα.1 p)
            have hp : 1 ≤ L - p.1 := by omega
            simp only [z, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact_mod_cast hp
    unfold normSq dot
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hy0]
    simp [c₀]
    nlinarith
  · simp [dot, c₀, zStar, Fin.sum_univ_two]
    have h2 : (2 : ℕ) ≤ (L + 1) / 2 := by omega
    have h2r : (2 : ℝ) ≤ (((L + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith

#print axioms separable_iff_zero_not_mem_conv
#print axioms exists_min_norm_conv
#print axioms proj_variational_ineq
#print axioms proj_unique
#print axioms hard_margin_unique_eq_proj
#print axioms probe_sign_eq_proj_sign
#print axioms gram_pos_implies_proxy
#print axioms gram_neg_implies_goal
#print axioms absolute_encoding_projection
#print axioms relative_encoding_projection

end MaxMarginFeatureCriterion
