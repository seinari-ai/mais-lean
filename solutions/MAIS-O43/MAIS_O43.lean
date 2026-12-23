-- *Prepared by Seinari's AI-assisted research group (Talya and Sara).*
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace MAISO43

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Definition 4.1 of MAIS-A3: `Ψ` ε-recovers `Φ` if there is an injection `τ : Fin m → Fin M`
with `⟪Ψ (τ i), Φ i⟫ ≥ 1 - ε` for every feature `i`. -/
def Recovers {n m M : ℕ} (Φ : Fin m → Vec n) (Ψ : Fin M → Vec n) (ε : ℝ) : Prop :=
  ∃ τ : Fin m → Fin M, Function.Injective τ ∧ ∀ i : Fin m, 1 - ε ≤ ⟪Ψ (τ i), Φ i⟫

/-- **Theorem 1 (Pigeonhole impossibility for undercomplete dictionaries).**
Whenever `M < m`, no dictionary `Ψ ∈ U_{n,M}` can ε-recover `Φ ∈ U_{n,m}` for any ε.
In particular, across all 55 cells of MAIS-O43 with `M = 128 < 256 = m`, the recovery
fraction is identically zero. -/
theorem pigeonhole_no_recovery {n m M : ℕ} (hM : M < m)
    (Φ : Fin m → Vec n) (Ψ : Fin M → Vec n) (ε : ℝ) :
    ¬ Recovers Φ Ψ ε := by
  rintro ⟨τ, hτ, _⟩
  have hle : Fintype.card (Fin m) ≤ Fintype.card (Fin M) :=
    Fintype.card_le_of_injective τ hτ
  simp only [Fintype.card_fin] at hle
  omega

/-- The scalar Huber / soft-thresholding energy `h_λ(t) = min_{z ≥ 0} (½(t - z)² + λ z)`. -/
def huber (lam t : ℝ) : ℝ :=
  if t ≤ lam then (1 / 2) * t ^ 2 else lam * t - (1 / 2) * lam ^ 2

/-- Scalar identity: for any `x ∈ ℝ` and `lam ≥ 0`, soft-thresholding with two antipodal
ReLU units `(ReLU(x - lam), ReLU(-x - lam))` achieves exact energy `huber lam |x|`. -/
lemma scalar_antipodal_huber (lam x : ℝ) (hlam : 0 ≤ lam) :
    let zp := max 0 (x - lam)
    let zm := max 0 (-x - lam)
    (1 / 2) * (x - (zp - zm)) ^ 2 + lam * (zp + zm) = huber lam |x| := by
  dsimp only [huber]
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0]
    have hm : max 0 (-x - lam) = 0 := max_eq_left (by linarith)
    rw [hm]
    by_cases hxl : x ≤ lam
    · simp only [hxl, ↓reduceIte, max_eq_left (by linarith : x - lam ≤ 0)]; ring
    · push Not at hxl
      have hnl : ¬ x ≤ lam := not_le.mpr hxl
      simp only [hnl, ↓reduceIte, max_eq_right (by linarith : 0 ≤ x - lam)]; ring
  · push Not at hx0
    rw [abs_of_neg hx0]
    have hp : max 0 (x - lam) = 0 := max_eq_left (by linarith)
    rw [hp]
    by_cases hxl : -x ≤ lam
    · simp only [hxl, ↓reduceIte, max_eq_left (by linarith : -x - lam ≤ 0)]; ring
    · push Not at hxl
      have hnl : ¬ -x ≤ lam := not_le.mpr hxl
      simp only [hnl, ↓reduceIte, max_eq_right (by linarith : 0 ≤ -x - lam)]; ring

/-- `huber lam t ≤ lam * t` for all `lam ≥ 0`, `t ≥ 0`. -/
lemma huber_le_mul (lam t : ℝ) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    huber lam t ≤ lam * t := by
  unfold huber
  split_ifs with h
  · nlinarith
  · nlinarith

/-- Pointwise centered amortized SAE loss for dictionary `Ψ`, encoder `(W, b)`, penalty `lam`. -/
def saeLoss {n M : ℕ} (Ψ : Fin M → Vec n) (W : Fin M → Vec n) (b : Fin M → ℝ)
    (lam : ℝ) (y : Vec n) : ℝ :=
  let c : Fin M → ℝ := fun j => max 0 (⟪W j, y⟫ + b j)
  (1 / 2) * ‖y - ∑ j : Fin M, c j • Ψ j‖ ^ 2 + lam * ∑ j : Fin M, c j

/-- Signed-orthonormal-basis (antipodal) dictionary `Ψ_Q` in `U_{n, M}` for `2 * n ≤ M`.
Atoms `2r` and `2r + 1` hold `+q_r` and `-q_r`; extra atoms `j ≥ 2n` hold a fixed unit vector `u0`. -/
def signedONBDict {n : ℕ} (M : ℕ) (Q : OrthonormalBasis (Fin n) ℝ (Vec n))
    (u0 : Vec n) (j : Fin M) : Vec n :=
  if h : j.val / 2 < n then
    if j.val % 2 = 0 then Q ⟨j.val / 2, h⟩ else -Q ⟨j.val / 2, h⟩
  else u0

def signedONBEnc {n : ℕ} (M : ℕ) (Q : OrthonormalBasis (Fin n) ℝ (Vec n)) (j : Fin M) : Vec n :=
  if h : j.val / 2 < n then
    if j.val % 2 = 0 then Q ⟨j.val / 2, h⟩ else -Q ⟨j.val / 2, h⟩
  else 0

def signedONBBias (n M : ℕ) (lam : ℝ) (j : Fin M) : ℝ :=
  if j.val / 2 < n then -lam else 0

lemma signedONBDict_unit {n : ℕ} (M : ℕ) (Q : OrthonormalBasis (Fin n) ℝ (Vec n))
    (u0 : Vec n) (hu0 : ‖u0‖ = 1) (j : Fin M) :
    ‖signedONBDict M Q u0 j‖ = 1 := by
  unfold signedONBDict
  split_ifs with h1 h2
  · exact Q.orthonormal.1 ⟨j.val / 2, h1⟩
  · rw [norm_neg]; exact Q.orthonormal.1 ⟨j.val / 2, h1⟩
  · exact hu0

/-- Parseval identity for linear combinations of an orthonormal basis. -/
lemma norm_sq_sum_smul_onb {n : ℕ} (Q : OrthonormalBasis (Fin n) ℝ (Vec n)) (a : Fin n → ℝ) :
    ‖∑ r : Fin n, a r • Q r‖ ^ 2 = ∑ r : Fin n, (a r) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [inner_sum]
  rw [Finset.sum_eq_single r]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, Q.orthonormal.1 r]
    simp [sq]
  · intro s _ hsr
    rw [inner_smul_left, inner_smul_right, Q.orthonormal.2 hsr.symm]
    simp
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Helper: reindex a sum over `Fin M` supported on `j.val < 2 * n` into pairs `(2r, 2r+1)`. -/
lemma sum_fin_pairs {E : Type*} [AddCommMonoid E] {n M : ℕ} (hM : 2 * n ≤ M)
    (f : Fin M → E) (hf : ∀ j : Fin M, 2 * n ≤ j.val → f j = 0) :
    ∑ j : Fin M, f j =
      ∑ r : Fin n, (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩) := by
  have hsplit : ∑ j : Fin M, f j = ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val < 2 * n), f j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact hf j hj
  rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hpe : (Finset.univ.filter (fun j : Fin M => j.val < 2 * n)) =
      (Finset.univ.image (fun r : Fin n => (⟨2 * r.val, by omega⟩ : Fin M))) ∪
      (Finset.univ.image (fun r : Fin n => (⟨2 * r.val + 1, by omega⟩ : Fin M))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hj
      by_cases he : j.val % 2 = 0
      · left; exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · right; exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩) <;> (dsimp; omega)
  rw [hpe, Finset.sum_union]
  · congr 1
    · rw [Finset.sum_image]; intro a _ b _ h; exact Fin.ext (by injection h with h'; omega)
    · rw [Finset.sum_image]; intro a _ b _ h; exact Fin.ext (by injection h with h'; omega)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨a, rfl⟩
    rcases hx2 with ⟨b, hb⟩
    have : 2 * b.val + 1 = 2 * a.val := congrArg Fin.val hb
    omega

/-- **Theorem 2a (Exact Huber identity for the antipodal signed-ONB).**
For any `M ≥ 2n`, any orthonormal basis `Q` of `ℝ^n`, any `lam ≥ 0`, and every `y ∈ ℝ^n`,
the signed-ONB with bias `-lam` attains exact pointwise amortized loss `∑_r huber lam |⟪Q r, y⟫|`. -/
theorem signed_onb_huber_identity {n M : ℕ} (hM : 2 * n ≤ M)
    (Q : OrthonormalBasis (Fin n) ℝ (Vec n)) (u0 : Vec n)
    (lam : ℝ) (hlam : 0 ≤ lam) (y : Vec n) :
    saeLoss (signedONBDict M Q u0) (signedONBEnc M Q) (signedONBBias n M lam) lam y =
      ∑ r : Fin n, huber lam |⟪Q r, y⟫| := by
  unfold saeLoss
  set c : Fin M → ℝ := fun j => max 0 (⟪signedONBEnc M Q j, y⟫ + signedONBBias n M lam j)
  have hc_zero : ∀ j : Fin M, 2 * n ≤ j.val → c j = 0 := by
    intro j hj
    have hnot : ¬ (j.val / 2 < n) := by omega
    simp only [c, signedONBEnc, signedONBBias, hnot, ↓reduceDIte, ↓reduceIte, inner_zero_left, add_zero, max_self]
  have hc_even : ∀ r : Fin n, c ⟨2 * r.val, by omega⟩ = max 0 (⟪Q r, y⟫ - lam) := by
    intro r
    have h1 : (2 * r.val) / 2 < n := by omega
    have h2 : (2 * r.val) % 2 = 0 := by omega
    have hr : (⟨(2 * r.val) / 2, h1⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
    simp only [c, signedONBEnc, signedONBBias, h1, h2, ↓reduceDIte, ↓reduceIte, hr, sub_eq_add_neg]
  have hc_odd : ∀ r : Fin n, c ⟨2 * r.val + 1, by omega⟩ = max 0 (-⟪Q r, y⟫ - lam) := by
    intro r
    have h1 : (2 * r.val + 1) / 2 < n := by omega
    have h2 : ¬ ((2 * r.val + 1) % 2 = 0) := by omega
    have hr : (⟨(2 * r.val + 1) / 2, h1⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
    simp only [c, signedONBEnc, signedONBBias, h1, h2, ↓reduceDIte, ↓reduceIte, hr, inner_neg_left, sub_eq_add_neg]
  have hd_even : ∀ r : Fin n, signedONBDict M Q u0 ⟨2 * r.val, by omega⟩ = Q r := by
    intro r
    have h1 : (2 * r.val) / 2 < n := by omega
    have h2 : (2 * r.val) % 2 = 0 := by omega
    have hr : (⟨(2 * r.val) / 2, h1⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
    simp only [signedONBDict, h1, h2, ↓reduceDIte, ↓reduceIte, hr]
  have hd_odd : ∀ r : Fin n, signedONBDict M Q u0 ⟨2 * r.val + 1, by omega⟩ = -Q r := by
    intro r
    have h1 : (2 * r.val + 1) / 2 < n := by omega
    have h2 : ¬ ((2 * r.val + 1) % 2 = 0) := by omega
    have hr : (⟨(2 * r.val + 1) / 2, h1⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
    simp only [signedONBDict, h1, h2, ↓reduceDIte, ↓reduceIte, hr]
  have hsum_l1 : ∑ j : Fin M, c j =
      ∑ r : Fin n, (max 0 (⟪Q r, y⟫ - lam) + max 0 (-⟪Q r, y⟫ - lam)) := by
    rw [sum_fin_pairs hM c hc_zero]
    exact Finset.sum_congr rfl fun r _ => by rw [hc_even r, hc_odd r]
  have hsum_vec : ∑ j : Fin M, c j • signedONBDict M Q u0 j =
      ∑ r : Fin n, (max 0 (⟪Q r, y⟫ - lam) - max 0 (-⟪Q r, y⟫ - lam)) • Q r := by
    rw [sum_fin_pairs hM (fun j => c j • signedONBDict M Q u0 j) (fun j hj => by rw [hc_zero j hj, zero_smul])]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hc_even r, hc_odd r, hd_even r, hd_odd r, smul_neg, sub_smul]
    abel
  have hy_exp : y = ∑ r : Fin n, ⟪Q r, y⟫ • Q r := (Q.sum_repr' y).symm
  have hdiff : y - ∑ j : Fin M, c j • signedONBDict M Q u0 j =
      ∑ r : Fin n, (⟪Q r, y⟫ - (max 0 (⟪Q r, y⟫ - lam) - max 0 (-⟪Q r, y⟫ - lam))) • Q r := by
    rw [hsum_vec]
    conv_lhs => arg 1; rw [hy_exp]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => (sub_smul _ _ _).symm
  have hnorm_sq : ‖y - ∑ j : Fin M, c j • signedONBDict M Q u0 j‖ ^ 2 =
      ∑ r : Fin n, (⟪Q r, y⟫ - (max 0 (⟪Q r, y⟫ - lam) - max 0 (-⟪Q r, y⟫ - lam))) ^ 2 := by
    rw [hdiff]
    exact norm_sq_sum_smul_onb Q _
  dsimp only
  rw [hnorm_sq, hsum_l1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => scalar_antipodal_huber lam ⟪Q r, y⟫ hlam

/-- **Theorem 2b (Exact zero-error reconstruction at `b = 0`).** -/
theorem signed_onb_exact_reconstruction {n M : ℕ} (hM : 2 * n ≤ M)
    (Q : OrthonormalBasis (Fin n) ℝ (Vec n)) (u0 : Vec n) (y : Vec n) :
    ∑ j : Fin M, max 0 ⟪signedONBEnc M Q j, y⟫ • signedONBDict M Q u0 j = y := by
  have h0 := signed_onb_huber_identity hM Q u0 0 le_rfl y
  have hhub : ∑ r : Fin n, huber 0 |⟪Q r, y⟫| = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    unfold huber
    split_ifs with h
    · have : |⟪Q r, y⟫| = 0 := le_antisymm h (abs_nonneg _)
      simp [this]
    · ring
  rw [hhub] at h0
  simp only [saeLoss, signedONBBias, neg_zero, ite_self, add_zero, zero_mul] at h0
  have hsq : ‖y - ∑ j : Fin M, max 0 ⟪signedONBEnc M Q j, y⟫ • signedONBDict M Q u0 j‖ ^ 2 = 0 := by linarith
  have hnorm : ‖y - ∑ j : Fin M, max 0 ⟪signedONBEnc M Q j, y⟫ • signedONBDict M Q u0 j‖ = 0 := sq_eq_zero_iff.mp hsq
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- **Theorem 2c (Global Cauchy-Schwarz upper bound `≤ λ √n ‖y‖`).** -/
theorem signed_onb_pointwise_upper_bound {n M : ℕ} (hM : 2 * n ≤ M)
    (Q : OrthonormalBasis (Fin n) ℝ (Vec n)) (u0 : Vec n)
    (lam : ℝ) (hlam : 0 ≤ lam) (y : Vec n) :
    saeLoss (signedONBDict M Q u0) (signedONBEnc M Q) (signedONBBias n M lam) lam y ≤
      lam * Real.sqrt n * ‖y‖ := by
  rw [signed_onb_huber_identity hM Q u0 lam hlam y]
  have h1 : ∑ r : Fin n, huber lam |⟪Q r, y⟫| ≤ lam * ∑ r : Fin n, |⟪Q r, y⟫| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => huber_le_mul lam |⟪Q r, y⟫| hlam (abs_nonneg _)
  have hcs : (∑ r : Fin n, |⟪Q r, y⟫|) ^ 2 ≤ (n : ℝ) * ∑ r : Fin n, ⟪Q r, y⟫ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) (fun r => |⟪Q r, y⟫|)
    simpa [sq_abs] using this
  have hparse : ∑ r : Fin n, ⟪Q r, y⟫ ^ 2 = ‖y‖ ^ 2 := by
    have h := norm_sq_sum_smul_onb Q (fun r => ⟪Q r, y⟫)
    rw [Q.sum_repr' y] at h
    exact h.symm
  have h2 : ∑ r : Fin n, |⟪Q r, y⟫| ≤ Real.sqrt n * ‖y‖ := by
    have hsq_le : (∑ r : Fin n, |⟪Q r, y⟫|) ^ 2 ≤ (Real.sqrt n * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← hparse]; exact hcs
    nlinarith [Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => abs_nonneg ⟪Q r, y⟫),
               mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg y)]
  calc ∑ r : Fin n, huber lam |⟪Q r, y⟫|
      ≤ lam * ∑ r : Fin n, |⟪Q r, y⟫| := h1
    _ ≤ lam * (Real.sqrt n * ‖y‖) := mul_le_mul_of_nonneg_left h2 hlam
    _ = lam * Real.sqrt n * ‖y‖ := by ring

/-- **Theorem 2d (Two-hit exclusion among the first `2n` signed-ONB columns at every `δ < 1 - 1/√2`, including `δ = 0.05`).**
No unit feature `v` can have inner product `≥ 1 - δ` with two distinct columns of `Ψ_Q` indexed below `2n`. Padding is excluded. -/
theorem signed_onb_no_splits {n M : ℕ} (Q : OrthonormalBasis (Fin n) ℝ (Vec n))
    (u0 v : Vec n) (hv : ‖v‖ = 1) (δ : ℝ) (hδ : 1 < 2 * (1 - δ) ^ 2) (hδ1 : δ ≤ 1)
    (j1 j2 : Fin M) (hne : j1 ≠ j2) (hj1 : j1.val / 2 < n) (hj2 : j2.val / 2 < n)
    (h1 : 1 - δ ≤ ⟪signedONBDict M Q u0 j1, v⟫) (h2 : 1 - δ ≤ ⟪signedONBDict M Q u0 j2, v⟫) :
    False := by
  set r1 : Fin n := ⟨j1.val / 2, hj1⟩
  set r2 : Fin n := ⟨j2.val / 2, hj2⟩
  by_cases hr : r1 = r2
  · have hpar : j1.val % 2 ≠ j2.val % 2 := by
      intro heq
      apply hne; apply Fin.ext
      have hdiv : j1.val / 2 = j2.val / 2 := congrArg Fin.val hr
      omega
    have hsum0 : ⟪signedONBDict M Q u0 j1, v⟫ + ⟪signedONBDict M Q u0 j2, v⟫ = 0 := by
      unfold signedONBDict
      simp only [hj1, hj2, ↓reduceDIte]
      have h12 : (⟨j1.val / 2, hj1⟩ : Fin n) = ⟨j2.val / 2, hj2⟩ := hr
      rw [h12]
      by_cases hp1 : j1.val % 2 = 0
      · have hp2 : j2.val % 2 ≠ 0 := fun h => hpar (by rw [hp1, h])
        simp [hp1, hp2, inner_neg_left]
      · have hp2 : j2.val % 2 = 0 := by omega
        simp [hp1, hp2, inner_neg_left]
    nlinarith
  · have hsq1 : (1 - δ) ^ 2 ≤ ⟪Q r1, v⟫ ^ 2 := by
      have ha : 1 - δ ≤ |⟪Q r1, v⟫| := by
        unfold signedONBDict at h1; simp only [hj1, ↓reduceDIte] at h1
        split_ifs at h1 with hp
        · exact h1.trans (le_abs_self _)
        · rw [inner_neg_left] at h1; exact h1.trans (neg_le_abs _)
      nlinarith [abs_nonneg ⟪Q r1, v⟫, sq_abs ⟪Q r1, v⟫]
    have hsq2 : (1 - δ) ^ 2 ≤ ⟪Q r2, v⟫ ^ 2 := by
      have ha : 1 - δ ≤ |⟪Q r2, v⟫| := by
        unfold signedONBDict at h2; simp only [hj2, ↓reduceDIte] at h2
        split_ifs at h2 with hp
        · exact h2.trans (le_abs_self _)
        · rw [inner_neg_left] at h2; exact h2.trans (neg_le_abs _)
      nlinarith [abs_nonneg ⟪Q r2, v⟫, sq_abs ⟪Q r2, v⟫]
    have hparse : ∑ r : Fin n, ⟪Q r, v⟫ ^ 2 = 1 := by
      have h := norm_sq_sum_smul_onb Q (fun r => ⟪Q r, v⟫)
      rw [Q.sum_repr' v, hv, one_pow] at h
      exact h.symm
    have hle : ⟪Q r1, v⟫ ^ 2 + ⟪Q r2, v⟫ ^ 2 ≤ ∑ r : Fin n, ⟪Q r, v⟫ ^ 2 := by
      have hsub : ({r1, r2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => sq_nonneg ⟪Q r, v⟫)
      rwa [Finset.sum_pair hr] at this
    linarith

/-! ### Theorem 3: Affine Encoder ℓ¹ Floor and conditional ReLU cancellation -/

/-- **Theorem 3a (Right-inverse trace lower bound).**
If a unit-column dictionary `Ψ` and linear encoder `W` satisfy `Ψ W = I_n`
(i.e. `∑_j ⟪W j, y⟫ • Ψ j = y` for all `y`), then `∑_j ‖W j‖ ≥ n`. -/
theorem affine_right_inverse_norm_sum {n M : ℕ}
    (Q : OrthonormalBasis (Fin n) ℝ (Vec n))
    (Ψ W : Fin M → Vec n) (hunit : ∀ j, ‖Ψ j‖ = 1)
    (hinv : ∀ y : Vec n, ∑ j : Fin M, ⟪W j, y⟫ • Ψ j = y) :
    (n : ℝ) ≤ ∑ j : Fin M, ‖W j‖ := by
  have htr : (n : ℝ) = ∑ r : Fin n, ⟪Q r, ∑ j : Fin M, ⟪W j, Q r⟫ • Ψ j⟫ := by
    calc (n : ℝ) = ∑ _r : Fin n, (1 : ℝ) := by simp
      _ = ∑ r : Fin n, ⟪Q r, Q r⟫ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [real_inner_self_eq_norm_sq, Q.orthonormal.1 r, one_pow]
      _ = ∑ r : Fin n, ⟪Q r, ∑ j : Fin M, ⟪W j, Q r⟫ • Ψ j⟫ := by
          refine Finset.sum_congr rfl fun r _ => by rw [hinv (Q r)]
  have hswap : ∑ r : Fin n, ⟪Q r, ∑ j : Fin M, ⟪W j, Q r⟫ • Ψ j⟫ =
      ∑ j : Fin M, ⟪W j, Ψ j⟫ := by
    have h1 : ∀ r : Fin n, ⟪Q r, ∑ j : Fin M, ⟪W j, Q r⟫ • Ψ j⟫ =
        ∑ j : Fin M, ⟪W j, Q r⟫ * ⟪Q r, Ψ j⟫ := by
      intro r; rw [inner_sum]; exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrep : Ψ j = ∑ r : Fin n, ⟪Q r, Ψ j⟫ • Q r := (Q.sum_repr' (Ψ j)).symm
    conv_rhs => rw [hrep]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [inner_smul_right]; ring
  rw [htr, hswap]
  refine Finset.sum_le_sum fun j _ => ?_
  calc ⟪W j, Ψ j⟫ ≤ |⟪W j, Ψ j⟫| := le_abs_self _
    _ ≤ ‖W j‖ * ‖Ψ j‖ := abs_real_inner_le_norm (W j) (Ψ j)
    _ = ‖W j‖ := by rw [hunit j, mul_one]

/-- **Theorem 3b (Affine non-clipping ℓ¹ floor `≥ R · n`).**
If the linear part satisfies `Ψ W = I_n` and the affine encoder `c(y) = W y + b` stays nonnegative
on the closed ball `B(μ, R)`, then its code norm at `μ` satisfies `∑_j (⟪W j, μ⟫ + b j) ≥ R · n`. -/
theorem affine_nonclipping_l1_floor {n M : ℕ}
    (Q : OrthonormalBasis (Fin n) ℝ (Vec n))
    (Ψ W : Fin M → Vec n) (b : Fin M → ℝ) (μ : Vec n) (R : ℝ)
    (hR : 0 ≤ R) (hunit : ∀ j, ‖Ψ j‖ = 1)
    (hinv : ∀ y : Vec n, ∑ j : Fin M, ⟪W j, y⟫ • Ψ j = y)
    (hnonneg : ∀ y : Vec n, ‖y - μ‖ ≤ R → ∀ j : Fin M, 0 ≤ ⟪W j, y⟫ + b j) :
    R * (n : ℝ) ≤ ∑ j : Fin M, (⟪W j, μ⟫ + b j) := by
  have hterm : ∀ j : Fin M, R * ‖W j‖ ≤ ⟪W j, μ⟫ + b j := by
    intro j
    by_cases hw : W j = 0
    · simp only [hw, norm_zero, mul_zero, inner_zero_left, zero_add]
      have := hnonneg μ (by simp [hR]) j
      simpa [hw] using this
    · have hwn : 0 < ‖W j‖ := norm_pos_iff.mpr hw
      set y : Vec n := μ - (R / ‖W j‖) • W j
      have hy_dist : ‖y - μ‖ ≤ R := by
        have hsub : y - μ = -((R / ‖W j‖) • W j) := by simp [y]
        rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hwn.le)]
        field_simp [hwn.ne']
        exact le_rfl
      have h0 := hnonneg y hy_dist j
      have hinner : ⟪W j, y⟫ = ⟪W j, μ⟫ - R * ‖W j‖ := by
        simp only [y, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hwn.ne']
      linarith
  calc R * (n : ℝ)
      ≤ R * ∑ j : Fin M, ‖W j‖ := mul_le_mul_of_nonneg_left (affine_right_inverse_norm_sum Q Ψ W hunit hinv) hR
    _ = ∑ j : Fin M, R * ‖W j‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin M, (⟪W j, μ⟫ + b j) := Finset.sum_le_sum fun j _ => hterm j

/-- **Theorem 3c (Cancellation at three exactly reconstructed points).**
Suppose `f(y) = ∑_j max(0, ⟪W j, y⟫ + b j) • Ψ j` equals `y` at `y0` and `y0 ± t • a` for `t > 0`,
where `y0` lies on a hyperplane `H = {y | ⟪a, y⟫ + β = 0}` (`a ≠ 0`). If every atom `j` is either
parallel to `H` with scaling `c j > 0` (same or opposite orientation) or strictly off its hinge along the segment,
then the positive weighted sum of decoder atoms on `H` vanishes: `∑_{j ∈ S} c j • Ψ j = 0`. -/
theorem relu_hyperplane_cancellation {n M : ℕ}
    (Ψ W : Fin M → Vec n) (b : Fin M → ℝ) (y0 a : Vec n) (β : ℝ) (ha : a ≠ 0)
    (hy0 : ⟪a, y0⟫ + β = 0)
    (S : Finset (Fin M)) (c : Fin M → ℝ)
    (hc_pos : ∀ j ∈ S, 0 < c j)
    (hS : ∀ j ∈ S, (W j = c j • a ∧ b j = c j * β) ∨ (W j = (-c j) • a ∧ b j = (-c j) * β))
    (hoff : ∀ j ∉ S, ⟪W j, y0⟫ + b j ≠ 0)
    (t : ℝ) (ht : 0 < t)
    (ht_small : ∀ j ∉ S, t * |⟪W j, a⟫| < |⟪W j, y0⟫ + b j|)
    (hrec_p : ∑ j : Fin M, max 0 (⟪W j, y0 + t • a⟫ + b j) • Ψ j = y0 + t • a)
    (hrec_m : ∑ j : Fin M, max 0 (⟪W j, y0 - t • a⟫ + b j) • Ψ j = y0 - t • a)
    (hrec_0 : ∑ j : Fin M, max 0 (⟪W j, y0⟫ + b j) • Ψ j = y0) :
    ∑ j ∈ S, c j • Ψ j = 0 := by
  -- Centered second difference f(y0 + t a) + f(y0 - t a) - 2 f(y0) = 0
  have hsec : ∑ j : Fin M,
      (max 0 (⟪W j, y0 + t • a⟫ + b j) + max 0 (⟪W j, y0 - t • a⟫ + b j) -
        2 * max 0 (⟪W j, y0⟫ + b j)) • Ψ j = 0 := by
    calc ∑ j : Fin M,
          (max 0 (⟪W j, y0 + t • a⟫ + b j) + max 0 (⟪W j, y0 - t • a⟫ + b j) -
            2 * max 0 (⟪W j, y0⟫ + b j)) • Ψ j
        = (∑ j : Fin M, max 0 (⟪W j, y0 + t • a⟫ + b j) • Ψ j) +
          (∑ j : Fin M, max 0 (⟪W j, y0 - t • a⟫ + b j) • Ψ j) -
          (2 : ℝ) • (∑ j : Fin M, max 0 (⟪W j, y0⟫ + b j) • Ψ j) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sub_smul, add_smul, mul_smul]
      _ = (y0 + t • a) + (y0 - t • a) - (2 : ℝ) • y0 := by rw [hrec_p, hrec_m, hrec_0]
      _ = 0 := by module
  -- Off-hyperplane terms cancel identically
  have hoff_zero : ∀ j ∉ S,
      max 0 (⟪W j, y0 + t • a⟫ + b j) + max 0 (⟪W j, y0 - t • a⟫ + b j) -
        2 * max 0 (⟪W j, y0⟫ + b j) = 0 := by
    intro j hj
    set u := ⟪W j, y0⟫ + b j
    set d := t * ⟪W j, a⟫
    have hp : ⟪W j, y0 + t • a⟫ + b j = u + d := by
      simp only [u, d, inner_add_right, inner_smul_right]; ring
    have hm : ⟪W j, y0 - t • a⟫ + b j = u - d := by
      simp only [u, d, inner_sub_right, inner_smul_right]; ring
    rw [hp, hm]
    have hsm : |d| < |u| := by
      rw [show |d| = t * |⟪W j, a⟫| by rw [abs_mul, abs_of_pos ht]]
      exact ht_small j hj
    rcases lt_or_gt_of_ne (hoff j hj) with hu | hu
    · have h1 : u + d ≤ 0 := by linarith [(abs_lt.mp hsm).2, abs_of_neg hu]
      have h2 : u - d ≤ 0 := by linarith [(abs_lt.mp hsm).1, abs_of_neg hu]
      rw [max_eq_left h1, max_eq_left h2, max_eq_left hu.le]; ring
    · have h1 : 0 ≤ u + d := by linarith [(abs_lt.mp hsm).1, abs_of_pos hu]
      have h2 : 0 ≤ u - d := by linarith [(abs_lt.mp hsm).2, abs_of_pos hu]
      rw [max_eq_right h1, max_eq_right h2, max_eq_right hu.le]; ring
  -- On-hyperplane terms contribute exactly t * ‖a‖^2 * c j
  have hon_val : ∀ j ∈ S,
      max 0 (⟪W j, y0 + t • a⟫ + b j) + max 0 (⟪W j, y0 - t • a⟫ + b j) -
        2 * max 0 (⟪W j, y0⟫ + b j) = (t * ‖a‖ ^ 2) * c j := by
    intro j hj
    have hcp : 0 ≤ (t * ‖a‖ ^ 2) * c j := by positivity [hc_pos j hj]
    rcases hS j hj with ⟨hW, hb⟩ | ⟨hW, hb⟩
    · have h0 : ⟪W j, y0⟫ + b j = 0 := by
        rw [hW, hb, inner_smul_left]; simp only [conj_trivial]; linear_combination c j * hy0
      have hp : ⟪W j, y0 + t • a⟫ + b j = (t * ‖a‖ ^ 2) * c j := by
        rw [hW, hb, inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left,
            real_inner_self_eq_norm_sq]; simp only [conj_trivial]; linear_combination c j * hy0
      have hm : ⟪W j, y0 - t • a⟫ + b j = -((t * ‖a‖ ^ 2) * c j) := by
        rw [hW, hb, inner_sub_right, inner_smul_right, inner_smul_left, inner_smul_left,
            real_inner_self_eq_norm_sq]; simp only [conj_trivial]; linear_combination c j * hy0
      rw [h0, hp, hm, max_eq_right hcp, max_eq_left (by linarith), max_self]; ring
    · have h0 : ⟪W j, y0⟫ + b j = 0 := by
        rw [hW, hb, inner_smul_left]; simp only [conj_trivial]; linear_combination (-c j) * hy0
      have hp : ⟪W j, y0 + t • a⟫ + b j = -((t * ‖a‖ ^ 2) * c j) := by
        rw [hW, hb, inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left,
            real_inner_self_eq_norm_sq]; simp only [conj_trivial]; linear_combination (-c j) * hy0
      have hm : ⟪W j, y0 - t • a⟫ + b j = (t * ‖a‖ ^ 2) * c j := by
        rw [hW, hb, inner_sub_right, inner_smul_right, inner_smul_left, inner_smul_left,
            real_inner_self_eq_norm_sq]; simp only [conj_trivial]; linear_combination (-c j) * hy0
      rw [h0, hp, hm, max_eq_left (by linarith), max_eq_right hcp, max_self]; ring
  have hsub : ∑ j : Fin M,
      (max 0 (⟪W j, y0 + t • a⟫ + b j) + max 0 (⟪W j, y0 - t • a⟫ + b j) -
        2 * max 0 (⟪W j, y0⟫ + b j)) • Ψ j =
      (t * ‖a‖ ^ 2) • ∑ j ∈ S, c j • Ψ j := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => by rw [hon_val j hj, mul_smul]
    · intro j _ hj; rw [hoff_zero j hj, zero_smul]
  rw [hsub] at hsec
  have hpos : t * ‖a‖ ^ 2 ≠ 0 := mul_ne_zero ht.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
  exact (smul_eq_zero.mp hsec).resolve_left hpos

/-- **Corollary 3d (Pairwise hyperplane cancellation forces exact antipodal pairs `u₂ = -u₁`).** -/
theorem pairwise_cancellation_forces_antipodal {n : ℕ} (u1 u2 : Vec n) (c1 c2 : ℝ)
    (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hsum : c1 • u1 + c2 • u2 = 0) :
    c1 = c2 ∧ u2 = -u1 := by
  have heq : c1 • u1 = (-c2) • u2 := by
    have : c1 • u1 = -(c2 • u2) := eq_neg_of_add_eq_zero_left hsum
    simpa [neg_smul] using this
  have hnorm : ‖c1 • u1‖ = ‖(-c2) • u2‖ := congrArg norm heq
  rw [norm_smul, norm_smul, hu1, hu2, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc1, abs_neg, abs_of_pos hc2] at hnorm
  refine ⟨hnorm, ?_⟩
  subst hnorm
  have hsmul : c1 • (u1 + u2) = 0 := by rw [smul_add]; exact hsum
  have hadd : u1 + u2 = 0 := (smul_eq_zero.mp hsmul).resolve_left hc1.ne'
  exact eq_neg_of_add_eq_zero_right hadd

/-- **Theorem 3e (Conditional comparison for a fixed dictionary).**
Assume `Δ` bounds the mean half squared residual from below for every encoder.
For nonnegative `lam` with `lam` times the mean basis-coordinate ℓ¹ norm below `Δ`,
the signed basis beats all those encoders. A fitted loss cannot supply `hmse_floor`. -/
theorem strict_suboptimality_below_lambda_crit {n M N : ℕ} (hM : 2 * n ≤ M) (hN : 0 < N)
    (Q : OrthonormalBasis (Fin n) ℝ (Vec n)) (u0 : Vec n)
    (Y : Fin N → Vec n) (Ψ : Fin M → Vec n) (Δ : ℝ)
    (hmse_floor : ∀ (W : Fin M → Vec n) (b : Fin M → ℝ),
      Δ ≤ (∑ s : Fin N, (1 / 2) * ‖Y s - ∑ j : Fin M, max 0 (⟪W j, Y s⟫ + b j) • Ψ j‖ ^ 2) / N)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlam_lt : lam * ((∑ s : Fin N, ∑ r : Fin n, |⟪Q r, Y s⟫|) / N) < Δ) :
    ∀ (W : Fin M → Vec n) (b : Fin M → ℝ),
      (∑ s : Fin N, saeLoss (signedONBDict M Q u0) (signedONBEnc M Q) (signedONBBias n M lam) lam (Y s)) / N <
      (∑ s : Fin N, saeLoss Ψ W b lam (Y s)) / N := by
  intro W b
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have honb : (∑ s : Fin N, saeLoss (signedONBDict M Q u0) (signedONBEnc M Q) (signedONBBias n M lam) lam (Y s)) / N ≤
      lam * ((∑ s : Fin N, ∑ r : Fin n, |⟪Q r, Y s⟫|) / N) := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hNpos, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [signed_onb_huber_identity hM Q u0 lam hlam (Y s), Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => huber_le_mul lam |⟪Q r, Y s⟫| hlam (abs_nonneg _)
  have hpsi : Δ ≤ (∑ s : Fin N, saeLoss Ψ W b lam (Y s)) / N := by
    refine le_trans (hmse_floor W b) ?_
    rw [div_le_div_iff_of_pos_right hNpos]
    refine Finset.sum_le_sum fun s _ => ?_
    unfold saeLoss
    have hl1 : 0 ≤ lam * ∑ j : Fin M, max 0 (⟪W j, Y s⟫ + b j) :=
      mul_nonneg hlam (Finset.sum_nonneg fun j _ => le_max_left _ _)
    linarith
  linarith

/-! ### Theorem 4: Exact 3-Candidate KKT Equivalence for Definition 4.2 Merging -/

/-- Quadratic residual `q(a, b) = 1 - 2(a p1 + b p2) + a² + b² + 2 a b c = ‖u - a v1 - b v2‖²`
for unit vectors `u, v1, v2` with `p1 = ⟪u, v1⟫`, `p2 = ⟪u, v2⟫`, `c = ⟪v1, v2⟫`. -/
def mergeQuad (p1 p2 c a b : ℝ) : ℝ :=
  1 - 2 * (a * p1 + b * p2) + a ^ 2 + b ^ 2 + 2 * a * b * c

lemma mergeQuad_eq_norm_sq {n : ℕ} (u v1 v2 : Vec n)
    (hu : ‖u‖ = 1) (hv1 : ‖v1‖ = 1) (hv2 : ‖v2‖ = 1) (a b : ℝ) :
    ‖u - a • v1 - b • v2‖ ^ 2 = mergeQuad ⟪u, v1⟫ ⟪u, v2⟫ ⟪v1, v2⟫ a b := by
  unfold mergeQuad
  have h1 : ‖u - a • v1 - b • v2‖ ^ 2 = ⟪u - a • v1 - b • v2, u - a • v1 - b • v2⟫ :=
    (real_inner_self_eq_norm_sq _).symm
  rw [h1]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
             real_inner_self_eq_norm_sq, hu, hv1, hv2, conj_trivial,
             real_inner_comm v1 u, real_inner_comm v2 u, real_inner_comm v2 v1]
  ring

/-- **Theorem 4a (Exact 3-candidate KKT minimization for Definition 4.2 merging).**
For any `c ∈ [-1, 1]`, `p1, p2, δ ∈ ℝ`, and any feasible `(a, b)` with `a ≥ δ` and `b ≥ δ`,
`mergeQuad p1 p2 c a b` is bounded below by the minimum over the three explicit candidates:
1. interior stationary point `(a0, b0)` when `1 - c² > 0` and `a0 ≥ δ, b0 ≥ δ`,
2. edge `a = δ, b = max (p2 - δ c) δ`,
3. edge `b = δ, a = max (p1 - δ c) δ`. -/
theorem merge_qp_three_candidates_exact (p1 p2 c δ a b : ℝ)
    (hc : c ^ 2 ≤ 1) (hdeg_pos : c = 1 → p1 = p2) (hdeg_neg : c = -1 → p1 + p2 = 0)
    (ha : δ ≤ a) (hb : δ ≤ b) :
    let e1 := mergeQuad p1 p2 c δ (max (p2 - δ * c) δ)
    let e2 := mergeQuad p1 p2 c (max (p1 - δ * c) δ) δ
    let det := 1 - c ^ 2
    let a0 := (p1 - c * p2) / det
    let b0 := (p2 - c * p1) / det
    (0 < det ∧ δ ≤ a0 ∧ δ ≤ b0 ∧ mergeQuad p1 p2 c a0 b0 ≤ mergeQuad p1 p2 c a b) ∨
    e1 ≤ mergeQuad p1 p2 c a b ∨
    e2 ≤ mergeQuad p1 p2 c a b := by
  dsimp only
  -- First prove edge optimality: on a = δ, b1 = max (p2 - δ c) δ minimizes mergeQuad
  have hedge1 : ∀ y : ℝ, δ ≤ y →
      mergeQuad p1 p2 c δ (max (p2 - δ * c) δ) ≤ mergeQuad p1 p2 c δ y := by
    intro y hy
    unfold mergeQuad
    by_cases h : p2 - δ * c ≤ δ
    · rw [max_eq_right h]; nlinarith [sq_nonneg (y - δ)]
    · push Not at h; rw [max_eq_left h.le]; nlinarith [sq_nonneg (y - (p2 - δ * c))]
  have hedge2 : ∀ x : ℝ, δ ≤ x →
      mergeQuad p1 p2 c (max (p1 - δ * c) δ) δ ≤ mergeQuad p1 p2 c x δ := by
    intro x hx
    unfold mergeQuad
    by_cases h : p1 - δ * c ≤ δ
    · rw [max_eq_right h]; nlinarith [sq_nonneg (x - δ)]
    · push Not at h; rw [max_eq_left h.le]; nlinarith [sq_nonneg (x - (p1 - δ * c))]
  by_cases hdet : 0 < 1 - c ^ 2
  · set det := 1 - c ^ 2
    set a0 := (p1 - c * p2) / det
    set b0 := (p2 - c * p1) / det
    by_cases hfeas : δ ≤ a0 ∧ δ ≤ b0
    · left
      refine ⟨hdet, hfeas.1, hfeas.2, ?_⟩
      -- Exact positive-definite quadratic expansion around (a0, b0)
      have hdiff : mergeQuad p1 p2 c a b - mergeQuad p1 p2 c a0 b0 =
          (a - a0) ^ 2 + (b - b0) ^ 2 + 2 * c * (a - a0) * (b - b0) := by
        unfold mergeQuad
        have ha0 : a0 * det = p1 - c * p2 := div_mul_cancel₀ _ hdet.ne'
        have hb0 : b0 * det = p2 - c * p1 := div_mul_cancel₀ _ hdet.ne'
        have hp1 : p1 = a0 + c * b0 := by
          have : (a0 + c * b0) * det = p1 * det := by
            calc (a0 + c * b0) * det = a0 * det + c * (b0 * det) := by ring
              _ = (p1 - c * p2) + c * (p2 - c * p1) := by rw [ha0, hb0]
              _ = p1 * (1 - c ^ 2) := by ring
          exact mul_right_cancel₀ hdet.ne' this.symm
        have hp2 : p2 = b0 + c * a0 := by
          have : (b0 + c * a0) * det = p2 * det := by
            calc (b0 + c * a0) * det = b0 * det + c * (a0 * det) := by ring
              _ = (p2 - c * p1) + c * (p1 - c * p2) := by rw [ha0, hb0]
              _ = p2 * (1 - c ^ 2) := by ring
          exact mul_right_cancel₀ hdet.ne' this.symm
        rw [hp1, hp2]; ring
      have hpsd : 0 ≤ (a - a0) ^ 2 + (b - b0) ^ 2 + 2 * c * (a - a0) * (b - b0) := by
        have : (a - a0) ^ 2 + (b - b0) ^ 2 + 2 * c * (a - a0) * (b - b0) =
            ((a - a0) + c * (b - b0)) ^ 2 + (1 - c ^ 2) * (b - b0) ^ 2 := by ring
        rw [this]; positivity
      linarith
    · -- (a0, b0) is infeasible: the segment from (a, b) to (a0, b0) exits through an edge a = δ or b = δ!
      -- By convexity along the segment, the exit point has value ≤ mergeQuad(a, b)
      have hconv : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
          mergeQuad p1 p2 c (a + t * (a0 - a)) (b + t * (b0 - b)) ≤ mergeQuad p1 p2 c a b := by
        intro t ht0 ht1
        have ha0 : a0 * det = p1 - c * p2 := div_mul_cancel₀ _ hdet.ne'
        have hb0 : b0 * det = p2 - c * p1 := div_mul_cancel₀ _ hdet.ne'
        have hp1 : p1 = a0 + c * b0 := by
          have : (a0 + c * b0) * det = p1 * det := by
            calc (a0 + c * b0) * det = a0 * det + c * (b0 * det) := by ring
              _ = (p1 - c * p2) + c * (p2 - c * p1) := by rw [ha0, hb0]
              _ = p1 * (1 - c ^ 2) := by ring
          exact mul_right_cancel₀ hdet.ne' this.symm
        have hp2 : p2 = b0 + c * a0 := by
          have : (b0 + c * a0) * det = p2 * det := by
            calc (b0 + c * a0) * det = b0 * det + c * (a0 * det) := by ring
              _ = (p2 - c * p1) + c * (p1 - c * p2) := by rw [ha0, hb0]
              _ = p2 * (1 - c ^ 2) := by ring
          exact mul_right_cancel₀ hdet.ne' this.symm
        have hval : mergeQuad p1 p2 c a b - mergeQuad p1 p2 c (a + t * (a0 - a)) (b + t * (b0 - b)) =
            t * (2 - t) * (((a - a0) + c * (b - b0)) ^ 2 + (1 - c ^ 2) * (b - b0) ^ 2) := by
          unfold mergeQuad; rw [hp1, hp2]; ring
        have hnn : 0 ≤ t * (2 - t) * (((a - a0) + c * (b - b0)) ^ 2 + (1 - c ^ 2) * (b - b0) ^ 2) := by
          have h2 : 0 ≤ 2 - t := by linarith
          positivity
        linarith
      -- Pick the smallest exit time t ∈ [0, 1] hitting a = δ or b = δ
      by_cases ha0lt : a0 < δ
      · by_cases hb0lt : b0 < δ
        · set ta := (a - δ) / (a - a0)
          set tb := (b - δ) / (b - b0)
          have hta0 : 0 ≤ ta := div_nonneg (by linarith) (by linarith)
          have hta1 : ta ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have htb0 : 0 ≤ tb := div_nonneg (by linarith) (by linarith)
          have htb1 : tb ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          by_cases htab : ta ≤ tb
          · right; left
            have ha_eq : a + ta * (a0 - a) = δ := by
              have hne : a - a0 ≠ 0 := by linarith
              simp only [ta]; field_simp [hne]; ring
            have hb_ge : δ ≤ b + ta * (b0 - b) := by
              have h1 : ta * (b - b0) ≤ b - δ := by
                have := mul_le_mul_of_nonneg_right htab (show 0 ≤ b - b0 by linarith)
                rwa [div_mul_cancel₀ _ (show b - b0 ≠ 0 by linarith)] at this
              linarith
            have hle := hconv ta hta0 hta1
            rw [ha_eq] at hle
            exact (hedge1 _ hb_ge).trans hle
          · right; right
            have hb_eq : b + tb * (b0 - b) = δ := by
              have hne : b - b0 ≠ 0 := by linarith
              simp only [tb]; field_simp [hne]; ring
            have ha_ge : δ ≤ a + tb * (a0 - a) := by
              have h1 : tb * (a - a0) ≤ a - δ := by
                have := mul_le_mul_of_nonneg_right (le_of_not_ge htab) (show 0 ≤ a - a0 by linarith)
                rwa [div_mul_cancel₀ _ (show a - a0 ≠ 0 by linarith)] at this
              linarith
            have hle := hconv tb htb0 htb1
            rw [hb_eq] at hle
            exact (hedge2 _ ha_ge).trans hle
        · -- a0 < δ ≤ b0: exit through edge a = δ
          right; left
          set ta := (a - δ) / (a - a0)
          have hta0 : 0 ≤ ta := div_nonneg (by linarith) (by linarith)
          have hta1 : ta ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have ha_eq : a + ta * (a0 - a) = δ := by
            have hne : a - a0 ≠ 0 := by linarith
            simp only [ta]; field_simp [hne]; ring
          have hb_ge : δ ≤ b + ta * (b0 - b) := by
            have hb0ge : δ ≤ b0 := le_of_not_gt hb0lt
            nlinarith
          have hle := hconv ta hta0 hta1
          rw [ha_eq] at hle
          exact (hedge1 _ hb_ge).trans hle
      · -- δ ≤ a0, so b0 < δ: exit through edge b = δ
        have hb0lt : b0 < δ := by
          have ha0ge : δ ≤ a0 := le_of_not_gt ha0lt
          by_contra hnb; exact hfeas ⟨ha0ge, le_of_not_gt hnb⟩
        right; right
        set tb := (b - δ) / (b - b0)
        have htb0 : 0 ≤ tb := div_nonneg (by linarith) (by linarith)
        have htb1 : tb ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hb_eq : b + tb * (b0 - b) = δ := by
          have hne : b - b0 ≠ 0 := by linarith
          simp only [tb]; field_simp [hne]; ring
        have ha_ge : δ ≤ a + tb * (a0 - a) := by
          have ha0ge : δ ≤ a0 := le_of_not_gt ha0lt
          nlinarith
        have hle := hconv tb htb0 htb1
        rw [hb_eq] at hle
        exact (hedge2 _ ha_ge).trans hle
  · -- Degenerate case c = ±1: quadratic depends only on a + c*b, so slide along level line to an edge!
    have hc_eq : c = 1 ∨ c = -1 := by
      have : c ^ 2 = 1 := le_antisymm hc (by linarith)
      exact sq_eq_one_iff.mp this
    rcases hc_eq with rfl | rfl
    · -- c = 1: move (a, b) -> (δ, a + b - δ) along constant a + b (and check linear slope!)
      by_cases hp : p2 ≤ p1
      · right; right
        have hge : δ ≤ a + b - δ := by linarith
        have hle : mergeQuad p1 p2 1 (a + b - δ) δ ≤ mergeQuad p1 p2 1 a b := by
          unfold mergeQuad; nlinarith
        exact (hedge2 _ hge).trans hle
      · right; left
        have hge : δ ≤ a + b - δ := by linarith
        have hle : mergeQuad p1 p2 1 δ (a + b - δ) ≤ mergeQuad p1 p2 1 a b := by
          unfold mergeQuad; nlinarith
        exact (hedge1 _ hge).trans hle
    · -- c = -1: since p1 + p2 = 0, shifting (a, b) -> (a - s, b - s) keeps mergeQuad IDENTICAL!
      have hp0 : p1 + p2 = 0 := hdeg_neg rfl
      by_cases hab : a ≤ b
      · right; left
        have hge : δ ≤ b - (a - δ) := by linarith
        have heq : mergeQuad p1 p2 (-1) δ (b - (a - δ)) = mergeQuad p1 p2 (-1) a b := by
          unfold mergeQuad; linear_combination 2 * (a - δ) * hp0
        rw [← heq]; exact hedge1 _ hge
      · right; right
        have hge : δ ≤ a - (b - δ) := by linarith
        have heq : mergeQuad p1 p2 (-1) (a - (b - δ)) δ = mergeQuad p1 p2 (-1) a b := by
          unfold mergeQuad; linear_combination 2 * (b - δ) * hp0
        rw [← heq]; exact hedge2 _ hge

/-- **Theorem 4b (Vector form of Theorem 4a for any three unit vectors `u, v1, v2 ∈ ℝ^n`).** -/
theorem merge_qp_unit_vectors_exact {n : ℕ} (u v1 v2 : Vec n)
    (hu : ‖u‖ = 1) (hv1 : ‖v1‖ = 1) (hv2 : ‖v2‖ = 1) (δ a b : ℝ)
    (ha : δ ≤ a) (hb : δ ≤ b) :
    let p1 := ⟪u, v1⟫
    let p2 := ⟪u, v2⟫
    let c := ⟪v1, v2⟫
    let e1 := mergeQuad p1 p2 c δ (max (p2 - δ * c) δ)
    let e2 := mergeQuad p1 p2 c (max (p1 - δ * c) δ) δ
    let det := 1 - c ^ 2
    let a0 := (p1 - c * p2) / det
    let b0 := (p2 - c * p1) / det
    (0 < det ∧ δ ≤ a0 ∧ δ ≤ b0 ∧ mergeQuad p1 p2 c a0 b0 ≤ ‖u - a • v1 - b • v2‖ ^ 2) ∨
    e1 ≤ ‖u - a • v1 - b • v2‖ ^ 2 ∨
    e2 ≤ ‖u - a • v1 - b • v2‖ ^ 2 := by
  rw [mergeQuad_eq_norm_sq u v1 v2 hu hv1 hv2 a b]
  apply merge_qp_three_candidates_exact ⟪u, v1⟫ ⟪u, v2⟫ ⟪v1, v2⟫ δ a b
  · have hcs := abs_real_inner_le_norm v1 v2
    rw [hv1, hv2, mul_one] at hcs
    nlinarith [sq_abs ⟪v1, v2⟫, abs_nonneg ⟪v1, v2⟫]
  · intro hc1
    have h0 : ‖v1 - v2‖ ^ 2 = 0 := by
      have hcomm : ⟪v2, v1⟫ = 1 := by rw [real_inner_comm]; exact hc1
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv1, hv2, hc1, hcomm]
      ring
    have hv : v1 = v2 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    rw [hv]
  · intro hcm1
    have h0 : ‖v1 + v2‖ ^ 2 = 0 := by
      have hcomm : ⟪v2, v1⟫ = -1 := by rw [real_inner_comm]; exact hcm1
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv1, hv2, hcm1, hcomm]
      ring
    have hv : v1 + v2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [← inner_add_right, hv, inner_zero_right]
  · exact ha
  · exact hb

/-! ### Theorem 5: Angular Disparity Between Recovery (Def 4.1) and Merging (Def 4.2) -/

/-- **Theorem 5 (Necessary directional bound).**
For unit `u`, nonzero `w` and `0 ≤ ε ≤ 1`, the distance bound forces
`⟪u, w / ‖w‖⟫ ≥ √(1 - ε²)`. At `ε = 0.05` this is `√399 / 20`. -/
theorem merge_angular_disparity {n : ℕ} (u w : Vec n) (hu : ‖u‖ = 1) (hw : w ≠ 0)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hdist : ‖u - w‖ ≤ ε) :
    Real.sqrt (1 - ε ^ 2) ≤ ⟪u, (‖w‖⁻¹) • w⟫ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : ‖u - w‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg (u - w)]
  have hexp : ‖u - w‖ ^ 2 = 1 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, real_inner_comm w u]
    ring
  have hproj : 1 - ε ^ 2 ≤ (⟪u, w⟫ / ‖w‖) ^ 2 := by
    have h1 : 1 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 ≤ ε ^ 2 := by linarith
    have h2 : (‖w‖ - ⟪u, w⟫ / ‖w‖) ^ 2 + (1 - (⟪u, w⟫ / ‖w‖) ^ 2) = 1 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 := by
      field_simp [hwn.ne']; ring
    nlinarith [sq_nonneg (‖w‖ - ⟪u, w⟫ / ‖w‖)]
  have hpos_in : 0 ≤ ⟪u, w⟫ := by
    have h1 : 1 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 ≤ ε ^ 2 := by linarith
    nlinarith [sq_nonneg ‖w‖]
  have hinner_eq : ⟪u, (‖w‖⁻¹) • w⟫ = ⟪u, w⟫ / ‖w‖ := by
    rw [inner_smul_right, div_eq_inv_mul]
  rw [hinner_eq]
  have hnn : 0 ≤ ⟪u, w⟫ / ‖w‖ := div_nonneg hpos_in hwn.le
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 - ε ^ 2 by nlinarith), Real.sqrt_nonneg (1 - ε ^ 2)]

/-! ### Theorem 6: Exact MAIS-O43 Generative Moments as Closed Functions of `q = ⌊128γ⌋` -/

def o43ExpectedSupport (q : ℕ) : ℝ :=
  (256 - (q : ℝ)) * (1 / 32) + (q : ℝ) * (1 / 1024)

def o43ExpectedL1 (q : ℕ) : ℝ := (3 / 2) * o43ExpectedSupport q
def o43ExpectedL2Sq (q : ℕ) : ℝ := (7 / 3) * o43ExpectedSupport q

theorem o43_moment_formulas (q : ℕ) :
    o43ExpectedSupport q = 8 - (31 / 1024 : ℝ) * q ∧
    o43ExpectedL1 0 = 12 ∧ o43ExpectedL1 128 = 99 / 16 ∧
    o43ExpectedL2Sq 0 = 56 / 3 ∧ o43ExpectedL2Sq 128 = 77 / 8 := by
  simp only [o43ExpectedL1, o43ExpectedL2Sq, o43ExpectedSupport]
  refine ⟨by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩

end MAISO43

#print axioms MAISO43.pigeonhole_no_recovery
#print axioms MAISO43.signed_onb_huber_identity
#print axioms MAISO43.signed_onb_exact_reconstruction
#print axioms MAISO43.signed_onb_pointwise_upper_bound
#print axioms MAISO43.signed_onb_no_splits
#print axioms MAISO43.affine_right_inverse_norm_sum
#print axioms MAISO43.affine_nonclipping_l1_floor
#print axioms MAISO43.relu_hyperplane_cancellation
#print axioms MAISO43.pairwise_cancellation_forces_antipodal
#print axioms MAISO43.strict_suboptimality_below_lambda_crit
#print axioms MAISO43.merge_qp_three_candidates_exact
#print axioms MAISO43.merge_qp_unit_vectors_exact
#print axioms MAISO43.merge_angular_disparity
#print axioms MAISO43.o43_moment_formulas

#print axioms MAISO43.scalar_antipodal_huber
#print axioms MAISO43.huber_le_mul
#print axioms MAISO43.signedONBDict_unit
#print axioms MAISO43.norm_sq_sum_smul_onb
#print axioms MAISO43.sum_fin_pairs
#print axioms MAISO43.mergeQuad_eq_norm_sq
