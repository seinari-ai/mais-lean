import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic

/-!
# MAIS-O48: Loss Frontier for Neuron-Feature Alignment Under a Bottleneck

End-to-end machine-checked resolution of MAIS-A4, Problem 5.8 (MAIS-O48),
over the actual product sparse-uniform measure `D_{m,S}`, the two-layer ReLU
autoencoder `g_θ(x) = ReLU(V ReLU(W x + β) + c)`, the row-alignment index
`M_j(W) = max_i W_{ji}^2 / ‖W_{j·}‖_2^2`, the monosemanticity index `M(θ)`,
and the full unconstrained parameter space.
-/

namespace MAISO48

open MeasureTheory Filter Topology Set BigOperators

noncomputable section

/-! ## Section 1: Exact Problem Definitions -/

/-- Scalar ReLU activation. -/
def relu (x : ℝ) : ℝ := max x 0

lemma relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

lemma relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx

lemma relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx

lemma continuous_relu : Continuous relu := continuous_id.max continuous_const

/-- Unconstrained parameter space `ℝ^{k×m} × ℝ^k × ℝ^{m×k} × ℝ^m`,
carrying the standard finite-dimensional product topology. -/
abbrev Params (m k : ℕ) :=
  (Fin k → Fin m → ℝ) × (Fin k → ℝ) × (Fin m → Fin k → ℝ) × (Fin m → ℝ)

def Params.W {m k : ℕ} (θ : Params m k) : Fin k → Fin m → ℝ := θ.1
def Params.β {m k : ℕ} (θ : Params m k) : Fin k → ℝ := θ.2.1
def Params.V {m k : ℕ} (θ : Params m k) : Fin m → Fin k → ℝ := θ.2.2.1
def Params.c {m k : ℕ} (θ : Params m k) : Fin m → ℝ := θ.2.2.2

/-- Hidden layer activation `h_j(x) = ReLU((W x)_j + β_j)`. -/
def hidden {m k : ℕ} (θ : Params m k) (x : Fin m → ℝ) (j : Fin k) : ℝ :=
  relu (∑ r : Fin m, θ.W j r * x r + θ.β j)

/-- Two-layer privileged-basis autoencoder `g_θ(x) = ReLU(V ReLU(W x + β) + c)`. -/
def net {m k : ℕ} (θ : Params m k) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  relu (∑ j : Fin k, θ.V i j * hidden θ x j + θ.c i)

lemma continuous_hidden {m k : ℕ} (θ : Params m k) (j : Fin k) :
    Continuous (fun x => hidden θ x j) := by
  unfold hidden
  exact continuous_relu.comp
    ((continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)).add
      continuous_const)

lemma continuous_net {m k : ℕ} (θ : Params m k) (i : Fin m) :
    Continuous (fun x => net θ x i) := by
  unfold net
  exact continuous_relu.comp
    ((continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_hidden θ j)).add
      continuous_const)

/-- One-dimensional sparse-uniform law `D_{1,S}`: atom `0` with weight `S`
and `Uniform[0, 1]` with weight `1 - S`. -/
def sparseUnif (S : ℝ) : Measure ℝ :=
  ENNReal.ofReal S • Measure.dirac 0 +
    ENNReal.ofReal (1 - S) • volume.restrict (Icc (0 : ℝ) 1)

/-- Product data law `D_{m,S}` on `ℝ^m`. -/
def dataLaw (m : ℕ) (S : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => sparseUnif S)

/-- Coordinatewise squared reconstruction error `E[(x_i - g_θ(x)_i)^2]`. -/
def coordLoss (m k : ℕ) (S : ℝ) (θ : Params m k) (i : Fin m) : ℝ :=
  ∫ x, (x i - net θ x i) ^ 2 ∂(dataLaw m S)

/-- Population MSE loss `L'_{m,k,S}(θ) = E[‖x - g_θ(x)‖_2^2]`. -/
def loss (m k : ℕ) (S : ℝ) (θ : Params m k) : ℝ :=
  ∫ x, ∑ i : Fin m, (x i - net θ x i) ^ 2 ∂(dataLaw m S)

/-- Squared Euclidean norm of row `j` of `W`. -/
def rowNormSq {m k : ℕ} (W : Fin k → Fin m → ℝ) (j : Fin k) : ℝ :=
  ∑ i : Fin m, (W j i) ^ 2

/-- Maximum squared coordinate of row `j` of `W` (0 if `m = 0`). -/
def rowMaxSq {m k : ℕ} (W : Fin k → Fin m → ℝ) (j : Fin k) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    (Finset.univ : Finset (Fin m)).sup' h (fun i => (W j i) ^ 2)
  else 0

/-- Row alignment `M_j(W) = max_i W_{ji}^2 / ‖W_{j·}‖_2^2` (1 for a zero row). -/
def rowAlign {m k : ℕ} (W : Fin k → Fin m → ℝ) (j : Fin k) : ℝ :=
  if rowNormSq W j = 0 then 1 else rowMaxSq W j / rowNormSq W j

/-- Monosemanticity index `M(θ) = min { M_j(W) : W_{j·} ≠ 0 }` (1 if `W = 0`). -/
def monoIndex {m k : ℕ} (θ : Params m k) : ℝ :=
  let active := (Finset.univ : Finset (Fin k)).filter (fun j => rowNormSq θ.W j ≠ 0)
  if h : active.Nonempty then
    active.inf' h (fun j => rowAlign θ.W j)
  else 1

/-- Dropped-feature variance `v(S) = (1 - S)(1 + 3 S) / 12`. -/
def v (S : ℝ) : ℝ := (1 - S) * (1 + 3 * S) / 12

/-- Monosemanticity-constrained loss frontier `P'_{m,k,S}(δ)`. -/
def frontier (m k : ℕ) (S δ : ℝ) : ℝ :=
  sInf { L : ℝ | ∃ θ : Params m k, 1 - δ ≤ monoIndex θ ∧ L = loss m k S θ }

/-- Impurity threshold `δ^*(m, k, S)`. -/
def deltaStar (m k : ℕ) (S : ℝ) : ℝ :=
  open Classical in
  if ({ δ : ℝ | δ ∈ Icc 0 1 ∧ frontier m k S δ < frontier m k S 0 }).Nonempty then
    sInf { δ : ℝ | δ ∈ Icc 0 1 ∧ frontier m k S δ < frontier m k S 0 }
  else 1

/-! ## Section 2: Measure & Integration Foundations -/

lemma v_pos {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) : 0 < v S := by
  unfold v
  positivity

lemma rowNormSq_nonneg {m k : ℕ} (W : Fin k → Fin m → ℝ) (j : Fin k) :
    0 ≤ rowNormSq W j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma rowNormSq_eq_zero_iff {m k : ℕ} (W : Fin k → Fin m → ℝ) (j : Fin k) :
    rowNormSq W j = 0 ↔ ∀ i : Fin m, W j i = 0 := by
  unfold rowNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

lemma rowAlign_le_one {m k : ℕ} (W : Fin k → Fin m → ℝ) (j : Fin k) :
    rowAlign W j ≤ 1 := by
  unfold rowAlign
  split_ifs with h0
  · exact le_rfl
  · have hpos : 0 < rowNormSq W j := lt_of_le_of_ne (rowNormSq_nonneg W j) (Ne.symm h0)
    rw [div_le_one hpos]
    unfold rowMaxSq
    split_ifs with hne
    · rw [Finset.sup'_le_iff]
      intro i _
      exact Finset.single_le_sum (fun r _ => sq_nonneg (W j r)) (Finset.mem_univ i)
    · exact le_of_lt hpos

lemma rowAlign_nonneg {m k : ℕ} (W : Fin k → Fin m → ℝ) (j : Fin k) :
    0 ≤ rowAlign W j := by
  unfold rowAlign
  split_ifs with h0
  · exact zero_le_one
  · apply div_nonneg _ (rowNormSq_nonneg W j)
    unfold rowMaxSq
    split_ifs with hne
    · obtain ⟨i, hi⟩ := hne
      exact le_trans (sq_nonneg (W j i)) (Finset.le_sup' (fun r => (W j r) ^ 2) hi)
    · exact le_rfl

lemma monoIndex_le_one {m k : ℕ} (θ : Params m k) : monoIndex θ ≤ 1 := by
  unfold monoIndex
  dsimp only
  split_ifs with hne
  · obtain ⟨j, hj⟩ := hne
    exact le_trans (Finset.inf'_le _ hj) (rowAlign_le_one θ.W j)
  · exact le_rfl

lemma le_monoIndex_iff {m k : ℕ} (θ : Params m k) {r : ℝ} (hr : r ≤ 1) :
    r ≤ monoIndex θ ↔ ∀ j : Fin k, rowNormSq θ.W j ≠ 0 → r ≤ rowAlign θ.W j := by
  unfold monoIndex
  dsimp only
  split_ifs with hne
  · simp [Finset.le_inf'_iff]
  · constructor
    · intro _ j hj
      exfalso
      exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    · intro _
      exact hr

lemma monoIndex_eq_one_iff {m k : ℕ} (θ : Params m k) :
    monoIndex θ = 1 ↔ ∀ j : Fin k, rowNormSq θ.W j ≠ 0 → rowAlign θ.W j = 1 := by
  constructor
  · intro h j hj
    have h1 : 1 ≤ monoIndex θ := h.ge
    have h2 := (le_monoIndex_iff θ le_rfl).mp h1 j hj
    exact le_antisymm (rowAlign_le_one θ.W j) h2
  · intro h
    apply le_antisymm (monoIndex_le_one θ)
    rw [le_monoIndex_iff θ le_rfl]
    intro j hj
    exact (h j hj).ge

lemma rowAlign_eq_one_exists_unique {m k : ℕ} (W : Fin k → Fin m → ℝ) (j : Fin k)
    (h0 : rowNormSq W j ≠ 0) (h1 : rowAlign W j = 1) :
    ∃ a : Fin m, ∀ i : Fin m, i ≠ a → W j i = 0 := by
  have hpos : 0 < rowNormSq W j := lt_of_le_of_ne (rowNormSq_nonneg W j) (Ne.symm h0)
  have hm : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h0
    unfold rowNormSq
    rw [hemp, Finset.sum_empty]
  unfold rowAlign at h1
  rw [if_neg h0, div_eq_one_iff_eq h0] at h1
  unfold rowMaxSq at h1
  rw [dif_pos hm] at h1
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' hm (fun i => (W j i) ^ 2)
  refine ⟨a, fun i hi => ?_⟩
  have hsum : (W j a) ^ 2 = ∑ r : Fin m, (W j r) ^ 2 := by
    rw [← ha, h1]; rfl
  have hrest : ∑ r ∈ (Finset.univ : Finset (Fin m)).erase a, (W j r) ^ 2 = 0 := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun r => (W j r) ^ 2)
      (Finset.mem_univ a)
    linarith
  have hsq : (W j i) ^ 2 = 0 := by
    have hle := Finset.single_le_sum (f := fun r => (W j r) ^ 2) (fun r _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    linarith [sq_nonneg (W j i)]
  exact sq_eq_zero_iff.mp hsq

/-- `sparseUnif S` is a probability measure for `S ∈ [0, 1]`. -/
lemma isProbabilityMeasure_sparseUnif {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    IsProbabilityMeasure (sparseUnif S) := by
  constructor
  unfold sparseUnif
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hS0 (sub_nonneg.mpr hS1)]
  simp

lemma isProbabilityMeasure_dataLaw (m : ℕ) {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    IsProbabilityMeasure (dataLaw m S) := by
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  unfold dataLaw
  infer_instance

/-- The unit cube `[0, 1]^m` as a set in `Fin m → ℝ`. -/
def unitCube (m : ℕ) : Set (Fin m → ℝ) := Set.univ.pi (fun _ => Icc (0 : ℝ) 1)

lemma isCompact_unitCube (m : ℕ) : IsCompact (unitCube m) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma ae_mem_Icc_sparseUnif {S : ℝ} :
    ∀ᵐ t ∂(sparseUnif S), t ∈ Icc (0 : ℝ) 1 := by
  unfold sparseUnif
  rw [ae_iff]
  change (ENNReal.ofReal S • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 - S) • volume.restrict (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1)ᶜ = 0
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Measure.dirac (0 : ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_Icc.compl)]
    simp
  have h2 : volume.restrict (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_Icc.compl), Set.compl_inter_self, measure_empty]
  simp [h1, h2]

lemma ae_mem_unitCube_dataLaw (m : ℕ) {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∀ᵐ x ∂(dataLaw m S), x ∈ unitCube m := by
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  have hcoord : ∀ i : Fin m, ∀ᵐ x ∂(dataLaw m S), x i ∈ Icc (0 : ℝ) 1 := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m => sparseUnif S) i
    exact hmp.quasiMeasurePreserving.ae ae_mem_Icc_sparseUnif
  rw [unitCube]
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  intro i _
  exact hx i

/-- Exact integral of a continuous function against `sparseUnif S`. -/
lemma integral_sparseUnif {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ t, f t ∂(sparseUnif S) = S * f 0 + (1 - S) * ∫ t in (0 : ℝ)..1, f t := by
  unfold sparseUnif
  have hint1 : Integrable f (ENNReal.ofReal S • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable f (ENNReal.ofReal (1 - S) • volume.restrict (Icc (0 : ℝ) 1)) :=
    (hf.continuousOn.integrableOn_Icc).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint1 hint2]
  rw [integral_smul_measure, integral_smul_measure]
  rw [ENNReal.toReal_ofReal hS0, ENNReal.toReal_ofReal (sub_nonneg.mpr hS1)]
  rw [integral_dirac' _ 0 hf.stronglyMeasurable]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  simp [smul_eq_mul]

lemma integrable_sparseUnif_of_continuous {S : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (sparseUnif S) := by
  unfold sparseUnif
  exact Integrable.add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((hf.continuousOn.integrableOn_Icc).smul_measure ENNReal.ofReal_ne_top)

lemma integrable_dataLaw_of_continuous {m : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (dataLaw m S) := by
  have := isProbabilityMeasure_dataLaw m hS0 hS1
  obtain ⟨C, hC⟩ := (isCompact_unitCube m).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
  exact hC x hx

/-- First moment of `sparseUnif S`. -/
lemma sparseUnif_first_moment {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∫ t, t ∂(sparseUnif S) = (1 - S) / 2 := by
  have h := integral_sparseUnif hS0 hS1 (f := fun t : ℝ => t) continuous_id
  rw [h]
  simp only [mul_zero, zero_add]
  have h1 : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    have := integral_pow (a := (0 : ℝ)) (b := 1) 1
    simp only [pow_one] at this
    rw [this]; norm_num
  rw [h1]; ring

/-- Second moment of `sparseUnif S`. -/
lemma sparseUnif_second_moment {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∫ t, t ^ 2 ∂(sparseUnif S) = (1 - S) / 3 := by
  rw [integral_sparseUnif hS0 hS1 (continuous_pow 2)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  have h2 : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
    rw [integral_pow]; norm_num
  rw [h2]; ring

/-- Bias-variance decomposition on `sparseUnif S`. -/
lemma sparseUnif_sq_sub {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (c : ℝ) :
    ∫ t, (t - c) ^ 2 ∂(sparseUnif S) = v S + (c - (1 - S) / 2) ^ 2 := by
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  have h_eq : (fun t : ℝ => (t - c) ^ 2) = fun t => (t ^ 2 - (2 * c) * t) + c ^ 2 := by
    ext t; ring
  rw [h_eq]
  have h1 : Integrable (fun t : ℝ => t ^ 2) (sparseUnif S) :=
    integrable_sparseUnif_of_continuous (continuous_pow 2)
  have h2 : Integrable (fun t : ℝ => (2 * c) * t) (sparseUnif S) :=
    integrable_sparseUnif_of_continuous (continuous_const.mul continuous_id)
  have h12 : Integrable (fun t : ℝ => t ^ 2 - (2 * c) * t) (sparseUnif S) := h1.sub h2
  have h3 : Integrable (fun _ : ℝ => c ^ 2) (sparseUnif S) := integrable_const _
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const]
  rw [sparseUnif_second_moment hS0 hS1, sparseUnif_first_moment hS0 hS1, probReal_univ]
  simp only [one_smul]
  unfold v
  ring

lemma sparseUnif_sq_sub_ge {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (c : ℝ) :
    v S ≤ ∫ t, (t - c) ^ 2 ∂(sparseUnif S) := by
  rw [sparseUnif_sq_sub hS0 hS1 c]
  linarith [sq_nonneg (c - (1 - S) / 2)]

/-- `loss` equals the sum of coordinate losses. -/
lemma loss_eq_sum_coordLoss {m k : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (θ : Params m k) :
    loss m k S θ = ∑ i : Fin m, coordLoss m k S θ i := by
  unfold loss coordLoss
  rw [integral_finsetSum]
  intro i _
  exact integrable_dataLaw_of_continuous hS0 hS1
    (((continuous_apply i).sub (continuous_net θ i)).pow 2)

lemma coordLoss_nonneg {m k : ℕ} (S : ℝ) (θ : Params m k) (i : Fin m) :
    0 ≤ coordLoss m k S θ i :=
  integral_nonneg fun _ => sq_nonneg _

lemma loss_nonneg {m k : ℕ} (S : ℝ) (θ : Params m k) : 0 ≤ loss m k S θ :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Single-coordinate marginal expectation on `dataLaw m S`. -/
lemma integral_dataLaw_coord {m : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (i : Fin m) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f (x i) ∂(dataLaw m S) = ∫ t, f t ∂(sparseUnif S) := by
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m => sparseUnif S) i
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

/-- Two-coordinate marginal expectation on `dataLaw m S` for distinct coordinates `i ≠ j`. -/
lemma integral_dataLaw_two_coords {m : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    {i j : Fin m} (hij : i ≠ j) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    ∫ x, f (x i) (x j) ∂(dataLaw m S) =
      ∫ p : ℝ × ℝ, f p.1 p.2 ∂((sparseUnif S).prod (sparseUnif S)) := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    have := isProbabilityMeasure_sparseUnif hS0 hS1
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
    have hmp1 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => sparseUnif S) i
    have hmp2 : MeasurePreserving (Prod.map id (Function.eval j'))
        ((sparseUnif S).prod (Measure.pi fun _ : Fin n => sparseUnif S))
        ((sparseUnif S).prod (sparseUnif S)) :=
      (MeasurePreserving.id (sparseUnif S)).prod
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => sparseUnif S) j')
    have hcomp := hmp2.comp hmp1
    have hfun : (Prod.map id (Function.eval j') ∘
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)) =
        fun x : Fin (n + 1) → ℝ => (x i, x j) := by
      ext x
      · rfl
      · change x (i.succAbove j') = x j
        rw [hj']
    rw [hfun] at hcomp
    rw [← hcomp.map_eq, integral_map hcomp.measurable.aemeasurable hf.aestronglyMeasurable]
    rfl

/-- Exact 2D expectation integrability on `(sparseUnif S).prod (sparseUnif S)`. -/
lemma integrable_prod_sparseUnif_of_continuous {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((sparseUnif S).prod (sparseUnif S)) := by
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  have h1 : ∀ᵐ p ∂((sparseUnif S).prod (sparseUnif S)), p.1 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_sparseUnif
  have h2 : ∀ᵐ p ∂((sparseUnif S).prod (sparseUnif S)), p.2 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_sparseUnif
  filter_upwards [h1, h2] with p hp1 hp2
  exact hC p ⟨hp1, hp2⟩

/-- Independence lower bound: if `Y` is continuous and does not depend on coordinate `i`,
then `E[(x_i - Y(x))^2] = v(S) + E[(Y(x) - (1-S)/2)^2] ≥ v(S)`. -/
lemma integral_sq_sub_of_indep_coord {m : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (i : Fin m) {Y : (Fin m → ℝ) → ℝ} (hY : Continuous Y)
    (hindep : ∀ x y : Fin m → ℝ, (∀ r : Fin m, r ≠ i → x r = y r) → Y x = Y y) :
    ∫ x, (x i - Y x) ^ 2 ∂(dataLaw m S) =
      v S + ∫ x, (Y x - (1 - S) / 2) ^ 2 ∂(dataLaw m S) := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    have := isProbabilityMeasure_sparseUnif hS0 hS1
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => sparseUnif S) i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    let Y₀ : (Fin n → ℝ) → ℝ := fun z => Y (i.insertNth 0 z)
    have hY_eq : ∀ x : Fin (n + 1) → ℝ, Y x = Y₀ (i.removeNth x) := by
      intro x
      apply hindep
      intro r hr
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
      exact (Fin.insertNth_apply_succAbove i 0 (i.removeNth x) j).symm
    have hY₀_cont : Continuous Y₀ := by
      apply hY.comp
      exact continuous_pi fun r => by
        by_cases hri : r = i
        · subst hri
          simp only [Fin.insertNth_apply_same]
          exact continuous_const
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri
          simp only [Fin.insertNth_apply_succAbove]
          exact continuous_apply j
    have hLHS : ∫ x, (x i - Y x) ^ 2 ∂(dataLaw (n + 1) S) =
        ∫ p : ℝ × (Fin n → ℝ), (p.1 - Y₀ p.2) ^ 2
          ∂((sparseUnif S).prod (Measure.pi fun _ : Fin n => sparseUnif S)) := by
      have h1 := hmp.integral_comp' (fun p : ℝ × (Fin n → ℝ) => (p.1 - Y₀ p.2) ^ 2)
      rw [← h1]
      congr 1; ext x
      simp [hY_eq x]
    have hRHS_int : ∫ x, (Y x - (1 - S) / 2) ^ 2 ∂(dataLaw (n + 1) S) =
        ∫ z : Fin n → ℝ, (Y₀ z - (1 - S) / 2) ^ 2 ∂(Measure.pi fun _ : Fin n => sparseUnif S) := by
      have h1 := hmp.integral_comp' (fun p : ℝ × (Fin n → ℝ) => (Y₀ p.2 - (1 - S) / 2) ^ 2)
      rw [integral_prod_symm] at h1
      · simp only [integral_const, probReal_univ, one_smul] at h1
        rw [← h1]
        congr 1; ext x
        simp [hY_eq x]
      · have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) => (Y₀ p.2 - (1 - S) / 2) ^ 2) :=
          ((hY₀_cont.comp continuous_snd).sub continuous_const).pow 2
        obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_unitCube n)).exists_bound_of_continuousOn hcont.continuousOn
        refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
        have ha1 : ∀ᵐ p ∂((sparseUnif S).prod (Measure.pi fun _ : Fin n => sparseUnif S)),
            p.1 ∈ Icc (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_sparseUnif
        have ha2 : ∀ᵐ p ∂((sparseUnif S).prod (Measure.pi fun _ : Fin n => sparseUnif S)),
            p.2 ∈ unitCube n :=
          Measure.quasiMeasurePreserving_snd.ae (ae_mem_unitCube_dataLaw n hS0 hS1)
        filter_upwards [ha1, ha2] with p hp1 hp2
        exact hC p ⟨hp1, hp2⟩
    rw [hLHS, hRHS_int]
    have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => (p.1 - Y₀ p.2) ^ 2)
        ((sparseUnif S).prod (Measure.pi fun _ : Fin n => sparseUnif S)) := by
      have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) => (p.1 - Y₀ p.2) ^ 2) :=
        (continuous_fst.sub (hY₀_cont.comp continuous_snd)).pow 2
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_unitCube n)).exists_bound_of_continuousOn hcont.continuousOn
      refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
      have ha1 : ∀ᵐ p ∂((sparseUnif S).prod (Measure.pi fun _ : Fin n => sparseUnif S)),
          p.1 ∈ Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_sparseUnif
      have ha2 : ∀ᵐ p ∂((sparseUnif S).prod (Measure.pi fun _ : Fin n => sparseUnif S)),
          p.2 ∈ unitCube n :=
        Measure.quasiMeasurePreserving_snd.ae (ae_mem_unitCube_dataLaw n hS0 hS1)
      filter_upwards [ha1, ha2] with p hp1 hp2
      exact hC p ⟨hp1, hp2⟩
    rw [integral_prod_symm _ hint_prod]
    simp_rw [sparseUnif_sq_sub hS0 hS1]
    have hint_Y₀ : Integrable (fun z : Fin n → ℝ => (Y₀ z - (1 - S) / 2) ^ 2)
        (Measure.pi fun _ : Fin n => sparseUnif S) :=
      integrable_dataLaw_of_continuous hS0 hS1 ((hY₀_cont.sub continuous_const).pow 2)
    rw [integral_add (integrable_const _) hint_Y₀, integral_const, probReal_univ, one_smul]

lemma integral_sq_sub_ge_of_indep_coord {m : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (i : Fin m) {Y : (Fin m → ℝ) → ℝ} (hY : Continuous Y)
    (hindep : ∀ x y : Fin m → ℝ, (∀ r : Fin m, r ≠ i → x r = y r) → Y x = Y y) :
    v S ≤ ∫ x, (x i - Y x) ^ 2 ∂(dataLaw m S) := by
  rw [integral_sq_sub_of_indep_coord hS0 hS1 i hY hindep]
  have : 0 ≤ ∫ x, (Y x - (1 - S) / 2) ^ 2 ∂(dataLaw m S) := integral_nonneg fun _ => sq_nonneg _
  linarith

/-! ## Section 3: Baseline & Theorem 1 — Zero Impurity Threshold + Explicit Linear Rate -/

/-- Canonical perfectly monosemantic network recovering features `0, ..., k-1`
and outputting `(1 - S) / 2` on features `k, ..., m-1`. -/
def monoBaseline (m k : ℕ) (S : ℝ) : Params m k :=
  ( fun j i => if (j : ℕ) = (i : ℕ) then 1 else 0
  , fun _ => 0
  , fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0
  , fun i => if (i : ℕ) < k then 0 else (1 - S) / 2 )

lemma monoIndex_monoBaseline {m k : ℕ} (hk : k ≤ m) (S : ℝ) :
    monoIndex (monoBaseline m k S) = 1 := by
  rw [monoIndex_eq_one_iff]
  intro j hj
  unfold rowAlign
  rw [if_neg hj]
  have hj_lt : (j : ℕ) < m := lt_of_lt_of_le j.isLt hk
  let i₀ : Fin m := ⟨j.val, hj_lt⟩
  have hnorm : rowNormSq (monoBaseline m k S).W j = 1 := by
    unfold rowNormSq monoBaseline Params.W
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi
      have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hmax : rowMaxSq (monoBaseline m k S).W j = 1 := by
    unfold rowMaxSq
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
    rw [dif_pos hne]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      unfold monoBaseline Params.W; dsimp only
      split_ifs <;> norm_num
    · have hle := Finset.le_sup'
        (f := fun i : Fin m => ((monoBaseline m k S).W j i) ^ 2) (Finset.mem_univ i₀)
      have hval : ((monoBaseline m k S).W j i₀) ^ 2 = 1 := by
        simp [monoBaseline, Params.W, i₀]
      linarith [hle, hval]
  rw [hmax, hnorm, div_one]

lemma loss_monoBaseline {m k : ℕ} (hk : k ≤ m) {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    loss m k S (monoBaseline m k S) = (m - k : ℝ) * v S := by
  rw [loss_eq_sum_coordLoss hS0 hS1]
  have hcoord : ∀ i : Fin m, coordLoss m k S (monoBaseline m k S) i =
      if (i : ℕ) < k then 0 else v S := by
    intro i
    unfold coordLoss
    have hae : ∀ᵐ x ∂(dataLaw m S),
        (x i - net (monoBaseline m k S) x i) ^ 2 =
          if (i : ℕ) < k then 0 else (x i - (1 - S) / 2) ^ 2 := by
      filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
      have hhid : ∀ j : Fin k, hidden (monoBaseline m k S) x j = x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
        intro j
        unfold hidden monoBaseline Params.W Params.β
        dsimp only
        let j' : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
        rw [Finset.sum_eq_single j']
        · simp only [j', ↓reduceIte, one_mul, add_zero]
          exact relu_of_nonneg (hx j' (Set.mem_univ _)).1
        · intro r _ hr
          have hne : (j : ℕ) ≠ (r : ℕ) := fun h => hr (Fin.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ j')).elim
      unfold net
      split_ifs with hik
      · let j₀ : Fin k := ⟨i.val, hik⟩
        have hsum : ∑ j : Fin k, (monoBaseline m k S).V i j * hidden (monoBaseline m k S) x j = x i := by
          rw [Finset.sum_eq_single j₀]
          · have hhid0 := hhid j₀
            simp only [monoBaseline, Params.V, j₀, ↓reduceIte, one_mul] at hhid0 ⊢
            exact hhid0
          · intro j _ hj
            have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
            simp [monoBaseline, Params.V, hne]
          · intro h; exact (h (Finset.mem_univ j₀)).elim
        rw [hsum]
        simp only [monoBaseline, Params.c, hik, ↓reduceIte, add_zero]
        rw [relu_of_nonneg (hx i (Set.mem_univ _)).1]
        ring
      · have hsum : ∑ j : Fin k, (monoBaseline m k S).V i j * hidden (monoBaseline m k S) x j = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hik (h ▸ j.isLt)
          simp [monoBaseline, Params.V, hne]
        rw [hsum]
        simp only [monoBaseline, Params.c, hik, ↓reduceIte, zero_add]
        rw [relu_of_nonneg (by linarith : (0 : ℝ) ≤ (1 - S) / 2)]
    rw [integral_congr_ae hae]
    split_ifs with hik
    · simp
    · rw [integral_dataLaw_coord hS0 hS1 i (f := fun t => (t - (1 - S) / 2) ^ 2)
        ((continuous_id.sub continuous_const).pow 2)]
      rw [sparseUnif_sq_sub hS0 hS1 ((1 - S) / 2)]
      ring
  simp_rw [hcoord]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => ¬ (i : ℕ) < k)).card = m - k := by
    have hcompl : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => (i : ℕ) < k)).card = k := by
      have : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => (i : ℕ) < k)) =
          (Finset.univ : Finset (Fin k)).map ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
            fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [this, Finset.card_map, Finset.card_fin]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun i : Fin m => (i : ℕ) < k)
    rw [Finset.card_fin, hcompl] at htot
    omega
  rw [hcard, Nat.cast_sub hk]

/-- Lower bound for any `0`-monosemantic network (`M(θ) = 1`). -/
lemma mono_lower_bound {m k : ℕ} (hk : k ≤ m) {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (θ : Params m k) (hM : monoIndex θ = 1) :
    (m - k : ℝ) * v S ≤ loss m k S θ := by
  have hrow : ∀ j : Fin k, ∃ a : Fin m, ∀ i : Fin m, i ≠ a → θ.W j i = 0 := by
    intro j
    by_cases h0 : rowNormSq θ.W j = 0
    · by_cases hm0 : m = 0
      · subst hm0; have : k = 0 := Nat.eq_zero_of_le_zero hk; subst this; exact j.elim0
      · refine ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, fun i _ => (rowNormSq_eq_zero_iff θ.W j).mp h0 i⟩
    · exact rowAlign_eq_one_exists_unique θ.W j h0 ((monoIndex_eq_one_iff θ).mp hM j h0)
  choose a ha using hrow
  let covered : Finset (Fin m) := (Finset.univ : Finset (Fin k)).image a
  let uncovered : Finset (Fin m) := Finset.univ \ covered
  have hcov_le : covered.card ≤ k := le_trans Finset.card_image_le (by simp)
  have huncov_ge : m - k ≤ uncovered.card := by
    have : uncovered.card = m - covered.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [loss_eq_sum_coordLoss hS0 hS1]
  have hsum_ge : ∑ i ∈ uncovered, coordLoss m k S θ i ≤ ∑ i : Fin m, coordLoss m k S θ i :=
    Finset.sum_le_univ_sum_of_nonneg (fun i => coordLoss_nonneg S θ i)
  have hterm : ∀ i ∈ uncovered, v S ≤ coordLoss m k S θ i := by
    intro i hi
    have hni : i ∉ covered := (Finset.mem_sdiff.mp hi).2
    have hWi : ∀ j : Fin k, θ.W j i = 0 := by
      intro j
      apply ha j i
      intro heq
      exact hni (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
    apply integral_sq_sub_ge_of_indep_coord hS0 hS1 i (continuous_net θ i)
    intro x y hxy
    unfold net hidden
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1; congr 1; congr 1
    apply Finset.sum_congr rfl
    intro r _
    by_cases hri : r = i
    · subst hri; simp [hWi j]
    · rw [hxy r hri]
  calc (m - k : ℝ) * v S
      = ((m - k : ℕ) : ℝ) * v S := by rw [Nat.cast_sub hk]
    _ ≤ (uncovered.card : ℝ) * v S := by
        apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr huncov_ge)
        unfold v; positivity
    _ = ∑ _i ∈ uncovered, v S := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ uncovered, coordLoss m k S θ i := Finset.sum_le_sum hterm
    _ ≤ ∑ i : Fin m, coordLoss m k S θ i := hsum_ge

/-- Exact baseline `P'_{m,k,S}(0) = (m - k) v(S)` (Proposition 4.7 of MAIS-A4). -/
theorem frontier_zero_eq {m k : ℕ} (hk : k ≤ m) {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    frontier m k S 0 = (m - k : ℝ) * v S := by
  unfold frontier
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro L ⟨θ, _, rfl⟩
      exact loss_nonneg S θ
    · refine ⟨monoBaseline m k S, ?_, (loss_monoBaseline hk hS0 hS1).symm⟩
      simp [monoIndex_monoBaseline hk S]
  · apply le_csInf
    · exact ⟨_, monoBaseline m k S, by simp [monoIndex_monoBaseline hk S], rfl⟩
    · rintro L ⟨θ, hM, rfl⟩
      have hM1 : monoIndex θ = 1 := le_antisymm (monoIndex_le_one θ) (by linarith)
      exact mono_lower_bound hk hS0 hS1 θ hM1

/-- Core 2D clipped affine orthogonal projection lemma:
for `ε ∈ (0, 1)`, tilting `h = x₁ + ε x₂` and decoding by ReLU-clipped affine MMSE
saves at least `S² (1 - S)² / 4 · ε² (1 - ε)² / (1 + ε²)²` below `v(S)`. -/
lemma clipped_proj_2d_saving {S ε : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let μ := (1 - S) / 2
    let ℓ₁ : ℝ → ℝ → ℝ := fun x₁ x₂ => (x₁ + ε * x₂ + (ε ^ 2 - ε) * μ) / (1 + ε ^ 2)
    let ℓ₂ : ℝ → ℝ → ℝ := fun x₁ x₂ => (ε * (x₁ + ε * x₂) + (1 - ε) * μ) / (1 + ε ^ 2)
    ∫ p : ℝ × ℝ, ((p.1 - relu (ℓ₁ p.1 p.2)) ^ 2 + (p.2 - relu (ℓ₂ p.1 p.2)) ^ 2)
      ∂((sparseUnif S).prod (sparseUnif S))
    ≤ v S - S ^ 2 * ((1 - S) ^ 2 / 4) * (ε ^ 2 * (1 - ε) ^ 2 / (1 + ε ^ 2) ^ 2) := by
  intro μ ℓ₁ ℓ₂
  have := isProbabilityMeasure_sparseUnif hS0.le hS1.le
  have hden : 0 < 1 + ε ^ 2 := by positivity
  -- Step 1: Unclipped affine MSE equals `v S` exactly.
  have hunclipped :
      ∫ p : ℝ × ℝ, ((p.1 - ℓ₁ p.1 p.2) ^ 2 + (p.2 - ℓ₂ p.1 p.2) ^ 2)
        ∂((sparseUnif S).prod (sparseUnif S)) = v S := by
    have hpt : ∀ x₁ x₂ : ℝ,
        (x₁ - ℓ₁ x₁ x₂) ^ 2 + (x₂ - ℓ₂ x₁ x₂) ^ 2 =
          (ε ^ 2 / (1 + ε ^ 2)) * (x₁ - μ) ^ 2 +
          (1 / (1 + ε ^ 2)) * (x₂ - μ) ^ 2 -
          (2 * ε / (1 + ε ^ 2)) * ((x₁ - μ) * (x₂ - μ)) := by
      intro x₁ x₂
      simp only [ℓ₁, ℓ₂]
      field_simp [hden.ne']
      ring
    simp_rw [hpt]
    have hcont1 : Continuous (fun p : ℝ × ℝ => (ε ^ 2 / (1 + ε ^ 2)) * (p.1 - μ) ^ 2) :=
      continuous_const.mul ((continuous_fst.sub continuous_const).pow 2)
    have hcont2 : Continuous (fun p : ℝ × ℝ => (1 / (1 + ε ^ 2)) * (p.2 - μ) ^ 2) :=
      continuous_const.mul ((continuous_snd.sub continuous_const).pow 2)
    have hcont3 : Continuous (fun p : ℝ × ℝ => (2 * ε / (1 + ε ^ 2)) * ((p.1 - μ) * (p.2 - μ))) :=
      continuous_const.mul ((continuous_fst.sub continuous_const).mul (continuous_snd.sub continuous_const))
    have hi1 := integrable_prod_sparseUnif_of_continuous hS0.le hS1.le hcont1
    have hi2 := integrable_prod_sparseUnif_of_continuous hS0.le hS1.le hcont2
    have hi12 : Integrable (fun p : ℝ × ℝ =>
        (ε ^ 2 / (1 + ε ^ 2)) * (p.1 - μ) ^ 2 + (1 / (1 + ε ^ 2)) * (p.2 - μ) ^ 2)
        ((sparseUnif S).prod (sparseUnif S)) := hi1.add hi2
    have hi3 := integrable_prod_sparseUnif_of_continuous hS0.le hS1.le hcont3
    rw [integral_sub hi12 hi3, integral_add hi1 hi2]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have hI1 : ∫ p : ℝ × ℝ, (p.1 - μ) ^ 2 ∂((sparseUnif S).prod (sparseUnif S)) = v S := by
      rw [integral_prod (f := fun p : ℝ × ℝ => (p.1 - μ) ^ 2)
        (integrable_prod_sparseUnif_of_continuous hS0.le hS1.le
          ((continuous_fst.sub continuous_const).pow 2))]
      simp only [integral_const, probReal_univ, one_smul]
      rw [sparseUnif_sq_sub hS0.le hS1.le μ]
      simp [μ]
    have hI2 : ∫ p : ℝ × ℝ, (p.2 - μ) ^ 2 ∂((sparseUnif S).prod (sparseUnif S)) = v S := by
      rw [integral_prod_symm (f := fun p : ℝ × ℝ => (p.2 - μ) ^ 2)
        (integrable_prod_sparseUnif_of_continuous hS0.le hS1.le
          ((continuous_snd.sub continuous_const).pow 2))]
      simp only [integral_const, probReal_univ, one_smul]
      rw [sparseUnif_sq_sub hS0.le hS1.le μ]
      simp [μ]
    have hI3 : ∫ p : ℝ × ℝ, (p.1 - μ) * (p.2 - μ) ∂((sparseUnif S).prod (sparseUnif S)) = 0 := by
      rw [integral_prod (f := fun p : ℝ × ℝ => (p.1 - μ) * (p.2 - μ))
        (integrable_prod_sparseUnif_of_continuous hS0.le hS1.le
          ((continuous_fst.sub continuous_const).mul (continuous_snd.sub continuous_const)))]
      have hmean : ∫ t, (t - μ) ∂(sparseUnif S) = 0 := by
        rw [integral_sub (integrable_sparseUnif_of_continuous (f := fun t : ℝ => t) continuous_id)
          (integrable_const _)]
        rw [sparseUnif_first_moment hS0.le hS1.le, integral_const, probReal_univ]
        simp [μ]
      simp [integral_const_mul, hmean]
    rw [hI1, hI2, hI3]
    field_simp [hden.ne']
    ring
  -- Step 2: Pointwise clipping inequality + strict saving at `(0, 0)`.
  let c₀ : ℝ := ((1 - S) ^ 2 / 4) * (ε ^ 2 * (1 - ε) ^ 2 / (1 + ε ^ 2) ^ 2)
  have hclip_le : ∀ x y : ℝ, 0 ≤ x → (x - relu y) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y hx
    by_cases hy : 0 ≤ y
    · rw [relu_of_nonneg hy]
    · rw [relu_of_nonpos (le_of_not_ge hy)]
      nlinarith
  have hzero_val : ℓ₁ 0 0 = -(ε * (1 - ε) * μ) / (1 + ε ^ 2) := by
    simp only [ℓ₁]; ring
  have hzero_neg : ℓ₁ 0 0 ≤ 0 := by
    rw [hzero_val, neg_div]
    have hμ : 0 < μ := by simp only [μ]; linarith
    have h1m : 0 < 1 - ε := sub_pos.mpr hε1
    have hpos : 0 ≤ ε * (1 - ε) * μ / (1 + ε ^ 2) := by positivity
    linarith
  have hzero_sq : (0 - ℓ₁ 0 0) ^ 2 = c₀ := by
    rw [hzero_val]
    simp only [c₀, μ]
    field_simp [hden.ne']
    ring
  let ind : ℝ × ℝ → ℝ := Set.indicator {(0, 0)} (fun _ => c₀)
  have hpt_bound : ∀ᵐ p : ℝ × ℝ ∂((sparseUnif S).prod (sparseUnif S)),
      (p.1 - relu (ℓ₁ p.1 p.2)) ^ 2 + (p.2 - relu (ℓ₂ p.1 p.2)) ^ 2 ≤
        ((p.1 - ℓ₁ p.1 p.2) ^ 2 + (p.2 - ℓ₂ p.1 p.2) ^ 2) - ind p := by
    have h1 : ∀ᵐ p ∂((sparseUnif S).prod (sparseUnif S)), p.1 ∈ Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_sparseUnif
    have h2 : ∀ᵐ p ∂((sparseUnif S).prod (sparseUnif S)), p.2 ∈ Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_sparseUnif
    filter_upwards [h1, h2] with p hp1 hp2
    by_cases hp0 : p = (0, 0)
    · subst hp0
      simp only [ind, Set.indicator_of_mem (Set.mem_singleton _)]
      have h1' : ((0 : ℝ) - relu (ℓ₁ 0 0)) ^ 2 = 0 := by
        rw [relu_of_nonpos hzero_neg]; ring
      have h2' : ((0 : ℝ) - relu (ℓ₂ 0 0)) ^ 2 ≤ ((0 : ℝ) - ℓ₂ 0 0) ^ 2 :=
        hclip_le 0 (ℓ₂ 0 0) le_rfl
      linarith [hzero_sq]
    · simp only [ind, Set.indicator_of_notMem (show p ∉ ({(0, 0)} : Set (ℝ × ℝ)) from hp0), sub_zero]
      exact add_le_add (hclip_le p.1 (ℓ₁ p.1 p.2) hp1.1) (hclip_le p.2 (ℓ₂ p.1 p.2) hp2.1)
  have hind_int : Integrable ind ((sparseUnif S).prod (sparseUnif S)) :=
    (integrable_const c₀).indicator (measurableSet_singleton _)
  have hind_val : ∫ p, ind p ∂((sparseUnif S).prod (sparseUnif S)) = S ^ 2 * c₀ := by
    simp only [ind]
    rw [integral_indicator_const _ (measurableSet_singleton _)]
    have hsing : ({(0, 0)} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by
      ext ⟨a, b⟩; simp
    rw [hsing, MeasureTheory.measureReal_def, Measure.prod_prod]
    have h0 : sparseUnif S {0} = ENNReal.ofReal S := by
      unfold sparseUnif
      simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem (Set.mem_singleton _),
        Pi.one_apply, mul_one]
      have hvol : volume.restrict (Icc (0 : ℝ) 1) {0} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton (0 : ℝ))
      simp [hvol]
    rw [h0, ← ENNReal.ofReal_mul hS0.le, ENNReal.toReal_ofReal (mul_nonneg hS0.le hS0.le)]
    simp [sq, smul_eq_mul]
  have hLHS_int : Integrable (fun p : ℝ × ℝ =>
      (p.1 - relu (ℓ₁ p.1 p.2)) ^ 2 + (p.2 - relu (ℓ₂ p.1 p.2)) ^ 2)
      ((sparseUnif S).prod (sparseUnif S)) := by
    refine integrable_prod_sparseUnif_of_continuous hS0.le hS1.le ?_
    have hc1 : Continuous (fun p : ℝ × ℝ => ℓ₁ p.1 p.2) := by
      simp only [ℓ₁]; continuity
    have hc2 : Continuous (fun p : ℝ × ℝ => ℓ₂ p.1 p.2) := by
      simp only [ℓ₂]; continuity
    exact ((continuous_fst.sub (continuous_relu.comp hc1)).pow 2).add
      ((continuous_snd.sub (continuous_relu.comp hc2)).pow 2)
  have hUncl_int : Integrable (fun p : ℝ × ℝ =>
      (p.1 - ℓ₁ p.1 p.2) ^ 2 + (p.2 - ℓ₂ p.1 p.2) ^ 2)
      ((sparseUnif S).prod (sparseUnif S)) := by
    refine integrable_prod_sparseUnif_of_continuous hS0.le hS1.le ?_
    have hc1 : Continuous (fun p : ℝ × ℝ => ℓ₁ p.1 p.2) := by simp only [ℓ₁]; continuity
    have hc2 : Continuous (fun p : ℝ × ℝ => ℓ₂ p.1 p.2) := by simp only [ℓ₂]; continuity
    exact ((continuous_fst.sub hc1).pow 2).add ((continuous_snd.sub hc2).pow 2)
  calc ∫ p, ((p.1 - relu (ℓ₁ p.1 p.2)) ^ 2 + (p.2 - relu (ℓ₂ p.1 p.2)) ^ 2)
        ∂((sparseUnif S).prod (sparseUnif S))
      ≤ ∫ p, (((p.1 - ℓ₁ p.1 p.2) ^ 2 + (p.2 - ℓ₂ p.1 p.2) ^ 2) - ind p)
        ∂((sparseUnif S).prod (sparseUnif S)) :=
          integral_mono_ae hLHS_int (hUncl_int.sub hind_int) hpt_bound
    _ = v S - S ^ 2 * c₀ := by
          rw [integral_sub hUncl_int hind_int, hunclipped, hind_val]
    _ = v S - S ^ 2 * ((1 - S) ^ 2 / 4) * (ε ^ 2 * (1 - ε) ^ 2 / (1 + ε ^ 2) ^ 2) := by
          simp only [c₀]; ring

/-- Tilted network for any `1 ≤ k < m`: neuron `0` reads `x_0 + ε x_k`,
neurons `1, ..., k-1` read `x_1, ..., x_{k-1}` purely, outputs `0, k` use the
clipped affine MMSE decoder, outputs `1, ..., k-1` use identity, and remaining
outputs `k+1, ..., m-1` use constant `(1 - S)/2`. -/
def tiltedNet {m k : ℕ} (_hk0 : 1 ≤ k) (_hkm : k < m) (S ε : ℝ) : Params m k :=
  let μ := (1 - S) / 2
  ( fun j i =>
      if (j : ℕ) = 0 then
        if (i : ℕ) = 0 then 1 else if (i : ℕ) = k then ε else 0
      else
        if (j : ℕ) = (i : ℕ) then 1 else 0
  , fun _ => 0
  , fun i j =>
      if (j : ℕ) = 0 then
        if (i : ℕ) = 0 then 1 / (1 + ε ^ 2)
        else if (i : ℕ) = k then ε / (1 + ε ^ 2)
        else 0
      else
        if (i : ℕ) = (j : ℕ) then 1 else 0
  , fun i =>
      if (i : ℕ) = 0 then (ε ^ 2 - ε) * μ / (1 + ε ^ 2)
      else if (i : ℕ) = k then (1 - ε) * μ / (1 + ε ^ 2)
      else if (i : ℕ) < k then 0
      else μ )

lemma monoIndex_tiltedNet {m k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m) (S : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    monoIndex (tiltedNet hk0 hkm S ε) = 1 / (1 + ε ^ 2) := by
  have hden : 0 < 1 + ε ^ 2 := by positivity
  have hle1 : 1 / (1 + ε ^ 2) ≤ 1 := by rw [div_le_one hden]; nlinarith
  have hrow0 : rowAlign (tiltedNet hk0 hkm S ε).W ⟨0, hk0⟩ = 1 / (1 + ε ^ 2) := by
    let i0 : Fin m := ⟨0, lt_trans hk0 hkm⟩
    let ik : Fin m := ⟨k, hkm⟩
    have hi0k : i0 ≠ ik := fun h => by
      have := congrArg Fin.val h; simp [i0, ik] at this; omega
    have hnorm : rowNormSq (tiltedNet hk0 hkm S ε).W ⟨0, hk0⟩ = 1 + ε ^ 2 := by
      unfold rowNormSq tiltedNet Params.W
      dsimp only
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0k.symm, Finset.mem_univ ik⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase ik,
          (if (i : ℕ) = 0 then (1 : ℝ) else if (i : ℕ) = k then ε else 0) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_erase] at hi
        have h1 : (i : ℕ) ≠ 0 := fun h => hi.2.1 (Fin.ext h)
        have h2 : (i : ℕ) ≠ k := fun h => hi.1 (Fin.ext h)
        simp [h1, h2]
      simp only [↓reduceIte] at hrest ⊢
      rw [hrest]
      simp [i0, ik, show k ≠ 0 by omega]
    have hmax : rowMaxSq (tiltedNet hk0 hkm S ε).W ⟨0, hk0⟩ = 1 := by
      unfold rowMaxSq
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ _⟩
      rw [dif_pos hne]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro i _
        unfold tiltedNet Params.W; dsimp only
        split_ifs <;> nlinarith
      · have hle := Finset.le_sup'
          (f := fun i : Fin m => ((tiltedNet hk0 hkm S ε).W ⟨0, hk0⟩ i) ^ 2) (Finset.mem_univ i0)
        have hval : ((tiltedNet hk0 hkm S ε).W ⟨0, hk0⟩ i0) ^ 2 = 1 := by
          simp [tiltedNet, Params.W, i0]
        linarith [hle, hval]
    unfold rowAlign
    rw [if_neg (by rw [hnorm]; exact hden.ne'), hmax, hnorm]
  have hrow0_nz : rowNormSq (tiltedNet hk0 hkm S ε).W ⟨0, hk0⟩ ≠ 0 := by
    intro h0
    let i0 : Fin m := ⟨0, lt_trans hk0 hkm⟩
    have := (rowNormSq_eq_zero_iff _ _).mp h0 i0
    simp [tiltedNet, Params.W, i0] at this
  apply le_antisymm
  · unfold monoIndex
    dsimp only
    have hne : ((Finset.univ : Finset (Fin k)).filter
        (fun j => rowNormSq (tiltedNet hk0 hkm S ε).W j ≠ 0)).Nonempty :=
      ⟨⟨0, hk0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow0_nz⟩⟩
    rw [dif_pos hne]
    calc _ ≤ rowAlign (tiltedNet hk0 hkm S ε).W ⟨0, hk0⟩ :=
          Finset.inf'_le (fun j : Fin k => rowAlign (tiltedNet hk0 hkm S ε).W j)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, hk0⟩ : Fin k), hrow0_nz⟩)
      _ = 1 / (1 + ε ^ 2) := hrow0
  · rw [le_monoIndex_iff _ hle1]
    intro j hj
    by_cases hj0 : (j : ℕ) = 0
    · have : j = ⟨0, hk0⟩ := Fin.ext hj0
      rw [this, hrow0]
    · have hj_lt : (j : ℕ) < m := lt_trans j.isLt hkm
      let ij : Fin m := ⟨j.val, hj_lt⟩
      have hnorm : rowNormSq (tiltedNet hk0 hkm S ε).W j = 1 := by
        unfold rowNormSq tiltedNet Params.W
        dsimp only
        rw [Finset.sum_eq_single ij]
        · simp [hj0, ij]
        · intro i _ hi
          have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
          simp [hj0, hne]
        · intro h; exact (h (Finset.mem_univ ij)).elim
      have hmax : rowMaxSq (tiltedNet hk0 hkm S ε).W j = 1 := by
        unfold rowMaxSq
        have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨ij, Finset.mem_univ _⟩
        rw [dif_pos hne]
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro i _
          unfold tiltedNet Params.W; dsimp only
          simp only [hj0, ↓reduceIte]; split_ifs <;> norm_num
        · have hle := Finset.le_sup'
            (f := fun i : Fin m => ((tiltedNet hk0 hkm S ε).W j i) ^ 2) (Finset.mem_univ ij)
          have hval : ((tiltedNet hk0 hkm S ε).W j ij) ^ 2 = 1 := by
            simp [tiltedNet, Params.W, hj0, ij]
          linarith [hle, hval]
      unfold rowAlign
      rw [if_neg hj, hmax, hnorm, div_one]
      exact hle1

/-- Explicit quantitative improvement for ALL `1 ≤ k < m`, `S ∈ (0, 1)`, `ε ∈ (0, 1)`. -/
theorem loss_tiltedNet_le {m k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m)
    {S ε : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    loss m k S (tiltedNet hk0 hkm S ε) ≤
      (m - k : ℝ) * v S - S ^ 2 * ((1 - S) ^ 2 / 4) * (ε ^ 2 * (1 - ε) ^ 2 / (1 + ε ^ 2) ^ 2) := by
  let θ := tiltedNet hk0 hkm S ε
  let μ := (1 - S) / 2
  let i0 : Fin m := ⟨0, lt_trans hk0 hkm⟩
  let ik : Fin m := ⟨k, hkm⟩
  have hi0k : i0 ≠ ik := fun h => by
    have := congrArg Fin.val h; simp [i0, ik] at this; omega
  have hk_ne_0 : k ≠ 0 := by omega
  let ℓ₁ : ℝ → ℝ → ℝ := fun x₁ x₂ => (x₁ + ε * x₂ + (ε ^ 2 - ε) * μ) / (1 + ε ^ 2)
  let ℓ₂ : ℝ → ℝ → ℝ := fun x₁ x₂ => (ε * (x₁ + ε * x₂) + (1 - ε) * μ) / (1 + ε ^ 2)
  -- Evaluate `hidden θ x j` on `unitCube m`
  have hhid : ∀ x ∈ unitCube m, ∀ j : Fin k,
      hidden θ x j = if (j : ℕ) = 0 then x i0 + ε * x ik else x ⟨j.val, lt_trans j.isLt hkm⟩ := by
    intro x hx j
    unfold hidden θ tiltedNet Params.W Params.β
    dsimp only
    split_ifs with hj0
    · have hsum : ∑ r : Fin m, (if (r : ℕ) = 0 then (1 : ℝ) else if (r : ℕ) = k then ε else 0) * x r =
          x i0 + ε * x ik := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0k.symm, Finset.mem_univ ik⟩)]
        have hrest : ∑ r ∈ (Finset.univ.erase i0).erase ik,
            (if (r : ℕ) = 0 then (1 : ℝ) else if (r : ℕ) = k then ε else 0) * x r = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          simp only [Finset.mem_erase] at hr
          have h1 : (r : ℕ) ≠ 0 := fun h => hr.2.1 (Fin.ext h)
          have h2 : (r : ℕ) ≠ k := fun h => hr.1 (Fin.ext h)
          simp [h1, h2]
        rw [hrest]
        simp [i0, ik, hk_ne_0]
      rw [hsum, add_zero]
      exact relu_of_nonneg (add_nonneg (hx i0 (Set.mem_univ _)).1
        (mul_nonneg hε0.le (hx ik (Set.mem_univ _)).1))
    · let j' : Fin m := ⟨j.val, lt_trans j.isLt hkm⟩
      have hsum : ∑ r : Fin m, (if (j : ℕ) = (r : ℕ) then (1 : ℝ) else 0) * x r = x j' := by
        rw [Finset.sum_eq_single j']
        · simp [j']
        · intro r _ hr
          have hne : (j : ℕ) ≠ (r : ℕ) := fun h => hr (Fin.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ j')).elim
      rw [hsum, add_zero]
      exact relu_of_nonneg (hx j' (Set.mem_univ _)).1
  -- Evaluate `net θ x i` on `unitCube m`
  have hnet : ∀ x ∈ unitCube m, ∀ i : Fin m,
      net θ x i =
        if i = i0 then relu (ℓ₁ (x i0) (x ik))
        else if i = ik then relu (ℓ₂ (x i0) (x ik))
        else if (i : ℕ) < k then x i
        else μ := by
    intro x hx i
    let j0 : Fin k := ⟨0, hk0⟩
    unfold net
    by_cases hi0 : i = i0
    · subst hi0
      simp only [↓reduceIte]
      have hsum : ∑ j : Fin k, θ.V i0 j * hidden θ x j = (x i0 + ε * x ik) / (1 + ε ^ 2) := by
        rw [Finset.sum_eq_single j0]
        · rw [hhid x hx j0]
          simp only [θ, tiltedNet, Params.V, j0, i0, ↓reduceIte]; ring
        · intro j _ hj
          have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          simp [θ, tiltedNet, Params.V, i0, hj0, Ne.symm hj0]
        · intro h; exact (h (Finset.mem_univ j0)).elim
      rw [hsum]
      simp only [θ, tiltedNet, Params.c, i0, ↓reduceIte, ℓ₁, μ]
      congr 1; ring
    · by_cases hik : i = ik
      · subst hik
        simp only [hi0, ↓reduceIte]
        have hsum : ∑ j : Fin k, θ.V ik j * hidden θ x j = ε * (x i0 + ε * x ik) / (1 + ε ^ 2) := by
          rw [Finset.sum_eq_single j0]
          · rw [hhid x hx j0]
            simp only [θ, tiltedNet, Params.V, j0, ik, ↓reduceIte, hk_ne_0]; ring
          · intro j _ hj
            have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
            have hne : k ≠ (j : ℕ) := (ne_of_lt j.isLt).symm
            simp [θ, tiltedNet, Params.V, ik, hj0, hne]
          · intro h; exact (h (Finset.mem_univ j0)).elim
        rw [hsum]
        simp only [θ, tiltedNet, Params.c, ik, hk_ne_0, ↓reduceIte, ℓ₂, μ]
        congr 1; ring
      · simp only [hi0, hik, ↓reduceIte]
        have hi0' : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
        have hik' : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
        split_ifs with hilt
        · let ji : Fin k := ⟨i.val, hilt⟩
          have hsum : ∑ j : Fin k, θ.V i j * hidden θ x j = x i := by
            rw [Finset.sum_eq_single ji]
            · rw [hhid x hx ji]
              simp only [θ, tiltedNet, Params.V, ji, hi0', ↓reduceIte, one_mul]
            · intro j _ hj
              have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
              by_cases hj0 : (j : ℕ) = 0
              · simp [θ, tiltedNet, Params.V, hj0, hi0', hik']
              · simp [θ, tiltedNet, Params.V, hj0, hne]
            · intro h; exact (h (Finset.mem_univ ji)).elim
          rw [hsum]
          simp only [θ, tiltedNet, Params.c, hi0', hik', hilt, ↓reduceIte, add_zero]
          exact relu_of_nonneg (hx i (Set.mem_univ _)).1
        · have hsum : ∑ j : Fin k, θ.V i j * hidden θ x j = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            by_cases hj0 : (j : ℕ) = 0
            · simp [θ, tiltedNet, Params.V, hj0, hi0', hik']
            · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hilt (h ▸ j.isLt)
              simp [θ, tiltedNet, Params.V, hj0, hne]
          rw [hsum]
          simp only [θ, tiltedNet, Params.c, hi0', hik', hilt, ↓reduceIte, zero_add]
          exact relu_of_nonneg (by change 0 ≤ (1 - S) / 2; linarith)
  -- Sum coordinate losses: pair `{i0, ik}` + remaining coordinates
  rw [loss_eq_sum_coordLoss hS0.le hS1.le]
  have hpair : coordLoss m k S θ i0 + coordLoss m k S θ ik ≤
      v S - S ^ 2 * ((1 - S) ^ 2 / 4) * (ε ^ 2 * (1 - ε) ^ 2 / (1 + ε ^ 2) ^ 2) := by
    unfold coordLoss
    have hi_int0 : Integrable (fun x : Fin m → ℝ => (x i0 - net θ x i0) ^ 2) (dataLaw m S) :=
      integrable_dataLaw_of_continuous hS0.le hS1.le
        (((continuous_apply i0).sub (continuous_net θ i0)).pow 2)
    have hi_intk : Integrable (fun x : Fin m → ℝ => (x ik - net θ x ik) ^ 2) (dataLaw m S) :=
      integrable_dataLaw_of_continuous hS0.le hS1.le
        (((continuous_apply ik).sub (continuous_net θ ik)).pow 2)
    rw [← integral_add hi_int0 hi_intk]
    have hae : ∀ᵐ x ∂(dataLaw m S),
        (x i0 - net θ x i0) ^ 2 + (x ik - net θ x ik) ^ 2 =
          (x i0 - relu (ℓ₁ (x i0) (x ik))) ^ 2 + (x ik - relu (ℓ₂ (x i0) (x ik))) ^ 2 := by
      filter_upwards [ae_mem_unitCube_dataLaw m hS0.le hS1.le] with x hx
      rw [hnet x hx i0, hnet x hx ik]
      rw [if_pos rfl, if_neg hi0k.symm, if_pos rfl]
    rw [integral_congr_ae hae]
    have hcont_pair : Continuous (fun p : ℝ × ℝ =>
        (p.1 - relu (ℓ₁ p.1 p.2)) ^ 2 + (p.2 - relu (ℓ₂ p.1 p.2)) ^ 2) := by
      have hc1 : Continuous (fun p : ℝ × ℝ => ℓ₁ p.1 p.2) := by dsimp only [ℓ₁]; continuity
      have hc2 : Continuous (fun p : ℝ × ℝ => ℓ₂ p.1 p.2) := by dsimp only [ℓ₂]; continuity
      exact ((continuous_fst.sub (continuous_relu.comp hc1)).pow 2).add
        ((continuous_snd.sub (continuous_relu.comp hc2)).pow 2)
    rw [integral_dataLaw_two_coords hS0.le hS1.le hi0k
      (f := fun a b => (a - relu (ℓ₁ a b)) ^ 2 + (b - relu (ℓ₂ a b)) ^ 2) hcont_pair]
    exact clipped_proj_2d_saving hS0 hS1 hε0 hε1
  have hother : ∀ i : Fin m, i ≠ i0 → i ≠ ik →
      coordLoss m k S θ i = if (i : ℕ) < k then 0 else v S := by
    intro i hi0 hik
    unfold coordLoss
    have hae : ∀ᵐ x ∂(dataLaw m S),
        (x i - net θ x i) ^ 2 = if (i : ℕ) < k then 0 else (x i - μ) ^ 2 := by
      filter_upwards [ae_mem_unitCube_dataLaw m hS0.le hS1.le] with x hx
      rw [hnet x hx i]
      simp only [hi0, hik, ↓reduceIte]
      split_ifs <;> ring
    rw [integral_congr_ae hae]
    split_ifs
    · simp
    · rw [integral_dataLaw_coord hS0.le hS1.le i (f := fun t => (t - μ) ^ 2)
        ((continuous_id.sub continuous_const).pow 2)]
      rw [sparseUnif_sq_sub hS0.le hS1.le μ]
      simp [μ]
  -- Split the sum over `Fin m` into `{i0, ik}` and the complement
  let pairSet : Finset (Fin m) := {i0, ik}
  have hsplit : ∑ i : Fin m, coordLoss m k S θ i =
      (coordLoss m k S θ i0 + coordLoss m k S θ ik) +
        ∑ i ∈ Finset.univ \ pairSet, coordLoss m k S θ i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ pairSet), add_comm]
    congr 1
    simp [pairSet, hi0k]
  rw [hsplit]
  have hrest_sum : ∑ i ∈ Finset.univ \ pairSet, coordLoss m k S θ i = ((m - k - 1 : ℕ) : ℝ) * v S := by
    have hcongr : ∑ i ∈ Finset.univ \ pairSet, coordLoss m k S θ i =
        ∑ i ∈ Finset.univ \ pairSet, if (i : ℕ) < k then (0 : ℝ) else v S := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, pairSet, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hi
      exact hother i hi.1 hi.2
    rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.univ \ pairSet).filter (fun i : Fin m => ¬ (i : ℕ) < k) =
        ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => ¬ (i : ℕ) < k)).erase ik := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, pairSet,
        Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hne_k⟩, hge⟩; exact ⟨hne_k, hge⟩
      · rintro ⟨hne_k, hge⟩
        refine ⟨⟨fun h0 => ?_, hne_k⟩, hge⟩
        subst h0; exact hge hk0
    rw [hfilt, Finset.card_erase_of_mem (by simp [ik])]
    have hcard_ge : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => ¬ (i : ℕ) < k)).card = m - k := by
      have hcompl : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => (i : ℕ) < k)).card = k := by
        have : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => (i : ℕ) < k)) =
            (Finset.univ : Finset (Fin k)).map ⟨fun j => ⟨j.val, lt_trans j.isLt hkm⟩,
              fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [this, Finset.card_map, Finset.card_fin]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun i : Fin m => (i : ℕ) < k)
      rw [Finset.card_fin, hcompl] at htot
      omega
    rw [hcard_ge]
  rw [hrest_sum]
  have hcast : ((m - k - 1 : ℕ) : ℝ) + 1 = (m : ℝ) - (k : ℝ) := by
    have : m - k - 1 + 1 = m - k := by omega
    have h1 : ((m - k - 1 : ℕ) : ℝ) + 1 = ((m - k : ℕ) : ℝ) := by exact_mod_cast this
    rw [h1, Nat.cast_sub hkm.le]
  have hmul : ((m - k - 1 : ℕ) : ℝ) * v S + v S = ((m : ℝ) - (k : ℝ)) * v S := by
    rw [← hcast]; ring
  linarith

/-- Theorem 1(a): Strict improvement at EVERY positive polysemanticity budget `δ ∈ (0, 1]`,
for ALL `1 ≤ k < m` and ALL `S ∈ (0, 1)`, with explicit quantitative rate. -/
theorem strict_improvement_all_pos {m k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m)
    {S δ : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hδ0 : 0 < δ) :
    frontier m k S δ < frontier m k S 0 := by
  rw [frontier_zero_eq hkm.le hS0.le hS1.le]
  -- Choose `ε = min (1/2) (√δ / 2)`: then `0 < ε < 1` and `1 - δ ≤ 1 / (1 + ε²)`.
  let ε : ℝ := min (1 / 2) (Real.sqrt (min δ 1) / 2)
  have hmin_pos : 0 < min δ 1 := lt_min hδ0 zero_lt_one
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_sq : ε ^ 2 ≤ min δ 1 / 4 := by
    have h1 : ε ≤ Real.sqrt (min δ 1) / 2 := min_le_right _ _
    have h2 : ε ^ 2 ≤ (Real.sqrt (min δ 1) / 2) ^ 2 := by nlinarith
    have h3 : (Real.sqrt (min δ 1) / 2) ^ 2 = min δ 1 / 4 := by
      rw [div_pow, Real.sq_sqrt hmin_pos.le]; norm_num
    linarith
  have hM : 1 - δ ≤ monoIndex (tiltedNet hk0 hkm S ε) := by
    rw [monoIndex_tiltedNet hk0 hkm S hε0.le hε1.le]
    have hden : 0 < 1 + ε ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have hδ_ge : min δ 1 ≤ δ := min_le_left _ _
    have hmin_le : min δ 1 ≤ 1 := min_le_right _ _
    nlinarith
  have hfr_le : frontier m k S δ ≤ loss m k S (tiltedNet hk0 hkm S ε) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro L ⟨θ, _, rfl⟩
      exact loss_nonneg S θ
    · exact ⟨tiltedNet hk0 hkm S ε, hM, rfl⟩
  have hsave_pos : 0 < S ^ 2 * ((1 - S) ^ 2 / 4) * (ε ^ 2 * (1 - ε) ^ 2 / (1 + ε ^ 2) ^ 2) := by
    have h1 : 0 < 1 - S := sub_pos.mpr hS1
    have h2 : 0 < 1 - ε := sub_pos.mpr hε1
    positivity
  linarith [loss_tiltedNet_le hk0 hkm hS0 hS1 hε0 hε1]

/-- Theorem 1(b): Exact zero impurity threshold `δ^*(m, k, S) = 0` for all `1 ≤ k < m` and `S ∈ (0, 1)`. -/
theorem deltaStar_eq_zero {m k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m)
    {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    deltaStar m k S = 0 := by
  unfold deltaStar
  have hne : ({ δ : ℝ | δ ∈ Icc 0 1 ∧ frontier m k S δ < frontier m k S 0 }).Nonempty :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, strict_improvement_all_pos hk0 hkm hS0 hS1 zero_lt_one⟩
  rw [if_pos hne]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let δ := min ε 1
    have hδ0 : 0 < δ := lt_min hε zero_lt_one
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hmem : δ ∈ { d : ℝ | d ∈ Icc 0 1 ∧ frontier m k S d < frontier m k S 0 } :=
      ⟨⟨hδ0.le, hδ1⟩, strict_improvement_all_pos hk0 hkm hS0 hS1 hδ0⟩
    calc sInf { d : ℝ | d ∈ Icc 0 1 ∧ frontier m k S d < frontier m k S 0 }
        ≤ δ := csInf_le ⟨0, fun d hd => hd.1.1⟩ hmem
      _ ≤ ε := min_le_left _ _
  · exact le_csInf hne fun d hd => hd.1.1

/-- Degenerate zero-width convention (`k = 0`): `δ^*(m, 0, S) = 1`. -/
theorem deltaStar_zero_width {m : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    deltaStar m 0 S = 1 := by
  have hconst : ∀ δ : ℝ, 0 ≤ δ → frontier m 0 S δ = (m : ℝ) * v S := by
    intro δ hδ
    unfold frontier
    apply le_antisymm
    · apply csInf_le
      · exact ⟨0, by rintro L ⟨θ, _, rfl⟩; exact loss_nonneg S θ⟩
      · refine ⟨monoBaseline m 0 S, ?_, ?_⟩
        · rw [monoIndex_monoBaseline (Nat.zero_le m) S]; linarith
        · simpa using (loss_monoBaseline (Nat.zero_le m) hS0 hS1).symm
    · apply le_csInf
      · refine ⟨_, monoBaseline m 0 S, ?_, rfl⟩
        rw [monoIndex_monoBaseline (Nat.zero_le m) S]; linarith
      · rintro L ⟨θ, _, rfl⟩
        have hM : monoIndex θ = 1 := by
          rw [monoIndex_eq_one_iff]; intro j; exact j.elim0
        simpa using mono_lower_bound (Nat.zero_le m) hS0 hS1 θ hM
  unfold deltaStar
  rw [if_neg]
  rintro ⟨δ, hδ, hlt⟩
  rw [hconst δ hδ.1, hconst 0 le_rfl] at hlt
  exact lt_irrefl _ hlt

/-! ## Section 4: Theorem 2 — Exact Right-Hand Limit & Sharp `S = 3/7` Phase Transition at `k = 1` -/

/-- One-neuron high-sparsity witness for any `m ≥ 2` and `ε ∈ (0, 1)`:
`W = (-1, ε, 0, ...)`, `β = 1`, `V = (-1, 1/ε, 0, ...)ᵀ`, `c = (1, -1/ε, μ, ...)`. -/
def k1HighSparsityNet (m : ℕ) (S ε : ℝ) : Params m 1 :=
  ( fun _ i => if (i : ℕ) = 0 then -1 else if (i : ℕ) = 1 then ε else 0
  , fun _ => 1
  , fun i _ => if (i : ℕ) = 0 then -1 else if (i : ℕ) = 1 then 1 / ε else 0
  , fun i => if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 / ε else (1 - S) / 2 )

lemma monoIndex_k1HighSparsityNet {m : ℕ} (hm : 2 ≤ m) (S : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    monoIndex (k1HighSparsityNet m S ε) = 1 / (1 + ε ^ 2) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have := congrArg Fin.val h; simp [i0, i1] at this
  have hden : 0 < 1 + ε ^ 2 := by positivity
  have hnorm : rowNormSq (k1HighSparsityNet m S ε).W 0 = 1 + ε ^ 2 := by
    unfold rowNormSq k1HighSparsityNet Params.W
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
        (if (i : ℕ) = 0 then (-1 : ℝ) else if (i : ℕ) = 1 then ε else 0) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_erase] at hi
      have h0 : (i : ℕ) ≠ 0 := fun h => hi.2.1 (Fin.ext h)
      have h1 : (i : ℕ) ≠ 1 := fun h => hi.1 (Fin.ext h)
      simp [h0, h1]
    rw [hrest]
    simp [i0, i1]
  have hmax : rowMaxSq (k1HighSparsityNet m S ε).W 0 = 1 := by
    unfold rowMaxSq
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ _⟩
    rw [dif_pos hne]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      unfold k1HighSparsityNet Params.W; dsimp only
      split_ifs <;> nlinarith
    · have hle := Finset.le_sup'
        (f := fun i : Fin m => ((k1HighSparsityNet m S ε).W 0 i) ^ 2) (Finset.mem_univ i0)
      have hval : ((k1HighSparsityNet m S ε).W 0 i0) ^ 2 = 1 := by
        simp [k1HighSparsityNet, Params.W, i0]
      linarith [hle, hval]
  have halign0 : rowAlign (k1HighSparsityNet m S ε).W 0 = 1 / (1 + ε ^ 2) := by
    unfold rowAlign
    rw [if_neg (by rw [hnorm]; exact hden.ne'), hmax, hnorm]
  have hnz : rowNormSq (k1HighSparsityNet m S ε).W 0 ≠ 0 := by
    rw [hnorm]; exact hden.ne'
  unfold monoIndex
  dsimp only
  have hfilt : (Finset.univ : Finset (Fin 1)).filter
      (fun j => rowNormSq (k1HighSparsityNet m S ε).W j ≠ 0) = {0} := by
    ext j; fin_cases j; simp [hnz]
  have hne : ((Finset.univ : Finset (Fin 1)).filter
      (fun j => rowNormSq (k1HighSparsityNet m S ε).W j ≠ 0)).Nonempty := by
    rw [hfilt]; exact Finset.singleton_nonempty 0
  rw [dif_pos hne]
  simp only [hfilt, Finset.inf'_singleton, halign0]

lemma loss_k1HighSparsityNet_le {m : ℕ} (hm : 2 ≤ m)
    {S ε : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hε0 : 0 < ε) :
    loss m 1 S (k1HighSparsityNet m S ε) ≤
      ((m - 2 : ℕ) : ℝ) * v S + (1 - S) ^ 2 / 3 + ε ^ 2 * ((1 - S) / 3) := by
  let θ := k1HighSparsityNet m S ε
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have := congrArg Fin.val h; simp [i0, i1] at this
  have hhid : ∀ x ∈ unitCube m, hidden θ x 0 = 1 - x i0 + ε * x i1 := by
    intro x hx
    unfold hidden θ k1HighSparsityNet Params.W Params.β
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase i0).erase i1,
        (if (r : ℕ) = 0 then (-1 : ℝ) else if (r : ℕ) = 1 then ε else 0) * x r = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      simp only [Finset.mem_erase] at hr
      have h0 : (r : ℕ) ≠ 0 := fun h => hr.2.1 (Fin.ext h)
      have h1 : (r : ℕ) ≠ 1 := fun h => hr.1 (Fin.ext h)
      simp [h0, h1]
    rw [hrest]
    simp only [i0, i1, ↓reduceIte, Nat.one_ne_zero, neg_mul, one_mul, add_zero]
    have hnonneg : 0 ≤ -x i0 + ε * x i1 + 1 := by
      have h01 := (hx i0 (Set.mem_univ _)).2
      have h10 := (hx i1 (Set.mem_univ _)).1
      nlinarith
    rw [relu_of_nonneg hnonneg]; ring
  -- Bound coordinate 0: `|x₀ - relu(x₀ - ε x₁)| ≤ ε x₁`
  have hc0 : coordLoss m 1 S θ i0 ≤ ε ^ 2 * ((1 - S) / 3) := by
    unfold coordLoss
    have hpt : ∀ᵐ x ∂(dataLaw m S), (x i0 - net θ x i0) ^ 2 ≤ ε ^ 2 * (x i1) ^ 2 := by
      filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
      have hnet0 : net θ x i0 = relu (x i0 - ε * x i1) := by
        unfold net
        rw [Fin.sum_univ_one, hhid x hx]
        simp only [θ, k1HighSparsityNet, Params.V, Params.c, i0, ↓reduceIte]
        congr 1; ring
      rw [hnet0]
      have hx0 := (hx i0 (Set.mem_univ _)).1
      have hx1 := (hx i1 (Set.mem_univ _)).1
      by_cases h : 0 ≤ x i0 - ε * x i1
      · rw [relu_of_nonneg h]; nlinarith
      · rw [relu_of_nonpos (le_of_not_ge h)]; nlinarith
    have hintL : Integrable (fun x : Fin m → ℝ => (x i0 - net θ x i0) ^ 2) (dataLaw m S) :=
      integrable_dataLaw_of_continuous hS0 hS1
        (((continuous_apply i0).sub (continuous_net θ i0)).pow 2)
    have hintR : Integrable (fun x : Fin m → ℝ => ε ^ 2 * (x i1) ^ 2) (dataLaw m S) :=
      integrable_dataLaw_of_continuous hS0 hS1
        (continuous_const.mul ((continuous_apply i1).pow 2))
    calc ∫ x, (x i0 - net θ x i0) ^ 2 ∂(dataLaw m S)
        ≤ ∫ x, ε ^ 2 * (x i1) ^ 2 ∂(dataLaw m S) := integral_mono_ae hintL hintR hpt
      _ = ε ^ 2 * ∫ x, (x i1) ^ 2 ∂(dataLaw m S) := integral_const_mul _ _
      _ = ε ^ 2 * ((1 - S) / 3) := by
          rw [integral_dataLaw_coord hS0 hS1 i1 (continuous_pow 2), sparseUnif_second_moment hS0 hS1]
  -- Bound coordinate 1: `(x₁ - relu(x₁ - x₀/ε))^2 ≤ 1_{x₀ ≠ 0} * x₁^2`
  have hc1 : coordLoss m 1 S θ i1 ≤ (1 - S) ^ 2 / 3 := by
    unfold coordLoss
    have hnet1 : ∀ x ∈ unitCube m, net θ x i1 = relu (x i1 - x i0 / ε) := by
      intro x hx
      unfold net
      rw [Fin.sum_univ_one, hhid x hx]
      simp only [θ, k1HighSparsityNet, Params.V, Params.c, i1, Nat.one_ne_zero, ↓reduceIte]
      congr 1; field_simp [hε0.ne']; ring
    have hae : ∀ᵐ x ∂(dataLaw m S),
        (x i1 - net θ x i1) ^ 2 = (x i1 - relu (x i1 - x i0 / ε)) ^ 2 := by
      filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
      rw [hnet1 x hx]
    rw [integral_congr_ae hae]
    have hcont : Continuous (fun p : ℝ × ℝ => (p.2 - relu (p.2 - p.1 / ε)) ^ 2) := by
      have hc : Continuous (fun p : ℝ × ℝ => p.2 - p.1 / ε) :=
        continuous_snd.sub (continuous_fst.div_const ε)
      exact (continuous_snd.sub (continuous_relu.comp hc)).pow 2
    rw [integral_dataLaw_two_coords hS0 hS1 hi01
      (f := fun a b => (b - relu (b - a / ε)) ^ 2) hcont]
    have := isProbabilityMeasure_sparseUnif hS0 hS1
    let g : ℝ × ℝ → ℝ := fun p => if p.1 = 0 then 0 else p.2 ^ 2
    have hpt : ∀ᵐ p : ℝ × ℝ ∂((sparseUnif S).prod (sparseUnif S)),
        (p.2 - relu (p.2 - p.1 / ε)) ^ 2 ≤ g p := by
      have h1 : ∀ᵐ p ∂((sparseUnif S).prod (sparseUnif S)), p.1 ∈ Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_sparseUnif
      have h2 : ∀ᵐ p ∂((sparseUnif S).prod (sparseUnif S)), p.2 ∈ Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_sparseUnif
      filter_upwards [h1, h2] with p hp1 hp2
      simp only [g]
      split_ifs with hp0
      · rw [hp0, zero_div, sub_zero, relu_of_nonneg hp2.1]; ring_nf; exact le_rfl
      · have hle : relu (p.2 - p.1 / ε) ≤ p.2 := by
          unfold relu
          apply max_le
          · have : 0 ≤ p.1 / ε := div_nonneg hp1.1 hε0.le
            linarith
          · exact hp2.1
        have hnn : 0 ≤ relu (p.2 - p.1 / ε) := relu_nonneg _
        nlinarith
    have hg_eq : g = Set.indicator (({0} : Set ℝ)ᶜ ×ˢ Set.univ) (fun p : ℝ × ℝ => p.2 ^ 2) := by
      ext ⟨a, b⟩
      by_cases ha : a = 0 <;> simp [g, ha]
    have hg_meas : MeasurableSet (({0} : Set ℝ)ᶜ ×ˢ (Set.univ : Set ℝ)) :=
      (measurableSet_singleton (0 : ℝ)).compl.prod MeasurableSet.univ
    have hg_int : Integrable g ((sparseUnif S).prod (sparseUnif S)) := by
      rw [hg_eq]
      exact (integrable_prod_sparseUnif_of_continuous hS0 hS1 (continuous_snd.pow 2)).indicator hg_meas
    have hg_val : ∫ p, g p ∂((sparseUnif S).prod (sparseUnif S)) = (1 - S) ^ 2 / 3 := by
      rw [integral_prod (f := g) hg_int]
      have hinner : ∀ a : ℝ, ∫ b, g (a, b) ∂(sparseUnif S) =
          if a = 0 then 0 else (1 - S) / 3 := by
        intro a
        by_cases ha : a = 0
        · simp [g, ha]
        · simp only [g, ha, ↓reduceIte]
          exact sparseUnif_second_moment hS0 hS1
      simp_rw [hinner]
      have hind : (fun a : ℝ => if a = 0 then (0 : ℝ) else (1 - S) / 3) =
          Set.indicator ({0} : Set ℝ)ᶜ (fun _ => (1 - S) / 3) := by
        ext a; by_cases ha : a = 0 <;> simp [ha]
      rw [hind, integral_indicator_const _ (measurableSet_singleton _).compl]
      rw [MeasureTheory.measureReal_def]
      have hcompl : sparseUnif S ({0} : Set ℝ)ᶜ = ENNReal.ofReal (1 - S) := by
        have h0 : sparseUnif S {0} = ENNReal.ofReal S := by
          unfold sparseUnif
          simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem (Set.mem_singleton _),
            Pi.one_apply, mul_one]
          have hvol : volume.restrict (Icc (0 : ℝ) 1) {0} = 0 := by
            rw [Measure.restrict_apply (measurableSet_singleton _)]
            exact measure_mono_null Set.inter_subset_left (measure_singleton (0 : ℝ))
          simp [hvol]
        rw [prob_compl_eq_one_sub (measurableSet_singleton _), h0, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub 1 hS0]
      rw [hcompl, ENNReal.toReal_ofReal (sub_nonneg.mpr hS1)]
      simp only [smul_eq_mul]; ring
    calc ∫ p : ℝ × ℝ, (p.2 - relu (p.2 - p.1 / ε)) ^ 2 ∂((sparseUnif S).prod (sparseUnif S))
        ≤ ∫ p, g p ∂((sparseUnif S).prod (sparseUnif S)) :=
            integral_mono_ae (integrable_prod_sparseUnif_of_continuous hS0 hS1 hcont) hg_int hpt
      _ = (1 - S) ^ 2 / 3 := hg_val
  -- Remaining coordinates `i ∉ {i0, i1}` have loss `v S`
  have hother : ∀ i : Fin m, i ≠ i0 → i ≠ i1 → coordLoss m 1 S θ i = v S := by
    intro i h0 h1
    unfold coordLoss
    have h0' : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
    have h1' : (i : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
    have hae : ∀ᵐ x ∂(dataLaw m S), (x i - net θ x i) ^ 2 = (x i - (1 - S) / 2) ^ 2 := by
      filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x _
      unfold net
      rw [Fin.sum_univ_one]
      simp only [θ, k1HighSparsityNet, Params.V, Params.c, h0', h1', ↓reduceIte, zero_mul, zero_add]
      rw [relu_of_nonneg (by linarith : (0 : ℝ) ≤ (1 - S) / 2)]
    rw [integral_congr_ae hae, integral_dataLaw_coord hS0 hS1 i
      (f := fun t => (t - (1 - S) / 2) ^ 2) ((continuous_id.sub continuous_const).pow 2)]
    rw [sparseUnif_sq_sub hS0 hS1 ((1 - S) / 2)]; ring
  -- Combine all coordinates
  rw [loss_eq_sum_coordLoss hS0 hS1]
  let pairSet : Finset (Fin m) := {i0, i1}
  have hsplit : ∑ i : Fin m, coordLoss m 1 S θ i =
      (coordLoss m 1 S θ i0 + coordLoss m 1 S θ i1) +
        ∑ i ∈ Finset.univ \ pairSet, coordLoss m 1 S θ i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ pairSet), add_comm]
    congr 1; simp [pairSet, hi01]
  rw [hsplit]
  have hrest : ∑ i ∈ Finset.univ \ pairSet, coordLoss m 1 S θ i = ((m - 2 : ℕ) : ℝ) * v S := by
    have hcongr : ∑ i ∈ Finset.univ \ pairSet, coordLoss m 1 S θ i =
        ∑ _i ∈ Finset.univ \ pairSet, v S := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, pairSet, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hi
      exact hother i hi.1 hi.2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hpair : pairSet.card = 2 := Finset.card_pair hi01
    rw [hpair]
  rw [hrest]
  linarith

/-- Theorem 2(a): For EVERY `m ≥ 2`, `S ∈ (0, 1)`, and EVERY positive budget `δ > 0`,
`P'_{m, 1, S}(δ) ≤ (m - 2) v(S) + (1 - S)^2 / 3`.
In particular, for EVERY `S > 3/7` and EVERY `m ≥ 2`, even width `k = 1` has a
strict right jump discontinuity at `δ = 0` of size at least `(1 - S)(7S - 3) / 12`. -/
theorem k1_high_sparsity_upper {m : ℕ} (hm : 2 ≤ m) {S δ : ℝ}
    (hS0 : 0 < S) (hS1 : S < 1) (hδ0 : 0 < δ) :
    frontier m 1 S δ ≤ ((m - 2 : ℕ) : ℝ) * v S + (1 - S) ^ 2 / 3 := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  let ε : ℝ := min (min (1 / 2) (Real.sqrt (min δ 1) / 2)) (Real.sqrt η)
  have hmin_pos : 0 < min δ 1 := lt_min hδ0 zero_lt_one
  have hε0 : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (Real.sqrt_pos.mpr hη)
  have hε1 : ε ≤ 1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by norm_num))
  have hε_sq_δ : ε ^ 2 ≤ min δ 1 / 4 := by
    have h1 : ε ≤ Real.sqrt (min δ 1) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 : ε ^ 2 ≤ (Real.sqrt (min δ 1) / 2) ^ 2 := by nlinarith
    have h3 : (Real.sqrt (min δ 1) / 2) ^ 2 = min δ 1 / 4 := by
      rw [div_pow, Real.sq_sqrt hmin_pos.le]; norm_num
    linarith
  have hε_sq_η : ε ^ 2 ≤ η := by
    have h1 : ε ≤ Real.sqrt η := min_le_right _ _
    have h2 : ε ^ 2 ≤ (Real.sqrt η) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hη.le] at h2
  have hM : 1 - δ ≤ monoIndex (k1HighSparsityNet m S ε) := by
    rw [monoIndex_k1HighSparsityNet hm S hε0.le hε1]
    have hden : 0 < 1 + ε ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have hδ_ge : min δ 1 ≤ δ := min_le_left _ _
    have hmin_le : min δ 1 ≤ 1 := min_le_right _ _
    nlinarith
  have hfr_le : frontier m 1 S δ ≤ loss m 1 S (k1HighSparsityNet m S ε) := by
    apply csInf_le
    · exact ⟨0, by rintro L ⟨θ, _, rfl⟩; exact loss_nonneg S θ⟩
    · exact ⟨k1HighSparsityNet m S ε, hM, rfl⟩
  have hbound := loss_k1HighSparsityNet_le hm hS0.le hS1.le hε0
  have htail : ε ^ 2 * ((1 - S) / 3) ≤ η := by
    have h1 : (1 - S) / 3 ≤ 1 := by linarith
    have h2 : 0 ≤ (1 - S) / 3 := by linarith
    nlinarith
  linarith

/-- Strict right jump at `k = 1` for every `m ≥ 2` and `S > 3/7`. -/
theorem k1_strict_jump_gt_three_sevenths {m : ℕ} (hm : 2 ≤ m) {S δ : ℝ}
    (hS0 : 3 / 7 < S) (hS1 : S < 1) (hδ0 : 0 < δ) :
    frontier m 1 S δ ≤ frontier m 1 S 0 - (1 - S) * (7 * S - 3) / 12 := by
  have hSpos : 0 < S := by linarith
  rw [frontier_zero_eq (by omega) hSpos.le hS1.le]
  have hup := k1_high_sparsity_upper hm hSpos hS1 hδ0
  have hcast : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
    have : m - 2 + 1 = m - 1 := by omega
    have h1 : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [h1, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hdiff : ((m : ℝ) - (1 : ℕ)) * v S - (((m - 2 : ℕ) : ℝ) * v S + (1 - S) ^ 2 / 3) =
      (1 - S) * (7 * S - 3) / 12 := by
    have hmv : ((m : ℝ) - (1 : ℕ)) * v S - ((m - 2 : ℕ) : ℝ) * v S = v S := by
      simp only [Nat.cast_one]; rw [← hcast]; ring
    rw [sub_add_eq_sub_sub, hmv]; unfold v; ring
  linarith

/-- Any real sequence has a strictly increasing subsequence tending to `-∞`, `+∞`, or a finite limit. -/
lemma exists_subseq_tendsto_real_or_inf (u : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (u ∘ φ) atTop atBot ∨
       Tendsto (u ∘ φ) atTop atTop ∨
       ∃ L : ℝ, Tendsto (u ∘ φ) atTop (𝓝 L)) := by
  let f : ℝ → ℝ := fun t => t / (1 + |t|)
  have hf_mem : ∀ t : ℝ, f t ∈ Icc (-1 : ℝ) 1 := by
    intro t
    have hden : 0 < 1 + |t| := by positivity
    constructor
    · rw [le_div_iff₀ hden]; have := neg_abs_le t; linarith
    · rw [div_le_iff₀ hden]; have := le_abs_self t; linarith
  obtain ⟨y, hy, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun n => hf_mem (u n))
  refine ⟨φ, hφ, ?_⟩
  by_cases hy1 : y = 1
  · right; left
    rw [hy1] at hlim
    rw [Filter.tendsto_atTop]
    intro M
    let M' := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hlt1 : M' / (1 + M') < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hev := (tendsto_order.mp hlim).1 (M' / (1 + M')) hlt1
    filter_upwards [hev] with n hn
    change M' / (1 + M') < u (φ n) / (1 + |u (φ n)|) at hn
    have hpos : 0 < u (φ n) := by
      by_contra hle
      push Not at hle
      have h1 : u (φ n) / (1 + |u (φ n)|) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (by positivity)
      have h2 : 0 < M' / (1 + M') := by positivity
      linarith
    rw [abs_of_pos hpos] at hn
    have hden1 : 0 < 1 + M' := by linarith
    have hden2 : 0 < 1 + u (φ n) := by linarith
    have hcross : M' * (1 + u (φ n)) < u (φ n) * (1 + M') := by
      rwa [div_lt_div_iff₀ hden1 hden2] at hn
    have hgt : M' < u (φ n) := by nlinarith
    exact le_trans (le_max_left M 1) hgt.le
  · by_cases hym1 : y = -1
    · left
      rw [hym1] at hlim
      rw [Filter.tendsto_atBot]
      intro M
      let M' := max (-M) 1
      have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right (-M) 1)
      have hgt : -1 < -M' / (1 + M') := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      have hev := (tendsto_order.mp hlim).2 (-M' / (1 + M')) hgt
      filter_upwards [hev] with n hn
      change u (φ n) / (1 + |u (φ n)|) < -M' / (1 + M') at hn
      have hneg : u (φ n) < 0 := by
        by_contra hge
        push Not at hge
        have h1 : 0 ≤ u (φ n) / (1 + |u (φ n)|) := div_nonneg hge (by positivity)
        have h2 : -M' / (1 + M') < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
        linarith
      rw [abs_of_neg hneg, ← sub_eq_add_neg] at hn
      have hden1 : 0 < 1 - u (φ n) := by linarith
      have hden2 : 0 < 1 + M' := by linarith
      have hcross : u (φ n) * (1 + M') < (-M') * (1 - u (φ n)) := by
        rwa [div_lt_div_iff₀ hden1 hden2] at hn
      have hlt : u (φ n) < -M' := by nlinarith
      have hMle : -M ≤ M' := le_max_left (-M) 1
      change u (φ n) ≤ M
      linarith
    · right; right
      have hy_abs : |y| < 1 := by
        rw [abs_lt]
        exact ⟨lt_of_le_of_ne hy.1 (Ne.symm hym1), lt_of_le_of_ne hy.2 hy1⟩
      refine ⟨y / (1 - |y|), ?_⟩
      have hinv : ∀ t : ℝ, t = f t / (1 - |f t|) := by
        intro t
        have hden : 0 < 1 + |t| := by positivity
        have habs : |f t| = |t| / (1 + |t|) := by
          simp only [f, abs_div, abs_of_pos hden]
        rw [habs]
        have hsub : 1 - |t| / (1 + |t|) = 1 / (1 + |t|) := by
          field_simp [hden.ne']; ring
        rw [hsub]
        simp only [f]
        field_simp [hden.ne']
      have hfun : (u ∘ φ) = fun n => (f (u (φ n))) / (1 - |f (u (φ n))|) := by
        ext n; exact hinv (u (φ n))
      rw [hfun]
      exact hlim.div (tendsto_const_nhds.sub hlim.abs) (by linarith)

/-- Fatou blowup contradiction: if nonnegative integrable `f_n` satisfy `∫ f_n ≤ B`
and `f_n(x) → +∞` on a positive-measure set `E`, contradiction. -/
lemma fatou_blowup_false {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hf_nn : ∀ n x, 0 ≤ f n x)
    {B : ℝ} (_hB : 0 ≤ B) (hint : ∀ n, Integrable (f n) μ) (hbound : ∀ n, ∫ x, f n x ∂μ ≤ B)
    {E : Set α} (hE_meas : MeasurableSet E) (hE_pos : μ E ≠ 0)
    (hblow : ∀ x ∈ E, Tendsto (fun n => f n x) atTop atTop) : False := by
  have hlinf : ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ ≤
      Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
    MeasureTheory.lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hf_meas n))
  have hleB : ∀ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ ≤ ENNReal.ofReal B := by
    intro n
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint n)
      (Filter.Eventually.of_forall (hf_nn n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hlim_le : Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop ≤
      ENNReal.ofReal B :=
    Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hleB)
  have htop_on_E : ∀ x ∈ E, Filter.liminf (fun n => ENNReal.ofReal (f n x)) atTop = ⊤ := by
    intro x hx
    have ht : Tendsto (fun n => ENNReal.ofReal (f n x)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (hblow x hx)
    exact ht.liminf_eq
  have hge_top : ⊤ ≤ ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ := by
    calc ⊤ = ⊤ * μ E := (ENNReal.top_mul hE_pos).symm
      _ = ∫⁻ _x in E, (⊤ : ENNReal) ∂μ := by rw [setLIntegral_const]
      _ = ∫⁻ x in E, Filter.liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ := by
          apply setLIntegral_congr_fun hE_meas
          intro x hx; exact (htop_on_E x hx).symm
      _ ≤ ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ :=
          setLIntegral_le_lintegral E _
  have hcontra : (⊤ : ENNReal) ≤ ENNReal.ofReal B := le_trans hge_top (le_trans hlinf hlim_le)
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hcontra)

/-- Fatou lower bound for a.e. pointwise limits of nonnegative integrable functions. -/
lemma fatou_integral_le_of_tendsto_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hf_nn : ∀ n x, 0 ≤ f n x)
    {g : α → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
    {B : ℝ} (hB : 0 ≤ B) (hint : ∀ n, Integrable (f n) μ) (hbound : ∀ n, ∫ x, f n x ∂μ ≤ B)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∫ x, g x ∂μ ≤ B := by
  have hlinf : ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ ≤
      Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
    MeasureTheory.lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hf_meas n))
  have hleB : ∀ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ ≤ ENNReal.ofReal B := by
    intro n
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint n)
      (Filter.Eventually.of_forall (hf_nn n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hlim_le : Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop ≤
      ENNReal.ofReal B :=
    Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hleB)
  have hga : ∫⁻ x, ENNReal.ofReal (g x) ∂μ =
      ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hae] with x hx
    have ht : Tendsto (fun n => ENNReal.ofReal (f n x)) atTop (𝓝 (ENNReal.ofReal (g x))) :=
      (ENNReal.continuous_ofReal.tendsto (g x)).comp hx
    exact ht.liminf_eq.symm
  have hle : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ENNReal.ofReal B := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn), hga]
    exact le_trans hlinf hlim_le
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hle

/-- Strict algebraic gap separating Regime II from `min(v(S), (1 - S)^2 / 3)` on `(0, 1)`. -/
lemma algebra_reg2_gt_min {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    min (v S) ((1 - S) ^ 2 / 3) < (1 - S) / 12 + (1 - S) * v S := by
  unfold v
  by_cases h : S ≤ 3 / 7
  · apply lt_of_le_of_lt (min_le_left _ _)
    have hpoly : 0 < 1 - S - 3 * S ^ 2 := by nlinarith
    have h1m : 0 < 1 - S := sub_pos.mpr hS1
    nlinarith
  · push Not at h
    apply lt_of_le_of_lt (min_le_right _ _)
    have hpoly : 0 < -2 + 6 * S - 3 * S ^ 2 := by nlinarith
    have h1m : 0 < 1 - S := sub_pos.mpr hS1
    nlinarith

/-- Positive measure of any nonempty open subinterval `(a, b) ⊆ (0, 1)` under `sparseUnif S`. -/
lemma sparseUnif_Ioo_pos {S a b : ℝ} (_hS0 : 0 ≤ S) (hS1 : S < 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    sparseUnif S (Ioo a b) ≠ 0 := by
  unfold sparseUnif
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  intro h0
  have h2 : ENNReal.ofReal (1 - S) * volume.restrict (Icc (0 : ℝ) 1) (Ioo a b) = 0 :=
    (add_eq_zero.mp h0).2
  have hsub : Ioo a b ⊆ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨le_trans ha hx.1.le, le_trans hx.2.le hb⟩
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo] at h2
  have hp1 : ENNReal.ofReal (1 - S) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hS1)).ne'
  have hp2 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  exact mul_ne_zero hp1 hp2 h2

/-- Measure of `{0}` under `sparseUnif S` equals `ofReal S`. -/
lemma sparseUnif_singleton_zero {S : ℝ} :
    sparseUnif S {0} = ENNReal.ofReal S := by
  unfold sparseUnif
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem (Set.mem_singleton _),
    Pi.one_apply, mul_one]
  have hvol : volume.restrict (Icc (0 : ℝ) 1) {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton (0 : ℝ))
  simp [hvol]

/-- Measure of `Ioo 0 1` under `sparseUnif S` equals `ofReal (1 - S)`. -/
lemma sparseUnif_Ioo_zero_one {S : ℝ} :
    sparseUnif S (Ioo (0 : ℝ) 1) = ENNReal.ofReal (1 - S) := by
  unfold sparseUnif
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Measure.dirac (0 : ℝ) (Ioo (0 : ℝ) 1) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ioo]; simp
  have h2 : volume.restrict (Icc (0 : ℝ) 1) (Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr Ioo_subset_Icc_self, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  simp [h1, h2]

/-- Core lower bound for `(m, k) = (2, 1)`:
any sequence `θ_n` with `M(θ_n) → 1` satisfies `liminf L'_{2,1,S}(θ_n) ≥ min(v(S), (1 - S)^2 / 3)`. -/

private lemma continuous_k1_coord_sq (s0 a β v c : ℝ) :
    Continuous (fun p : ℝ × ℝ => (p.2 - relu (v * relu (s0 * p.1 + a * p.2 + β) + c)) ^ 2) := by
  have hh : Continuous (fun p : ℝ × ℝ => relu (s0 * p.1 + a * p.2 + β)) :=
    continuous_relu.comp (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add continuous_const)
  exact (continuous_snd.sub (continuous_relu.comp ((continuous_const.mul hh).add continuous_const))).pow 2

private lemma continuous_k1_pair_sq (s0 a β v₀ c₀ v₁ c₁ : ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      (p.1 - relu (v₀ * relu (s0 * p.1 + a * p.2 + β) + c₀)) ^ 2 +
      (p.2 - relu (v₁ * relu (s0 * p.1 + a * p.2 + β) + c₁)) ^ 2) := by
  have hh : Continuous (fun p : ℝ × ℝ => relu (s0 * p.1 + a * p.2 + β)) :=
    continuous_relu.comp (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add continuous_const)
  have h0 : Continuous (fun p : ℝ × ℝ => (p.1 - relu (v₀ * relu (s0 * p.1 + a * p.2 + β) + c₀)) ^ 2) :=
    (continuous_fst.sub (continuous_relu.comp ((continuous_const.mul hh).add continuous_const))).pow 2
  exact h0.add (continuous_k1_coord_sq s0 a β v₁ c₁)

private lemma sparseUnif_Icc_eq_one {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    sparseUnif S (Icc (0 : ℝ) 1) = 1 := by
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  rw [← measure_univ (μ := sparseUnif S)]
  exact measure_congr (ae_eq_univ.mpr ae_mem_Icc_sparseUnif)

private lemma k1_sq_blowup_of_lin_blowup {x : ℝ} (hx : x ≤ 1) {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun n => (x - relu (g n)) ^ 2) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let K := max (Real.sqrt (max M 0) + 1) 1
  filter_upwards [Filter.tendsto_atTop.mp hg K] with n hK
  have hK_nn : 0 ≤ K := le_trans zero_le_one (le_max_right _ _)
  rw [relu_of_nonneg (le_trans hK_nn hK)]
  have hdiff : Real.sqrt (max M 0) ≤ g n - x := by
    have : Real.sqrt (max M 0) + 1 ≤ K := le_max_left _ _; linarith
  have hsq : max M 0 ≤ (x - g n) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (max M 0) := Real.sqrt_nonneg _
    have h1 : (Real.sqrt (max M 0)) ^ 2 ≤ (g n - x) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (le_max_right M 0)] at h1; linarith
  exact le_trans (le_max_left M 0) hsq

/-- Reusable blowup contradiction on coordinate 1 over any measurable `E ⊆ ℝ × [0, 1]` of positive `μ₂`-measure. -/
private lemma k1_m2_coord1_blowup_contra {S s0 B : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hB : 0 ≤ B)
    {a β v₁ c₁ : ℕ → ℝ}
    (hbd1 : ∀ n, ∫ p : ℝ × ℝ,
      (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ B)
    {E : Set (ℝ × ℝ)} (hE_meas : MeasurableSet E)
    (hE_pos : ((sparseUnif S).prod (sparseUnif S)) E ≠ 0)
    (hE_sub : ∀ p ∈ E, p.2 ≤ 1)
    (hblow : ∀ p ∈ E, Tendsto (fun n => v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n) atTop atTop) :
    False := by
  apply fatou_blowup_false (μ := (sparseUnif S).prod (sparseUnif S))
    (f := fun n p => (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2)
    (B := B) (E := E)
  · intro n; exact (continuous_k1_coord_sq s0 (a n) (β n) (v₁ n) (c₁ n)).measurable
  · intro n p; exact sq_nonneg _
  · exact hB
  · intro n
    exact integrable_prod_sparseUnif_of_continuous hS0 hS1
      (continuous_k1_coord_sq s0 (a n) (β n) (v₁ n) (c₁ n))
  · exact hbd1
  · exact hE_meas
  · exact hE_pos
  · intro p hp; exact k1_sq_blowup_of_lin_blowup (hE_sub p hp) (hblow p hp)

/-- Reusable Fatou contradiction when `g₁(p) → ψ(p.1)` a.e. for a bounded measurable `ψ : ℝ → ℝ`. -/
private lemma k1_m2_dep_x0_contra {S s0 B : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hB : 0 ≤ B)
    (hBv : B < v S) {a β v₁ c₁ : ℕ → ℝ}
    (hbd1 : ∀ n, ∫ p : ℝ × ℝ,
      (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ B)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_bd : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1, ψ x ≤ C)
    (hae_lim : ∀ᵐ p : ℝ × ℝ ∂((sparseUnif S).prod (sparseUnif S)),
      Tendsto (fun n => relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n))
        atTop (𝓝 (ψ p.1))) : False := by
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  let μ₂ := (sparseUnif S).prod (sparseUnif S)
  obtain ⟨C, hC⟩ := hψ_bd
  have hg_meas : Measurable (fun p : ℝ × ℝ => (p.2 - ψ p.1) ^ 2) :=
    (measurable_snd.sub (hψ_meas.comp measurable_fst)).pow_const 2
  have hg_int : Integrable (fun p : ℝ × ℝ => (p.2 - ψ p.1) ^ 2) μ₂ := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable ((1 + C) ^ 2) ?_
    have h1 : ∀ᵐ p ∂μ₂, p.1 ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_sparseUnif
    have h2 : ∀ᵐ p ∂μ₂, p.2 ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_sparseUnif
    filter_upwards [h1, h2] with p hp1 hp2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hleC := hC p.1 hp1
    have hnn := hψ_nn p.1
    nlinarith [hp2.1, hp2.2]
  have hfatou : ∫ p : ℝ × ℝ, (p.2 - ψ p.1) ^ 2 ∂μ₂ ≤ B := by
    refine fatou_integral_le_of_tendsto_ae (μ := μ₂)
      (f := fun (n : ℕ) (p : ℝ × ℝ) => (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2)
      (g := fun p : ℝ × ℝ => (p.2 - ψ p.1) ^ 2) (B := B) ?_ ?_ ?_ hg_int hB ?_ hbd1 ?_
    · intro n; exact (continuous_k1_coord_sq s0 (a n) (β n) (v₁ n) (c₁ n)).measurable
    · intro n p; exact sq_nonneg _
    · intro p; exact sq_nonneg _
    · intro n
      exact integrable_prod_sparseUnif_of_continuous hS0 hS1
        (continuous_k1_coord_sq s0 (a n) (β n) (v₁ n) (c₁ n))
    · filter_upwards [hae_lim] with p hp
      exact (tendsto_const_nhds.sub hp).pow 2
  have hv_le : v S ≤ ∫ p : ℝ × ℝ, (p.2 - ψ p.1) ^ 2 ∂μ₂ := by
    rw [integral_prod (f := fun p : ℝ × ℝ => (p.2 - ψ p.1) ^ 2) hg_int]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, (y - ψ x) ^ 2 ∂(sparseUnif S) = v S + (ψ x - (1 - S) / 2) ^ 2 :=
      fun x => sparseUnif_sq_sub hS0 hS1 (ψ x)
    have hint_left : Integrable (fun x : ℝ => v S + (ψ x - (1 - S) / 2) ^ 2) (sparseUnif S) :=
      hg_int.integral_prod_left.congr (Filter.Eventually.of_forall hinner)
    simp_rw [hinner]
    have hge : ∫ _x : ℝ, v S ∂(sparseUnif S) ≤ ∫ x : ℝ, (v S + (ψ x - (1 - S) / 2) ^ 2) ∂(sparseUnif S) :=
      integral_mono (integrable_const _) hint_left (fun x => by linarith [sq_nonneg (ψ x - (1 - S) / 2)])
    simpa [integral_const, probReal_univ] using hge
  linarith

/-- Reusable Fatou contradiction when `g₁(p) → 0` for a.e. `p` with `p.1 ∈ (0, 1)`. -/
private lemma k1_m2_zero_on_pos_contra {S s0 B : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hB : 0 ≤ B)
    (hB3 : B < (1 - S) ^ 2 / 3) {a β v₁ c₁ : ℕ → ℝ}
    (hbd1 : ∀ n, ∫ p : ℝ × ℝ,
      (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ B)
    (hae_zero : ∀ᵐ p : ℝ × ℝ ∂((sparseUnif S).prod (sparseUnif S)), p.1 ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n))
        atTop (𝓝 0)) : False := by
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  let μ₂ := (sparseUnif S).prod (sparseUnif S)
  let E : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Set.univ
  have hE_meas : MeasurableSet E := measurableSet_Ioo.prod MeasurableSet.univ
  let g : ℝ × ℝ → ℝ := E.indicator (fun p => p.2 ^ 2)
  have hg_int : Integrable g μ₂ :=
    (integrable_prod_sparseUnif_of_continuous hS0 hS1 (continuous_snd.pow 2)).indicator hE_meas
  have hfatou : ∫ p, g p ∂μ₂ ≤ B := by
    apply fatou_integral_le_of_tendsto_ae (μ := μ₂)
      (f := fun n p => E.indicator (fun p =>
        (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2) p)
      (g := g) (B := B)
    · intro n; exact (continuous_k1_coord_sq s0 (a n) (β n) (v₁ n) (c₁ n)).measurable.indicator hE_meas
    · intro n p; exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
    · intro p; exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) p
    · exact hg_int
    · exact hB
    · intro n
      exact (integrable_prod_sparseUnif_of_continuous hS0 hS1
        (continuous_k1_coord_sq s0 (a n) (β n) (v₁ n) (c₁ n))).indicator hE_meas
    · intro n
      calc ∫ p, E.indicator (fun p =>
            (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2) p ∂μ₂
          ≤ ∫ p, (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2 ∂μ₂ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun p =>
              Set.indicator_nonneg (fun _ _ => sq_nonneg _) p)
              (integrable_prod_sparseUnif_of_continuous hS0 hS1
                (continuous_k1_coord_sq s0 (a n) (β n) (v₁ n) (c₁ n)))
              (Filter.Eventually.of_forall fun p => by
                by_cases hp : p ∈ E <;> simp [hp]; exact sq_nonneg _)
        _ ≤ B := hbd1 n
    · filter_upwards [hae_zero] with p hp
      by_cases hpE : p ∈ E
      · simp only [g, Set.indicator_of_mem hpE]
        have hlim := hp hpE.1
        simpa using (tendsto_const_nhds.sub hlim).pow 2
      · simp [g, hpE]
  have hg_val : ∫ p, g p ∂μ₂ = (1 - S) ^ 2 / 3 := by
    rw [integral_prod (f := g) hg_int]
    have hinner : ∀ x : ℝ, ∫ y, g (x, y) ∂(sparseUnif S) =
        (Ioo (0 : ℝ) 1).indicator (fun _ => (1 - S) / 3) x := by
      intro x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        have : ∀ y, g (x, y) = y ^ 2 := fun y => by simp [g, E, hx]
        simp_rw [this]; exact sparseUnif_second_moment hS0 hS1
      · rw [Set.indicator_of_notMem hx]
        have : ∀ y, g (x, y) = 0 := fun y => by simp [g, E, hx]
        simp [this]
    simp_rw [hinner]
    rw [integral_indicator_const _ measurableSet_Ioo, MeasureTheory.measureReal_def,
        sparseUnif_Ioo_zero_one, ENNReal.toReal_ofReal (sub_nonneg.mpr hS1)]
    simp only [smul_eq_mul]; ring
  linarith

/-- Subcase 3A (Regime II): `∀ t ∈ (0, 1], s0 * t + βstar ≤ 0` contradicts `loss ≤ B < min(v(S), (1-S)^2/3)`. -/
private lemma k1_m2_reg2_contra {S s0 βstar B : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hs0 : s0 = 1 ∨ s0 = -1) (hB : 0 ≤ B) (hBm : B < min (v S) ((1 - S) ^ 2 / 3))
    {a β v₀ c₀ v₁ c₁ : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 βstar))
    (hbd : ∀ n, ∫ p : ℝ × ℝ,
      ((p.1 - relu (v₀ n * relu (s0 * p.1 + a n * p.2 + β n) + c₀ n)) ^ 2 +
       (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2)
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ B)
    (h3A : ∀ t : ℝ, 0 < t → t ≤ 1 → s0 * t + βstar ≤ 0) : False := by
  have := isProbabilityMeasure_sparseUnif hS0.le hS1.le
  let μ₂ := (sparseUnif S).prod (sparseUnif S)
  have hstrict : ∀ t : ℝ, 0 < t → t < 1 → s0 * t + βstar < 0 := by
    intro t ht0 ht1
    rcases hs0 with rfl | rfl
    · have := h3A 1 zero_lt_one le_rfl; linarith
    · have := h3A (t / 2) (by linarith) (by linarith); linarith
  obtain ⟨ρ1, hρ1_mono, hc0_lim⟩ := exists_subseq_tendsto_real_or_inf (fun n => relu (c₀ n))
  obtain ⟨ρ2, hρ2_mono, hc1_lim⟩ := exists_subseq_tendsto_real_or_inf (fun n => relu (c₁ (ρ1 n)))
  let ρ := ρ1 ∘ ρ2
  have hρ_atTop : Tendsto ρ atTop atTop := (hρ1_mono.comp hρ2_mono).tendsto_atTop
  let E : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hE_meas : MeasurableSet E := measurableSet_Ioo.prod measurableSet_Icc
  have hE_pos : μ₂ E ≠ 0 := by
    dsimp only [μ₂, E]
    rw [Measure.prod_prod, sparseUnif_Ioo_zero_one, sparseUnif_Icc_eq_one hS0.le hS1.le, mul_one]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hS1)).ne'
  have hev_zero : ∀ p ∈ E, ∀ᶠ n in atTop, relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) = 0 := by
    intro p hp
    have hlin : Tendsto (fun n => s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) atTop (𝓝 (s0 * p.1 + βstar)) := by
      have h1 : Tendsto (fun n => a (ρ n) * p.2) atTop (𝓝 0) := by
        simpa using (ha.comp hρ_atTop).mul_const p.2
      simpa using ((tendsto_const_nhds.add h1).add (hβ.comp hρ_atTop))
    filter_upwards [(tendsto_order.mp hlin).2 0 (hstrict p.1 hp.1.1 hp.1.2)] with n hn
    exact relu_of_nonpos hn.le
  have hc0_fin : ∃ γ0 : ℝ, Tendsto (fun n => relu (c₀ (ρ n))) atTop (𝓝 γ0) := by
    rcases hc0_lim with hbot | htop | ⟨γ0, hγ0⟩
    · exfalso; obtain ⟨n, hn⟩ := (Filter.tendsto_atBot.mp hbot (-1)).exists
      change relu (c₀ (ρ1 n)) ≤ -1 at hn
      linarith [relu_nonneg (c₀ (ρ1 n))]
    · exfalso
      have htop' := htop.comp hρ2_mono.tendsto_atTop
      apply fatou_blowup_false (μ := μ₂)
        (f := fun n p =>
          (p.1 - relu (v₀ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₀ (ρ n))) ^ 2 +
          (p.2 - relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n))) ^ 2)
        (B := B) (E := E)
      · intro n; exact (continuous_k1_pair_sq s0 (a (ρ n)) (β (ρ n)) (v₀ (ρ n)) (c₀ (ρ n)) (v₁ (ρ n)) (c₁ (ρ n))).measurable
      · intro n p; positivity
      · exact hB
      · intro n
        exact integrable_prod_sparseUnif_of_continuous hS0.le hS1.le
          (continuous_k1_pair_sq s0 (a (ρ n)) (β (ρ n)) (v₀ (ρ n)) (c₀ (ρ n)) (v₁ (ρ n)) (c₁ (ρ n)))
      · intro n; exact hbd (ρ n)
      · exact hE_meas
      · exact hE_pos
      · intro p hp
        have hsq := k1_sq_blowup_of_lin_blowup hp.1.2.le htop'
        rw [Filter.tendsto_atTop]; intro M
        filter_upwards [hev_zero p hp, Filter.tendsto_atTop.mp hsq M] with n h0 hM
        rw [h0, mul_zero, zero_add]
        have hsq' : M ≤ (p.1 - relu (c₀ (ρ n))) ^ 2 := by
          change M ≤ (p.1 - relu (relu (c₀ (ρ n)))) ^ 2 at hM
          rwa [relu_of_nonneg (relu_nonneg _)] at hM
        linarith [sq_nonneg (p.2 - relu (v₁ (ρ n) * 0 + c₁ (ρ n)))]
    · exact ⟨γ0, hγ0.comp hρ2_mono.tendsto_atTop⟩
  have hc1_fin : ∃ γ1 : ℝ, Tendsto (fun n => relu (c₁ (ρ n))) atTop (𝓝 γ1) := by
    rcases hc1_lim with hbot | htop | ⟨γ1, hγ1⟩
    · exfalso; obtain ⟨n, hn⟩ := (Filter.tendsto_atBot.mp hbot (-1)).exists
      change relu (c₁ (ρ n)) ≤ -1 at hn
      linarith [relu_nonneg (c₁ (ρ n))]
    · exfalso
      apply fatou_blowup_false (μ := μ₂)
        (f := fun n p =>
          (p.1 - relu (v₀ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₀ (ρ n))) ^ 2 +
          (p.2 - relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n))) ^ 2)
        (B := B) (E := E)
      · intro n; exact (continuous_k1_pair_sq s0 (a (ρ n)) (β (ρ n)) (v₀ (ρ n)) (c₀ (ρ n)) (v₁ (ρ n)) (c₁ (ρ n))).measurable
      · intro n p; positivity
      · exact hB
      · intro n
        exact integrable_prod_sparseUnif_of_continuous hS0.le hS1.le
          (continuous_k1_pair_sq s0 (a (ρ n)) (β (ρ n)) (v₀ (ρ n)) (c₀ (ρ n)) (v₁ (ρ n)) (c₁ (ρ n)))
      · intro n; exact hbd (ρ n)
      · exact hE_meas
      · exact hE_pos
      · intro p hp
        have hsq := k1_sq_blowup_of_lin_blowup hp.2.2 htop
        rw [Filter.tendsto_atTop]; intro M
        filter_upwards [hev_zero p hp, Filter.tendsto_atTop.mp hsq M] with n h0 hM
        simp_rw [h0, mul_zero, zero_add]
        have hsq' : M ≤ (p.2 - relu (c₁ (ρ n))) ^ 2 := by
          change M ≤ (p.2 - relu (relu (c₁ (ρ n)))) ^ 2 at hM
          rwa [relu_of_nonneg (relu_nonneg _)] at hM
        linarith [sq_nonneg (p.1 - relu (c₀ (ρ n)))]
    · exact ⟨γ1, hγ1⟩
  obtain ⟨γ0, hγ0⟩ := hc0_fin
  obtain ⟨γ1, hγ1⟩ := hc1_fin
  let g : ℝ × ℝ → ℝ := E.indicator (fun p => (p.1 - γ0) ^ 2 + (p.2 - γ1) ^ 2)
  have hg_cont : Continuous (fun p : ℝ × ℝ => (p.1 - γ0) ^ 2 + (p.2 - γ1) ^ 2) :=
    ((continuous_fst.sub continuous_const).pow 2).add ((continuous_snd.sub continuous_const).pow 2)
  have hg_int : Integrable g μ₂ :=
    (integrable_prod_sparseUnif_of_continuous hS0.le hS1.le hg_cont).indicator hE_meas
  have hfatou : ∫ p, g p ∂μ₂ ≤ B := by
    apply fatou_integral_le_of_tendsto_ae (μ := μ₂)
      (f := fun n p => E.indicator (fun p =>
        (p.1 - relu (v₀ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₀ (ρ n))) ^ 2 +
        (p.2 - relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n))) ^ 2) p)
      (g := g) (B := B)
    · intro n
      exact (continuous_k1_pair_sq s0 (a (ρ n)) (β (ρ n)) (v₀ (ρ n)) (c₀ (ρ n)) (v₁ (ρ n)) (c₁ (ρ n))).measurable.indicator hE_meas
    · intro n p; exact Set.indicator_nonneg (fun _ _ => by positivity) p
    · intro p; exact Set.indicator_nonneg (fun _ _ => by positivity) p
    · exact hg_int
    · exact hB
    · intro n
      exact (integrable_prod_sparseUnif_of_continuous hS0.le hS1.le
        (continuous_k1_pair_sq s0 (a (ρ n)) (β (ρ n)) (v₀ (ρ n)) (c₀ (ρ n)) (v₁ (ρ n)) (c₁ (ρ n)))).indicator hE_meas
    · intro n
      calc ∫ p, E.indicator (fun p =>
            (p.1 - relu (v₀ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₀ (ρ n))) ^ 2 +
            (p.2 - relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n))) ^ 2) p ∂μ₂
          ≤ ∫ p, ((p.1 - relu (v₀ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₀ (ρ n))) ^ 2 +
                  (p.2 - relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n))) ^ 2) ∂μ₂ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun p =>
              Set.indicator_nonneg (fun _ _ => by positivity) p)
              (integrable_prod_sparseUnif_of_continuous hS0.le hS1.le
                (continuous_k1_pair_sq s0 (a (ρ n)) (β (ρ n)) (v₀ (ρ n)) (c₀ (ρ n)) (v₁ (ρ n)) (c₁ (ρ n))))
              (Filter.Eventually.of_forall fun p => by
                by_cases hp : p ∈ E <;> simp [hp]; positivity)
        _ ≤ B := hbd (ρ n)
    · refine Filter.Eventually.of_forall fun p => ?_
      by_cases hp : p ∈ E
      · simp only [g, Set.indicator_of_mem hp]
        have ht0 : Tendsto (fun n => (p.1 - relu (v₀ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₀ (ρ n))) ^ 2)
            atTop (𝓝 ((p.1 - γ0) ^ 2)) := by
          refine ((tendsto_const_nhds.sub hγ0).pow 2).congr' ?_
          filter_upwards [hev_zero p hp] with n h0; rw [h0, mul_zero, zero_add]
        have ht1 : Tendsto (fun n => (p.2 - relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n))) ^ 2)
            atTop (𝓝 ((p.2 - γ1) ^ 2)) := by
          refine ((tendsto_const_nhds.sub hγ1).pow 2).congr' ?_
          filter_upwards [hev_zero p hp] with n h0; rw [h0, mul_zero, zero_add]
        exact ht0.add ht1
      · simp [g, hp]
  have hg_ge : (1 - S) / 12 + (1 - S) * v S ≤ ∫ p, g p ∂μ₂ := by
    rw [integral_prod (f := g) hg_int]
    have hinner : ∀ x : ℝ, ∫ y, g (x, y) ∂(sparseUnif S) =
        (Ioo (0 : ℝ) 1).indicator (fun x => (x - γ0) ^ 2 + (v S + (γ1 - (1 - S) / 2) ^ 2)) x := by
      intro x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        have hae : ∀ᵐ y ∂(sparseUnif S), g (x, y) = (x - γ0) ^ 2 + (y - γ1) ^ 2 := by
          filter_upwards [ae_mem_Icc_sparseUnif] with y hy; simp [g, E, hx, hy]
        have hiy : Integrable (fun y : ℝ => (y - γ1) ^ 2) (sparseUnif S) :=
          integrable_sparseUnif_of_continuous ((continuous_id.sub continuous_const).pow 2)
        rw [integral_congr_ae hae, integral_add (integrable_const _) hiy,
            integral_const, probReal_univ, one_smul, sparseUnif_sq_sub hS0.le hS1.le γ1]
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ y, g (x, y) = 0 := fun y => by simp [g, E, hx]
        simp [h0]
    simp_rw [hinner]
    let F : ℝ → ℝ := fun x => (x - γ0) ^ 2 + (v S + (γ1 - (1 - S) / 2) ^ 2)
    have hF_cont : Continuous F := ((continuous_id.sub continuous_const).pow 2).add continuous_const
    have hval : ∫ x, (Ioo (0 : ℝ) 1).indicator F x ∂(sparseUnif S) =
        (1 - S) * (∫ x in (0 : ℝ)..1, (x - γ0) ^ 2) + (1 - S) * (v S + (γ1 - (1 - S) / 2) ^ 2) := by
      unfold sparseUnif
      have hint1 : Integrable (Set.indicator (Ioo (0 : ℝ) 1) F) (ENNReal.ofReal S • Measure.dirac 0) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hint2 : Integrable (Set.indicator (Ioo (0 : ℝ) 1) F)
          (ENNReal.ofReal (1 - S) • volume.restrict (Icc (0 : ℝ) 1)) :=
        ((hF_cont.continuousOn.integrableOn_Icc).indicator measurableSet_Ioo).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal hS0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hS1.le)]
      have hdir : ∫ x, Set.indicator (Ioo (0 : ℝ) 1) F x ∂(Measure.dirac 0) = 0 := by
        rw [integral_dirac' _ 0 (hF_cont.stronglyMeasurable.indicator measurableSet_Ioo)]; simp
      rw [hdir, smul_zero, zero_add, smul_eq_mul]
      have hvol : ∫ x in Icc (0 : ℝ) 1, Set.indicator (Ioo (0 : ℝ) 1) F x ∂volume =
          ∫ x in (0 : ℝ)..1, F x := by
        rw [MeasureTheory.integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo,
            Set.inter_eq_left.mpr Ioo_subset_Icc_self,
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      rw [hvol]
      have hsplit : ∫ x in (0 : ℝ)..1, F x =
          (∫ x in (0 : ℝ)..1, (x - γ0) ^ 2) + (v S + (γ1 - (1 - S) / 2) ^ 2) := by
        dsimp only [F]
        have hiF : IntervalIntegrable (fun x : ℝ => (x - γ0) ^ 2) volume 0 1 :=
          ((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hiF intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [hsplit]; ring
    rw [hval]
    have hquad : 1 / 12 ≤ ∫ x in (0 : ℝ)..1, (x - γ0) ^ 2 := by
      have hexp : ∫ x in (0 : ℝ)..1, (x - γ0) ^ 2 = 1 / 12 + (γ0 - 1 / 2) ^ 2 := by
        have h_eq : (fun x : ℝ => (x - γ0) ^ 2) = fun x => (x ^ 2 - (2 * γ0) * x) + γ0 ^ 2 := by
          ext x; ring
        have hi2 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 :=
          (continuous_pow 2).intervalIntegrable _ _
        have hi1 : IntervalIntegrable (fun x : ℝ => (2 * γ0) * x) volume 0 1 :=
          (continuous_const.mul continuous_id).intervalIntegrable _ _
        have hi12 : IntervalIntegrable (fun x : ℝ => x ^ 2 - (2 * γ0) * x) volume 0 1 := hi2.sub hi1
        rw [h_eq, intervalIntegral.integral_add hi12 intervalIntegrable_const,
            intervalIntegral.integral_sub hi2 hi1,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        have h1 : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
          have := integral_pow (a := (0 : ℝ)) (b := 1) 1; simp only [pow_one] at this; rw [this]; norm_num
        have h2 : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
        rw [h1, h2]; simp; ring
      rw [hexp]; linarith [sq_nonneg (γ0 - 1 / 2)]
    have h1m : 0 < 1 - S := sub_pos.mpr hS1
    nlinarith [sq_nonneg (γ1 - (1 - S) / 2)]
  linarith [algebra_reg2_gt_min hS0 hS1]

/-- Helper: positive-measure open subinterval `(a1, b1) ⊆ (0, 1)` around any `t ∈ [0, 1]` of radius `δ / 2`. -/
private lemma exists_subinterval_in_unit {t δ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ a1 b1 : ℝ, 0 ≤ a1 ∧ b1 ≤ 1 ∧ a1 < b1 ∧ ∀ x ∈ Ioo a1 b1, dist x t < δ := by
  let a1 := max 0 (t - δ / 2)
  let b1 := min 1 (t + δ / 2)
  refine ⟨a1, b1, le_max_left _ _, min_le_left _ _, ?_, ?_⟩
  · dsimp only [a1, b1]
    by_cases ht0 : t = 0
    · subst ht0; simp only [max_eq_left (by linarith : 0 - δ / 2 ≤ 0), zero_add, lt_min_iff]
      exact ⟨zero_lt_one, by linarith⟩
    · have ht0' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      by_cases ht1 : t = 1
      · subst ht1; simp only [min_eq_left (by linarith : (1 : ℝ) ≤ 1 + δ / 2), max_lt_iff]
        exact ⟨zero_lt_one, by linarith⟩
      · have ht1' : t < 1 := lt_of_le_of_ne ht.2 ht1
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro x hx
    rw [Real.dist_eq, abs_lt]
    have h1 : t - δ / 2 ≤ a1 := le_max_right _ _
    have h2 : b1 ≤ t + δ / 2 := min_le_right _ _
    constructor <;> linarith [hx.1, hx.2]

/-- Helper: a single point inside `(0, 1)` has `sparseUnif S`-measure `0`. -/
private lemma sparseUnif_Ioo_inter_singleton_zero (S x0 : ℝ) :
    sparseUnif S (Ioo (0 : ℝ) 1 ∩ {x0}) = 0 := by
  unfold sparseUnif
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Measure.dirac (0 : ℝ) (Ioo (0 : ℝ) 1 ∩ {x0}) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_Ioo.inter (measurableSet_singleton _))]; simp
  have h2 : volume.restrict (Icc (0 : ℝ) 1) (Ioo (0 : ℝ) 1 ∩ {x0}) = 0 := by
    rw [Measure.restrict_apply (measurableSet_Ioo.inter (measurableSet_singleton _))]
    exact measure_mono_null (Set.inter_subset_left.trans Set.inter_subset_right) (measure_singleton _)
  simp [h1, h2]

private lemma sparseUnif_singleton_ne_zero (S x0 : ℝ) (hx0 : x0 ≠ 0) :
    sparseUnif S {x0} = 0 := by
  unfold sparseUnif
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Measure.dirac (0 : ℝ) {x0} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [hx0.symm]
  have h2 : volume.restrict (Icc (0 : ℝ) 1) {x0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)
  simp [h1, h2]

/-- Subcase 3B(i): `v₁ → -∞`. -/
private lemma k1_m2_v_neg_inf_contra {S s0 βstar B : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hs0 : s0 = 1 ∨ s0 = -1) (hB : 0 ≤ B) (hBm : B < min (v S) ((1 - S) ^ 2 / 3))
    {a β v₁ c₁ : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 βstar))
    (hbd1 : ∀ n, ∫ p : ℝ × ℝ,
      (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ B)
    (hpos_ex : ∃ t ∈ Ioc (0 : ℝ) 1, 0 < s0 * t + βstar)
    (hv_bot : Tendsto v₁ atTop atBot) : False := by
  have := isProbabilityMeasure_sparseUnif hS0.le hS1.le
  let μ₂ := (sparseUnif S).prod (sparseUnif S)
  let h0 : ℝ → ℝ := fun t => relu (s0 * t + βstar)
  have hBv : B < v S := lt_of_lt_of_le hBm (min_le_left _ _)
  have hB3 : B < (1 - S) ^ 2 / 3 := lt_of_lt_of_le hBm (min_le_right _ _)
  have hh_lim : ∀ p : ℝ × ℝ, Tendsto (fun n => relu (s0 * p.1 + a n * p.2 + β n)) atTop (𝓝 (h0 p.1)) := by
    intro p
    have h1 : Tendsto (fun n => a n * p.2) atTop (𝓝 0) := by simpa using ha.mul_const p.2
    exact (continuous_relu.tendsto _).comp (by simpa using (tendsto_const_nhds.add h1).add hβ)
  let tseq : ℕ → ℝ := fun n => -c₁ n / v₁ n
  obtain ⟨ρ, hρ_mono, ht_lim⟩ := exists_subseq_tendsto_real_or_inf tseq
  have hρ_atTop : Tendsto ρ atTop atTop := hρ_mono.tendsto_atTop
  have hv_bot' : Tendsto (fun n => v₁ (ρ n)) atTop atBot := hv_bot.comp hρ_atTop
  have hbd1' : ∀ n, ∫ p : ℝ × ℝ,
      (p.2 - relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n))) ^ 2 ∂μ₂ ≤ B :=
    fun n => hbd1 (ρ n)
  rcases ht_lim with ht_bot | ht_top | ⟨tstar, ht_fin⟩
  · apply k1_m2_zero_on_pos_contra hS0.le hS1.le hB hB3 hbd1'
    refine Filter.Eventually.of_forall fun p _ => ?_
    have hev0 : ∀ᶠ n in atTop,
        relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n)) = 0 := by
      filter_upwards [Filter.tendsto_atBot.mp hv_bot' (-1), Filter.tendsto_atBot.mp ht_bot (-1)] with n hv1 ht1
      change tseq (ρ n) ≤ -1 at ht1
      have hv0 : v₁ (ρ n) < 0 := by linarith
      have hc : c₁ (ρ n) = -v₁ (ρ n) * tseq (ρ n) := by dsimp only [tseq]; field_simp [hv0.ne]
      rw [hc]
      have hrew : v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + -v₁ (ρ n) * tseq (ρ n) =
          v₁ (ρ n) * (relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) - tseq (ρ n)) := by ring
      rw [hrew]
      exact relu_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hv0.le (by linarith [relu_nonneg (s0 * p.1 + a (ρ n) * p.2 + β (ρ n))]))
    exact tendsto_const_nhds.congr' (hev0.mono fun n hn => hn.symm)
  · apply k1_m2_coord1_blowup_contra hS0.le hS1.le hB hbd1'
      (measurableSet_Ioo.prod measurableSet_Icc)
      (by rw [Measure.prod_prod, sparseUnif_Ioo_zero_one, sparseUnif_Icc_eq_one hS0.le hS1.le, mul_one]
          exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hS1)).ne')
      (fun p hp => hp.2.2)
    intro p _
    rw [Filter.tendsto_atTop]; intro M
    have hh_bd := (tendsto_order.mp ((hh_lim p).comp hρ_atTop)).2 (h0 p.1 + 1) (by linarith)
    filter_upwards [hh_bd, Filter.tendsto_atBot.mp hv_bot' (-(max M 1)),
      Filter.tendsto_atTop.mp ht_top (h0 p.1 + 2)] with n hh1 hvM ht2
    change relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) < h0 p.1 + 1 at hh1
    change h0 p.1 + 2 ≤ tseq (ρ n) at ht2
    have hv0 : v₁ (ρ n) < 0 := by have : (1 : ℝ) ≤ max M 1 := le_max_right _ _; linarith
    have hc : c₁ (ρ n) = -v₁ (ρ n) * tseq (ρ n) := by dsimp only [tseq]; field_simp [hv0.ne]
    rw [hc]
    have : M ≤ max M 1 := le_max_left _ _
    nlinarith
  · have htstar_le : ∀ t ∈ Icc (0 : ℝ) 1, tstar ≤ h0 t := by
      intro t ht
      by_contra hlt; push Not at hlt
      have hcont_h0 : Continuous h0 := continuous_relu.comp ((continuous_const.mul continuous_id).add continuous_const)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuous_iff.mp hcont_h0 t ((tstar - h0 t) / 2) (by linarith)
      obtain ⟨a1, b1, ha1, hb1, hab, hsub⟩ := exists_subinterval_in_unit ht hδ_pos
      apply k1_m2_coord1_blowup_contra hS0.le hS1.le hB hbd1'
        (measurableSet_Ioo.prod measurableSet_Icc)
        (by rw [Measure.prod_prod, sparseUnif_Icc_eq_one hS0.le hS1.le, mul_one]
            exact sparseUnif_Ioo_pos hS0.le hS1 ha1 hb1 hab)
        (fun p hp => hp.2.2)
      intro p hp
      have hh_lt : h0 p.1 < tstar := by
        have hball := hδ_ball p.1 (hsub p.1 hp.1)
        rw [Real.dist_eq, abs_lt] at hball; linarith
      have hdiff_lim : Tendsto (fun n => tseq (ρ n) - relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)))
          atTop (𝓝 (tstar - h0 p.1)) := ht_fin.sub ((hh_lim p).comp hρ_atTop)
      have hgap : 0 < (tstar - h0 p.1) / 2 := by linarith
      rw [Filter.tendsto_atTop]; intro M
      filter_upwards [(tendsto_order.mp hdiff_lim).1 ((tstar - h0 p.1) / 2) (by linarith),
        Filter.tendsto_atBot.mp hv_bot' (-(max M 1 / ((tstar - h0 p.1) / 2)))] with n hdg hvM
      change (tstar - h0 p.1) / 2 < tseq (ρ n) - relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) at hdg
      have hv0 : v₁ (ρ n) < 0 := by
        have : 0 < max M 1 / ((tstar - h0 p.1) / 2) := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hgap
        linarith
      have hc : c₁ (ρ n) = -v₁ (ρ n) * tseq (ρ n) := by dsimp only [tseq]; field_simp [hv0.ne]
      rw [hc]
      have hmul : max M 1 = (max M 1 / ((tstar - h0 p.1) / 2)) * ((tstar - h0 p.1) / 2) :=
        (div_mul_cancel₀ _ hgap.ne').symm
      have : M ≤ max M 1 := le_max_left _ _
      nlinarith
    have hgt_zero : ∀ p : ℝ × ℝ, tstar < h0 p.1 →
        Tendsto (fun n => relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n)))
          atTop (𝓝 0) := by
      intro p hgt
      have hdiff_lim := ((hh_lim p).comp hρ_atTop).sub ht_fin
      have hev0 : ∀ᶠ n in atTop,
          relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n)) = 0 := by
        filter_upwards [(tendsto_order.mp hdiff_lim).1 0 (sub_pos.mpr hgt),
          Filter.tendsto_atBot.mp hv_bot' (-1)] with n hdp hv1
        change 0 < relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) - tseq (ρ n) at hdp
        have hv0 : v₁ (ρ n) < 0 := by linarith
        have hc : c₁ (ρ n) = -v₁ (ρ n) * tseq (ρ n) := by dsimp only [tseq]; field_simp [hv0.ne]
        rw [hc]
        exact relu_of_nonpos (by nlinarith)
      exact tendsto_const_nhds.congr' (hev0.mono fun n hn => hn.symm)
    by_cases ht0 : tstar = 0
    · rcases hs0 with rfl | rfl
      · by_cases hβ0 : 0 ≤ βstar
        · apply k1_m2_zero_on_pos_contra hS0.le hS1.le hB hB3 hbd1'
          refine Filter.Eventually.of_forall fun p hp => hgt_zero p ?_
          rw [ht0]; dsimp only [h0]; rw [relu_of_nonneg (by linarith [hp.1])]; linarith [hp.1]
        · push Not at hβ0
          obtain ⟨ρ3, hρ3_mono, hc1_lim⟩ := exists_subseq_tendsto_real_or_inf (fun n => relu (c₁ (ρ n)))
          let ρ' := ρ ∘ ρ3
          have hρ'_atTop : Tendsto ρ' atTop atTop := hρ_atTop.comp hρ3_mono.tendsto_atTop
          have hbd1'' : ∀ n, ∫ p : ℝ × ℝ,
              (p.2 - relu (v₁ (ρ' n) * relu (1 * p.1 + a (ρ' n) * p.2 + β (ρ' n)) + c₁ (ρ' n))) ^ 2 ∂μ₂ ≤ B :=
            fun n => hbd1 (ρ' n)
          have hc1_fin : ∃ γ : ℝ, 0 ≤ γ ∧ Tendsto (fun n => relu (c₁ (ρ' n))) atTop (𝓝 γ) := by
            rcases hc1_lim with hbot | htop | ⟨γ, hγ⟩
            · exfalso; obtain ⟨n, hn⟩ := (Filter.tendsto_atBot.mp hbot (-1)).exists
              change relu (c₁ (ρ (ρ3 n))) ≤ -1 at hn
              linarith [relu_nonneg (c₁ (ρ (ρ3 n)))]
            · exfalso
              apply k1_m2_coord1_blowup_contra hS0.le hS1.le hB hbd1''
                ((measurableSet_singleton (0 : ℝ)).prod measurableSet_Icc)
                (by rw [Measure.prod_prod, sparseUnif_singleton_zero, sparseUnif_Icc_eq_one hS0.le hS1.le, mul_one]
                    exact (ENNReal.ofReal_pos.mpr hS0).ne')
                (fun p hp => hp.2.2)
              intro p hp
              have hp0 : p.1 = 0 := hp.1
              have hlin : Tendsto (fun n => 1 * p.1 + a (ρ' n) * p.2 + β (ρ' n)) atTop (𝓝 βstar) := by
                simp only [hp0, mul_zero, zero_add]
                have h1 : Tendsto (fun n => a (ρ' n) * p.2) atTop (𝓝 0) := by
                  simpa using (ha.comp hρ'_atTop).mul_const p.2
                simpa using h1.add (hβ.comp hρ'_atTop)
              rw [Filter.tendsto_atTop]; intro M
              filter_upwards [(tendsto_order.mp hlin).2 0 hβ0, Filter.tendsto_atTop.mp htop (max M 1)] with n hneg hK
              change max M 1 ≤ relu (c₁ (ρ' n)) at hK
              rw [relu_of_nonpos hneg.le, mul_zero, zero_add]
              have hpos : 0 < c₁ (ρ' n) := by
                by_contra hle; push Not at hle
                rw [relu_of_nonpos hle] at hK; linarith [le_max_right M 1]
              rw [relu_of_nonneg hpos.le] at hK
              exact le_trans (le_max_left M 1) hK
            · exact ⟨γ, ge_of_tendsto hγ (Filter.Eventually.of_forall fun n => relu_nonneg _), hγ⟩
          obtain ⟨γ, hγ_nn, hγ_lim⟩ := hc1_fin
          let ψ : ℝ → ℝ := fun x => if x < -βstar then γ else 0
          apply k1_m2_dep_x0_contra hS0.le hS1.le hB hBv hbd1'' (ψ := ψ)
            (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
            (fun x => by dsimp only [ψ]; split_ifs <;> [exact hγ_nn; exact le_rfl])
            ⟨γ, fun x _ => by dsimp only [ψ]; split_ifs <;> [exact le_rfl; exact hγ_nn]⟩
          have hae1 : ∀ᵐ x ∂(sparseUnif S), x ≠ -βstar :=
            ae_iff.mpr (by convert sparseUnif_singleton_ne_zero S (-βstar) (by linarith) using 2; ext x; simp)
          have hne : ∀ᵐ p : ℝ × ℝ ∂μ₂, p.1 ≠ -βstar := Measure.quasiMeasurePreserving_fst.ae hae1
          filter_upwards [hne] with p hp
          rcases lt_or_gt_of_ne hp with hlt | hgt
          · simp only [ψ, hlt, ↓reduceIte]
            have hlin : Tendsto (fun n => 1 * p.1 + a (ρ' n) * p.2 + β (ρ' n)) atTop (𝓝 (p.1 + βstar)) := by
              have h1 : Tendsto (fun n => a (ρ' n) * p.2) atTop (𝓝 0) := by
                simpa using (ha.comp hρ'_atTop).mul_const p.2
              simpa using (tendsto_const_nhds.add h1).add (hβ.comp hρ'_atTop)
            refine hγ_lim.congr' ?_
            filter_upwards [(tendsto_order.mp hlin).2 0 (by linarith)] with n hneg
            rw [relu_of_nonpos hneg.le, mul_zero, zero_add]
          · simp only [ψ, not_lt.mpr hgt.le, ↓reduceIte]
            exact (hgt_zero p (by rw [ht0]; dsimp only [h0]; rw [relu_of_nonneg (by linarith)]; linarith)).comp
              hρ3_mono.tendsto_atTop
      · obtain ⟨tpos, ⟨htp0, htp1⟩, htp_gt⟩ := hpos_ex
        have hβpos : 0 < βstar := by linarith
        by_cases hβ1 : 1 ≤ βstar
        · apply k1_m2_zero_on_pos_contra hS0.le hS1.le hB hB3 hbd1'
          refine Filter.Eventually.of_forall fun p hp => hgt_zero p ?_
          rw [ht0]; dsimp only [h0]; rw [relu_of_nonneg (by linarith [hp.2])]; linarith [hp.2]
        · push Not at hβ1
          obtain ⟨ρ3, hρ3_mono, hc1_lim⟩ := exists_subseq_tendsto_real_or_inf (fun n => relu (c₁ (ρ n)))
          let ρ' := ρ ∘ ρ3
          have hρ'_atTop : Tendsto ρ' atTop atTop := hρ_atTop.comp hρ3_mono.tendsto_atTop
          have hbd1'' : ∀ n, ∫ p : ℝ × ℝ,
              (p.2 - relu (v₁ (ρ' n) * relu (-1 * p.1 + a (ρ' n) * p.2 + β (ρ' n)) + c₁ (ρ' n))) ^ 2 ∂μ₂ ≤ B :=
            fun n => hbd1 (ρ' n)
          have hc1_fin : ∃ γ : ℝ, 0 ≤ γ ∧ Tendsto (fun n => relu (c₁ (ρ' n))) atTop (𝓝 γ) := by
            rcases hc1_lim with hbot | htop | ⟨γ, hγ⟩
            · exfalso; obtain ⟨n, hn⟩ := (Filter.tendsto_atBot.mp hbot (-1)).exists
              change relu (c₁ (ρ (ρ3 n))) ≤ -1 at hn
              linarith [relu_nonneg (c₁ (ρ (ρ3 n)))]
            · exfalso
              apply k1_m2_coord1_blowup_contra hS0.le hS1.le hB hbd1''
                (measurableSet_Ioo.prod measurableSet_Icc)
                (by rw [Measure.prod_prod, sparseUnif_Icc_eq_one hS0.le hS1.le, mul_one]
                    exact sparseUnif_Ioo_pos hS0.le hS1 hβpos.le le_rfl hβ1)
                (fun p hp => hp.2.2)
              intro p hp
              have hlin : Tendsto (fun n => -1 * p.1 + a (ρ' n) * p.2 + β (ρ' n)) atTop (𝓝 (-p.1 + βstar)) := by
                have h1 : Tendsto (fun n => a (ρ' n) * p.2) atTop (𝓝 0) := by
                  simpa using (ha.comp hρ'_atTop).mul_const p.2
                simpa using (tendsto_const_nhds.add h1).add (hβ.comp hρ'_atTop)
              rw [Filter.tendsto_atTop]; intro M
              filter_upwards [(tendsto_order.mp hlin).2 0 (by linarith [hp.1.1]),
                Filter.tendsto_atTop.mp htop (max M 1)] with n hneg hK
              change max M 1 ≤ relu (c₁ (ρ' n)) at hK
              rw [relu_of_nonpos hneg.le, mul_zero, zero_add]
              have hpos : 0 < c₁ (ρ' n) := by
                by_contra hle; push Not at hle
                rw [relu_of_nonpos hle] at hK; linarith [le_max_right M 1]
              rw [relu_of_nonneg hpos.le] at hK
              exact le_trans (le_max_left M 1) hK
            · exact ⟨γ, ge_of_tendsto hγ (Filter.Eventually.of_forall fun n => relu_nonneg _), hγ⟩
          obtain ⟨γ, hγ_nn, hγ_lim⟩ := hc1_fin
          let ψ : ℝ → ℝ := fun x => if βstar < x then γ else 0
          apply k1_m2_dep_x0_contra hS0.le hS1.le hB hBv hbd1'' (ψ := ψ)
            (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
            (fun x => by dsimp only [ψ]; split_ifs <;> [exact hγ_nn; exact le_rfl])
            ⟨γ, fun x _ => by dsimp only [ψ]; split_ifs <;> [exact le_rfl; exact hγ_nn]⟩
          have hae1 : ∀ᵐ x ∂(sparseUnif S), x ≠ βstar :=
            ae_iff.mpr (by convert sparseUnif_singleton_ne_zero S βstar hβpos.ne' using 2; ext x; simp)
          have hne : ∀ᵐ p : ℝ × ℝ ∂μ₂, p.1 ≠ βstar := Measure.quasiMeasurePreserving_fst.ae hae1
          filter_upwards [hne] with p hp
          rcases lt_or_gt_of_ne hp with hlt | hgt
          · simp only [ψ, not_lt.mpr hlt.le, ↓reduceIte]
            exact (hgt_zero p (by rw [ht0]; dsimp only [h0]; rw [relu_of_nonneg (by linarith)]; linarith)).comp
              hρ3_mono.tendsto_atTop
          · simp only [ψ, hgt, ↓reduceIte]
            have hlin : Tendsto (fun n => -1 * p.1 + a (ρ' n) * p.2 + β (ρ' n)) atTop (𝓝 (-p.1 + βstar)) := by
              have h1 : Tendsto (fun n => a (ρ' n) * p.2) atTop (𝓝 0) := by
                simpa using (ha.comp hρ'_atTop).mul_const p.2
              simpa using (tendsto_const_nhds.add h1).add (hβ.comp hρ'_atTop)
            refine hγ_lim.congr' ?_
            filter_upwards [(tendsto_order.mp hlin).2 0 (by linarith)] with n hneg
            rw [relu_of_nonpos hneg.le, mul_zero, zero_add]
    · apply k1_m2_zero_on_pos_contra hS0.le hS1.le hB hB3 hbd1'
      let xbad : ℝ := (tstar - βstar) / s0
      have hae1 : ∀ᵐ x ∂(sparseUnif S), x ∉ Ioo (0 : ℝ) 1 ∩ {xbad} :=
        ae_iff.mpr (by
          convert sparseUnif_Ioo_inter_singleton_zero S xbad using 2
          ext x; simp [and_assoc])
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae1] with p hp hpI
      apply hgt_zero p
      refine lt_of_le_of_ne (htstar_le p.1 ⟨hpI.1.le, hpI.2.le⟩) ?_
      intro heq
      by_cases hneg : s0 * p.1 + βstar ≤ 0
      · exact ht0 (heq.trans (relu_of_nonpos hneg))
      · push Not at hneg
        have hval : h0 p.1 = s0 * p.1 + βstar := relu_of_nonneg hneg.le
        have hs0_ne : s0 ≠ 0 := by rcases hs0 with rfl | rfl <;> norm_num
        apply hp; refine ⟨hpI, ?_⟩
        dsimp only [xbad]; rw [Set.mem_singleton_iff, eq_div_iff hs0_ne]; linarith

/-- Subcase 3B(ii): `v₁ → +∞`. -/
private lemma k1_m2_v_pos_inf_contra {S s0 βstar B : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hs0 : s0 = 1 ∨ s0 = -1) (hB : 0 ≤ B) (hBm : B < min (v S) ((1 - S) ^ 2 / 3))
    {a β v₁ c₁ : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 βstar))
    (hbd1 : ∀ n, ∫ p : ℝ × ℝ,
      (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ B)
    (hpos_ex : ∃ t ∈ Ioc (0 : ℝ) 1, 0 < s0 * t + βstar)
    (hv_top : Tendsto v₁ atTop atTop) : False := by
  have := isProbabilityMeasure_sparseUnif hS0.le hS1.le
  let μ₂ := (sparseUnif S).prod (sparseUnif S)
  let h0 : ℝ → ℝ := fun t => relu (s0 * t + βstar)
  have hB3 : B < (1 - S) ^ 2 / 3 := lt_of_lt_of_le hBm (min_le_right _ _)
  have hh_lim : ∀ p : ℝ × ℝ, Tendsto (fun n => relu (s0 * p.1 + a n * p.2 + β n)) atTop (𝓝 (h0 p.1)) := by
    intro p
    have h1 : Tendsto (fun n => a n * p.2) atTop (𝓝 0) := by simpa using ha.mul_const p.2
    exact (continuous_relu.tendsto _).comp (by simpa using (tendsto_const_nhds.add h1).add hβ)
  let tseq : ℕ → ℝ := fun n => -c₁ n / v₁ n
  obtain ⟨ρ, hρ_mono, ht_lim⟩ := exists_subseq_tendsto_real_or_inf tseq
  have hρ_atTop : Tendsto ρ atTop atTop := hρ_mono.tendsto_atTop
  have hv_top' : Tendsto (fun n => v₁ (ρ n)) atTop atTop := hv_top.comp hρ_atTop
  have hbd1' : ∀ n, ∫ p : ℝ × ℝ,
      (p.2 - relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n))) ^ 2 ∂μ₂ ≤ B :=
    fun n => hbd1 (ρ n)
  rcases ht_lim with ht_bot | ht_top | ⟨tstar, ht_fin⟩
  · apply k1_m2_coord1_blowup_contra hS0.le hS1.le hB hbd1'
      (measurableSet_Ioo.prod measurableSet_Icc)
      (by rw [Measure.prod_prod, sparseUnif_Ioo_zero_one, sparseUnif_Icc_eq_one hS0.le hS1.le, mul_one]
          exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hS1)).ne')
      (fun p hp => hp.2.2)
    intro p _
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [Filter.tendsto_atTop.mp hv_top' (max M 1), Filter.tendsto_atBot.mp ht_bot (-1)] with n hvM ht1
    change tseq (ρ n) ≤ -1 at ht1
    have hv0 : 0 < v₁ (ρ n) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hvM)
    have hc : c₁ (ρ n) = -v₁ (ρ n) * tseq (ρ n) := by dsimp only [tseq]; field_simp [hv0.ne']
    rw [hc]
    have : M ≤ max M 1 := le_max_left _ _
    nlinarith [relu_nonneg (s0 * p.1 + a (ρ n) * p.2 + β (ρ n))]
  · apply k1_m2_zero_on_pos_contra hS0.le hS1.le hB hB3 hbd1'
    refine Filter.Eventually.of_forall fun p _ => ?_
    have hh_bd := (tendsto_order.mp ((hh_lim p).comp hρ_atTop)).2 (h0 p.1 + 1) (by linarith)
    have hev0 : ∀ᶠ n in atTop,
        relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n)) = 0 := by
      filter_upwards [hh_bd, Filter.tendsto_atTop.mp hv_top' 1,
        Filter.tendsto_atTop.mp ht_top (h0 p.1 + 2)] with n hh1 hv1 ht2
      change relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) < h0 p.1 + 1 at hh1
      change h0 p.1 + 2 ≤ tseq (ρ n) at ht2
      have hv0 : 0 < v₁ (ρ n) := by linarith
      have hc : c₁ (ρ n) = -v₁ (ρ n) * tseq (ρ n) := by dsimp only [tseq]; field_simp [hv0.ne']
      rw [hc]
      exact relu_of_nonpos (by nlinarith)
    exact tendsto_const_nhds.congr' (hev0.mono fun n hn => hn.symm)
  · have htstar_ge : ∀ t ∈ Icc (0 : ℝ) 1, h0 t ≤ tstar := by
      intro t ht
      by_contra hgt; push Not at hgt
      have hcont_h0 : Continuous h0 := continuous_relu.comp ((continuous_const.mul continuous_id).add continuous_const)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuous_iff.mp hcont_h0 t ((h0 t - tstar) / 2) (by linarith)
      obtain ⟨a1, b1, ha1, hb1, hab, hsub⟩ := exists_subinterval_in_unit ht hδ_pos
      apply k1_m2_coord1_blowup_contra hS0.le hS1.le hB hbd1'
        (measurableSet_Ioo.prod measurableSet_Icc)
        (by rw [Measure.prod_prod, sparseUnif_Icc_eq_one hS0.le hS1.le, mul_one]
            exact sparseUnif_Ioo_pos hS0.le hS1 ha1 hb1 hab)
        (fun p hp => hp.2.2)
      intro p hp
      have hh_gt : tstar < h0 p.1 := by
        have hball := hδ_ball p.1 (hsub p.1 hp.1)
        rw [Real.dist_eq, abs_lt] at hball; linarith
      have hdiff_lim := ((hh_lim p).comp hρ_atTop).sub ht_fin
      have hgap : 0 < (h0 p.1 - tstar) / 2 := by linarith
      rw [Filter.tendsto_atTop]; intro M
      filter_upwards [(tendsto_order.mp hdiff_lim).1 ((h0 p.1 - tstar) / 2) (by linarith),
        Filter.tendsto_atTop.mp hv_top' (max M 1 / ((h0 p.1 - tstar) / 2))] with n hdg hvM
      change (h0 p.1 - tstar) / 2 < relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) - tseq (ρ n) at hdg
      have hv0 : 0 < v₁ (ρ n) := lt_of_lt_of_le (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hgap) hvM
      have hc : c₁ (ρ n) = -v₁ (ρ n) * tseq (ρ n) := by dsimp only [tseq]; field_simp [hv0.ne']
      rw [hc]
      have hmul : max M 1 = (max M 1 / ((h0 p.1 - tstar) / 2)) * ((h0 p.1 - tstar) / 2) :=
        (div_mul_cancel₀ _ hgap.ne').symm
      have : M ≤ max M 1 := le_max_left _ _
      nlinarith
    obtain ⟨tpos, ⟨htp0, htp1⟩, htp_gt⟩ := hpos_ex
    have htstar_pos : 0 < tstar := by
      have h1 := htstar_ge tpos ⟨htp0.le, htp1⟩
      have h2 : 0 < h0 tpos := by dsimp only [h0]; rw [relu_of_nonneg htp_gt.le]; exact htp_gt
      linarith
    apply k1_m2_zero_on_pos_contra hS0.le hS1.le hB hB3 hbd1'
    let xbad : ℝ := (tstar - βstar) / s0
    have hae1 : ∀ᵐ x ∂(sparseUnif S), x ∉ Ioo (0 : ℝ) 1 ∩ {xbad} :=
      ae_iff.mpr (by
        convert sparseUnif_Ioo_inter_singleton_zero S xbad using 2
        ext x; simp [and_assoc])
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae1] with p hp hpI
    have hlt : h0 p.1 < tstar := by
      refine lt_of_le_of_ne (htstar_ge p.1 ⟨hpI.1.le, hpI.2.le⟩) ?_
      intro heq
      by_cases hneg : s0 * p.1 + βstar ≤ 0
      · have : h0 p.1 = 0 := relu_of_nonpos hneg; linarith
      · push Not at hneg
        have hval : h0 p.1 = s0 * p.1 + βstar := relu_of_nonneg hneg.le
        have hs0_ne : s0 ≠ 0 := by rcases hs0 with rfl | rfl <;> norm_num
        apply hp; refine ⟨hpI, ?_⟩
        dsimp only [xbad]; rw [Set.mem_singleton_iff, eq_div_iff hs0_ne]; linarith
    have hdiff_lim := ((hh_lim p).comp hρ_atTop).sub ht_fin
    have hev0 : ∀ᶠ n in atTop,
        relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n)) = 0 := by
      filter_upwards [(tendsto_order.mp hdiff_lim).2 0 (sub_neg.mpr hlt),
        Filter.tendsto_atTop.mp hv_top' 1] with n hdp hv1
      change relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) - tseq (ρ n) < 0 at hdp
      have hv0 : 0 < v₁ (ρ n) := by linarith
      have hc : c₁ (ρ n) = -v₁ (ρ n) * tseq (ρ n) := by dsimp only [tseq]; field_simp [hv0.ne']
      rw [hc]; exact relu_of_nonpos (by nlinarith)
    exact tendsto_const_nhds.congr' (hev0.mono fun n hn => hn.symm)

/-- Subcase 3B(iii): `v₁ → vstar ∈ ℝ`. -/
private lemma k1_m2_v_fin_contra {S s0 βstar vstar B : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hB : 0 ≤ B) (hBm : B < min (v S) ((1 - S) ^ 2 / 3))
    {a β v₁ c₁ : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 βstar))
    (hbd1 : ∀ n, ∫ p : ℝ × ℝ,
      (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ B)
    (hv_fin : Tendsto v₁ atTop (𝓝 vstar)) : False := by
  have := isProbabilityMeasure_sparseUnif hS0.le hS1.le
  let h0 : ℝ → ℝ := fun t => relu (s0 * t + βstar)
  have hBv : B < v S := lt_of_lt_of_le hBm (min_le_left _ _)
  have hh_lim : ∀ p : ℝ × ℝ, Tendsto (fun n => relu (s0 * p.1 + a n * p.2 + β n)) atTop (𝓝 (h0 p.1)) := by
    intro p
    have h1 : Tendsto (fun n => a n * p.2) atTop (𝓝 0) := by simpa using ha.mul_const p.2
    exact (continuous_relu.tendsto _).comp (by simpa using (tendsto_const_nhds.add h1).add hβ)
  obtain ⟨ρ, hρ_mono, hc_lim⟩ := exists_subseq_tendsto_real_or_inf c₁
  have hρ_atTop : Tendsto ρ atTop atTop := hρ_mono.tendsto_atTop
  have hv_fin' : Tendsto (fun n => v₁ (ρ n)) atTop (𝓝 vstar) := hv_fin.comp hρ_atTop
  have hbd1' : ∀ n, ∫ p : ℝ × ℝ,
      (p.2 - relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n))) ^ 2
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ B := fun n => hbd1 (ρ n)
  rcases hc_lim with hc_bot | hc_top | ⟨cstar, hc_fin⟩
  · apply k1_m2_dep_x0_contra hS0.le hS1.le hB hBv hbd1' (ψ := fun _ => 0)
      measurable_const (fun _ => le_rfl) ⟨0, fun _ _ => le_rfl⟩
    refine Filter.Eventually.of_forall fun p => ?_
    have hprod := hv_fin'.mul ((hh_lim p).comp hρ_atTop)
    have hev0 : ∀ᶠ n in atTop,
        relu (v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) + c₁ (ρ n)) = 0 := by
      filter_upwards [(tendsto_order.mp hprod).2 (vstar * h0 p.1 + 1) (by linarith),
        Filter.tendsto_atBot.mp hc_bot (-(vstar * h0 p.1 + 1))] with n h1 h2
      change v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) < vstar * h0 p.1 + 1 at h1
      change c₁ (ρ n) ≤ -(vstar * h0 p.1 + 1) at h2
      exact relu_of_nonpos (by linarith)
    exact tendsto_const_nhds.congr' (hev0.mono fun n hn => hn.symm)
  · apply k1_m2_coord1_blowup_contra hS0.le hS1.le hB hbd1'
      (measurableSet_Ioo.prod measurableSet_Icc)
      (by rw [Measure.prod_prod, sparseUnif_Ioo_zero_one, sparseUnif_Icc_eq_one hS0.le hS1.le, mul_one]
          exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hS1)).ne')
      (fun p hp => hp.2.2)
    intro p _
    have hprod := hv_fin'.mul ((hh_lim p).comp hρ_atTop)
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [(tendsto_order.mp hprod).1 (vstar * h0 p.1 - 1) (by linarith),
      Filter.tendsto_atTop.mp hc_top (M - (vstar * h0 p.1 - 1))] with n h1 h2
    change vstar * h0 p.1 - 1 < v₁ (ρ n) * relu (s0 * p.1 + a (ρ n) * p.2 + β (ρ n)) at h1
    change M - (vstar * h0 p.1 - 1) ≤ c₁ (ρ n) at h2
    linarith
  · let ψ : ℝ → ℝ := fun x => relu (vstar * h0 x + cstar)
    have hψ_cont : Continuous ψ :=
      continuous_relu.comp ((continuous_const.mul
        (continuous_relu.comp ((continuous_const.mul continuous_id).add continuous_const))).add continuous_const)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont.continuousOn
    apply k1_m2_dep_x0_contra hS0.le hS1.le hB hBv hbd1' (ψ := ψ) hψ_cont.measurable
      (fun _ => relu_nonneg _)
      ⟨C, fun x hx => le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC x hx)⟩
    refine Filter.Eventually.of_forall fun p => ?_
    exact (continuous_relu.tendsto _).comp ((hv_fin'.mul ((hh_lim p).comp hρ_atTop)).add hc_fin)

/-- Combining Subcases 3A and 3B for any finite limit `β → βstar ∈ ℝ`. -/
private lemma k1_m2_finite_β_contra {S s0 βstar B : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hs0 : s0 = 1 ∨ s0 = -1) (hB : 0 ≤ B) (hBm : B < min (v S) ((1 - S) ^ 2 / 3))
    {a β v₀ c₀ v₁ c₁ : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 βstar))
    (hbd : ∀ n, ∫ p : ℝ × ℝ,
      ((p.1 - relu (v₀ n * relu (s0 * p.1 + a n * p.2 + β n) + c₀ n)) ^ 2 +
       (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2)
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ B) : False := by
  by_cases h3A : ∀ t : ℝ, 0 < t → t ≤ 1 → s0 * t + βstar ≤ 0
  · exact k1_m2_reg2_contra hS0 hS1 hs0 hB hBm ha hβ hbd h3A
  · push Not at h3A
    obtain ⟨tpos, ht0, ht1, htgt⟩ := h3A
    have hbd1 : ∀ n, ∫ p : ℝ × ℝ,
        (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2
          ∂((sparseUnif S).prod (sparseUnif S)) ≤ B := by
      intro n
      calc ∫ p : ℝ × ℝ, (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2
            ∂((sparseUnif S).prod (sparseUnif S))
          ≤ ∫ p : ℝ × ℝ,
              ((p.1 - relu (v₀ n * relu (s0 * p.1 + a n * p.2 + β n) + c₀ n)) ^ 2 +
               (p.2 - relu (v₁ n * relu (s0 * p.1 + a n * p.2 + β n) + c₁ n)) ^ 2)
              ∂((sparseUnif S).prod (sparseUnif S)) :=
            integral_mono
              (integrable_prod_sparseUnif_of_continuous hS0.le hS1.le
                (continuous_k1_coord_sq s0 (a n) (β n) (v₁ n) (c₁ n)))
              (integrable_prod_sparseUnif_of_continuous hS0.le hS1.le
                (continuous_k1_pair_sq s0 (a n) (β n) (v₀ n) (c₀ n) (v₁ n) (c₁ n)))
              (fun p => by linarith [sq_nonneg (p.1 - relu (v₀ n * relu (s0 * p.1 + a n * p.2 + β n) + c₀ n))])
        _ ≤ B := hbd n
    obtain ⟨ρ1, hρ1_mono, hv1_lim⟩ := exists_subseq_tendsto_real_or_inf v₁
    have hρ1_atTop : Tendsto ρ1 atTop atTop := hρ1_mono.tendsto_atTop
    have ha1 := ha.comp hρ1_atTop
    have hβ1 := hβ.comp hρ1_atTop
    have hbd1' := fun n => hbd1 (ρ1 n)
    rcases hv1_lim with hv_bot | hv_top | ⟨vstar, hv_fin⟩
    · exact k1_m2_v_neg_inf_contra hS0 hS1 hs0 hB hBm ha1 hβ1 hbd1' ⟨tpos, ⟨ht0, ht1⟩, htgt⟩ hv_bot
    · exact k1_m2_v_pos_inf_contra hS0 hS1 hs0 hB hBm ha1 hβ1 hbd1' ⟨tpos, ⟨ht0, ht1⟩, htgt⟩ hv_top
    · exact k1_m2_v_fin_contra hS0 hS1 hB hBm ha1 hβ1 hbd1' hv_fin

/-- Core lower bound for `(m, k) = (2, 1)`:
any sequence `θ_n` with `M(θ_n) → 1` satisfies `liminf L'_{2,1,S}(θ_n) ≥ min(v(S), (1 - S)^2 / 3)`. -/
lemma k1_m2_lower_bound_limit {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ θ : Params 2 1, 1 - δ₀ ≤ monoIndex θ →
      min (v S) ((1 - S) ^ 2 / 3) - η ≤ loss 2 1 S θ := by
  by_contra hcontra
  push Not at hcontra
  have hseq : ∀ n : ℕ, ∃ θ : Params 2 1,
      1 - 1 / ((n : ℝ) + 2) ≤ monoIndex θ ∧ loss 2 1 S θ < min (v S) ((1 - S) ^ 2 / 3) - η :=
    fun n => hcontra (1 / ((n : ℝ) + 2)) (by positivity)
  choose θ hM hL using hseq
  let m₀ : ℝ := min (v S) ((1 - S) ^ 2 / 3)
  have hB : 0 ≤ m₀ - η := by linarith [loss_nonneg S (θ 0), hL 0]
  have hBm : m₀ - η < min (v S) ((1 - S) ^ 2 / 3) := by dsimp only [m₀]; linarith
  -- Swapping coordinates 0 and 1 preserves `loss 2 1 S`.
  let swapP : Params 2 1 → Params 2 1 := fun p =>
    (fun j i => p.W j (1 - i), p.β, fun i j => p.V (1 - i) j, fun i => p.c (1 - i))
  have hswap_loss : ∀ p : Params 2 1, loss 2 1 S (swapP p) = loss 2 1 S p := by
    intro p
    have := isProbabilityMeasure_sparseUnif hS0.le hS1.le
    let e : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin 2 => sparseUnif S) e
    unfold loss dataLaw
    rw [← hmp.integral_comp' (fun x : Fin 2 → ℝ => ∑ i : Fin 2, (x i - net p x i) ^ 2)]
    congr 1; ext x
    have h0 : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e x 0 = x 1 := by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
    have h1 : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e x 1 = x 0 := by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
    have hhid : hidden (swapP p) x 0 = hidden p (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) 0 := by
      unfold hidden swapP Params.W Params.β; dsimp only
      congr 1; congr 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1, add_comm]; rfl
    have hn0 : net (swapP p) x 0 = net p (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e x) 1 := by
      unfold net; rw [Fin.sum_univ_one, Fin.sum_univ_one, hhid]; rfl
    have hn1 : net (swapP p) x 1 = net p (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e x) 0 := by
      unfold net; rw [Fin.sum_univ_one, Fin.sum_univ_one, hhid]; rfl
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1, hn0, hn1, add_comm]
  have hrow_nz : ∀ n, rowNormSq (θ n).W 0 ≠ 0 := by
    intro n h0
    have hM1 : monoIndex (θ n) = 1 := by
      rw [monoIndex_eq_one_iff]; intro j hj; fin_cases j; exact (hj h0).elim
    have hge := mono_lower_bound (by norm_num : 1 ≤ 2) hS0.le hS1.le (θ n) hM1
    have h1 : ((2 : ℕ) - (1 : ℕ) : ℝ) * v S = v S := by norm_num
    rw [h1] at hge
    linarith [hL n, min_le_left (v S) ((1 - S) ^ 2 / 3)]
  have hnorm_step : ∀ n : ℕ, ∃ (s a β v₀ c₀ v₁ c₁ : ℝ),
      (s = 1 ∨ s = -1) ∧ a ^ 2 ≤ 1 / ((n : ℝ) + 1) ∧
      ∫ p : ℝ × ℝ,
        ((p.1 - relu (v₀ * relu (s * p.1 + a * p.2 + β) + c₀)) ^ 2 +
         (p.2 - relu (v₁ * relu (s * p.1 + a * p.2 + β) + c₁)) ^ 2)
        ∂((sparseUnif S).prod (sparseUnif S)) ≤ m₀ - η := by
    intro n
    let q : Params 2 1 := if ((θ n).W 0 1) ^ 2 ≤ ((θ n).W 0 0) ^ 2 then θ n else swapP (θ n)
    have hq_loss : loss 2 1 S q < m₀ - η := by
      dsimp only [q]; split_ifs
      · exact hL n
      · rw [hswap_loss]; exact hL n
    have hq_dom : (q.W 0 1) ^ 2 ≤ (q.W 0 0) ^ 2 := by
      dsimp only [q]; split_ifs with h
      · exact h
      · push Not at h; simp [swapP, Params.W]; exact h.le
    have hq_nz : rowNormSq q.W 0 ≠ 0 := by
      dsimp only [q]; split_ifs
      · exact hrow_nz n
      · unfold rowNormSq swapP Params.W; dsimp only
        rw [Fin.sum_univ_two, add_comm]
        have hne := hrow_nz n; unfold rowNormSq at hne; rw [Fin.sum_univ_two] at hne
        exact fun h => hne (by simpa [Params.W] using h)
    have hq_w0_ne : q.W 0 0 ≠ 0 := by
      intro h0
      have h1 : q.W 0 1 = 0 := by nlinarith [hq_dom, sq_nonneg (q.W 0 1)]
      apply hq_nz; unfold rowNormSq; rw [Fin.sum_univ_two, h0, h1]; norm_num
    have hq_align : 1 - 1 / ((n : ℝ) + 2) ≤ (q.W 0 0) ^ 2 / ((q.W 0 0) ^ 2 + (q.W 0 1) ^ 2) := by
      have hle1 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have hA := (le_monoIndex_iff (θ n) hle1).mp (hM n) 0 (hrow_nz n)
      unfold rowAlign at hA; rw [if_neg (hrow_nz n)] at hA
      have hmax_eq : rowMaxSq (θ n).W 0 = (q.W 0 0) ^ 2 := by
        unfold rowMaxSq
        have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
        rw [dif_pos hne]
        have hsup : (Finset.univ : Finset (Fin 2)).sup' hne (fun i => ((θ n).W 0 i) ^ 2) =
            max (((θ n).W 0 0) ^ 2) (((θ n).W 0 1) ^ 2) := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff]; intro i _; fin_cases i
            · exact le_max_left _ _
            · exact le_max_right _ _
          · exact max_le
              (Finset.le_sup' (f := fun i : Fin 2 => ((θ n).W 0 i) ^ 2) (Finset.mem_univ 0))
              (Finset.le_sup' (f := fun i : Fin 2 => ((θ n).W 0 i) ^ 2) (Finset.mem_univ 1))
        rw [hsup]; dsimp only [q]; split_ifs with h
        · exact max_eq_left h
        · push Not at h
          rw [max_eq_right h.le]; rfl
      have hnorm_eq : rowNormSq (θ n).W 0 = (q.W 0 0) ^ 2 + (q.W 0 1) ^ 2 := by
        unfold rowNormSq; rw [Fin.sum_univ_two]; dsimp only [q]; split_ifs
        · rfl
        · simp [swapP, Params.W]; ring
      rwa [hmax_eq, hnorm_eq] at hA
    let lam : ℝ := |q.W 0 0|
    have hlam : 0 < lam := abs_pos.mpr hq_w0_ne
    let s : ℝ := q.W 0 0 / lam
    let a : ℝ := q.W 0 1 / lam
    have hs : s = 1 ∨ s = -1 := by
      dsimp only [s, lam]
      rcases lt_or_gt_of_ne hq_w0_ne with hneg | hpos
      · right; rw [abs_of_neg hneg]; field_simp [hneg.ne]
      · left; rw [abs_of_pos hpos]; exact div_self hpos.ne'
    have ha_sq : a ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
      have hden : 0 < (q.W 0 0) ^ 2 + (q.W 0 1) ^ 2 := by
        linarith [sq_pos_of_ne_zero hq_w0_ne, sq_nonneg (q.W 0 1)]
      rw [le_div_iff₀ hden] at hq_align
      have hn2 : 0 < (n : ℝ) + 2 := by positivity
      have h1 : (1 - 1 / ((n : ℝ) + 2)) * ((n : ℝ) + 2) = (n : ℝ) + 1 := by field_simp [hn2.ne']; ring
      have h2 := mul_le_mul_of_nonneg_right hq_align hn2.le
      have h3 : ((q.W 0 0) ^ 2 + (q.W 0 1) ^ 2) * ((n : ℝ) + 1) ≤ (q.W 0 0) ^ 2 * ((n : ℝ) + 2) := by
        calc ((q.W 0 0) ^ 2 + (q.W 0 1) ^ 2) * ((n : ℝ) + 1)
            = (1 - 1 / ((n : ℝ) + 2)) * ((q.W 0 0) ^ 2 + (q.W 0 1) ^ 2) * ((n : ℝ) + 2) := by rw [← h1]; ring
          _ ≤ (q.W 0 0) ^ 2 * ((n : ℝ) + 2) := h2
      have hlam_sq : lam ^ 2 = (q.W 0 0) ^ 2 := sq_abs _
      dsimp only [a]
      rw [div_pow, hlam_sq, div_le_div_iff₀ (sq_pos_of_ne_zero hq_w0_ne) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith
    refine ⟨s, a, q.β 0 / lam, q.V 0 0 * lam, q.c 0, q.V 1 0 * lam, q.c 1, hs, ha_sq, ?_⟩
    have hloss_eq : loss 2 1 S q =
        ∫ p : ℝ × ℝ,
          ((p.1 - relu ((q.V 0 0 * lam) * relu (s * p.1 + a * p.2 + q.β 0 / lam) + q.c 0)) ^ 2 +
           (p.2 - relu ((q.V 1 0 * lam) * relu (s * p.1 + a * p.2 + q.β 0 / lam) + q.c 1)) ^ 2)
          ∂((sparseUnif S).prod (sparseUnif S)) := by
      unfold loss
      have hfun : (fun x : Fin 2 → ℝ => ∑ i : Fin 2, (x i - net q x i) ^ 2) = fun x =>
          (x 0 - relu ((q.V 0 0 * lam) * relu (s * x 0 + a * x 1 + q.β 0 / lam) + q.c 0)) ^ 2 +
          (x 1 - relu ((q.V 1 0 * lam) * relu (s * x 0 + a * x 1 + q.β 0 / lam) + q.c 1)) ^ 2 := by
        ext x
        have hhid : hidden q x 0 = lam * relu (s * x 0 + a * x 1 + q.β 0 / lam) := by
          unfold hidden; rw [Fin.sum_univ_two]
          have hlin : q.W 0 0 * x 0 + q.W 0 1 * x 1 + q.β 0 = lam * (s * x 0 + a * x 1 + q.β 0 / lam) := by
            simp only [s, a]; field_simp [hlam.ne']
          rw [hlin]; unfold relu; rw [mul_max_of_nonneg _ _ hlam.le, mul_zero]
        rw [Fin.sum_univ_two]
        unfold net; rw [Fin.sum_univ_one, Fin.sum_univ_one, hhid]
        congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> ring
      rw [hfun]
      exact integral_dataLaw_two_coords hS0.le hS1.le (by decide : (0 : Fin 2) ≠ 1)
        (f := fun x y =>
          (x - relu ((q.V 0 0 * lam) * relu (s * x + a * y + q.β 0 / lam) + q.c 0)) ^ 2 +
          (y - relu ((q.V 1 0 * lam) * relu (s * x + a * y + q.β 0 / lam) + q.c 1)) ^ 2)
        (continuous_k1_pair_sq s a (q.β 0 / lam) (q.V 0 0 * lam) (q.c 0) (q.V 1 0 * lam) (q.c 1))
    linarith
  choose s a β v₀ c₀ v₁ c₁ hs ha hloss_p using hnorm_step
  have hex_mono : ∀ (t : Set ℕ), t.Infinite → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, ψ n ∈ t := by
    intro t ht
    let next : ℕ → ℕ := fun k => Classical.choose (ht.exists_gt k)
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose ht.nonempty) (fun _ prev => next prev)
    have hmem : ∀ n, ψ n ∈ t := by
      intro n; cases n with
      | zero => exact Classical.choose_spec ht.nonempty
      | succ k => exact (Classical.choose_spec (ht.exists_gt (ψ k))).1
    have hlt : ∀ n, ψ n < ψ (n + 1) := fun n => (Classical.choose_spec (ht.exists_gt (ψ n))).2
    exact ⟨ψ, strictMono_nat_of_lt_succ hlt, hmem⟩
  have hsign_sub : ∃ (s0 : ℝ) (ψ : ℕ → ℕ), (s0 = 1 ∨ s0 = -1) ∧ StrictMono ψ ∧ ∀ n, s (ψ n) = s0 := by
    by_cases hinf : {n : ℕ | s n = 1}.Infinite
    · obtain ⟨ψ, hm, hmem⟩ := hex_mono _ hinf
      exact ⟨1, ψ, Or.inl rfl, hm, hmem⟩
    · rw [Set.not_infinite] at hinf
      have hinf2 : {n : ℕ | s n = -1}.Infinite := by
        intro hfin2
        have huniv : ({n : ℕ | s n = 1} ∪ {n : ℕ | s n = -1}) = Set.univ := by ext n; simp [hs n]
        exact Set.infinite_univ (huniv ▸ hinf.union hfin2)
      obtain ⟨ψ, hm, hmem⟩ := hex_mono _ hinf2
      exact ⟨-1, ψ, Or.inr rfl, hm, hmem⟩
  obtain ⟨s0, ψ0, hs0, hψ0_mono, hs_const⟩ := hsign_sub
  obtain ⟨ψ1, hψ1_mono, hβ_cases⟩ := exists_subseq_tendsto_real_or_inf (β ∘ ψ0)
  let φ := ψ0 ∘ ψ1
  have hφ_mono : StrictMono φ := hψ0_mono.comp hψ1_mono
  have ha_zero : Tendsto (a ∘ φ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h1 : (N : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (le_trans hn (hφ_mono.id_le n))
    have h2 : 1 / ((φ n : ℝ) + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (φ n : ℝ) + 1)]
      have h3 : 1 < ε ^ 2 * (N : ℝ) := by rwa [div_lt_iff₀ (sq_pos_of_pos hε), mul_comm] at hN
      nlinarith [sq_pos_of_pos hε]
    have h4 : |a (φ n)| < |ε| := sq_lt_sq.mp (lt_of_le_of_lt (ha (φ n)) h2)
    rwa [abs_of_pos hε] at h4
  have hloss_φ : ∀ n, ∫ p : ℝ × ℝ,
      ((p.1 - relu (v₀ (φ n) * relu (s0 * p.1 + a (φ n) * p.2 + β (φ n)) + c₀ (φ n))) ^ 2 +
       (p.2 - relu (v₁ (φ n) * relu (s0 * p.1 + a (φ n) * p.2 + β (φ n)) + c₁ (φ n))) ^ 2)
      ∂((sparseUnif S).prod (sparseUnif S)) ≤ m₀ - η := by
    intro n
    have hp := hloss_p (φ n)
    have hseq : s (φ n) = s0 := hs_const (ψ1 n)
    rwa [hseq] at hp
  have := isProbabilityMeasure_sparseUnif hS0.le hS1.le
  let μ₂ := (sparseUnif S).prod (sparseUnif S)
  rcases hβ_cases with hβ_bot | hβ_top | ⟨βstar, hβ_fin⟩
  · have ha_bd : ∀ᶠ n in atTop, |a (φ n)| ≤ 1 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_zero 1 zero_lt_one
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have h := hN n hn; rw [Real.dist_eq, sub_zero] at h; exact h.le⟩
    obtain ⟨n, hna, hnβ⟩ := (ha_bd.and (Filter.tendsto_atBot.mp hβ_bot (-3))).exists
    change β (φ n) ≤ -3 at hnβ
    have hbd := hloss_φ n
    have hzero : ∀ᵐ p : ℝ × ℝ ∂μ₂, relu (s0 * p.1 + a (φ n) * p.2 + β (φ n)) = 0 := by
      have h1 : ∀ᵐ p ∂μ₂, p.1 ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_sparseUnif
      have h2 : ∀ᵐ p ∂μ₂, p.2 ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_sparseUnif
      filter_upwards [h1, h2] with p hp1 hp2
      apply relu_of_nonpos
      have hs1 : s0 * p.1 ≤ 1 := by rcases hs0 with rfl | rfl <;> linarith [hp1.1, hp1.2]
      have ha1 : a (φ n) * p.2 ≤ 1 := by have := (abs_le.mp hna).2; nlinarith [hp2.1, hp2.2]
      linarith
    have heq : ∫ p : ℝ × ℝ,
        ((p.1 - relu (v₀ (φ n) * relu (s0 * p.1 + a (φ n) * p.2 + β (φ n)) + c₀ (φ n))) ^ 2 +
         (p.2 - relu (v₁ (φ n) * relu (s0 * p.1 + a (φ n) * p.2 + β (φ n)) + c₁ (φ n))) ^ 2) ∂μ₂ =
        ∫ p : ℝ × ℝ, ((p.1 - relu (c₀ (φ n))) ^ 2 + (p.2 - relu (c₁ (φ n))) ^ 2) ∂μ₂ := by
      apply integral_congr_ae
      filter_upwards [hzero] with p hp; rw [hp, mul_zero, zero_add, mul_zero, zero_add]
    rw [heq] at hbd
    have hc0_int : Integrable (fun p : ℝ × ℝ => (p.1 - relu (c₀ (φ n))) ^ 2) μ₂ :=
      integrable_prod_sparseUnif_of_continuous hS0.le hS1.le ((continuous_fst.sub continuous_const).pow 2)
    have hc1_int : Integrable (fun p : ℝ × ℝ => (p.2 - relu (c₁ (φ n))) ^ 2) μ₂ :=
      integrable_prod_sparseUnif_of_continuous hS0.le hS1.le ((continuous_snd.sub continuous_const).pow 2)
    rw [integral_add hc0_int hc1_int] at hbd
    have h1 : v S ≤ ∫ p : ℝ × ℝ, (p.1 - relu (c₀ (φ n))) ^ 2 ∂μ₂ := by
      rw [integral_prod (f := fun p : ℝ × ℝ => (p.1 - relu (c₀ (φ n))) ^ 2) hc0_int]
      simp only [integral_const, probReal_univ, one_smul]; exact sparseUnif_sq_sub_ge hS0.le hS1.le _
    have h2 : v S ≤ ∫ p : ℝ × ℝ, (p.2 - relu (c₁ (φ n))) ^ 2 ∂μ₂ := by
      rw [integral_prod_symm (f := fun p : ℝ × ℝ => (p.2 - relu (c₁ (φ n))) ^ 2) hc1_int]
      simp only [integral_const, probReal_univ, one_smul]; exact sparseUnif_sq_sub_ge hS0.le hS1.le _
    linarith [v_pos hS0 hS1, min_le_left (v S) ((1 - S) ^ 2 / 3)]
  · have ha_bd : ∀ᶠ n in atTop, |a (φ n)| ≤ 1 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_zero 1 zero_lt_one
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        have h := hN n hn; rw [Real.dist_eq, sub_zero] at h; exact h.le⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ha_bd.and (Filter.tendsto_atTop.mp hβ_top 3))
    apply k1_m2_finite_β_contra hS0 hS1 hs0 hB hBm
      (a := fun n => a (φ (n + N))) (β := fun _ => 2)
      (v₀ := fun n => v₀ (φ (n + N))) (c₀ := fun n => c₀ (φ (n + N)) + v₀ (φ (n + N)) * (β (φ (n + N)) - 2))
      (v₁ := fun n => v₁ (φ (n + N))) (c₁ := fun n => c₁ (φ (n + N)) + v₁ (φ (n + N)) * (β (φ (n + N)) - 2))
      (βstar := 2) (ha_zero.comp (tendsto_add_atTop_nat N)) tendsto_const_nhds
    intro n
    have hNA := (hN (n + N) (Nat.le_add_left N n)).1
    have hNβ : 3 ≤ β (φ (n + N)) := (hN (n + N) (Nat.le_add_left N n)).2
    have hcongr : ∀ᵐ p : ℝ × ℝ ∂μ₂,
        (p.1 - relu (v₀ (φ (n + N)) * relu (s0 * p.1 + a (φ (n + N)) * p.2 + 2) +
            (c₀ (φ (n + N)) + v₀ (φ (n + N)) * (β (φ (n + N)) - 2)))) ^ 2 +
        (p.2 - relu (v₁ (φ (n + N)) * relu (s0 * p.1 + a (φ (n + N)) * p.2 + 2) +
            (c₁ (φ (n + N)) + v₁ (φ (n + N)) * (β (φ (n + N)) - 2)))) ^ 2 =
        (p.1 - relu (v₀ (φ (n + N)) * relu (s0 * p.1 + a (φ (n + N)) * p.2 + β (φ (n + N))) + c₀ (φ (n + N)))) ^ 2 +
        (p.2 - relu (v₁ (φ (n + N)) * relu (s0 * p.1 + a (φ (n + N)) * p.2 + β (φ (n + N))) + c₁ (φ (n + N)))) ^ 2 := by
      have h1 : ∀ᵐ p ∂μ₂, p.1 ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_sparseUnif
      have h2 : ∀ᵐ p ∂μ₂, p.2 ∈ Icc (0 : ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_sparseUnif
      filter_upwards [h1, h2] with p hp1 hp2
      have hs1 : -1 ≤ s0 * p.1 := by rcases hs0 with rfl | rfl <;> linarith [hp1.1, hp1.2]
      have ha1 : -1 ≤ a (φ (n + N)) * p.2 := by have := (abs_le.mp hNA).1; nlinarith [hp2.1, hp2.2]
      rw [relu_of_nonneg (by linarith : 0 ≤ s0 * p.1 + a (φ (n + N)) * p.2 + 2),
          relu_of_nonneg (by linarith : 0 ≤ s0 * p.1 + a (φ (n + N)) * p.2 + β (φ (n + N)))]
      congr 1 <;> congr 1 <;> congr 1 <;> congr 1 <;> ring
    rw [integral_congr_ae hcongr]; exact hloss_φ (n + N)
  · exact k1_m2_finite_β_contra hS0 hS1 hs0 hB hBm ha_zero hβ_fin hloss_φ

/-- Theorem 2(b): Exact right-hand limit at `k = 1, m = 2` for EVERY `S ∈ (0, 1)`:
`lim_{δ ↓ 0} P'_{2, 1, S}(δ) = min(v(S), (1 - S)^2 / 3)`. -/
theorem k1_m2_right_limit_exact {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    Tendsto (frontier 2 1 S) (𝓝[>] 0) (𝓝 (min (v S) ((1 - S) ^ 2 / 3))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hlow⟩ := k1_m2_lower_bound_limit hS0 hS1 (half_pos hε)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_dist => ?_⟩
  have hδp : 0 < δ := hδ_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hδp] at hδ_dist
  rw [Real.dist_eq]
  have hup1 : frontier 2 1 S δ ≤ v S := by
    have hlt := strict_improvement_all_pos (m := 2) (k := 1) le_rfl (by omega) hS0 hS1 hδp
    rw [frontier_zero_eq (by omega) hS0.le hS1.le] at hlt
    have : ((2 : ℕ) - (1 : ℕ) : ℝ) * v S = v S := by norm_num
    linarith
  have hup2 : frontier 2 1 S δ ≤ (1 - S) ^ 2 / 3 := by
    have h := k1_high_sparsity_upper (m := 2) le_rfl hS0 hS1 hδp
    simpa using h
  have hup : frontier 2 1 S δ ≤ min (v S) ((1 - S) ^ 2 / 3) := le_min hup1 hup2
  have hlo : min (v S) ((1 - S) ^ 2 / 3) - ε / 2 ≤ frontier 2 1 S δ := by
    unfold frontier
    apply le_csInf
    · refine ⟨_, monoBaseline 2 1 S, ?_, rfl⟩
      rw [monoIndex_monoBaseline (by omega) S]; linarith
    · rintro L ⟨θ, hM, rfl⟩
      exact hlow θ (by linarith)
  rw [abs_lt]
  constructor <;> linarith

/-- Corollary 2(c): Sharp `S = 3/7` continuity/discontinuity dichotomy for `(m, k) = (2, 1)`. -/
theorem k1_m2_phase_transition {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    (S ≤ 3 / 7 → Tendsto (frontier 2 1 S) (𝓝[>] 0) (𝓝 (frontier 2 1 S 0))) ∧
    (3 / 7 < S → Tendsto (frontier 2 1 S) (𝓝[>] 0) (𝓝 (frontier 2 1 S 0 - (1 - S) * (7 * S - 3) / 12))) := by
  have h0 : frontier 2 1 S 0 = v S := by
    rw [frontier_zero_eq (by omega) hS0.le hS1.le]; norm_num
  have hlim := k1_m2_right_limit_exact hS0 hS1
  constructor
  · intro hle
    have hmin : min (v S) ((1 - S) ^ 2 / 3) = v S := by
      apply min_eq_left; unfold v; nlinarith
    rwa [h0, ← hmin]
  · intro hgt
    have hmin : min (v S) ((1 - S) ^ 2 / 3) = (1 - S) ^ 2 / 3 := by
      apply min_eq_right; unfold v; nlinarith
    have heq : (1 - S) ^ 2 / 3 = v S - (1 - S) * (7 * S - 3) / 12 := by unfold v; ring
    rwa [h0, ← heq, ← hmin]


/-! ## Section 5: Theorem 3 — Shared-Anchor Subspace Collapse & Multi-Pair Right Discontinuity (`k ≥ 2`) -/

/-- Shared-anchor network embedding ANY linear-encoder affine-ReLU-decoder bottleneck
`(A, B, d)` on `(m - 1, k - 1)` into `Params m k` with alignment `≥ 1 - δ` for every `δ > 0`. -/
def sharedAnchorNet {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (δ : ℝ)
    (A : Fin (k - 1) → Fin (m - 1) → ℝ)
    (B : Fin (m - 1) → Fin (k - 1) → ℝ)
    (d : Fin (m - 1) → ℝ) : Params m k :=
  let MA : ℝ := 1 + ∑ j : Fin (k - 1), ∑ r : Fin (m - 1), (A j r) ^ 2
  let ε : ℝ := Real.sqrt (min δ 1 / (2 * MA))
  let bias : ℝ := 1 + ε * ∑ j : Fin (k - 1), ∑ r : Fin (m - 1), |A j r|
  ( fun j i =>
      if h0 : (j : ℕ) = 0 then
        if (i : ℕ) = 0 then 1 else 0
      else
        if hi0 : (i : ℕ) = 0 then 1
        else ε * A ⟨j.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩
  , fun _ => bias
  , fun i j =>
      if hi0 : (i : ℕ) = 0 then
        if (j : ℕ) = 0 then 1 else 0
      else
        if hj0 : (j : ℕ) = 0 then
          -(1 / ε) * ∑ t : Fin (k - 1), B ⟨i.val - 1, by omega⟩ t
        else
          (1 / ε) * B ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
  , fun i =>
      if hi0 : (i : ℕ) = 0 then -bias
      else d ⟨i.val - 1, by omega⟩ )

/-- Exact alignment bound for `sharedAnchorNet`: `1 - δ ≤ M(θ)` for every `δ > 0`. -/
lemma monoIndex_sharedAnchorNet_ge {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m)
    {δ : ℝ} (hδ0 : 0 < δ)
    (A : Fin (k - 1) → Fin (m - 1) → ℝ)
    (B : Fin (m - 1) → Fin (k - 1) → ℝ)
    (d : Fin (m - 1) → ℝ) :
    1 - δ ≤ monoIndex (sharedAnchorNet hk2 hkm δ A B d) := by
  let θ := sharedAnchorNet hk2 hkm δ A B d
  let MA : ℝ := 1 + ∑ j : Fin (k - 1), ∑ r : Fin (m - 1), (A j r) ^ 2
  let ε : ℝ := Real.sqrt (min δ 1 / (2 * MA))
  have hMA_ge : 1 ≤ MA := by
    dsimp only [MA]
    have : 0 ≤ ∑ j : Fin (k - 1), ∑ r : Fin (m - 1), (A j r) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hMA_pos : 0 < MA := by linarith
  have hmin_pos : 0 < min δ 1 := lt_min hδ0 zero_lt_one
  have hε_sq : ε ^ 2 = min δ 1 / (2 * MA) := Real.sq_sqrt (by positivity)
  rw [le_monoIndex_iff θ (by linarith)]
  intro j hj
  let i0 : Fin m := ⟨0, by omega⟩
  have hmax_ge : 1 ≤ rowMaxSq θ.W j := by
    unfold rowMaxSq
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ _⟩
    rw [dif_pos hne]
    have hle := Finset.le_sup' (f := fun i : Fin m => (θ.W j i) ^ 2) (Finset.mem_univ i0)
    have hval : (θ.W j i0) ^ 2 = 1 := by
      simp [θ, sharedAnchorNet, Params.W, i0]
    linarith
  have hnorm_pos : 0 < rowNormSq θ.W j := lt_of_le_of_ne (rowNormSq_nonneg θ.W j) (Ne.symm hj)
  unfold rowAlign; rw [if_neg hj]
  by_cases hj0 : (j : ℕ) = 0
  · have hnorm1 : rowNormSq θ.W j = 1 := by
      unfold rowNormSq
      rw [Finset.sum_eq_single i0]
      · dsimp only [θ, sharedAnchorNet, Params.W, i0]; simp [hj0]
      · intro i _ hi
        have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        dsimp only [θ, sharedAnchorNet, Params.W]; simp [hj0, hi0]
      · intro h; exact (h (Finset.mem_univ i0)).elim
    rw [hnorm1, div_one]; linarith
  · have hnorm_le : rowNormSq θ.W j ≤ 1 + min δ 1 / 2 := by
      unfold rowNormSq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hw0 : (θ.W j i0) ^ 2 = 1 := by
        dsimp only [θ, sharedAnchorNet, Params.W, i0]; simp [hj0]
      rw [hw0]
      let j' : Fin (k - 1) := ⟨j.val - 1, by omega⟩
      have hrest : ∑ i ∈ Finset.univ.erase i0, (θ.W j i) ^ 2 =
          ε ^ 2 * ∑ r : Fin (m - 1), (A j' r) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun (i : Fin m) (hi : i ∈ Finset.univ.erase i0) =>
            (⟨i.val - 1, by
              have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
              have hi0 : (i : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
              omega⟩ : Fin (m - 1))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha0 : (a : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          have hb0 : (b : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
          have hval : a.val - 1 = b.val - 1 := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨r.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro h; have := congrArg Fin.val h; simp [i0] at this
          · ext; simp
        · intro i hi
          have hi0 : (i : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          dsimp only [θ, sharedAnchorNet, Params.W, j']
          rw [dif_neg hj0, dif_neg hi0]; ring
      rw [hrest, hε_sq]
      have hrow_le_MA : ∑ r : Fin (m - 1), (A j' r) ^ 2 ≤ MA := by
        have h1 : ∑ r : Fin (m - 1), (A j' r) ^ 2 ≤
            ∑ jj : Fin (k - 1), ∑ r : Fin (m - 1), (A jj r) ^ 2 :=
          Finset.single_le_sum (f := fun jj => ∑ r : Fin (m - 1), (A jj r) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j')
        dsimp only [MA]; linarith
      have hprod : min δ 1 / (2 * MA) * ∑ r : Fin (m - 1), (A j' r) ^ 2 ≤ min δ 1 / 2 := by
        have h1 : min δ 1 / (2 * MA) * ∑ r : Fin (m - 1), (A j' r) ^ 2 ≤
            min δ 1 / (2 * MA) * MA :=
          mul_le_mul_of_nonneg_left hrow_le_MA (by positivity)
        have h2 : min δ 1 / (2 * MA) * MA = min δ 1 / 2 := by field_simp [hMA_pos.ne']
        linarith
      linarith
    calc 1 - δ
        ≤ 1 / (1 + min δ 1 / 2) := by
          rw [le_div_iff₀ (by linarith)]
          have h1 : min δ 1 ≤ δ := min_le_left _ _
          have h2 : min δ 1 ≤ 1 := min_le_right _ _
          nlinarith
      _ ≤ 1 / rowNormSq θ.W j := one_div_le_one_div_of_le hnorm_pos hnorm_le
      _ ≤ rowMaxSq θ.W j / rowNormSq θ.W j := div_le_div_of_nonneg_right hmax_ge hnorm_pos.le

/-- Theorem 3(a) (Shared-Anchor Subspace Collapse):
For EVERY `2 ≤ k < m`, EVERY `S ∈ [0, 1]`, EVERY `δ > 0`, and EVERY linear-encoder
affine-ReLU-decoder bottleneck `(A, B, d)` on `(m - 1, k - 1)`, `sharedAnchorNet`
satisfies `M(θ) ≥ 1 - δ` and attains the EXACT bottleneck loss on `(m - 1, k - 1)`! -/
theorem shared_anchor_subspace_collapse {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m)
    {S δ : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hδ0 : 0 < δ)
    (A : Fin (k - 1) → Fin (m - 1) → ℝ)
    (B : Fin (m - 1) → Fin (k - 1) → ℝ)
    (d : Fin (m - 1) → ℝ) :
    frontier m k S δ ≤
      ∫ y : Fin (m - 1) → ℝ,
        ∑ i : Fin (m - 1), (y i - relu (∑ j : Fin (k - 1), B i j * (∑ r : Fin (m - 1), A j r * y r) + d i)) ^ 2
        ∂(dataLaw (m - 1) S) := by
  let θ := sharedAnchorNet hk2 hkm δ A B d
  have hM := monoIndex_sharedAnchorNet_ge hk2 hkm hδ0 A B d
  have hfr : frontier m k S δ ≤ loss m k S θ := by
    apply csInf_le
    · exact ⟨0, by rintro L ⟨p, _, rfl⟩; exact loss_nonneg S p⟩
    · exact ⟨θ, hM, rfl⟩
  let MA : ℝ := 1 + ∑ j : Fin (k - 1), ∑ r : Fin (m - 1), (A j r) ^ 2
  let ε : ℝ := Real.sqrt (min δ 1 / (2 * MA))
  let bias : ℝ := 1 + ε * ∑ j : Fin (k - 1), ∑ r : Fin (m - 1), |A j r|
  have hMA_pos : 0 < MA := by
    dsimp only [MA]
    have : 0 ≤ ∑ j : Fin (k - 1), ∑ r : Fin (m - 1), (A j r) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos (lt_min hδ0 zero_lt_one) (by linarith))
  -- Exact evaluation of `hidden θ x j` on `unitCube m`
  let i0 : Fin m := ⟨0, by omega⟩
  let j0 : Fin k := ⟨0, by omega⟩
  have hhid : ∀ x ∈ unitCube m, ∀ j : Fin k,
      hidden θ x j =
        if hj0 : (j : ℕ) = 0 then x i0 + bias
        else x i0 + ε * (∑ r : Fin (m - 1), A ⟨j.val - 1, by omega⟩ r * x ⟨r.val + 1, by omega⟩) + bias := by
    intro x hx j
    unfold hidden
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    split_ifs with hj0
    · have h0 : θ.W j i0 = 1 := by dsimp only [θ, sharedAnchorNet, Params.W, i0]; simp [hj0]
      have hrest : ∑ r ∈ Finset.univ.erase i0, θ.W j r * x r = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        have hr0 : (r : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        dsimp only [θ, sharedAnchorNet, Params.W]; simp [hj0, hr0]
      rw [h0, one_mul, hrest, add_zero]
      have hbias_nn : 0 ≤ bias := by
        dsimp only [bias]
        have : 0 ≤ ∑ jj : Fin (k - 1), ∑ r : Fin (m - 1), |A jj r| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith
      exact relu_of_nonneg (add_nonneg (hx i0 (Set.mem_univ _)).1 hbias_nn)
    · have h0 : θ.W j i0 = 1 := by dsimp only [θ, sharedAnchorNet, Params.W, i0]; simp [hj0]
      let j' : Fin (k - 1) := ⟨j.val - 1, by omega⟩
      have hrest : ∑ r ∈ Finset.univ.erase i0, θ.W j r * x r =
          ε * ∑ r : Fin (m - 1), A j' r * x ⟨r.val + 1, by omega⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun (r : Fin m) (hr : r ∈ Finset.univ.erase i0) =>
            (⟨r.val - 1, by
              have hr0 : (r : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
              omega⟩ : Fin (m - 1))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha0 : (a : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
          have hb0 : (b : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
          have hval : a.val - 1 = b.val - 1 := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨r.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro h; have := congrArg Fin.val h; simp [i0] at this
          · ext; simp
        · intro r hr
          have hr0 : (r : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
          dsimp only [θ, sharedAnchorNet, Params.W, j']
          rw [dif_neg hj0, dif_neg hr0]
          have hidx : (⟨r.val - 1 + 1, by have := r.isLt; omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
          rw [hidx]; ring
      rw [h0, one_mul, hrest]
      have hnonneg : 0 ≤ x i0 + ε * ∑ r : Fin (m - 1), A j' r * x ⟨r.val + 1, by omega⟩ + bias := by
        have hsum_abs : |∑ r : Fin (m - 1), A j' r * x ⟨r.val + 1, by omega⟩| ≤
            ∑ jj : Fin (k - 1), ∑ r : Fin (m - 1), |A jj r| := by
          calc |∑ r : Fin (m - 1), A j' r * x ⟨r.val + 1, by omega⟩|
              ≤ ∑ r : Fin (m - 1), |A j' r * x ⟨r.val + 1, by omega⟩| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r : Fin (m - 1), |A j' r| := by
                apply Finset.sum_le_sum; intro r _
                rw [abs_mul, abs_of_nonneg (hx ⟨r.val + 1, by omega⟩ (Set.mem_univ _)).1]
                exact mul_le_of_le_one_right (abs_nonneg _) (hx ⟨r.val + 1, by omega⟩ (Set.mem_univ _)).2
            _ ≤ ∑ jj : Fin (k - 1), ∑ r : Fin (m - 1), |A jj r| :=
                Finset.single_le_sum (f := fun jj => ∑ r : Fin (m - 1), |A jj r|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j')
        have hneg : -(∑ jj : Fin (k - 1), ∑ r : Fin (m - 1), |A jj r|) ≤
            ∑ r : Fin (m - 1), A j' r * x ⟨r.val + 1, by omega⟩ := (abs_le.mp hsum_abs).1
        have hx0 := (hx i0 (Set.mem_univ _)).1
        dsimp only [bias]
        nlinarith
      exact relu_of_nonneg hnonneg
  -- Exact evaluation of `net θ x i` on `unitCube m`
  have hnet0 : ∀ x ∈ unitCube m, net θ x i0 = x i0 := by
    intro x hx
    unfold net
    rw [Finset.sum_eq_single j0]
    · rw [hhid x hx j0]; dsimp only [θ, sharedAnchorNet, Params.V, Params.c, i0, j0, bias, ε, MA]
      simp only [↓reduceDIte, ↓reduceIte, one_mul, add_neg_cancel_right]
      exact relu_of_nonneg (hx i0 (Set.mem_univ _)).1
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      dsimp only [θ, sharedAnchorNet, Params.V, i0]; simp [hj0]
    · intro h; exact (h (Finset.mem_univ j0)).elim
  have hnet_succ : ∀ x ∈ unitCube m, ∀ i : Fin (m - 1),
      net θ x ⟨i.val + 1, by omega⟩ =
        relu (∑ j : Fin (k - 1), B i j * (∑ r : Fin (m - 1), A j r * x ⟨r.val + 1, by omega⟩) + d i) := by
    intro x hx i
    let im : Fin m := ⟨i.val + 1, by omega⟩
    have him0 : (im : ℕ) ≠ 0 := by simp [im]
    unfold net
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have ht0 : θ.V im j0 * hidden θ x j0 =
        -(1 / ε) * (∑ t : Fin (k - 1), B i t) * (x i0 + bias) := by
      rw [hhid x hx j0]
      dsimp only [θ, sharedAnchorNet, Params.V, im, j0, ε, MA]
      rw [dif_neg (by simp : ¬ (i.val + 1 = 0)), dif_pos rfl, dif_pos rfl]
      simp only [Nat.add_sub_cancel, Fin.eta]
    have hrest : ∑ j ∈ Finset.univ.erase j0, θ.V im j * hidden θ x j =
        ∑ j : Fin (k - 1), (1 / ε) * B i j *
          (x i0 + ε * (∑ r : Fin (m - 1), A j r * x ⟨r.val + 1, by omega⟩) + bias) := by
      refine Finset.sum_bij (fun (j : Fin k) (hj : j ∈ Finset.univ.erase j0) =>
          (⟨j.val - 1, by
            have hj0 : (j : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            omega⟩ : Fin (k - 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha0 : (a : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : (b : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
      · intro j _
        refine ⟨⟨j.val + 1, by have := j.isLt; omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro h; have := congrArg Fin.val h; simp [j0] at this
        · ext; simp
      · intro j hj
        have hj0 : (j : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        rw [hhid x hx j, dif_neg hj0]
        dsimp only [θ, sharedAnchorNet, Params.V, im, ε, MA]
        rw [dif_neg him0, dif_neg hj0]
        simp only [Nat.add_sub_cancel, Fin.eta]
    rw [ht0, hrest]
    have hcancel :
        -(1 / ε) * (∑ t : Fin (k - 1), B i t) * (x i0 + bias) +
          ∑ j : Fin (k - 1), (1 / ε) * B i j *
            (x i0 + ε * (∑ r : Fin (m - 1), A j r * x ⟨r.val + 1, by omega⟩) + bias) =
        ∑ j : Fin (k - 1), B i j * (∑ r : Fin (m - 1), A j r * x ⟨r.val + 1, by omega⟩) := by
      have hexp : ∑ j : Fin (k - 1), (1 / ε) * B i j *
            (x i0 + ε * (∑ r : Fin (m - 1), A j r * x ⟨r.val + 1, by omega⟩) + bias) =
          (1 / ε) * (∑ j : Fin (k - 1), B i j) * (x i0 + bias) +
            ∑ j : Fin (k - 1), B i j * (∑ r : Fin (m - 1), A j r * x ⟨r.val + 1, by omega⟩) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        field_simp [hε_pos.ne']; ring
      rw [hexp]; ring
    rw [hcancel]
    dsimp only [θ, sharedAnchorNet, Params.c, im]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  -- Evaluate `loss m k S θ` by integrating out `x i0` using `measurePreserving_piFinSuccAbove`!
  have hloss_eq : loss m k S θ =
      ∫ y : Fin (m - 1) → ℝ,
        ∑ i : Fin (m - 1), (y i - relu (∑ j : Fin (k - 1), B i j * (∑ r : Fin (m - 1), A j r * y r) + d i)) ^ 2
        ∂(dataLaw (m - 1) S) := by
    have := isProbabilityMeasure_sparseUnif hS0 hS1
    let F : (Fin (m - 1) → ℝ) → ℝ := fun y =>
      ∑ i : Fin (m - 1), (y i - relu (∑ j : Fin (k - 1), B i j * (∑ r : Fin (m - 1), A j r * y r) + d i)) ^ 2
    have hF_cont : Continuous F := by
      apply continuous_finsetSum; intro i _
      have hlin : Continuous (fun y : Fin (m - 1) → ℝ =>
          ∑ j : Fin (k - 1), B i j * (∑ r : Fin (m - 1), A j r * y r) + d i) :=
        (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r))).add
          continuous_const
      exact (continuous_pow 2).comp ((continuous_apply i).sub (continuous_relu.comp hlin))
    let tailMap : (Fin m → ℝ) → (Fin (m - 1) → ℝ) := fun x r => x ⟨r.val + 1, by omega⟩
    have hae : ∀ᵐ x ∂(dataLaw m S),
        ∑ i : Fin m, (x i - net θ x i) ^ 2 = F (tailMap x) := by
      filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h0 : (x i0 - net θ x i0) ^ 2 = 0 := by rw [hnet0 x hx, sub_self, zero_pow two_ne_zero]
      rw [h0, zero_add]
      dsimp only [F, tailMap]
      refine Finset.sum_bij (fun (i : Fin m) (hi : i ∈ Finset.univ.erase i0) =>
          (⟨i.val - 1, by
            have hi0 : (i : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            omega⟩ : Fin (m - 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha0 : (a : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : (b : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
      · intro r _
        refine ⟨⟨r.val + 1, by have := r.isLt; omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by ext; simp⟩
        intro h; have := congrArg Fin.val h; simp [i0] at this
      · intro i hi
        have hi0 : (i : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hidx : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
        have hs := hnet_succ x hx ⟨i.val - 1, by omega⟩
        simp only [hidx] at hs
        rw [hidx, hs]
    unfold loss
    rw [integral_congr_ae hae]
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
    let eMeas : (Fin ((m - 1) + 1) → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
    have hmp1 : MeasurePreserving eMeas (dataLaw ((m - 1) + 1) S) (dataLaw m S) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => sparseUnif S) e
    have hmp_inv : MeasurePreserving eMeas.symm (dataLaw m S) (dataLaw ((m - 1) + 1) S) :=
      hmp1.symm eMeas
    have : IsProbabilityMeasure (dataLaw (m - 1) S) := by unfold dataLaw; infer_instance
    have hmp2 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin ((m - 1) + 1) => sparseUnif S) 0
    have hmp_tail : MeasurePreserving (Prod.snd ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((m - 1) + 1) => ℝ) 0))
        (dataLaw ((m - 1) + 1) S) (dataLaw (m - 1) S) :=
      (MeasureTheory.measurePreserving_snd).comp hmp2
    have htail_eq : tailMap = (Prod.snd ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((m - 1) + 1) => ℝ) 0)) ∘ ⇑eMeas.symm := by
      ext x r
      change x ⟨r.val + 1, by omega⟩ = (eMeas.symm x) r.succ
      have hsym : eMeas.symm x r.succ = x (e r.succ) :=
        Equiv.piCongrLeft_symm_apply (fun _ => ℝ) e x r.succ
      rw [hsym]
      exact congrArg x (Fin.ext (by simp [e]))
    have hmp_tm : MeasurePreserving tailMap (dataLaw m S) (dataLaw (m - 1) S) := by
      rw [htail_eq]; exact hmp_tail.comp hmp_inv
    rw [← hmp_tm.map_eq, integral_map hmp_tm.measurable.aemeasurable hF_cont.aestronglyMeasurable]
  linarith

/-- Exact antipodal pair loss: `E[(x - ReLU(x - y))^2 + (y - ReLU(y - x))^2] = (1 - S)^2 / 3`. -/
lemma antipodal_pair_exact {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∫ p : ℝ × ℝ, ((p.1 - relu (p.1 - p.2)) ^ 2 + (p.2 - relu (p.2 - p.1)) ^ 2)
      ∂((sparseUnif S).prod (sparseUnif S)) = (1 - S) ^ 2 / 3 := by
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  have hpt : ∀ᵐ p : ℝ × ℝ ∂((sparseUnif S).prod (sparseUnif S)),
      (p.1 - relu (p.1 - p.2)) ^ 2 + (p.2 - relu (p.2 - p.1)) ^ 2 = 2 * (min p.1 p.2) ^ 2 := by
    have h1 : ∀ᵐ p ∂((sparseUnif S).prod (sparseUnif S)), p.1 ∈ Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_sparseUnif
    have h2 : ∀ᵐ p ∂((sparseUnif S).prod (sparseUnif S)), p.2 ∈ Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_sparseUnif
    filter_upwards [h1, h2] with p hp1 hp2
    rcases le_total p.1 p.2 with hle | hge
    · rw [min_eq_left hle, relu_of_nonpos (by linarith), relu_of_nonneg (by linarith)]; ring
    · rw [min_eq_right hge, relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]; ring
  rw [integral_congr_ae hpt, integral_const_mul]
  have hint : Integrable (fun p : ℝ × ℝ => (min p.1 p.2) ^ 2) ((sparseUnif S).prod (sparseUnif S)) :=
    integrable_prod_sparseUnif_of_continuous hS0 hS1 ((continuous_fst.min continuous_snd).pow 2)
  rw [integral_prod (f := fun p : ℝ × ℝ => (min p.1 p.2) ^ 2) hint]
  have hinner : ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 →
      ∫ b, (min a b) ^ 2 ∂(sparseUnif S) = (1 - S) * (a ^ 2 - 2 * a ^ 3 / 3) := by
    intro a ha
    rw [integral_sparseUnif hS0 hS1 (f := fun b : ℝ => (min a b) ^ 2) ((continuous_const.min continuous_id).pow 2)]
    rw [min_eq_right ha.1, zero_pow two_ne_zero, mul_zero, zero_add]
    congr 1
    have hcont_min : Continuous (fun b : ℝ => (min a b) ^ 2) := (continuous_const.min continuous_id).pow 2
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := 0) (b := a) (c := 1)
      (hcont_min.intervalIntegrable (μ := volume) 0 a)
      (hcont_min.intervalIntegrable (μ := volume) a 1)).symm
    rw [hsplit]
    have hleft : ∫ b in (0 : ℝ)..a, (min a b) ^ 2 = a ^ 3 / 3 := by
      have hcongr : ∫ b in (0 : ℝ)..a, (min a b) ^ 2 = ∫ b in (0 : ℝ)..a, b ^ 2 := by
        apply intervalIntegral.integral_congr
        intro b hb; dsimp only; rw [Set.uIcc_of_le ha.1] at hb; rw [min_eq_right hb.2]
      rw [hcongr, integral_pow]; ring
    have hright : ∫ b in a..1, (min a b) ^ 2 = a ^ 2 * (1 - a) := by
      have hcongr : ∫ b in a..1, (min a b) ^ 2 = ∫ _b in a..1, a ^ 2 := by
        apply intervalIntegral.integral_congr
        intro b hb; dsimp only; rw [Set.uIcc_of_le ha.2] at hb; rw [min_eq_left hb.1]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hleft, hright]; ring
  have hae_a : ∀ᵐ a ∂(sparseUnif S),
      ∫ b, (min a b) ^ 2 ∂(sparseUnif S) = (1 - S) * (a ^ 2 - 2 * a ^ 3 / 3) := by
    filter_upwards [ae_mem_Icc_sparseUnif] with a ha; exact hinner a ha
  rw [integral_congr_ae hae_a, integral_const_mul]
  have hcont_a : Continuous (fun a : ℝ => a ^ 2 - 2 * a ^ 3 / 3) :=
    (continuous_pow 2).sub ((continuous_const.mul (continuous_pow 3)).div_const 3)
  rw [integral_sparseUnif hS0 hS1 hcont_a]
  have h0val : (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 3 / 3 = 0 := by norm_num
  rw [h0val, mul_zero, zero_add]
  have hint_a : ∫ a in (0 : ℝ)..1, (a ^ 2 - 2 * a ^ 3 / 3) = 1 / 6 := by
    have hi2 : IntervalIntegrable (fun a : ℝ => a ^ 2) volume 0 1 := (continuous_pow 2).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun a : ℝ => 2 * a ^ 3 / 3) volume 0 1 :=
      ((continuous_const.mul (continuous_pow 3)).div_const 3).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi2 hi3]
    have h2 : ∫ a in (0 : ℝ)..1, a ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
    have h3 : ∫ a in (0 : ℝ)..1, 2 * a ^ 3 / 3 = 1 / 6 := by
      have heq : (fun a : ℝ => 2 * a ^ 3 / 3) = fun a => (2 / 3 : ℝ) * a ^ 3 := by ext a; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_pow]; norm_num
    rw [h2, h3]; norm_num
  rw [hint_a]; ring

/-- Exact clipped linear-difference pair loss:
`E[(x - ReLU(μ + (x - y)/2))^2 + (y - ReLU(μ + (y - x)/2))^2] = v(S) - S^4 (1 - S)(7 - 3S) / 24`. -/
lemma clipped_diff_pair_exact {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    let μ := (1 - S) / 2
    ∫ p : ℝ × ℝ, ((p.1 - relu (μ + (p.1 - p.2) / 2)) ^ 2 + (p.2 - relu (μ + (p.2 - p.1) / 2)) ^ 2)
      ∂((sparseUnif S).prod (sparseUnif S)) =
    v S - S ^ 4 * (1 - S) * (7 - 3 * S) / 24 := by
  intro μ
  have := isProbabilityMeasure_sparseUnif hS0 hS1
  let μ₂ := (sparseUnif S).prod (sparseUnif S)
  let save : ℝ → ℝ → ℝ := fun a b =>
    (relu (-(μ + (a - b) / 2))) ^ 2 + 2 * a * relu (-(μ + (a - b) / 2))
  -- Pointwise exact identity: `(a - relu ℓ)^2 = (a - ℓ)^2 - (relu (-ℓ)^2 + 2 a relu (-ℓ))`!
  have hclip_id : ∀ a ℓ : ℝ, (a - relu ℓ) ^ 2 = (a - ℓ) ^ 2 - ((relu (-ℓ)) ^ 2 + 2 * a * relu (-ℓ)) := by
    intro a ℓ
    by_cases h : 0 ≤ ℓ
    · rw [relu_of_nonneg h, relu_of_nonpos (by linarith)]; ring
    · rw [relu_of_nonpos (le_of_not_ge h), relu_of_nonneg (by linarith)]; ring
  have hsplit : (fun p : ℝ × ℝ =>
      (p.1 - relu (μ + (p.1 - p.2) / 2)) ^ 2 + (p.2 - relu (μ + (p.2 - p.1) / 2)) ^ 2) =
      fun p => ((p.1 - (μ + (p.1 - p.2) / 2)) ^ 2 + (p.2 - (μ + (p.2 - p.1) / 2)) ^ 2) -
        (save p.1 p.2 + save p.2 p.1) := by
    ext p; dsimp only [save]; linarith [hclip_id p.1 (μ + (p.1 - p.2) / 2), hclip_id p.2 (μ + (p.2 - p.1) / 2)]
  rw [hsplit]
  have hcont_uncl : Continuous (fun p : ℝ × ℝ =>
      (p.1 - (μ + (p.1 - p.2) / 2)) ^ 2 + (p.2 - (μ + (p.2 - p.1) / 2)) ^ 2) := by
    have c1 : Continuous (fun p : ℝ × ℝ => p.1 - (μ + (p.1 - p.2) / 2)) :=
      continuous_fst.sub (continuous_const.add ((continuous_fst.sub continuous_snd).div_const 2))
    have c2 : Continuous (fun p : ℝ × ℝ => p.2 - (μ + (p.2 - p.1) / 2)) :=
      continuous_snd.sub (continuous_const.add ((continuous_snd.sub continuous_fst).div_const 2))
    exact (c1.pow 2).add (c2.pow 2)
  have hcont_save : Continuous (fun p : ℝ × ℝ => save p.1 p.2) := by
    have cr : Continuous (fun p : ℝ × ℝ => relu (-(μ + (p.1 - p.2) / 2))) :=
      continuous_relu.comp (continuous_const.add ((continuous_fst.sub continuous_snd).div_const 2)).neg
    exact (cr.pow 2).add ((continuous_const.mul continuous_fst).mul cr)
  have hcont_save2 : Continuous (fun p : ℝ × ℝ => save p.2 p.1) :=
    hcont_save.comp continuous_swap
  have hi_uncl := integrable_prod_sparseUnif_of_continuous hS0 hS1 hcont_uncl
  have hi_s1 := integrable_prod_sparseUnif_of_continuous hS0 hS1 hcont_save
  have hi_s2 := integrable_prod_sparseUnif_of_continuous hS0 hS1 hcont_save2
  have hi_s : Integrable (fun p : ℝ × ℝ => save p.1 p.2 + save p.2 p.1) μ₂ := hi_s1.add hi_s2
  rw [integral_sub hi_uncl hi_s, integral_add hi_s1 hi_s2]
  -- 1. Unclipped integral = `v S`
  have huncl_val : ∫ p : ℝ × ℝ,
      ((p.1 - (μ + (p.1 - p.2) / 2)) ^ 2 + (p.2 - (μ + (p.2 - p.1) / 2)) ^ 2) ∂μ₂ = v S := by
    have hpt : ∀ p : ℝ × ℝ,
        (p.1 - (μ + (p.1 - p.2) / 2)) ^ 2 + (p.2 - (μ + (p.2 - p.1) / 2)) ^ 2 =
        (1 / 2) * (p.1 - μ) ^ 2 + (1 / 2) * (p.2 - μ) ^ 2 + (p.1 - μ) * (p.2 - μ) := by
      intro p; ring
    simp_rw [hpt]
    have h1 : Integrable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (p.1 - μ) ^ 2) μ₂ :=
      integrable_prod_sparseUnif_of_continuous hS0 hS1 (continuous_const.mul ((continuous_fst.sub continuous_const).pow 2))
    have h2 : Integrable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (p.2 - μ) ^ 2) μ₂ :=
      integrable_prod_sparseUnif_of_continuous hS0 hS1 (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2))
    have h3 : Integrable (fun p : ℝ × ℝ => (p.1 - μ) * (p.2 - μ)) μ₂ :=
      integrable_prod_sparseUnif_of_continuous hS0 hS1 ((continuous_fst.sub continuous_const).mul (continuous_snd.sub continuous_const))
    have h12 : Integrable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (p.1 - μ) ^ 2 + (1 / 2 : ℝ) * (p.2 - μ) ^ 2) μ₂ := h1.add h2
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
    have hI1 : ∫ p : ℝ × ℝ, (p.1 - μ) ^ 2 ∂μ₂ = v S := by
      rw [integral_prod (f := fun p : ℝ × ℝ => (p.1 - μ) ^ 2)
        (integrable_prod_sparseUnif_of_continuous hS0 hS1 ((continuous_fst.sub continuous_const).pow 2))]
      simp only [integral_const, probReal_univ, one_smul, sparseUnif_sq_sub hS0 hS1 μ]; simp [μ]
    have hI2 : ∫ p : ℝ × ℝ, (p.2 - μ) ^ 2 ∂μ₂ = v S := by
      rw [integral_prod_symm (f := fun p : ℝ × ℝ => (p.2 - μ) ^ 2)
        (integrable_prod_sparseUnif_of_continuous hS0 hS1 ((continuous_snd.sub continuous_const).pow 2))]
      simp only [integral_const, probReal_univ, one_smul, sparseUnif_sq_sub hS0 hS1 μ]; simp [μ]
    have hI3 : ∫ p : ℝ × ℝ, (p.1 - μ) * (p.2 - μ) ∂μ₂ = 0 := by
      rw [integral_prod (f := fun p : ℝ × ℝ => (p.1 - μ) * (p.2 - μ)) h3]
      have hmean : ∫ t, (t - μ) ∂(sparseUnif S) = 0 := by
        rw [integral_sub (integrable_sparseUnif_of_continuous (f := fun t : ℝ => t) continuous_id)
          (integrable_const _), sparseUnif_first_moment hS0 hS1, integral_const, probReal_univ]; simp [μ]
      simp [integral_const_mul, hmean]
    rw [hI1, hI2, hI3]; ring
  -- 2. Equal marginals for the two `save` integrals
  have hswap_save : ∫ p : ℝ × ℝ, save p.2 p.1 ∂μ₂ = ∫ p : ℝ × ℝ, save p.1 p.2 ∂μ₂ := by
    rw [integral_prod (f := fun p : ℝ × ℝ => save p.2 p.1) hi_s2,
        integral_prod_symm (f := fun p : ℝ × ℝ => save p.1 p.2) hi_s1]
  -- 3. Exact computation of `∫ save p.1 p.2 ∂μ₂ = S^4 (1 - S)(7 - 3S) / 48`
  have hsave_val : ∫ p : ℝ × ℝ, save p.1 p.2 ∂μ₂ = S ^ 4 * (1 - S) * (7 - 3 * S) / 48 := by
    rw [integral_prod (f := fun p : ℝ × ℝ => save p.1 p.2) hi_s1]
    have hinner : ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 →
        ∫ b, save a b ∂(sparseUnif S) =
          if a ≤ S then (1 - S) * ((S - a) ^ 3 / 12 + a * (S - a) ^ 2 / 2) else 0 := by
      intro a ha
      have hcont_b : Continuous (fun b : ℝ => save a b) := hcont_save.comp (continuous_const.prodMk continuous_id)
      rw [integral_sparseUnif hS0 hS1 hcont_b]
      have h0 : save a 0 = 0 := by
        dsimp only [save, μ]
        rw [relu_of_nonpos (by linarith [ha.1, hS1])]; ring
      rw [h0, mul_zero, zero_add]
      split_ifs with haS
      · congr 1
        let c : ℝ := a + (1 - S)
        have hc0 : 0 ≤ c := by dsimp only [c]; linarith [ha.1, hS1]
        have hc1 : c ≤ 1 := by dsimp only [c]; linarith
        have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := c) (c := 1)
          (hcont_b.intervalIntegrable (μ := volume) _ _) (hcont_b.intervalIntegrable (μ := volume) _ _)).symm
        rw [hsp]
        have hleft : ∫ b in (0 : ℝ)..c, save a b = 0 := by
          have hcongr : ∫ b in (0 : ℝ)..c, save a b = ∫ _b in (0 : ℝ)..c, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro b hb; rw [Set.uIcc_of_le hc0] at hb
            dsimp only [save, μ, c] at hb ⊢
            rw [relu_of_nonpos (by linarith [hb.2])]; ring
          rw [hcongr, intervalIntegral.integral_zero]
        have hright : ∫ b in c..1, save a b = (S - a) ^ 3 / 12 + a * (S - a) ^ 2 / 2 := by
          have hcongr : ∫ b in c..1, save a b = ∫ b in c..1, ((b - c) ^ 2 / 4 + a * (b - c)) := by
            apply intervalIntegral.integral_congr
            intro b hb; rw [Set.uIcc_of_le hc1] at hb
            dsimp only [save, μ, c] at hb ⊢
            have hlin : -((1 - S) / 2 + (a - b) / 2) = (b - (a + (1 - S))) / 2 := by ring
            rw [hlin, relu_of_nonneg (by linarith [hb.1])]; ring
          rw [hcongr]
          have hsub := intervalIntegral.integral_comp_sub_right
            (f := fun t : ℝ => t ^ 2 / 4 + a * t) (a := c) (b := 1) c
          rw [sub_self] at hsub
          have h1c : 1 - c = S - a := by dsimp only [c]; ring
          rw [h1c] at hsub
          rw [hsub]
          have hi1 : IntervalIntegrable (fun t : ℝ => t ^ 2 / 4) volume 0 (S - a) :=
            ((continuous_pow 2).div_const 4).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun t : ℝ => a * t) volume 0 (S - a) :=
            (continuous_const.mul continuous_id).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2]
          have hI1 : ∫ t in (0 : ℝ)..(S - a), t ^ 2 / 4 = (S - a) ^ 3 / 12 := by
            have heq : (fun t : ℝ => t ^ 2 / 4) = fun t => (1 / 4 : ℝ) * t ^ 2 := by ext t; ring
            rw [heq, intervalIntegral.integral_const_mul, integral_pow]; ring
          have hI2 : ∫ t in (0 : ℝ)..(S - a), a * t = a * (S - a) ^ 2 / 2 := by
            rw [intervalIntegral.integral_const_mul]
            have h1 := integral_pow (a := (0 : ℝ)) (b := S - a) 1
            simp only [pow_one] at h1; rw [h1]; ring
          rw [hI1, hI2]
        rw [hleft, zero_add, hright]
      · push Not at haS
        have hcongr : ∫ b in (0 : ℝ)..1, save a b = ∫ _b in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro b hb; rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hb
          dsimp only [save, μ]
          rw [relu_of_nonpos (by linarith [hb.2])]; ring
        rw [hcongr, intervalIntegral.integral_zero, mul_zero]
    have hae_a : ∀ᵐ a ∂(sparseUnif S),
        ∫ b, save a b ∂(sparseUnif S) =
          (1 - S) * ((relu (S - a)) ^ 3 / 12 + a * (relu (S - a)) ^ 2 / 2) := by
      filter_upwards [ae_mem_Icc_sparseUnif] with a ha
      rw [hinner a ha]
      split_ifs with haS
      · rw [relu_of_nonneg (by linarith)]
      · rw [relu_of_nonpos (by linarith)]; ring
    rw [integral_congr_ae hae_a, integral_const_mul]
    have hcont_a : Continuous (fun a : ℝ => (relu (S - a)) ^ 3 / 12 + a * (relu (S - a)) ^ 2 / 2) := by
      have hr : Continuous (fun a : ℝ => relu (S - a)) :=
        continuous_relu.comp (continuous_const.sub continuous_id)
      exact ((hr.pow 3).div_const 12).add ((continuous_id.mul (hr.pow 2)).div_const 2)
    rw [integral_sparseUnif hS0 hS1 hcont_a]
    have h0val : (relu (S - 0)) ^ 3 / 12 + 0 * (relu (S - 0)) ^ 2 / 2 = S ^ 3 / 12 := by
      rw [sub_zero, relu_of_nonneg hS0]; ring
    rw [h0val]
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := S) (c := 1)
      (hcont_a.intervalIntegrable (μ := volume) 0 S) (hcont_a.intervalIntegrable (μ := volume) S 1)).symm
    rw [hsp]
    have hright0 : ∫ a in S..1, ((relu (S - a)) ^ 3 / 12 + a * (relu (S - a)) ^ 2 / 2) = 0 := by
      have hcongr : ∫ a in S..1, ((relu (S - a)) ^ 3 / 12 + a * (relu (S - a)) ^ 2 / 2) =
          ∫ _a in S..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro a ha; dsimp only; rw [Set.uIcc_of_le hS1] at ha
        rw [relu_of_nonpos (by linarith [ha.1])]; ring
      rw [hcongr, intervalIntegral.integral_zero]
    have hleft_val : ∫ a in (0 : ℝ)..S, ((relu (S - a)) ^ 3 / 12 + a * (relu (S - a)) ^ 2 / 2) = S ^ 4 / 16 := by
      have hcongr : ∫ a in (0 : ℝ)..S, ((relu (S - a)) ^ 3 / 12 + a * (relu (S - a)) ^ 2 / 2) =
          ∫ a in (0 : ℝ)..S, ((S ^ 3 / 12 + (S ^ 2 / 4) * a) + ((-3 * S / 4) * a ^ 2 + (5 / 12) * a ^ 3)) := by
        apply intervalIntegral.integral_congr
        intro a ha; dsimp only; rw [Set.uIcc_of_le hS0] at ha
        rw [relu_of_nonneg (by linarith [ha.2])]; ring
      rw [hcongr]
      have ha1 : IntervalIntegrable (fun a : ℝ => (S ^ 2 / 4) * a) volume 0 S :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have ha2 : IntervalIntegrable (fun a : ℝ => (-3 * S / 4) * a ^ 2) volume 0 S :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      have ha3 : IntervalIntegrable (fun a : ℝ => (5 / 12 : ℝ) * a ^ 3) volume 0 S :=
        (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (intervalIntegrable_const.add ha1) (ha2.add ha3),
          intervalIntegral.integral_add intervalIntegrable_const ha1,
          intervalIntegral.integral_add ha2 ha3,
          intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      have hp1 : ∫ a in (0 : ℝ)..S, a = S ^ 2 / 2 := by
        have := integral_pow (a := (0 : ℝ)) (b := S) 1; simp only [pow_one] at this; rw [this]; ring
      have hp2 : ∫ a in (0 : ℝ)..S, a ^ 2 = S ^ 3 / 3 := by rw [integral_pow]; ring
      have hp3 : ∫ a in (0 : ℝ)..S, a ^ 3 = S ^ 4 / 4 := by rw [integral_pow]; ring
      rw [hp1, hp2, hp3, smul_eq_mul]; ring
    rw [hright0, add_zero, hleft_val]; ring
  rw [huncl_val, hswap_save, hsave_val]; ring

/-- Helper: building a multi-pair linear-encoder affine-ReLU-decoder bottleneck on `(n, r)`
packing `q = min r (n - r)` disjoint pairs `(2t, 2t+1)` with decoder `α, c` per pair. -/
private lemma multi_pair_linear_bottleneck {n r : ℕ} (hrn : r < n) {S : ℝ}
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (α c pairLoss : ℝ)
    (hpair : ∫ p : ℝ × ℝ, ((p.1 - relu (α * (p.1 - p.2) + c)) ^ 2 + (p.2 - relu (α * (p.2 - p.1) + c)) ^ 2)
      ∂((sparseUnif S).prod (sparseUnif S)) = pairLoss) :
    ∃ (A : Fin r → Fin n → ℝ) (B : Fin n → Fin r → ℝ) (d : Fin n → ℝ),
      ∫ y : Fin n → ℝ,
        ∑ i : Fin n, (y i - relu (∑ j : Fin r, B i j * (∑ t : Fin n, A j t * y t) + d i)) ^ 2
        ∂(dataLaw n S) =
      (min r (n - r) : ℝ) * pairLoss + ((n - r - min r (n - r) : ℕ) : ℝ) * v S := by
  let q : ℕ := min r (n - r)
  have h2q : 2 * q ≤ n := by omega
  have hqr : q ≤ r := min_le_left _ _
  -- Features `0..2q-1`: `q` pairs `(2j, 2j+1)` encoded by neuron `j < q` as `y_{2j} - y_{2j+1}`.
  -- Features `2q..q+r-1`: `r - q` exact features encoded by neurons `j ∈ [q, r)` as `y_{q+j}`.
  -- Features `q+r..n-1`: `n - r - q` dropped features predicted by constant `(1 - S)/2`.
  let A : Fin r → Fin n → ℝ := fun j t =>
    if (j : ℕ) < q then
      if (t : ℕ) = 2 * (j : ℕ) then 1 else if (t : ℕ) = 2 * (j : ℕ) + 1 then -1 else 0
    else
      if (t : ℕ) = q + (j : ℕ) then 1 else 0
  let B : Fin n → Fin r → ℝ := fun i j =>
    if (j : ℕ) < q then
      if (i : ℕ) = 2 * (j : ℕ) then α else if (i : ℕ) = 2 * (j : ℕ) + 1 then -α else 0
    else
      if (i : ℕ) = q + (j : ℕ) then 1 else 0
  let d : Fin n → ℝ := fun i =>
    if (i : ℕ) < 2 * q then c
    else if (i : ℕ) < q + r then 0
    else (1 - S) / 2
  refine ⟨A, B, d, ?_⟩
  let g : (Fin n → ℝ) → Fin n → ℝ := fun y i =>
    relu (∑ j : Fin r, B i j * (∑ t : Fin n, A j t * y t) + d i)
  have hg_cont : ∀ i : Fin n, Continuous (fun y : Fin n → ℝ => g y i) := by
    intro i
    exact continuous_relu.comp ((continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_apply t))).add continuous_const)
  change ∫ y : Fin n → ℝ, ∑ i : Fin n, (y i - g y i) ^ 2 ∂(dataLaw n S) = _
  rw [integral_finsetSum _ (fun i _ => integrable_dataLaw_of_continuous hS0 hS1 (f := fun y => (y i - g y i) ^ 2) (((continuous_apply i).sub (hg_cont i)).pow 2))]
  -- Evaluate `∑ t, A j t * y t` for each `j : Fin r`
  have hAy : ∀ (y : Fin n → ℝ) (j : Fin r),
      ∑ t : Fin n, A j t * y t =
        if hj : (j : ℕ) < q then y ⟨2 * j.val, by omega⟩ - y ⟨2 * j.val + 1, by omega⟩
        else y ⟨q + j.val, by omega⟩ := by
    intro y j
    split_ifs with hj
    · let t0 : Fin n := ⟨2 * j.val, by omega⟩
      let t1 : Fin n := ⟨2 * j.val + 1, by omega⟩
      have ht01 : t0 ≠ t1 := fun h => by have := congrArg Fin.val h; simp [t0, t1] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ t1⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase t0).erase t1, A j t * y t = 0 := by
        apply Finset.sum_eq_zero; intro t ht
        simp only [Finset.mem_erase] at ht
        have h0 : (t : ℕ) ≠ 2 * j.val := fun h => ht.2.1 (Fin.ext h)
        have h1 : (t : ℕ) ≠ 2 * j.val + 1 := fun h => ht.1 (Fin.ext h)
        simp [A, hj, h0, h1]
      rw [hrest]; simp [A, hj, t0, t1]; ring
    · let t0 : Fin n := ⟨q + j.val, by omega⟩
      rw [Finset.sum_eq_single t0]
      · simp [A, hj, t0]
      · intro t _ ht
        have h0 : (t : ℕ) ≠ q + j.val := fun h => ht (Fin.ext h)
        simp [A, hj, h0]
      · intro h; exact (h (Finset.mem_univ t0)).elim
  -- Evaluate `g y i` on `unitCube n`
  have h2q_le : 2 * q ≤ n := by dsimp only [q]; omega
  have hqr_le : q + r ≤ n := by dsimp only [q]; omega
  have hq_le_r : q ≤ r := by dsimp only [q]; omega
  have hg_eval : ∀ y ∈ unitCube n, ∀ i : Fin n,
      g y i =
        if hi2q : (i : ℕ) < 2 * q then
          if hev : (i : ℕ) % 2 = 0 then relu (α * (y i - y ⟨i.val + 1, by omega⟩) + c)
          else relu (α * (y i - y ⟨i.val - 1, by omega⟩) + c)
        else if (i : ℕ) < q + r then y i
        else (1 - S) / 2 := by
    intro y hy i
    unfold g
    split_ifs with hi2q heven hiqr
    · let j₀ : Fin r := ⟨i.val / 2, by omega⟩
      have hj₀_lt : (j₀ : ℕ) < q := by dsimp only [j₀]; omega
      have h2j : 2 * (j₀ : ℕ) = (i : ℕ) := by dsimp only [j₀]; omega
      have hsum : ∑ j : Fin r, B i j * (∑ t : Fin n, A j t * y t) =
          α * (y i - y ⟨i.val + 1, by omega⟩) := by
        rw [Finset.sum_eq_single j₀]
        · rw [hAy y j₀, dif_pos hj₀_lt]
          simp only [B, hj₀_lt, h2j, ↓reduceIte, Fin.eta]
        · intro j _ hj
          by_cases hjq : (j : ℕ) < q
          · have h1 : (i : ℕ) ≠ 2 * (j : ℕ) := fun h => hj (Fin.ext (by dsimp only [j₀]; omega))
            have h2 : (i : ℕ) ≠ 2 * (j : ℕ) + 1 := by omega
            simp [B, hjq, h1, h2]
          · have h1 : (i : ℕ) ≠ q + (j : ℕ) := by omega
            simp [B, hjq, h1]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      rw [hsum]; simp [d, hi2q]
    · let j₀ : Fin r := ⟨i.val / 2, by omega⟩
      have hj₀_lt : (j₀ : ℕ) < q := by dsimp only [j₀]; omega
      have h2j1 : 2 * (j₀ : ℕ) + 1 = (i : ℕ) := by dsimp only [j₀]; omega
      have h2j_ne : (i : ℕ) ≠ 2 * (j₀ : ℕ) := by omega
      have hsum : ∑ j : Fin r, B i j * (∑ t : Fin n, A j t * y t) =
          α * (y i - y ⟨i.val - 1, by omega⟩) := by
        rw [Finset.sum_eq_single j₀]
        · rw [hAy y j₀, dif_pos hj₀_lt]
          simp only [B, hj₀_lt, h2j_ne, h2j1, ↓reduceIte, Fin.eta]
          have h1 : (⟨2 * j₀.val, by omega⟩ : Fin n) = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h1]; ring
        · intro j _ hj
          by_cases hjq : (j : ℕ) < q
          · have h1 : (i : ℕ) ≠ 2 * (j : ℕ) := by omega
            have h2 : (i : ℕ) ≠ 2 * (j : ℕ) + 1 := fun h => hj (Fin.ext (by dsimp only [j₀]; omega))
            simp [B, hjq, h1, h2]
          · have h1 : (i : ℕ) ≠ q + (j : ℕ) := by omega
            simp [B, hjq, h1]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      rw [hsum]; simp [d, hi2q]
    · let j₀ : Fin r := ⟨i.val - q, by omega⟩
      have hj₀_ge : ¬ (j₀ : ℕ) < q := by dsimp only [j₀]; omega
      have hqj : q + (j₀ : ℕ) = (i : ℕ) := by dsimp only [j₀]; omega
      have hsum : ∑ j : Fin r, B i j * (∑ t : Fin n, A j t * y t) = y i := by
        rw [Finset.sum_eq_single j₀]
        · rw [hAy y j₀, dif_neg hj₀_ge]
          simp only [B, hj₀_ge, hqj, ↓reduceIte, one_mul, Fin.eta]
        · intro j _ hj
          by_cases hjq : (j : ℕ) < q
          · have h1 : (i : ℕ) ≠ 2 * (j : ℕ) := by omega
            have h2 : (i : ℕ) ≠ 2 * (j : ℕ) + 1 := by omega
            simp [B, hjq, h1, h2]
          · have h1 : (i : ℕ) ≠ q + (j : ℕ) := fun h => hj (Fin.ext (by dsimp only [j₀]; omega))
            simp [B, hjq, h1]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      rw [hsum]; simp only [d, hi2q, hiqr, ↓reduceIte, add_zero]
      exact relu_of_nonneg (hy i (Set.mem_univ _)).1
    · have hsum : ∑ j : Fin r, B i j * (∑ t : Fin n, A j t * y t) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        by_cases hjq : (j : ℕ) < q
        · have h1 : (i : ℕ) ≠ 2 * (j : ℕ) := by omega
          have h2 : (i : ℕ) ≠ 2 * (j : ℕ) + 1 := by omega
          simp [B, hjq, h1, h2]
        · have h1 : (i : ℕ) ≠ q + (j : ℕ) := by omega
          simp [B, hjq, h1]
      rw [hsum]; simp only [d, hi2q, hiqr, ↓reduceIte, zero_add]
      exact relu_of_nonneg (by linarith)
  -- Partition `Fin n` into `S_pair = {i < 2q}`, `S_id = {2q ≤ i < q+r}`, `S_drop = {q+r ≤ i}`
  let Spair : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < 2 * q)
  let Srest : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < 2 * q)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < 2 * q)]
  -- Part 1: Sum over `Spair` equals `q * pairLoss`
  have hsum_pair : ∑ i ∈ Spair, ∫ y : Fin n → ℝ, (y i - g y i) ^ 2 ∂(dataLaw n S) = (q : ℝ) * pairLoss := by
    have hbij : ∑ i ∈ Spair, ∫ y : Fin n → ℝ, (y i - g y i) ^ 2 ∂(dataLaw n S) =
        ∑ j : Fin q, ((∫ y, (y ⟨2 * j.val, by omega⟩ - g y ⟨2 * j.val, by omega⟩) ^ 2 ∂(dataLaw n S)) +
                      (∫ y, (y ⟨2 * j.val + 1, by omega⟩ - g y ⟨2 * j.val + 1, by omega⟩) ^ 2 ∂(dataLaw n S))) := by
      have hpart : Spair =
          (Finset.univ.image (fun j : Fin q => (⟨2 * j.val, by omega⟩ : Fin n))) ∪
          (Finset.univ.image (fun j : Fin q => (⟨2 * j.val + 1, by omega⟩ : Fin n))) := by
        ext i; simp only [Spair, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hi
          by_cases he : (i : ℕ) % 2 = 0
          · left; exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
          · right; exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> dsimp only <;> omega
      have hdisj : Disjoint
          (Finset.univ.image (fun j : Fin q => (⟨2 * j.val, by omega⟩ : Fin n)))
          (Finset.univ.image (fun j : Fin q => (⟨2 * j.val + 1, by omega⟩ : Fin n))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
        rcases hx1 with ⟨a, rfl⟩; rcases hx2 with ⟨b, hb⟩
        have := congrArg Fin.val hb; dsimp only at this; omega
      rw [hpart, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
          Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
          ← Finset.sum_add_distrib]
    rw [hbij]
    have hterm : ∀ j : Fin q,
        (∫ y, (y ⟨2 * j.val, by omega⟩ - g y ⟨2 * j.val, by omega⟩) ^ 2 ∂(dataLaw n S)) +
        (∫ y, (y ⟨2 * j.val + 1, by omega⟩ - g y ⟨2 * j.val + 1, by omega⟩) ^ 2 ∂(dataLaw n S)) = pairLoss := by
      intro j
      let i0 : Fin n := ⟨2 * j.val, by omega⟩
      let i1 : Fin n := ⟨2 * j.val + 1, by omega⟩
      have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
      have hi_int0 : Integrable (fun y : Fin n → ℝ => (y i0 - g y i0) ^ 2) (dataLaw n S) :=
        integrable_dataLaw_of_continuous hS0 hS1 (((continuous_apply i0).sub (hg_cont i0)).pow 2)
      have hi_int1 : Integrable (fun y : Fin n → ℝ => (y i1 - g y i1) ^ 2) (dataLaw n S) :=
        integrable_dataLaw_of_continuous hS0 hS1 (((continuous_apply i1).sub (hg_cont i1)).pow 2)
      rw [← integral_add hi_int0 hi_int1]
      have hae : ∀ᵐ y ∂(dataLaw n S),
          (y i0 - g y i0) ^ 2 + (y i1 - g y i1) ^ 2 =
          (y i0 - relu (α * (y i0 - y i1) + c)) ^ 2 + (y i1 - relu (α * (y i1 - y i0) + c)) ^ 2 := by
        filter_upwards [ae_mem_unitCube_dataLaw n hS0 hS1] with y hy
        rw [hg_eval y hy i0, hg_eval y hy i1]
        have h0lt : (i0 : ℕ) < 2 * q := by dsimp only [i0]; omega
        have h1lt : (i1 : ℕ) < 2 * q := by dsimp only [i1]; omega
        have h0ev : (i0 : ℕ) % 2 = 0 := by dsimp only [i0]; omega
        have h1od : ¬ (i1 : ℕ) % 2 = 0 := by dsimp only [i1]; omega
        rw [dif_pos h0lt, dif_pos h0ev, dif_pos h1lt, dif_neg h1od]
        have hs0 : (⟨i0.val + 1, by omega⟩ : Fin n) = i1 := Fin.ext rfl
        have hs1 : (⟨i1.val - 1, by omega⟩ : Fin n) = i0 := Fin.ext (by simp [i0, i1])
        rw [hs0, hs1]
      rw [integral_congr_ae hae]
      have hcont_p : Continuous (fun p : ℝ × ℝ =>
          (p.1 - relu (α * (p.1 - p.2) + c)) ^ 2 + (p.2 - relu (α * (p.2 - p.1) + c)) ^ 2) := by
        have c1 : Continuous (fun p : ℝ × ℝ => relu (α * (p.1 - p.2) + c)) :=
          continuous_relu.comp ((continuous_const.mul (continuous_fst.sub continuous_snd)).add continuous_const)
        have c2 : Continuous (fun p : ℝ × ℝ => relu (α * (p.2 - p.1) + c)) :=
          continuous_relu.comp ((continuous_const.mul (continuous_snd.sub continuous_fst)).add continuous_const)
        exact ((continuous_fst.sub c1).pow 2).add ((continuous_snd.sub c2).pow 2)
      rw [integral_dataLaw_two_coords hS0 hS1 hi01
        (f := fun a b => (a - relu (α * (a - b) + c)) ^ 2 + (b - relu (α * (b - a) + c)) ^ 2) hcont_p]
      exact hpair
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  -- Part 2: Sum over `Srest` equals `(n - r - q) * v S`
  have hsum_rest : ∑ i ∈ Srest, ∫ y : Fin n → ℝ, (y i - g y i) ^ 2 ∂(dataLaw n S) =
      ((n - r - q : ℕ) : ℝ) * v S := by
    have hterm : ∀ i ∈ Srest, ∫ y : Fin n → ℝ, (y i - g y i) ^ 2 ∂(dataLaw n S) =
        if (i : ℕ) < q + r then 0 else v S := by
      intro i hi
      have hge2q : ¬ (i : ℕ) < 2 * q := (Finset.mem_filter.mp hi).2
      have hae : ∀ᵐ y ∂(dataLaw n S), (y i - g y i) ^ 2 =
          if (i : ℕ) < q + r then 0 else (y i - (1 - S) / 2) ^ 2 := by
        filter_upwards [ae_mem_unitCube_dataLaw n hS0 hS1] with y hy
        rw [hg_eval y hy i, dif_neg hge2q]
        split_ifs <;> ring
      rw [integral_congr_ae hae]
      split_ifs
      · simp
      · rw [integral_dataLaw_coord hS0 hS1 i (f := fun t => (t - (1 - S) / 2) ^ 2)
          ((continuous_id.sub continuous_const).pow 2), sparseUnif_sq_sub hS0 hS1 ((1 - S) / 2)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add,
        Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : Srest.filter (fun i : Fin n => ¬ (i : ℕ) < q + r) =
        Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < q + r) := by
      ext i; simp only [Srest, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩
    rw [hfilt]
    have hcompl : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < q + r)).card = q + r := by
      have hqr_le : q + r ≤ n := by omega
      have : Finset.univ.filter (fun i : Fin n => (i : ℕ) < q + r) =
          (Finset.univ : Finset (Fin (q + r))).map ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hqr_le⟩,
            fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [this, Finset.card_map, Finset.card_fin]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => (i : ℕ) < q + r)
    rw [Finset.card_fin, hcompl] at htot
    congr 1; omega
  have hq_cast : (q : ℝ) = min (r : ℝ) ((n : ℝ) - (r : ℝ)) := by
    dsimp only [q]; rw [Nat.cast_min, Nat.cast_sub hrn.le]
  rw [hsum_pair, hsum_rest, hq_cast]

/-- Theorem 3(b) (Multi-Pair Right Discontinuity for ALL `2 ≤ k < m` and ALL `S ∈ (0, 1)`):
Even at arbitrarily tiny `δ > 0`, `P'_{m,k,S}(δ)` drops below `P'_{m,k,S}(0)` by at least
`min(k - 1, m - k) * max(S^4 (1 - S)(7 - 3S) / 24, (1 - S)(7S - 3) / 12) > 0`. -/
theorem multi_pair_right_jump {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m)
    {S δ : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hδ0 : 0 < δ) :
    frontier m k S δ ≤
      frontier m k S 0 -
        (min (k - 1) (m - k) : ℝ) *
          max (S ^ 4 * (1 - S) * (7 - 3 * S) / 24) ((1 - S) * (7 * S - 3) / 12) := by
  rw [frontier_zero_eq hkm.le hS0.le hS1.le]
  have hsub_eq : m - 1 - (k - 1) = m - k := by omega
  let q : ℕ := min (k - 1) (m - k)
  have hq_le : q ≤ m - k := min_le_right _ _
  have hcast_q : ((m - 1 - (k - 1) - min (k - 1) (m - 1 - (k - 1)) : ℕ) : ℝ) + (q : ℝ) = (m : ℝ) - (k : ℝ) := by
    have h1 : m - 1 - (k - 1) - min (k - 1) (m - 1 - (k - 1)) + q = m - k := by omega
    have h2 : ((m - 1 - (k - 1) - min (k - 1) (m - 1 - (k - 1)) : ℕ) : ℝ) + (q : ℝ) = ((m - k : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [h2, Nat.cast_sub hkm.le]
  have hmin_eq_q : min (((k - 1 : ℕ) : ℝ)) (((m - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)) = (q : ℝ) := by
    have h1 : ((m - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hkm.le]; ring
    rw [h1]; dsimp only [q]; exact_mod_cast (Nat.cast_min (α := ℝ) (k - 1) (m - k)).symm
  have hq_eq_min : (q : ℝ) = min ((k : ℝ) - 1) ((m : ℝ) - (k : ℝ)) := by
    rw [← hmin_eq_q, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    congr 1; ring
  -- Bound 1: clipped linear-difference pairs
  have hb1 : frontier m k S δ ≤
      ((m : ℝ) - (k : ℝ)) * v S - (q : ℝ) * (S ^ 4 * (1 - S) * (7 - 3 * S) / 24) := by
    obtain ⟨A, B, d, hval⟩ := multi_pair_linear_bottleneck (n := m - 1) (r := k - 1) (by omega)
      hS0.le hS1.le (1 / 2) ((1 - S) / 2) (v S - S ^ 4 * (1 - S) * (7 - 3 * S) / 24)
      (by
        convert clipped_diff_pair_exact hS0.le hS1.le using 2
        ext p
        have h1 : (1 / 2 : ℝ) * (p.1 - p.2) + (1 - S) / 2 = (1 - S) / 2 + (p.1 - p.2) / 2 := by ring
        have h2 : (1 / 2 : ℝ) * (p.2 - p.1) + (1 - S) / 2 = (1 - S) / 2 + (p.2 - p.1) / 2 := by ring
        rw [h1, h2])
    have hcol := shared_anchor_subspace_collapse hk2 hkm hS0.le hS1.le hδ0 A B d
    rw [hval, hmin_eq_q] at hcol
    have heq : (q : ℝ) * (v S - S ^ 4 * (1 - S) * (7 - 3 * S) / 24) +
        ((m - 1 - (k - 1) - min (k - 1) (m - 1 - (k - 1)) : ℕ) : ℝ) * v S =
        ((m : ℝ) - (k : ℝ)) * v S - (q : ℝ) * (S ^ 4 * (1 - S) * (7 - 3 * S) / 24) := by
      rw [← hcast_q]; ring
    linarith
  -- Bound 2: antipodal pairs
  have hb2 : frontier m k S δ ≤
      ((m : ℝ) - (k : ℝ)) * v S - (q : ℝ) * ((1 - S) * (7 * S - 3) / 12) := by
    obtain ⟨A, B, d, hval⟩ := multi_pair_linear_bottleneck (n := m - 1) (r := k - 1) (by omega)
      hS0.le hS1.le 1 0 ((1 - S) ^ 2 / 3)
      (by
        convert antipodal_pair_exact hS0.le hS1.le using 2
        ext p; simp)
    have hcol := shared_anchor_subspace_collapse hk2 hkm hS0.le hS1.le hδ0 A B d
    rw [hval, hmin_eq_q] at hcol
    have hpair_diff : (1 - S) ^ 2 / 3 = v S - (1 - S) * (7 * S - 3) / 12 := by unfold v; ring
    have heq : (q : ℝ) * ((1 - S) ^ 2 / 3) +
        ((m - 1 - (k - 1) - min (k - 1) (m - 1 - (k - 1)) : ℕ) : ℝ) * v S =
        ((m : ℝ) - (k : ℝ)) * v S - (q : ℝ) * ((1 - S) * (7 * S - 3) / 12) := by
      rw [hpair_diff, ← hcast_q]; ring
    linarith
  rw [← hq_eq_min]
  rcases le_total (S ^ 4 * (1 - S) * (7 - 3 * S) / 24) ((1 - S) * (7 * S - 3) / 12) with h | h
  · rw [max_eq_right h]; exact hb2
  · rw [max_eq_left h]; exact hb1

/-- Corollary 3(c) (High-Sparsity Collapse): whenever `2 ≤ k < m ≤ 2k - 1`,
for EVERY `δ > 0` and `S ∈ (0, 1)`, `P'_{m,k,S}(δ) / P'_{m,k,S}(0) ≤ 4(1 - S)/(1 + 3S) → 0` as `S ↑ 1`. -/
theorem high_sparsity_collapse {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m) (hm2k : m ≤ 2 * k - 1)
    {S δ : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hδ0 : 0 < δ) :
    frontier m k S δ / frontier m k S 0 ≤ 4 * (1 - S) / (1 + 3 * S) := by
  have hjump := multi_pair_right_jump hk2 hkm hS0 hS1 hδ0
  have hmin_eq : min (k - 1) (m - k) = m - k := Nat.min_eq_right (by omega)
  have hfr0 : frontier m k S 0 = ((m - k : ℕ) : ℝ) * v S := by
    rw [frontier_zero_eq hkm.le hS0.le hS1.le, Nat.cast_sub hkm.le]
  have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfr0_pos : 0 < frontier m k S 0 := by rw [hfr0]; exact mul_pos hmk_pos (v_pos hS0 hS1)
  have hle_antip : frontier m k S δ ≤ ((m - k : ℕ) : ℝ) * ((1 - S) ^ 2 / 3) := by
    have hmax_ge : (1 - S) * (7 * S - 3) / 12 ≤
        max (S ^ 4 * (1 - S) * (7 - 3 * S) / 24) ((1 - S) * (7 * S - 3) / 12) := le_max_right _ _
    have h1 : frontier m k S δ ≤ frontier m k S 0 - ((m - k : ℕ) : ℝ) * ((1 - S) * (7 * S - 3) / 12) := by
      have hmin_cast : min ((k : ℝ) - 1) ((m : ℝ) - (k : ℝ)) = ((m - k : ℕ) : ℝ) := by
        rw [min_eq_right (by
          have hle : (m : ℝ) ≤ 2 * (k : ℝ) - 1 := by
            have h1 : m + 1 ≤ 2 * k := by omega
            have h2 : (m : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast h1
            linarith
          linarith), Nat.cast_sub hkm.le]
      rw [hmin_cast] at hjump
      nlinarith
    rw [hfr0] at h1
    have h2 : ((m - k : ℕ) : ℝ) * v S - ((m - k : ℕ) : ℝ) * ((1 - S) * (7 * S - 3) / 12) =
        ((m - k : ℕ) : ℝ) * ((1 - S) ^ 2 / 3) := by unfold v; ring
    linarith
  rw [div_le_iff₀ hfr0_pos]
  have hrhs : 4 * (1 - S) / (1 + 3 * S) * frontier m k S 0 = ((m - k : ℕ) : ℝ) * ((1 - S) ^ 2 / 3) := by
    rw [hfr0]; unfold v
    have hden : (1 + 3 * S) ≠ 0 := by linarith
    field_simp [hden]; ring
  linarith


/-! ## Section 6: Theorem 4 — No Global Monosemantic Optimum Is a Local Minimum -/

/-- If a continuous function `f` on `ℝ^m` has `∫ f(x)^2 ∂(dataLaw m S) = 0` (`S < 1`),
then `f` vanishes everywhere on `[0, 1]^m`. -/
private lemma eq_zero_on_unitCube_of_integral_sq_eq_zero {m : ℕ} {S : ℝ}
    (hS0 : 0 ≤ S) (hS1 : S < 1) {f : (Fin m → ℝ) → ℝ} (hf : Continuous f)
    (h0 : ∫ x, (f x) ^ 2 ∂(dataLaw m S) = 0) :
    ∀ x ∈ unitCube m, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hfpos : 0 < |f x₀| := abs_pos.mpr hne
  have hcont_at := Metric.continuousAt_iff.mp (hf.continuousAt (x := x₀)) (|f x₀| / 2) (half_pos hfpos)
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at
  have hsub : ∀ i : Fin m, ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ ∀ t ∈ Ioo a b, dist t (x₀ i) < δ :=
    fun i => exists_subinterval_in_unit (hx₀ i (Set.mem_univ _)) hδ_pos
  choose a b ha hb hab hdist using hsub
  let B : Set (Fin m → ℝ) := Set.univ.pi (fun i => Ioo (a i) (b i))
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have := isProbabilityMeasure_sparseUnif hS0 hS1.le
  have : IsProbabilityMeasure (dataLaw m S) := by unfold dataLaw; infer_instance
  have hB_pos : 0 < (dataLaw m S).real B := by
    rw [MeasureTheory.measureReal_def]
    unfold dataLaw
    rw [Measure.pi_pi]
    have hprod_pos : 0 < ∏ i : Fin m, sparseUnif S (Ioo (a i) (b i)) :=
      pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => sparseUnif_Ioo_pos hS0 hS1 (ha i) (hb i) (hab i))
    have hprod_lt_top : (∏ i : Fin m, sparseUnif S (Ioo (a i) (b i))) ≠ ⊤ := by
      have hfin : ∀ i : Fin m, sparseUnif S (Ioo (a i) (b i)) ≠ ⊤ :=
        fun i => measure_ne_top (sparseUnif S) _
      exact ENNReal.prod_ne_top (fun i _ => hfin i)
    exact ENNReal.toReal_pos hprod_pos.ne' hprod_lt_top
  have hge_on_B : ∀ x ∈ B, (|f x₀| / 2) ^ 2 ≤ (f x) ^ 2 := by
    intro x hx
    have hdx : dist x x₀ < δ := by
      rw [dist_pi_lt_iff hδ_pos]
      intro i; exact hdist i (x i) (hx i (Set.mem_univ _))
    have hfx : dist (f x) (f x₀) < |f x₀| / 2 := hδ hdx
    rw [Real.dist_eq] at hfx
    have htri : |f x₀| - |f x| ≤ |f x - f x₀| := by
      have := abs_sub_abs_le_abs_sub (f x₀) (f x)
      rwa [abs_sub_comm] at this
    have hge : |f x₀| / 2 ≤ |f x| := by linarith
    have hsq : (|f x₀| / 2) ^ 2 ≤ |f x| ^ 2 := by nlinarith
    rwa [sq_abs] at hsq
  have hpos_int : 0 < ∫ x, (f x) ^ 2 ∂(dataLaw m S) := by
    have h1 : (|f x₀| / 2) ^ 2 * (dataLaw m S).real B =
        ∫ x, B.indicator (fun _ => (|f x₀| / 2) ^ 2) x ∂(dataLaw m S) := by
      rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm]
    have h2 : ∫ x, B.indicator (fun _ => (|f x₀| / 2) ^ 2) x ∂(dataLaw m S) ≤
        ∫ x, (f x) ^ 2 ∂(dataLaw m S) := by
      apply integral_mono
      · exact (integrable_const _).indicator hB_meas
      · exact integrable_dataLaw_of_continuous hS0 hS1.le (hf.pow 2)
      · intro x
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx]; exact hge_on_B x hx
        · rw [Set.indicator_of_notMem hx]; exact sq_nonneg _
    have h3 : 0 < (|f x₀| / 2) ^ 2 * (dataLaw m S).real B := by positivity
    linarith
  linarith

/-- Theorem 4 (Obstruction to Monosemantic Optimal Local Minima):
For EVERY `1 ≤ k < m` and EVERY `S ∈ (0, 1)`, NO parameter `θ` achieving the
monosemantic optimum (`M(θ) = 1` and `L'_{m,k,S}(θ) = (m - k) v(S)`) is a
local minimum of the unconstrained loss `L'_{m,k,S}`. -/
theorem no_mono_opt_local_min {m k : ℕ} (hk0 : 1 ≤ k) (hkm : k < m)
    {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (θ : Params m k) (hM : monoIndex θ = 1) (hL : loss m k S θ = (m - k : ℝ) * v S) :
    ¬ IsLocalMin (loss m k S) θ := by
  let μ : ℝ := (1 - S) / 2
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
  -- Step 1: Extract the single feature `a j` read by each neuron `j`.
  have hrow : ∀ j : Fin k, ∃ a : Fin m, ∀ i : Fin m, i ≠ a → θ.W j i = 0 := by
    intro j
    by_cases h0 : rowNormSq θ.W j = 0
    · exact ⟨⟨0, by omega⟩, fun i _ => (rowNormSq_eq_zero_iff θ.W j).mp h0 i⟩
    · exact rowAlign_eq_one_exists_unique θ.W j h0 ((monoIndex_eq_one_iff θ).mp hM j h0)
  choose a ha using hrow
  let covered : Finset (Fin m) := (Finset.univ : Finset (Fin k)).image a
  let uncovered : Finset (Fin m) := Finset.univ \ covered
  have hcov_le : covered.card ≤ k := le_trans Finset.card_image_le (by simp)
  have huncov_card : uncovered.card = m - covered.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hindep_uncov : ∀ u ∈ uncovered, ∀ x y : Fin m → ℝ,
      (∀ r : Fin m, r ≠ u → x r = y r) → net θ x u = net θ y u := by
    intro u hu x y hxy
    have hnu : u ∉ covered := (Finset.mem_sdiff.mp hu).2
    have hWu : ∀ j : Fin k, θ.W j u = 0 := fun j =>
      ha j u fun heq => hnu (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
    unfold net hidden
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro j _
    congr 1; congr 1; congr 1
    apply Finset.sum_congr rfl; intro r _
    by_cases hru : r = u
    · subst hru; simp [hWu j]
    · rw [hxy r hru]
  have huncov_ge : ∀ u ∈ uncovered, v S ≤ coordLoss m k S θ u := fun u hu =>
    integral_sq_sub_ge_of_indep_coord hS0.le hS1.le u (continuous_net θ u) (hindep_uncov u hu)
  -- Step 2: Equality forces `|covered| = k`, `coordLoss i = 0` on `covered`, `coordLoss u = v S` on `uncovered`.
  have hsum_eq : ∑ i ∈ covered, coordLoss m k S θ i + ∑ u ∈ uncovered, coordLoss m k S θ u =
      ((m - k : ℕ) : ℝ) * v S := by
    rw [loss_eq_sum_coordLoss hS0.le hS1.le, ← Nat.cast_sub hkm.le] at hL
    have hpart := Finset.sum_sdiff (s₁ := covered) (s₂ := (Finset.univ : Finset (Fin m)))
      (f := fun i => coordLoss m k S θ i) (Finset.subset_univ _)
    have hsum_all : ∑ i : Fin m, coordLoss m k S θ i = loss m k S θ :=
      (loss_eq_sum_coordLoss hS0.le hS1.le θ).symm
    change ∑ i ∈ covered, coordLoss m k S θ i + ∑ u ∈ Finset.univ \ covered, coordLoss m k S θ u = _
    linarith [hpart, hsum_all, hL]
  have hcov_card : covered.card = k := by
    have h1 : ((m - covered.card : ℕ) : ℝ) * v S ≤ ∑ u ∈ uncovered, coordLoss m k S θ u := by
      calc ((m - covered.card : ℕ) : ℝ) * v S
          = (uncovered.card : ℝ) * v S := by rw [huncov_card]
        _ = ∑ _u ∈ uncovered, v S := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ uncovered, coordLoss m k S θ u := Finset.sum_le_sum huncov_ge
    have h2 : 0 ≤ ∑ i ∈ covered, coordLoss m k S θ i :=
      Finset.sum_nonneg fun i _ => coordLoss_nonneg S θ i
    have h3 : ((m - covered.card : ℕ) : ℝ) * v S ≤ ((m - k : ℕ) : ℝ) * v S := by linarith
    have h4 : m - covered.card ≤ m - k := by
      have hv := v_pos hS0 hS1
      have : ((m - covered.card : ℕ) : ℝ) ≤ ((m - k : ℕ) : ℝ) := by nlinarith
      exact Nat.cast_le.mp this
    omega
  have ha_inj : Function.Injective a := by
    have hcard : (Finset.univ.image a).card = (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact hcov_card
    intro x y hxy
    exact Finset.injOn_of_card_image_eq hcard (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hcov_zero : ∀ i ∈ covered, coordLoss m k S θ i = 0 := by
    have hsum_uncov_ge : ((m - k : ℕ) : ℝ) * v S ≤ ∑ u ∈ uncovered, coordLoss m k S θ u := by
      have huc : uncovered.card = m - k := by omega
      calc ((m - k : ℕ) : ℝ) * v S
          = (uncovered.card : ℝ) * v S := by rw [huc]
        _ = ∑ _u ∈ uncovered, v S := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ uncovered, coordLoss m k S θ u := Finset.sum_le_sum huncov_ge
    have hsum_cov_zero : ∑ i ∈ covered, coordLoss m k S θ i = 0 := by
      have hnn : 0 ≤ ∑ i ∈ covered, coordLoss m k S θ i :=
        Finset.sum_nonneg fun i _ => coordLoss_nonneg S θ i
      linarith
    intro i hi
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => coordLoss_nonneg S θ r)).mp hsum_cov_zero i hi
  have huncov_eq_v : ∀ u ∈ uncovered, coordLoss m k S θ u = v S := by
    have hsum_cov_zero : ∑ i ∈ covered, coordLoss m k S θ i = 0 :=
      Finset.sum_eq_zero hcov_zero
    have hsum_uncov_eq : ∑ u ∈ uncovered, (coordLoss m k S θ u - v S) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have huc : uncovered.card = m - k := by omega
      rw [huc]; linarith
    intro u hu
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r hr => sub_nonneg.mpr (huncov_ge r hr))).mp
      hsum_uncov_eq u hu
    linarith
  -- Step 3: Exact pointwise identities on `unitCube m`!
  have hnet_cov : ∀ i ∈ covered, ∀ x ∈ unitCube m, net θ x i = x i := by
    intro i hi x hx
    have h0 := eq_zero_on_unitCube_of_integral_sq_eq_zero hS0.le hS1
      ((continuous_apply i).sub (continuous_net θ i)) (hcov_zero i hi) x hx
    change x i - net θ x i = 0 at h0
    linarith
  have hnet_uncov : ∀ u ∈ uncovered, ∀ x ∈ unitCube m, net θ x u = μ := by
    intro u hu x hx
    have hcv := huncov_eq_v u hu
    unfold coordLoss at hcv
    rw [integral_sq_sub_of_indep_coord hS0.le hS1.le u (continuous_net θ u) (hindep_uncov u hu)] at hcv
    have hint0 : ∫ y, (net θ y u - μ) ^ 2 ∂(dataLaw m S) = 0 := by dsimp only [μ]; linarith
    have h0 := eq_zero_on_unitCube_of_integral_sq_eq_zero hS0.le hS1
      ((continuous_net θ u).sub continuous_const) hint0 x hx
    change net θ x u - μ = 0 at h0
    linarith
  -- Step 4: Fix neuron `j₀ = 0` (reading `a₀ = a j₀`) and an uncovered feature `u ∈ uncovered`.
  let j₀ : Fin k := ⟨0, hk0⟩
  let a₀ : Fin m := a j₀
  have ha₀_cov : a₀ ∈ covered := Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, rfl⟩
  have huncov_ne : uncovered.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := huncov_ne
  have ha₀_ne_u : a₀ ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ ha₀_cov)
  let w : ℝ := θ.W j₀ a₀
  let β₀ : ℝ := θ.β j₀
  have hhid_j₀ : ∀ x : Fin m → ℝ, hidden θ x j₀ = relu (w * x a₀ + β₀) := by
    intro x; unfold hidden; congr 1; congr 1
    rw [Finset.sum_eq_single a₀]
    · intro r _ hr; rw [ha j₀ r hr, zero_mul]
    · intro h; exact (h (Finset.mem_univ a₀)).elim
  have hhid_other_indep : ∀ j : Fin k, j ≠ j₀ → ∀ x y : Fin m → ℝ,
      (∀ r, r ≠ a₀ → x r = y r) → hidden θ x j = hidden θ y j := by
    intro j hj x y hxy
    unfold hidden; congr 1; congr 1
    apply Finset.sum_congr rfl; intro r _
    by_cases hra : r = a₀
    · subst hra; rw [ha j a₀ (fun h => hj (ha_inj h.symm)), zero_mul, zero_mul]
    · rw [hxy r hra]
  -- Evaluate along the 1D ray `ray t` = `t` at `a₀`, `0` elsewhere.
  let ray : ℝ → Fin m → ℝ := fun t r => if r = a₀ then t else 0
  have hray_mem : ∀ t ∈ Icc (0 : ℝ) 1, ray t ∈ unitCube m := by
    intro t ht r _; dsimp only [ray]; split_ifs
    · exact ht
    · exact ⟨le_rfl, zero_le_one⟩
  let C₀ : ℝ := ∑ j ∈ Finset.univ.erase j₀, θ.V a₀ j * hidden θ (ray 0) j + θ.c a₀
  have hray_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      θ.V a₀ j₀ * relu (w * t + β₀) + C₀ = t := by
    have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, θ.V a₀ j₀ * relu (w * t + β₀) + C₀ = t := by
      intro t ht
      have hnet_t := hnet_cov a₀ ha₀_cov (ray t) (hray_mem t ⟨ht.1.le, ht.2⟩)
      have hr0 : ray t a₀ = t := by simp [ray]
      rw [hr0] at hnet_t
      unfold net at hnet_t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hhid_j₀, hr0] at hnet_t
      have hrest : ∑ j ∈ Finset.univ.erase j₀, θ.V a₀ j * hidden θ (ray t) j =
          ∑ j ∈ Finset.univ.erase j₀, θ.V a₀ j * hidden θ (ray 0) j := by
        apply Finset.sum_congr rfl; intro j hj
        rw [hhid_other_indep j (Finset.mem_erase.mp hj).1 (ray t) (ray 0) (fun r hr => by simp [ray, hr])]
      rw [hrest, add_assoc] at hnet_t
      change relu (θ.V a₀ j₀ * relu (w * t + β₀) + C₀) = t at hnet_t
      by_contra hne
      have hle : θ.V a₀ j₀ * relu (w * t + β₀) + C₀ ≤ 0 := by
        by_contra hgt; push Not at hgt
        rw [relu_of_nonneg hgt.le] at hnet_t; exact hne hnet_t
      rw [relu_of_nonpos hle] at hnet_t; linarith [ht.1]
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hcont : Continuous (fun s : ℝ => θ.V a₀ j₀ * relu (w * s + β₀) + C₀) :=
        (continuous_const.mul (continuous_relu.comp ((continuous_const.mul continuous_id).add continuous_const))).add continuous_const
      have hlim1 : Tendsto (fun n : ℕ => θ.V a₀ j₀ * relu (w * (1 / ((n : ℝ) + 1)) + β₀) + C₀)
          atTop (𝓝 (θ.V a₀ j₀ * relu (w * 0 + β₀) + C₀)) :=
        (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have heq_seq : ∀ n : ℕ, θ.V a₀ j₀ * relu (w * (1 / ((n : ℝ) + 1)) + β₀) + C₀ = 1 / ((n : ℝ) + 1) := by
        intro n
        apply hpos _ ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]; linarith
      exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (heq_seq n).symm)
    · exact hpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
  -- Deduce `w * t + β₀ ≥ 0` on `[0, 1]`, `w ≠ 0`, `θ.V a₀ j₀ * w = 1`, `θ.V a₀ j₀ * β₀ + C₀ = 0`!
  have hlin_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w * t + β₀ := by
    intro t ht
    by_contra hneg; push Not at hneg
    have hcont : Continuous (fun s : ℝ => w * s + β₀) := (continuous_const.mul continuous_id).add continuous_const
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t)) (-(w * t + β₀) / 2) (by linarith)
    obtain ⟨a1, b1, ha1, hb1, hab, hsub⟩ := exists_subinterval_in_unit ht hδ_pos
    let s1 := (2 * a1 + b1) / 3
    let s2 := (a1 + 2 * b1) / 3
    have hs1_in : s1 ∈ Ioo a1 b1 := ⟨by dsimp only [s1]; linarith, by dsimp only [s1]; linarith⟩
    have hs2_in : s2 ∈ Ioo a1 b1 := ⟨by dsimp only [s2]; linarith, by dsimp only [s2]; linarith⟩
    have hs1_neg : w * s1 + β₀ < 0 := by
      have h1 := hδ (hsub s1 hs1_in); rw [Real.dist_eq, abs_lt] at h1; linarith
    have hs2_neg : w * s2 + β₀ < 0 := by
      have h2 := hδ (hsub s2 hs2_in); rw [Real.dist_eq, abs_lt] at h2; linarith
    have he1 := hray_eq s1 ⟨by linarith [hs1_in.1], by linarith [hs1_in.2]⟩
    have he2 := hray_eq s2 ⟨by linarith [hs2_in.1], by linarith [hs2_in.2]⟩
    rw [relu_of_nonpos hs1_neg.le] at he1
    rw [relu_of_nonpos hs2_neg.le] at he2
    have hlt : s1 < s2 := by dsimp only [s1, s2]; linarith
    linarith
  have hVw : θ.V a₀ j₀ * w = 1 := by
    have h0 := hray_eq 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hray_eq 1 ⟨zero_le_one, le_rfl⟩
    rw [relu_of_nonneg (hlin_nn 0 ⟨le_rfl, zero_le_one⟩)] at h0
    rw [relu_of_nonneg (hlin_nn 1 ⟨zero_le_one, le_rfl⟩)] at h1
    linarith
  have hw_ne : w ≠ 0 := fun h => by rw [h, mul_zero] at hVw; norm_num at hVw
  have hV_eq : θ.V a₀ j₀ = 1 / w := by rw [eq_div_iff hw_ne]; exact hVw
  -- Show `θ.V i j₀ = 0` for EVERY `i ≠ a₀`!
  have hV_col_zero : ∀ i : Fin m, i ≠ a₀ → θ.V i j₀ = 0 := by
    intro i hi
    -- Pick a point `x_base` with `net θ x_base i > 0` for both `x a₀ = 0` and `x a₀ = 1`
    let x0 : Fin m → ℝ := fun r => if r = i then 1 else 0
    let x1 : Fin m → ℝ := fun r => if r = a₀ then 1 else if r = i then 1 else 0
    have hx0_mem : x0 ∈ unitCube m := fun r _ => by dsimp only [x0]; split_ifs <;> norm_num
    have hx1_mem : x1 ∈ unitCube m := fun r _ => by dsimp only [x1]; split_ifs <;> norm_num
    have hval_eq : net θ x0 i = net θ x1 i ∧ 0 < net θ x0 i := by
      by_cases hic : i ∈ covered
      · rw [hnet_cov i hic x0 hx0_mem, hnet_cov i hic x1 hx1_mem]
        simp [x0, x1, hi]
      · have hiu : i ∈ uncovered := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hic⟩
        rw [hnet_uncov i hiu x0 hx0_mem, hnet_uncov i hiu x1 hx1_mem]
        exact ⟨rfl, hμ_pos⟩
    have hpos0 : 0 < ∑ j : Fin k, θ.V i j * hidden θ x0 j + θ.c i := by
      by_contra hle; push Not at hle
      have : net θ x0 i = 0 := relu_of_nonpos hle
      linarith [hval_eq.2]
    have hpos1 : 0 < ∑ j : Fin k, θ.V i j * hidden θ x1 j + θ.c i := by
      by_contra hle; push Not at hle
      have : net θ x1 i = 0 := relu_of_nonpos hle
      linarith [hval_eq.1, hval_eq.2]
    have hpre_eq : ∑ j : Fin k, θ.V i j * hidden θ x0 j + θ.c i =
        ∑ j : Fin k, θ.V i j * hidden θ x1 j + θ.c i := by
      have := hval_eq.1; unfold net at this
      rwa [relu_of_nonneg hpos0.le, relu_of_nonneg hpos1.le] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hpre_eq
    have hrest : ∑ j ∈ Finset.univ.erase j₀, θ.V i j * hidden θ x0 j =
        ∑ j ∈ Finset.univ.erase j₀, θ.V i j * hidden θ x1 j := by
      apply Finset.sum_congr rfl; intro j hj
      rw [hhid_other_indep j (Finset.mem_erase.mp hj).1 x0 x1 (fun r hr => by simp [x0, x1, hr])]
    rw [hrest, hhid_j₀, hhid_j₀] at hpre_eq
    have hx0a : x0 a₀ = 0 := by simp [x0, hi.symm]
    have hx1a : x1 a₀ = 1 := by simp [x1]
    rw [hx0a, hx1a, relu_of_nonneg (hlin_nn 0 ⟨le_rfl, zero_le_one⟩),
        relu_of_nonneg (hlin_nn 1 ⟨zero_le_one, le_rfl⟩)] at hpre_eq
    have hmul0 : θ.V i j₀ * w = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hw_ne
  -- Constant rest sums for `a₀` and `u` on `unitCube m`!
  have hrest_a₀ : ∀ x ∈ unitCube m,
      ∑ j ∈ Finset.univ.erase j₀, θ.V a₀ j * hidden θ x j + θ.c a₀ = -(β₀ / w) := by
    intro x hx
    -- Evaluate at `x'` agreeing with `x` everywhere except `x' a₀ = 1`
    let x' : Fin m → ℝ := fun r => if r = a₀ then 1 else x r
    have hx'_mem : x' ∈ unitCube m := fun r _ => by
      dsimp only [x']; split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hx r (Set.mem_univ _)
    have hnet1 := hnet_cov a₀ ha₀_cov x' hx'_mem
    have hx'a : x' a₀ = 1 := by simp [x']
    rw [hx'a] at hnet1
    unfold net at hnet1
    have hpos : 0 < ∑ j : Fin k, θ.V a₀ j * hidden θ x' j + θ.c a₀ := by
      by_contra hle; push Not at hle; rw [relu_of_nonpos hle] at hnet1; norm_num at hnet1
    rw [relu_of_nonneg hpos.le, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hhid_j₀, hx'a,
        relu_of_nonneg (hlin_nn 1 ⟨zero_le_one, le_rfl⟩), hV_eq] at hnet1
    have hsame : ∑ j ∈ Finset.univ.erase j₀, θ.V a₀ j * hidden θ x' j =
        ∑ j ∈ Finset.univ.erase j₀, θ.V a₀ j * hidden θ x j := by
      apply Finset.sum_congr rfl; intro j hj
      rw [hhid_other_indep j (Finset.mem_erase.mp hj).1 x' x (fun r hr => by simp [x', hr])]
    rw [hsame] at hnet1
    have hcalc : 1 / w * (w * 1 + β₀) = 1 + β₀ / w := by field_simp [hw_ne]
    linarith
  have hrest_u : ∀ x ∈ unitCube m,
      ∑ j ∈ Finset.univ.erase j₀, θ.V u j * hidden θ x j + θ.c u = μ := by
    intro x hx
    have hnetu := hnet_uncov u hu x hx
    unfold net at hnetu
    have hpos : 0 < ∑ j : Fin k, θ.V u j * hidden θ x j + θ.c u := by
      by_contra hle; push Not at hle; rw [relu_of_nonpos hle] at hnetu; linarith
    rw [relu_of_nonneg hpos.le, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        hV_col_zero u ha₀_ne_u.symm, zero_mul, zero_add] at hnetu
    exact hnetu
  -- Step 5: Construct the `O(ε)` perturbation `θ_ε → θ` strictly lowering `loss` for all `ε ∈ (0, 1)`!
  let pert : ℝ → Params m k := fun ε =>
    let β' : ℝ := if 0 < w then β₀ else β₀ + |w| * ε
    ( fun j r => if j = j₀ ∧ r = u then w * ε else θ.W j r
    , fun j => if j = j₀ then β' else θ.β j
    , fun i j =>
        if j = j₀ then
          if i = a₀ then 1 / (w * (1 + ε ^ 2))
          else if i = u then ε / (w * (1 + ε ^ 2))
          else 0
        else θ.V i j
    , fun i =>
        if i = a₀ then θ.c a₀ + β₀ / w - β' / (w * (1 + ε ^ 2)) + (ε ^ 2 - ε) * μ / (1 + ε ^ 2)
        else if i = u then θ.c u - ε * β' / (w * (1 + ε ^ 2)) + (1 - ε) * μ / (1 + ε ^ 2) - μ
        else θ.c i )
  -- Continuity of `pert` at `0` with `pert 0 = θ`!
  have hpert0 : pert 0 = θ := by
    have hβ'0 : (if 0 < w then β₀ else β₀ + |w| * (0 : ℝ)) = β₀ := by split_ifs <;> ring
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext j r; change (if j = j₀ ∧ r = u then w * 0 else θ.W j r) = θ.W j r
      by_cases h : j = j₀ ∧ r = u
      · rw [if_pos h, mul_zero, h.1, h.2]; exact (ha j₀ u ha₀_ne_u.symm).symm
      · rw [if_neg h]
    · ext j; change (if j = j₀ then (if 0 < w then β₀ else β₀ + |w| * 0) else θ.β j) = θ.β j
      by_cases hj : j = j₀
      · rw [if_pos hj, hj, hβ'0]
      · rw [if_neg hj]
    · ext i j
      change (if j = j₀ then if i = a₀ then 1 / (w * (1 + (0 : ℝ) ^ 2))
        else if i = u then 0 / (w * (1 + (0 : ℝ) ^ 2)) else 0 else θ.V i j) = θ.V i j
      by_cases hj : j = j₀
      · rw [if_pos hj, hj]
        by_cases ha0 : i = a₀
        · rw [if_pos ha0, ha0, hV_eq]; ring
        · rw [if_neg ha0]
          by_cases hiu : i = u
          · rw [if_pos hiu, hiu, hV_col_zero u ha₀_ne_u.symm]; ring
          · rw [if_neg hiu]; exact (hV_col_zero i ha0).symm
      · rw [if_neg hj]
    · ext i
      change (if i = a₀ then θ.c a₀ + β₀ / w - (if 0 < w then β₀ else β₀ + |w| * 0) / (w * (1 + (0 : ℝ) ^ 2)) +
          ((0 : ℝ) ^ 2 - 0) * μ / (1 + (0 : ℝ) ^ 2)
        else if i = u then θ.c u - 0 * (if 0 < w then β₀ else β₀ + |w| * 0) / (w * (1 + (0 : ℝ) ^ 2)) +
          (1 - 0) * μ / (1 + (0 : ℝ) ^ 2) - μ
        else θ.c i) = θ.c i
      by_cases ha0 : i = a₀
      · rw [if_pos ha0, ha0, hβ'0]; ring
      · rw [if_neg ha0]
        by_cases hiu : i = u
        · rw [if_pos hiu, hiu]; ring
        · rw [if_neg hiu]
  have hpert_cont : ContinuousAt pert 0 := by
    have hden_ne : (w * (1 + (0 : ℝ) ^ 2)) ≠ 0 := by simpa using hw_ne
    have h10_ne : (1 + (0 : ℝ) ^ 2 : ℝ) ≠ 0 := by norm_num
    have hβ'_cont : ContinuousAt (fun ε : ℝ => if 0 < w then β₀ else β₀ + |w| * ε) 0 := by
      by_cases hw : 0 < w
      · simp only [hw, ↓reduceIte]; exact continuousAt_const
      · simp only [hw, ↓reduceIte]; exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_))
    · refine continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun r => ?_
      change ContinuousAt (fun ε : ℝ => if j = j₀ ∧ r = u then w * ε else θ.W j r) 0
      by_cases h : j = j₀ ∧ r = u
      · simp only [h]; exact continuousAt_const.mul continuousAt_id
      · simp only [h, ↓reduceIte]; exact continuousAt_const
    · refine continuousAt_pi.mpr fun j => ?_
      change ContinuousAt (fun ε : ℝ => if j = j₀ then (if 0 < w then β₀ else β₀ + |w| * ε) else θ.β j) 0
      by_cases hj : j = j₀
      · simp only [hj, ↓reduceIte]; exact hβ'_cont
      · simp only [hj, ↓reduceIte]; exact continuousAt_const
    · refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
      change ContinuousAt (fun ε : ℝ => if j = j₀ then if i = a₀ then 1 / (w * (1 + ε ^ 2))
        else if i = u then ε / (w * (1 + ε ^ 2)) else 0 else θ.V i j) 0
      by_cases hj : j = j₀
      · simp only [hj, ↓reduceIte]
        by_cases ha0 : i = a₀
        · simp only [ha0, ↓reduceIte]
          exact continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))) hden_ne
        · simp only [ha0, ↓reduceIte]
          by_cases hiu : i = u
          · simp only [hiu, ↓reduceIte]
            exact continuousAt_id.div (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))) hden_ne
          · simp only [hiu, ↓reduceIte]; exact continuousAt_const
      · simp only [hj, ↓reduceIte]; exact continuousAt_const
    · refine continuousAt_pi.mpr fun i => ?_
      change ContinuousAt (fun ε : ℝ =>
        if i = a₀ then θ.c a₀ + β₀ / w - (if 0 < w then β₀ else β₀ + |w| * ε) / (w * (1 + ε ^ 2)) +
          (ε ^ 2 - ε) * μ / (1 + ε ^ 2)
        else if i = u then θ.c u - ε * (if 0 < w then β₀ else β₀ + |w| * ε) / (w * (1 + ε ^ 2)) +
          (1 - ε) * μ / (1 + ε ^ 2) - μ
        else θ.c i) 0
      by_cases ha0 : i = a₀
      · simp only [ha0, ↓reduceIte]
        exact ((continuousAt_const.sub
          (hβ'_cont.div (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))) hden_ne)).add
          (((continuousAt_id.pow 2).sub continuousAt_id).mul continuousAt_const |>.div
            (continuousAt_const.add (continuousAt_id.pow 2)) h10_ne))
      · simp only [ha0, ↓reduceIte]
        by_cases hiu : i = u
        · simp only [hiu, ↓reduceIte]
          exact ((continuousAt_const.sub
            ((continuousAt_id.mul hβ'_cont).div
              (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))) hden_ne)).add
            (((continuousAt_const.sub continuousAt_id).mul continuousAt_const).div
              (continuousAt_const.add (continuousAt_id.pow 2)) h10_ne)).sub continuousAt_const
        · simp only [hiu, ↓reduceIte]; exact continuousAt_const
  -- For EVERY `ε ∈ (0, 1)`, `loss m k S (pert ε) < loss m k S θ`!
  have hpert_lt : ∀ ε : ℝ, 0 < ε → ε < 1 → loss m k S (pert ε) < loss m k S θ := by
    intro ε hε0 hε1
    let β' : ℝ := if 0 < w then β₀ else β₀ + |w| * ε
    let ℓ₁ : ℝ → ℝ → ℝ := fun x₁ x₂ => (x₁ + ε * x₂ + (ε ^ 2 - ε) * μ) / (1 + ε ^ 2)
    let ℓ₂ : ℝ → ℝ → ℝ := fun x₁ x₂ => (ε * (x₁ + ε * x₂) + (1 - ε) * μ) / (1 + ε ^ 2)
    have hden : 0 < 1 + ε ^ 2 := by positivity
    have hhid_pert_j₀ : ∀ x ∈ unitCube m, hidden (pert ε) x j₀ = w * (x a₀ + ε * x u) + β' := by
      intro x hx
      unfold hidden
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha₀_ne_u.symm, Finset.mem_univ u⟩)]
      have hrest0 : ∑ r ∈ (Finset.univ.erase a₀).erase u, (pert ε).W j₀ r * x r = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        simp only [Finset.mem_erase] at hr
        have h1 : ¬ (j₀ = j₀ ∧ r = u) := fun h => hr.1 h.2
        have hW : (pert ε).W j₀ r = θ.W j₀ r := by dsimp only [pert, Params.W]; rw [if_neg h1]
        rw [hW, ha j₀ r hr.2.1, zero_mul]
      rw [hrest0, add_zero]
      have hwa : (pert ε).W j₀ a₀ = w := by dsimp only [pert, Params.W]; rw [if_neg (fun h => ha₀_ne_u h.2)]; rfl
      have hwu : (pert ε).W j₀ u = w * ε := by dsimp only [pert, Params.W]; rw [if_pos ⟨rfl, rfl⟩]
      have hβp : (pert ε).β j₀ = β' := by dsimp only [pert, Params.β]; rw [if_pos rfl]
      rw [hwa, hwu, hβp]
      have hlin : w * x a₀ + w * ε * x u + β' = w * (x a₀ + ε * x u) + β' := by ring
      rw [hlin]
      apply relu_of_nonneg
      dsimp only [β']
      split_ifs with hwpos
      · have h0 := hlin_nn (x a₀) (hx a₀ (Set.mem_univ _))
        have hxu := (hx u (Set.mem_univ _)).1
        have hmul_nn : 0 ≤ w * (ε * x u) := mul_nonneg hwpos.le (mul_nonneg hε0.le hxu)
        linarith
      · have hwneg : w < 0 := lt_of_le_of_ne (le_of_not_gt hwpos) hw_ne
        rw [abs_of_neg hwneg]
        have h1 := hlin_nn 1 ⟨zero_le_one, le_rfl⟩
        have hxa := (hx a₀ (Set.mem_univ _)).2
        have hxu := (hx u (Set.mem_univ _)).2
        have h1' : w * 1 ≤ w * x a₀ := by nlinarith
        have h2' : 0 ≤ w * ε * (x u - 1) :=
          mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hwneg.le hε0.le) (by linarith)
        linarith
    have hhid_pert_other : ∀ j : Fin k, j ≠ j₀ → ∀ x : Fin m → ℝ, hidden (pert ε) x j = hidden θ x j := by
      intro j hj x; unfold hidden; congr 1; congr 1
      · apply Finset.sum_congr rfl; intro r _
        dsimp only [pert, Params.W]; rw [if_neg (fun h => hj h.1)]
      · dsimp only [pert, Params.β]; rw [if_neg hj]
    have hnet_pert_other : ∀ i : Fin m, i ≠ a₀ → i ≠ u → ∀ x ∈ unitCube m,
        net (pert ε) x i = net θ x i := by
      intro i hi0 hiu x _
      unfold net
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hv0 : (pert ε).V i j₀ = 0 := by dsimp only [pert, Params.V]; rw [if_pos rfl, if_neg hi0, if_neg hiu]
      have hvθ : θ.V i j₀ = 0 := hV_col_zero i hi0
      have hcp : (pert ε).c i = θ.c i := by dsimp only [pert, Params.c]; rw [if_neg hi0, if_neg hiu]
      rw [hv0, hvθ, zero_mul, zero_mul, zero_add, zero_add, hcp]
      congr 1; congr 1
      apply Finset.sum_congr rfl; intro j hj
      have hjne := (Finset.mem_erase.mp hj).1
      have hvp : (pert ε).V i j = θ.V i j := by dsimp only [pert, Params.V]; rw [if_neg hjne]
      rw [hvp, hhid_pert_other j hjne x]
    have hnet_pert_a₀ : ∀ x ∈ unitCube m, net (pert ε) x a₀ = relu (ℓ₁ (x a₀) (x u)) := by
      intro x hx
      unfold net
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hhid_pert_j₀ x hx]
      have hv : (pert ε).V a₀ j₀ = 1 / (w * (1 + ε ^ 2)) := by dsimp only [pert, Params.V]; rw [if_pos rfl, if_pos rfl]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, (pert ε).V a₀ j * hidden (pert ε) x j =
          ∑ j ∈ Finset.univ.erase j₀, θ.V a₀ j * hidden θ x j := by
        apply Finset.sum_congr rfl; intro j hj
        have hjne := (Finset.mem_erase.mp hj).1
        have hVp : (pert ε).V a₀ j = θ.V a₀ j := by dsimp only [pert, Params.V]; rw [if_neg hjne]
        rw [hVp, hhid_pert_other j hjne x]
      have hc : (pert ε).c a₀ = θ.c a₀ + β₀ / w - β' / (w * (1 + ε ^ 2)) + (ε ^ 2 - ε) * μ / (1 + ε ^ 2) := by
        dsimp only [pert, Params.c]; rw [if_pos rfl]
      rw [hv, hrest, hc]
      have hsum_c := hrest_a₀ x hx
      congr 1; dsimp only [ℓ₁]
      have h1 : ∑ j ∈ Finset.univ.erase j₀, θ.V a₀ j * hidden θ x j + θ.c a₀ = -(β₀ / w) := hsum_c
      have h2 : 1 / (w * (1 + ε ^ 2)) * (w * (x a₀ + ε * x u) + β') - β' / (w * (1 + ε ^ 2)) =
          (x a₀ + ε * x u) / (1 + ε ^ 2) := by field_simp [hw_ne, hden.ne']; ring
      have h3 : (x a₀ + ε * x u) / (1 + ε ^ 2) + (ε ^ 2 - ε) * μ / (1 + ε ^ 2) =
          (x a₀ + ε * x u + (ε ^ 2 - ε) * μ) / (1 + ε ^ 2) := by ring
      linarith
    have hnet_pert_u : ∀ x ∈ unitCube m, net (pert ε) x u = relu (ℓ₂ (x a₀) (x u)) := by
      intro x hx
      unfold net
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hhid_pert_j₀ x hx]
      have hv : (pert ε).V u j₀ = ε / (w * (1 + ε ^ 2)) := by
        dsimp only [pert, Params.V]; rw [if_pos rfl, if_neg ha₀_ne_u.symm, if_pos rfl]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, (pert ε).V u j * hidden (pert ε) x j =
          ∑ j ∈ Finset.univ.erase j₀, θ.V u j * hidden θ x j := by
        apply Finset.sum_congr rfl; intro j hj
        have hjne := (Finset.mem_erase.mp hj).1
        have hVp : (pert ε).V u j = θ.V u j := by dsimp only [pert, Params.V]; rw [if_neg hjne]
        rw [hVp, hhid_pert_other j hjne x]
      have hc : (pert ε).c u = θ.c u - ε * β' / (w * (1 + ε ^ 2)) + (1 - ε) * μ / (1 + ε ^ 2) - μ := by
        dsimp only [pert, Params.c]; rw [if_neg ha₀_ne_u.symm, if_pos rfl]
      rw [hv, hrest, hc]
      have hsum_c := hrest_u x hx
      congr 1; dsimp only [ℓ₂]
      have h2 : ε / (w * (1 + ε ^ 2)) * (w * (x a₀ + ε * x u) + β') - ε * β' / (w * (1 + ε ^ 2)) =
          ε * (x a₀ + ε * x u) / (1 + ε ^ 2) := by field_simp [hw_ne, hden.ne']; ring
      have h3 : ε * (x a₀ + ε * x u) / (1 + ε ^ 2) + (1 - ε) * μ / (1 + ε ^ 2) =
          (ε * (x a₀ + ε * x u) + (1 - ε) * μ) / (1 + ε ^ 2) := by ring
      linarith
    -- Compare coordinate losses!
    rw [loss_eq_sum_coordLoss hS0.le hS1.le (pert ε), loss_eq_sum_coordLoss hS0.le hS1.le θ]
    let pairSet : Finset (Fin m) := {a₀, u}
    rw [← Finset.sum_sdiff (Finset.subset_univ pairSet), ← Finset.sum_sdiff (Finset.subset_univ pairSet)]
    have hrest_eq : ∑ i ∈ Finset.univ \ pairSet, coordLoss m k S (pert ε) i =
        ∑ i ∈ Finset.univ \ pairSet, coordLoss m k S θ i := by
      apply Finset.sum_congr rfl; intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, pairSet, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hi
      unfold coordLoss
      apply integral_congr_ae
      filter_upwards [ae_mem_unitCube_dataLaw m hS0.le hS1.le] with x hx
      rw [hnet_pert_other i hi.1 hi.2 x hx]
    have hpair_θ : ∑ i ∈ pairSet, coordLoss m k S θ i = v S := by
      simp only [pairSet, Finset.sum_pair ha₀_ne_u, hcov_zero a₀ ha₀_cov, huncov_eq_v u hu, zero_add]
    have hpair_pert : ∑ i ∈ pairSet, coordLoss m k S (pert ε) i < v S := by
      simp only [pairSet, Finset.sum_pair ha₀_ne_u]
      unfold coordLoss
      have hi0 : Integrable (fun x : Fin m → ℝ => (x a₀ - net (pert ε) x a₀) ^ 2) (dataLaw m S) :=
        integrable_dataLaw_of_continuous hS0.le hS1.le (((continuous_apply a₀).sub (continuous_net (pert ε) a₀)).pow 2)
      have hiu : Integrable (fun x : Fin m → ℝ => (x u - net (pert ε) x u) ^ 2) (dataLaw m S) :=
        integrable_dataLaw_of_continuous hS0.le hS1.le (((continuous_apply u).sub (continuous_net (pert ε) u)).pow 2)
      rw [← integral_add hi0 hiu]
      have hae : ∀ᵐ x ∂(dataLaw m S),
          (x a₀ - net (pert ε) x a₀) ^ 2 + (x u - net (pert ε) x u) ^ 2 =
          (x a₀ - relu (ℓ₁ (x a₀) (x u))) ^ 2 + (x u - relu (ℓ₂ (x a₀) (x u))) ^ 2 := by
        filter_upwards [ae_mem_unitCube_dataLaw m hS0.le hS1.le] with x hx
        rw [hnet_pert_a₀ x hx, hnet_pert_u x hx]
      rw [integral_congr_ae hae]
      have hcont_p : Continuous (fun p : ℝ × ℝ =>
          (p.1 - relu (ℓ₁ p.1 p.2)) ^ 2 + (p.2 - relu (ℓ₂ p.1 p.2)) ^ 2) := by
        have c1 : Continuous (fun p : ℝ × ℝ => ℓ₁ p.1 p.2) :=
          ((continuous_fst.add (continuous_const.mul continuous_snd)).add continuous_const).div_const (1 + ε ^ 2)
        have c2 : Continuous (fun p : ℝ × ℝ => ℓ₂ p.1 p.2) :=
          ((continuous_const.mul (continuous_fst.add (continuous_const.mul continuous_snd))).add continuous_const).div_const (1 + ε ^ 2)
        exact ((continuous_pow 2).comp (continuous_fst.sub (continuous_relu.comp c1))).add
          ((continuous_pow 2).comp (continuous_snd.sub (continuous_relu.comp c2)))
      rw [integral_dataLaw_two_coords hS0.le hS1.le ha₀_ne_u
        (f := fun x₁ x₂ => (x₁ - relu (ℓ₁ x₁ x₂)) ^ 2 + (x₂ - relu (ℓ₂ x₁ x₂)) ^ 2) hcont_p]
      have hsave := clipped_proj_2d_saving hS0 hS1 hε0 hε1
      have hpos_s : 0 < S ^ 2 * ((1 - S) ^ 2 / 4) * (ε ^ 2 * (1 - ε) ^ 2 / (1 + ε ^ 2) ^ 2) := by
        have : 0 < 1 - S := sub_pos.mpr hS1
        have : 0 < 1 - ε := sub_pos.mpr hε1
        positivity
      linarith
    linarith
  -- Step 6: Contradict `IsLocalMin (loss m k S) θ`!
  intro hloc
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), loss m k S θ ≤ loss m k S (pert ε) := by
    have ht : Tendsto pert (𝓝 (0 : ℝ)) (𝓝 θ) := by rwa [← hpert0]
    exact ht.eventually hloc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  linarith [hδ hε_dist, hpert_lt ε hε0 hε1]


/-! ## Section 7: Theorem 5 — Full-Rank & Unequal-Loss Local Minima (Part 2 at Full Generality) -/

/-- Compactness tube lemma: if `F : Params m k → (Fin m → ℝ) → ℝ` is continuous in both variables
and strictly negative on `{θ} × [0, 1]^m`, then it remains strictly negative on `[0, 1]^m`
throughout a neighborhood of `θ` in `Params m k`. -/
private lemma eventually_forall_unitCube_neg {m k : ℕ}
    {F : Params m k → (Fin m → ℝ) → ℝ} (hF : Continuous (Function.uncurry F))
    {θ : Params m k} (hneg : ∀ x ∈ unitCube m, F θ x < 0) :
    ∀ᶠ θ' in 𝓝 θ, ∀ x ∈ unitCube m, F θ' x < 0 := by
  have hopen : IsOpen {p : Params m k × (Fin m → ℝ) | F p.1 p.2 < 0} :=
    isOpen_lt hF continuous_const
  have hsub : ({θ} : Set (Params m k)) ×ˢ unitCube m ⊆ {p : Params m k × (Fin m → ℝ) | F p.1 p.2 < 0} := by
    rintro ⟨θ', x⟩ ⟨hθ', hx⟩
    rw [Set.mem_singleton_iff] at hθ'
    subst hθ'; exact hneg x hx
  obtain ⟨U, V, hU_open, _, hθU, hcubeV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_unitCube m) hopen hsub
  have hθ_mem : θ ∈ U := hθU (Set.mem_singleton θ)
  filter_upwards [hU_open.mem_nhds hθ_mem] with θ' hθ' x hx
  exact hUV (show (θ', x) ∈ U ×ˢ V from ⟨hθ', hcubeV hx⟩)

private lemma continuous_uncurry_hidden {m k : ℕ} (j : Fin k) :
    Continuous (Function.uncurry fun (θ : Params m k) (x : Fin m → ℝ) => hidden θ x j) := by
  unfold Function.uncurry hidden
  apply continuous_relu.comp
  refine Continuous.add ?_ ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  apply continuous_finsetSum; intro r _
  have hW : Continuous (fun p : Params m k × (Fin m → ℝ) => p.1.W j r) :=
    (continuous_apply r).comp ((continuous_apply j).comp (continuous_fst.comp continuous_fst))
  have hx : Continuous (fun p : Params m k × (Fin m → ℝ) => p.2 r) :=
    (continuous_apply r).comp continuous_snd
  exact hW.mul hx

private lemma continuous_uncurry_outputPre {m k : ℕ} (i : Fin m) :
    Continuous (Function.uncurry fun (θ : Params m k) (x : Fin m → ℝ) =>
      ∑ j : Fin k, θ.V i j * hidden θ x j + θ.c i) := by
  unfold Function.uncurry
  refine Continuous.add ?_
    ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))
  apply continuous_finsetSum; intro j _
  have hV : Continuous (fun p : Params m k × (Fin m → ℝ) => p.1.V i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))
  exact hV.mul (continuous_uncurry_hidden j)

/-- Helper A: Any parameter `θ` that reconstructs `i ∈ active` exactly on `[0, 1]^m` and has
strictly negative output pre-activations on `[0, 1]^m` for all `i ∉ active` is a local minimum
over the FULL unconstrained parameter space `Params m k`, with exact loss `(m - |active|) (1 - S) / 3`. -/
private lemma local_min_of_exact_and_dead_outputs {m k : ℕ} {S : ℝ}
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (θ : Params m k) (active : Finset (Fin m))
    (hexact : ∀ i ∈ active, ∀ x ∈ unitCube m, net θ x i = x i)
    (hdead : ∀ i ∉ active, ∀ x ∈ unitCube m, ∑ j : Fin k, θ.V i j * hidden θ x j + θ.c i < 0) :
    loss m k S θ = ((m - active.card : ℕ) : ℝ) * ((1 - S) / 3) ∧ IsLocalMin (loss m k S) θ := by
  have hloss_θ : loss m k S θ = ((m - active.card : ℕ) : ℝ) * ((1 - S) / 3) := by
    rw [loss_eq_sum_coordLoss hS0 hS1]
    have hterm : ∀ i : Fin m, coordLoss m k S θ i = if i ∈ active then 0 else (1 - S) / 3 := by
      intro i
      unfold coordLoss
      split_ifs with hi
      · have hae : ∀ᵐ x ∂(dataLaw m S), (x i - net θ x i) ^ 2 = 0 := by
          filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
          rw [hexact i hi x hx, sub_self, zero_pow two_ne_zero]
        rw [integral_congr_ae hae, integral_zero]
      · have hae : ∀ᵐ x ∂(dataLaw m S), (x i - net θ x i) ^ 2 = (x i) ^ 2 := by
          filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
          unfold net; rw [relu_of_nonpos (hdead i hi x hx).le, sub_zero]
        rw [integral_congr_ae hae, integral_dataLaw_coord hS0 hS1 i (continuous_pow 2),
            sparseUnif_second_moment hS0 hS1]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i => i ∉ active) = Finset.univ \ active := by
      ext i; simp
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨hloss_θ, ?_⟩
  have hev_i : ∀ i : Fin m, i ∉ active →
      ∀ᶠ θ' in 𝓝 θ, ∀ x ∈ unitCube m, ∑ j : Fin k, θ'.V i j * hidden θ' x j + θ'.c i < 0 :=
    fun i hi => eventually_forall_unitCube_neg (continuous_uncurry_outputPre i) (hdead i hi)
  have hev_all : ∀ᶠ θ' in 𝓝 θ, ∀ i : Fin m, i ∉ active →
      ∀ x ∈ unitCube m, ∑ j : Fin k, θ'.V i j * hidden θ' x j + θ'.c i < 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ active
    · exact Filter.Eventually.of_forall fun _ h => (h hi).elim
    · filter_upwards [hev_i i hi] with θ' hθ' _; exact hθ'
  filter_upwards [hev_all] with θ' hθ'
  rw [hloss_θ, loss_eq_sum_coordLoss hS0 hS1]
  have hge : ∀ i : Fin m, (if i ∈ active then (0 : ℝ) else (1 - S) / 3) ≤ coordLoss m k S θ' i := by
    intro i
    split_ifs with hi
    · exact coordLoss_nonneg S θ' i
    · unfold coordLoss
      have hae : ∀ᵐ x ∂(dataLaw m S), (x i - net θ' x i) ^ 2 = (x i) ^ 2 := by
        filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
        unfold net; rw [relu_of_nonpos (hθ' i hi x hx).le, sub_zero]
      rw [integral_congr_ae hae, integral_dataLaw_coord hS0 hS1 i (continuous_pow 2),
          sparseUnif_second_moment hS0 hS1]
  calc ((m - active.card : ℕ) : ℝ) * ((1 - S) / 3)
      = ∑ i : Fin m, (if i ∈ active then (0 : ℝ) else (1 - S) / 3) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i => i ∉ active) = Finset.univ \ active := by
          ext i; simp
        rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ i : Fin m, coordLoss m k S θ' i := Finset.sum_le_sum fun i _ => hge i

/-- Helper B: Any parameter `θ` whose hidden pre-activations are strictly negative everywhere on
`[0, 1]^m` and whose output biases equal `(1 - S)/2` is a local minimum over the FULL parameter
space `Params m k`, with exact loss `m * v(S)`. -/
private lemma local_min_of_dead_hidden {m k : ℕ} {S : ℝ}
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (θ : Params m k)
    (hdead : ∀ j : Fin k, ∀ x ∈ unitCube m, ∑ r : Fin m, θ.W j r * x r + θ.β j < 0)
    (hc : ∀ i : Fin m, θ.c i = (1 - S) / 2) :
    loss m k S θ = (m : ℝ) * v S ∧ IsLocalMin (loss m k S) θ := by
  have hloss_θ : loss m k S θ = (m : ℝ) * v S := by
    rw [loss_eq_sum_coordLoss hS0 hS1]
    have hterm : ∀ i : Fin m, coordLoss m k S θ i = v S := by
      intro i; unfold coordLoss
      have hae : ∀ᵐ x ∂(dataLaw m S), (x i - net θ x i) ^ 2 = (x i - (1 - S) / 2) ^ 2 := by
        filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
        unfold net
        have h0 : ∑ j : Fin k, θ.V i j * hidden θ x j = 0 := by
          apply Finset.sum_eq_zero; intro j _
          unfold hidden; rw [relu_of_nonpos (hdead j x hx).le, mul_zero]
        rw [h0, zero_add, hc i, relu_of_nonneg (by linarith)]
      rw [integral_congr_ae hae, integral_dataLaw_coord hS0 hS1 i (f := fun t => (t - (1 - S) / 2) ^ 2)
        ((continuous_id.sub continuous_const).pow 2), sparseUnif_sq_sub hS0 hS1 ((1 - S) / 2)]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine ⟨hloss_θ, ?_⟩
  have hev_j : ∀ j : Fin k,
      ∀ᶠ θ' in 𝓝 θ, ∀ x ∈ unitCube m, ∑ r : Fin m, θ'.W j r * x r + θ'.β j < 0 := by
    intro j
    apply eventually_forall_unitCube_neg _ (hdead j)
    unfold Function.uncurry
    refine Continuous.add ?_
      ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    apply continuous_finsetSum; intro r _
    exact ((continuous_apply r).comp ((continuous_apply j).comp (continuous_fst.comp continuous_fst))).mul
      ((continuous_apply r).comp continuous_snd)
  have hev_all : ∀ᶠ θ' in 𝓝 θ, ∀ j : Fin k, ∀ x ∈ unitCube m,
      ∑ r : Fin m, θ'.W j r * x r + θ'.β j < 0 := Filter.eventually_all.mpr hev_j
  filter_upwards [hev_all] with θ' hθ'
  rw [hloss_θ, loss_eq_sum_coordLoss hS0 hS1]
  have hge : ∀ i : Fin m, v S ≤ coordLoss m k S θ' i := by
    intro i; unfold coordLoss
    have hae : ∀ᵐ x ∂(dataLaw m S), (x i - net θ' x i) ^ 2 = (x i - relu (θ'.c i)) ^ 2 := by
      filter_upwards [ae_mem_unitCube_dataLaw m hS0 hS1] with x hx
      unfold net
      have h0 : ∑ j : Fin k, θ'.V i j * hidden θ' x j = 0 := by
        apply Finset.sum_eq_zero; intro j _
        unfold hidden; rw [relu_of_nonpos (hθ' j x hx).le, mul_zero]
      rw [h0, zero_add]
    rw [integral_congr_ae hae, integral_dataLaw_coord hS0 hS1 i (f := fun t => (t - relu (θ'.c i)) ^ 2)
      ((continuous_id.sub continuous_const).pow 2)]
    exact sparseUnif_sq_sub_ge hS0 hS1 _
  calc (m : ℝ) * v S = ∑ _i : Fin m, v S := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin m, coordLoss m k S θ' i := Finset.sum_le_sum fun i _ => hge i

/-- Explicit invertible `±1` matrix `A_k` of order `k ≥ 2`:
for `k = 2`, `[[1, 1], [1, -1]]`; for `k ≥ 3`, `J_k - 2 I_k`. -/
def polyMat (k : ℕ) (j r : Fin k) : ℝ :=
  if k = 2 then
    if (j : ℕ) = 1 ∧ (r : ℕ) = 1 then -1 else 1
  else
    if j = r then -1 else 1

/-- Explicit closed-form inverse `A_k⁻¹` for `k ≥ 2`. -/
def polyMatInv (k : ℕ) (r j : Fin k) : ℝ :=
  if k = 2 then
    if (r : ℕ) = 1 ∧ (j : ℕ) = 1 then -1 / 2 else 1 / 2
  else
    if r = j then 1 / (2 * ((k : ℝ) - 2)) - 1 / 2 else 1 / (2 * ((k : ℝ) - 2))

lemma polyMat_sq_entry {k : ℕ} (j r : Fin k) : (polyMat k j r) ^ 2 = 1 := by
  unfold polyMat; split_ifs <;> norm_num

lemma polyMatInv_mul_polyMat {k : ℕ} (hk2 : 2 ≤ k) (r s : Fin k) :
    ∑ j : Fin k, polyMatInv k r j * polyMat k j s = if r = s then 1 else 0 := by
  by_cases hk : k = 2
  · subst hk
    fin_cases r <;> fin_cases s <;>
      simp [polyMatInv, polyMat, Fin.sum_univ_two] <;> norm_num
  · have hk3 : 3 ≤ k := by omega
    have hden : (k : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have hterm : ∀ j : Fin k, polyMatInv k r j * polyMat k j s =
        (if r = j then (1 / (2 * ((k : ℝ) - 2)) - 1 / 2) else 1 / (2 * ((k : ℝ) - 2))) *
        (if j = s then -1 else 1) := by
      intro j; simp [polyMatInv, polyMat, hk]
    simp_rw [hterm]
    let c : ℝ := 1 / (2 * ((k : ℝ) - 2))
    have hsum_c : ∑ j : Fin k, (if r = j then c - 1 / 2 else c) * (if j = s then (-1 : ℝ) else 1) =
        if r = s then 1 else 0 := by
      have hexp : ∀ j : Fin k,
          (if r = j then c - 1 / 2 else c) * (if j = s then (-1 : ℝ) else 1) =
          c + (if j = s then -2 * c else 0) + (if r = j then -1 / 2 else 0) +
            (if r = j ∧ j = s then 1 else 0) := by
        intro j
        by_cases h1 : r = j
        · by_cases h2 : j = s
          · subst h1; subst h2; simp; ring
          · subst h1; simp [h2]; ring
        · by_cases h2 : j = s
          · subst h2; simp [h1]; ring
          · simp [h1, h2]
      simp_rw [hexp, Finset.sum_add_distrib]
      have h1 : ∑ _j : Fin k, c = (k : ℝ) * c := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have h2 : ∑ j : Fin k, (if j = s then -2 * c else (0 : ℝ)) = -2 * c := by simp
      have h3 : ∑ j : Fin k, (if r = j then (-1 / 2 : ℝ) else 0) = -1 / 2 := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro h; exact (h (Finset.mem_univ r)).elim
      have h4 : ∑ j : Fin k, (if r = j ∧ j = s then (1 : ℝ) else 0) = if r = s then 1 else 0 := by
        split_ifs with hrs
        · subst hrs
          rw [Finset.sum_eq_single r]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro h; exact (h (Finset.mem_univ r)).elim
        · apply Finset.sum_eq_zero; intro j _
          have : ¬ (r = j ∧ j = s) := fun ⟨h1, h2⟩ => hrs (h1.trans h2)
          simp [this]
      rw [h1, h2, h3, h4]
      have hc_id : (k : ℝ) * c + -2 * c + -1 / 2 = 0 := by
        dsimp only [c]; field_simp [hden]; ring
      linarith
    exact hsum_c

/-- Full-rank active-hidden monosemantic local minimum on features `0, ..., k - 1`
(dead outputs on `k, ..., m - 1`). -/
def monoFullRankMin (m k : ℕ) : Params m k :=
  ( fun j i => if (j : ℕ) = (i : ℕ) then 1 else 0
  , fun _ => 1
  , fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0
  , fun i => if (i : ℕ) < k then -1 else -1 )

/-- Full-rank active-hidden maximally polysemantic (`M_j = 1/k` on EVERY neuron!)
local minimum on features `1, ..., k` (dead outputs on `{0, k+1, ..., m-1}`). -/
def polyFullRankMin (m k : ℕ) : Params m k :=
  ( fun j i =>
      if h : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k then polyMat k j ⟨i.val - 1, by omega⟩ else 0
  , fun _ => (k : ℝ) + 1
  , fun i j =>
      if h : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k then polyMatInv k ⟨i.val - 1, by omega⟩ j else 0
  , fun i =>
      if h : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k then
        -((k : ℝ) + 1) * ∑ j : Fin k, polyMatInv k ⟨i.val - 1, by omega⟩ j
      else -1 )

/-- Theorem 5(a) (Part 2 at Full Generality for ALL `2 ≤ k < m` and ALL `S ∈ (0, 1)`):
Exhibits two full-rank, active-hidden local minima `θ_mono` and `θ_poly` over the FULL
parameter space `Params m k` with:
- `M(θ_mono) = 1` and `M(θ_poly) = 1/k ≤ 1/2` (with EVERY hidden neuron at alignment `1/k`!),
- Full rank `k` encoder rows and decoder columns (`LinearIndependent`),
- Distinct reconstruction maps (`net θ_mono ≠ net θ_poly`),
- Equal loss `(m - k)(1 - S)/3`, hence `|L'(θ_mono) - L'(θ_poly)| = 0 < v(S) / 10`. -/
theorem full_rank_local_min_pair {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k < m)
    {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    let θ_mono := monoFullRankMin m k
    let θ_poly := polyFullRankMin m k
    IsLocalMin (loss m k S) θ_mono ∧
    IsLocalMin (loss m k S) θ_poly ∧
    monoIndex θ_mono = 1 ∧
    monoIndex θ_poly = 1 / (k : ℝ) ∧
    monoIndex θ_poly ≤ 1 / 2 ∧
    (∀ j : Fin k, rowAlign θ_poly.W j = 1 / (k : ℝ)) ∧
    LinearIndependent ℝ θ_mono.W ∧
    LinearIndependent ℝ θ_poly.W ∧
    LinearIndependent ℝ (fun j : Fin k => fun i : Fin m => θ_mono.V i j) ∧
    LinearIndependent ℝ (fun j : Fin k => fun i : Fin m => θ_poly.V i j) ∧
    net θ_mono ≠ net θ_poly ∧
    loss m k S θ_mono = ((m - k : ℕ) : ℝ) * ((1 - S) / 3) ∧
    loss m k S θ_poly = ((m - k : ℕ) : ℝ) * ((1 - S) / 3) ∧
    |loss m k S θ_mono - loss m k S θ_poly| < v S / 10 := by
  intro θ_mono θ_poly
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- 1. Local minimum & loss for `θ_mono`
  let actM : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (i : ℕ) < k)
  have hactM_card : actM.card = k := by
    have : actM = (Finset.univ : Finset (Fin k)).map ⟨fun j => ⟨j.val, lt_trans j.isLt hkm⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext i; simp only [actM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [this, Finset.card_map, Finset.card_fin]
  have hmono_hid : ∀ x ∈ unitCube m, ∀ j : Fin k, hidden θ_mono x j = x ⟨j.val, lt_trans j.isLt hkm⟩ + 1 := by
    intro x hx j; unfold hidden θ_mono monoFullRankMin Params.W Params.β; dsimp only
    let j' : Fin m := ⟨j.val, lt_trans j.isLt hkm⟩
    rw [Finset.sum_eq_single j']
    · simp only [j', ↓reduceIte, one_mul]
      exact relu_of_nonneg (by linarith [(hx j' (Set.mem_univ _)).1])
    · intro r _ hr; simp [show (j : ℕ) ≠ (r : ℕ) from fun h => hr (Fin.ext h.symm)]
    · intro h; exact (h (Finset.mem_univ j')).elim
  have hmono_res := local_min_of_exact_and_dead_outputs hS0.le hS1.le θ_mono actM
    (by
      intro i hi x hx
      have hilt : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
      let j₀ : Fin k := ⟨i.val, hilt⟩
      unfold net
      have hsum : ∑ j : Fin k, θ_mono.V i j * hidden θ_mono x j = x i + 1 := by
        rw [Finset.sum_eq_single j₀]
        · rw [hmono_hid x hx j₀]; simp [θ_mono, monoFullRankMin, Params.V, j₀]
        · intro j _ hj; simp [θ_mono, monoFullRankMin, Params.V, show (i : ℕ) ≠ (j : ℕ) from fun h => hj (Fin.ext h.symm)]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      rw [hsum]; dsimp only [θ_mono, monoFullRankMin, Params.c]; rw [if_pos hilt]
      have : x i + 1 + -1 = x i := by ring
      rw [this]; exact relu_of_nonneg (hx i (Set.mem_univ _)).1)
    (by
      intro i hi x _
      have hge : ¬ (i : ℕ) < k := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hsum : ∑ j : Fin k, θ_mono.V i j * hidden θ_mono x j = 0 := by
        apply Finset.sum_eq_zero; intro j _
        simp [θ_mono, monoFullRankMin, Params.V, show (i : ℕ) ≠ (j : ℕ) from fun h => hge (h ▸ j.isLt)]
      rw [hsum]; dsimp only [θ_mono, monoFullRankMin, Params.c]; rw [if_neg hge]; norm_num)
  rw [hactM_card] at hmono_res
  -- 2. Local minimum & loss for `θ_poly`
  let actP : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k)
  have hactP_card : actP.card = k := by
    let emb : Fin k ↪ Fin m := ⟨fun j => ⟨j.val + 1, by omega⟩, by
      intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
    have hemb : ∀ j : Fin k, (emb j : ℕ) = (j : ℕ) + 1 := fun _ => rfl
    have : actP = (Finset.univ : Finset (Fin k)).map emb := by
      ext i; simp only [actP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi; exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by rw [hemb]; dsimp only; omega)⟩
      · rintro ⟨j, rfl⟩; rw [hemb]; omega
    rw [this, Finset.card_map, Finset.card_fin]
  have hpoly_hid : ∀ x ∈ unitCube m, ∀ j : Fin k,
      hidden θ_poly x j = (∑ r : Fin k, polyMat k j r * x ⟨r.val + 1, by omega⟩) + ((k : ℝ) + 1) := by
    intro x hx j; unfold hidden θ_poly polyFullRankMin Params.W Params.β; dsimp only
    have hsum : ∑ i : Fin m, (if h : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k then polyMat k j ⟨i.val - 1, by omega⟩ else 0) * x i =
        ∑ r : Fin k, polyMat k j r * x ⟨r.val + 1, by omega⟩ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k)),
          (if h : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k then polyMat k j ⟨i.val - 1, by omega⟩ else 0) * x i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        rw [dif_neg (Finset.mem_filter.mp hi).2, zero_mul]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun (i : Fin m) (hi : i ∈ Finset.univ.filter (fun i : Fin m => 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k)) =>
          (⟨i.val - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
      · intro r _
        refine ⟨⟨r.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := r.isLt; omega⟩, by ext; simp⟩
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        rw [dif_pos hi']
        have hidx : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
        rw [hidx]
    rw [hsum]
    apply relu_of_nonneg
    have hlow : -(k : ℝ) ≤ ∑ r : Fin k, polyMat k j r * x ⟨r.val + 1, by omega⟩ := by
      have h1 : ∀ r : Fin k, -1 ≤ polyMat k j r * x ⟨r.val + 1, by omega⟩ := by
        intro r
        have hxr := hx ⟨r.val + 1, by omega⟩ (Set.mem_univ _)
        have hpm : polyMat k j r = 1 ∨ polyMat k j r = -1 := by
          unfold polyMat; split_ifs <;> [right; left; right; left] <;> rfl
        rcases hpm with h | h <;> rw [h] <;> linarith [hxr.1, hxr.2]
      calc -(k : ℝ) = ∑ _r : Fin k, (-1 : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ r : Fin k, polyMat k j r * x ⟨r.val + 1, by omega⟩ := Finset.sum_le_sum fun r _ => h1 r
    linarith
  have hpoly_res := local_min_of_exact_and_dead_outputs hS0.le hS1.le θ_poly actP
    (by
      intro i hi x hx
      have hi' : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k := (Finset.mem_filter.mp hi).2
      let r₀ : Fin k := ⟨i.val - 1, by omega⟩
      unfold net
      have hsum : ∑ j : Fin k, θ_poly.V i j * hidden θ_poly x j + θ_poly.c i = x i := by
        have hV : ∀ j : Fin k, θ_poly.V i j = polyMatInv k r₀ j := fun j => by
          dsimp only [θ_poly, polyFullRankMin, Params.V, r₀]; rw [dif_pos hi']
        have hc : θ_poly.c i = -((k : ℝ) + 1) * ∑ j : Fin k, polyMatInv k r₀ j := by
          dsimp only [θ_poly, polyFullRankMin, Params.c, r₀]; rw [dif_pos hi']
        have hmul : ∀ j : Fin k,
            θ_poly.V i j * hidden θ_poly x j =
            polyMatInv k r₀ j * (∑ s : Fin k, polyMat k j s * x ⟨s.val + 1, by omega⟩) +
            polyMatInv k r₀ j * ((k : ℝ) + 1) := fun j => by
          rw [hV j, hpoly_hid x hx j, mul_add]
        simp_rw [hmul, Finset.sum_add_distrib, hc]
        have hcancel : ∑ j : Fin k, polyMatInv k r₀ j * ((k : ℝ) + 1) +
            -((k : ℝ) + 1) * ∑ j : Fin k, polyMatInv k r₀ j = 0 := by
          rw [← Finset.sum_mul]; ring
        have hmat : ∑ j : Fin k, polyMatInv k r₀ j * ∑ s : Fin k, polyMat k j s * x ⟨s.val + 1, by omega⟩ =
            x i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ s : Fin k, ∑ j : Fin k, polyMatInv k r₀ j * (polyMat k j s * x ⟨s.val + 1, by omega⟩) =
              if r₀ = s then x ⟨s.val + 1, by omega⟩ else 0 := by
            intro s
            have hf : ∀ j : Fin k, polyMatInv k r₀ j * (polyMat k j s * x ⟨s.val + 1, by omega⟩) =
                (polyMatInv k r₀ j * polyMat k j s) * x ⟨s.val + 1, by omega⟩ := fun j => by ring
            simp_rw [hf, ← Finset.sum_mul, polyMatInv_mul_polyMat hk2 r₀ s]
            split_ifs <;> ring
          simp_rw [hinner]
          rw [Finset.sum_eq_single r₀]
          · simp only [↓reduceIte]; congr 1; exact Fin.ext (by dsimp only [r₀]; omega)
          · intro s _ hs; simp [hs.symm]
          · intro h; exact (h (Finset.mem_univ r₀)).elim
        rw [add_assoc, hcancel, add_zero, hmat]
      rw [hsum]; exact relu_of_nonneg (hx i (Set.mem_univ _)).1)
    (by
      intro i hi x _
      have hni : ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hsum : ∑ j : Fin k, θ_poly.V i j * hidden θ_poly x j = 0 := by
        apply Finset.sum_eq_zero; intro j _
        dsimp only [θ_poly, polyFullRankMin, Params.V]; rw [dif_neg hni, zero_mul]
      rw [hsum]; dsimp only [θ_poly, polyFullRankMin, Params.c]; rw [dif_neg hni]; norm_num)
  rw [hactP_card] at hpoly_res
  -- 3. Exact monosemanticity indices (`M(θ_mono) = 1`, `M_j(θ_poly) = 1/k` for every `j`)
  have hM_mono : monoIndex θ_mono = 1 := by
    have hW_eq : θ_mono.W = (monoBaseline m k S).W := rfl
    unfold monoIndex; simp only [hW_eq]
    exact monoIndex_monoBaseline hkm.le S
  have hrow_poly : ∀ j : Fin k, rowAlign θ_poly.W j = 1 / (k : ℝ) := by
    intro j
    have hnorm : rowNormSq θ_poly.W j = (k : ℝ) := by
      unfold rowNormSq
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ k)), (θ_poly.W j i) ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        dsimp only [θ_poly, polyFullRankMin, Params.W]; rw [dif_neg (Finset.mem_filter.mp hi).2]; norm_num
      have h1 : ∑ i ∈ actP, (θ_poly.W j i) ^ 2 = (k : ℝ) := by
        have hsq : ∀ i ∈ actP, (θ_poly.W j i) ^ 2 = 1 := fun i hi => by
          dsimp only [θ_poly, polyFullRankMin, Params.W]
          rw [dif_pos (Finset.mem_filter.mp hi).2]; exact polyMat_sq_entry _ _
        rw [Finset.sum_congr rfl hsq, Finset.sum_const, hactP_card, nsmul_eq_mul, mul_one]
      change ∑ i ∈ actP, (θ_poly.W j i) ^ 2 + _ = (k : ℝ)
      rw [h1, h0, add_zero]
    have hmax : rowMaxSq θ_poly.W j = 1 := by
      unfold rowMaxSq
      let i1 : Fin m := ⟨1, by omega⟩
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i1, Finset.mem_univ _⟩
      rw [dif_pos hne]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro i _
        dsimp only [θ_poly, polyFullRankMin, Params.W]
        split_ifs with hi
        · rw [polyMat_sq_entry]
        · norm_num
      · have hle := Finset.le_sup' (f := fun i : Fin m => (θ_poly.W j i) ^ 2) (Finset.mem_univ i1)
        have hval : (θ_poly.W j i1) ^ 2 = 1 := by
          dsimp only [θ_poly, polyFullRankMin, Params.W, i1]
          rw [dif_pos (by omega)]; exact polyMat_sq_entry _ _
        linarith
    unfold rowAlign; rw [if_neg (by rw [hnorm]; exact hk_pos.ne'), hmax, hnorm]
  have hM_poly : monoIndex θ_poly = 1 / (k : ℝ) := by
    have hnz : ∀ j : Fin k, rowNormSq θ_poly.W j ≠ 0 := by
      intro j h0
      have h := hrow_poly j; unfold rowAlign at h; rw [if_pos h0] at h
      have hle : 1 / (k : ℝ) ≤ 1 / 2 := by
        rw [one_div_le_one_div hk_pos (by norm_num)]; exact_mod_cast hk2
      linarith
    have hfilt : (Finset.univ : Finset (Fin k)).filter (fun j => rowNormSq θ_poly.W j ≠ 0) = Finset.univ := by
      ext j; simp [hnz j]
    unfold monoIndex; dsimp only; rw [hfilt]
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [dif_pos hne]
    apply le_antisymm
    · exact le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)) (hrow_poly _).le
    · rw [Finset.le_inf'_iff]; intro j _; exact (hrow_poly j).ge
  have hM_poly_le : monoIndex θ_poly ≤ 1 / 2 := by
    rw [hM_poly, one_div_le_one_div hk_pos (by norm_num)]; exact_mod_cast hk2
  -- 4. Full rank `k` (`LinearIndependent`) for both encoders and decoders!
  have hli_mono_W : LinearIndependent ℝ θ_mono.W := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hval := congrFun hg ⟨j.val, lt_trans j.isLt hkm⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single j] at hval
    · simp only [θ_mono, monoFullRankMin, Params.W, ↓reduceIte, mul_one] at hval; exact hval
    · intro r _ hr
      simp [θ_mono, monoFullRankMin, Params.W, show (r : ℕ) ≠ (j : ℕ) from fun h => hr (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hli_mono_V : LinearIndependent ℝ (fun j : Fin k => fun i : Fin m => θ_mono.V i j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hval := congrFun hg ⟨j.val, lt_trans j.isLt hkm⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single j] at hval
    · simp only [θ_mono, monoFullRankMin, Params.V, ↓reduceIte, mul_one] at hval; exact hval
    · intro r _ hr
      simp [θ_mono, monoFullRankMin, Params.V, show (j : ℕ) ≠ (r : ℕ) from fun h => hr (Fin.ext h.symm)]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hli_poly_W : LinearIndependent ℝ θ_poly.W := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hcoeff : ∀ r : Fin k, ∑ t : Fin k, g t * polyMat k t r = 0 := by
      intro r
      have hval := congrFun hg ⟨r.val + 1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
      simpa [θ_poly, polyFullRankMin, Params.W, show 1 ≤ r.val + 1 ∧ r.val + 1 ≤ k by omega] using hval
    -- Note `polyMat` equals its transpose (`polyMat k t r = polyMat k r t`), so multiply by `polyMatInv k j r` and sum over `r`!
    have hmat_t : ∀ r t : Fin k, polyMat k t r = polyMat k r t := by
      intro r t; unfold polyMat; by_cases hk : k = 2 <;> simp [hk, and_comm, eq_comm]
    have hsum0 : ∑ r : Fin k, polyMatInv k j r * (∑ t : Fin k, g t * polyMat k t r) = 0 := by
      apply Finset.sum_eq_zero; intro r _; rw [hcoeff r, mul_zero]
    simp_rw [Finset.mul_sum] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hrew : ∀ t : Fin k, ∑ r : Fin k, polyMatInv k j r * (g t * polyMat k t r) =
        g t * (if j = t then 1 else 0) := by
      intro t
      have hf : ∀ r : Fin k, polyMatInv k j r * (g t * polyMat k t r) =
          g t * (polyMatInv k j r * polyMat k r t) := fun r => by rw [hmat_t r t]; ring
      simp_rw [hf, ← Finset.mul_sum, polyMatInv_mul_polyMat hk2 j t]
    simp_rw [hrew] at hsum0
    rw [Finset.sum_eq_single j] at hsum0
    · simpa using hsum0
    · intro t _ ht; simp [ht.symm]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hli_poly_V : LinearIndependent ℝ (fun j : Fin k => fun i : Fin m => θ_poly.V i j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hcoeff : ∀ r : Fin k, ∑ t : Fin k, g t * polyMatInv k r t = 0 := by
      intro r
      have hval := congrFun hg ⟨r.val + 1, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
      simpa [θ_poly, polyFullRankMin, Params.V, show 1 ≤ r.val + 1 ∧ r.val + 1 ≤ k by omega] using hval
    have hinv_t : ∀ r t : Fin k, polyMatInv k r t = polyMatInv k t r := by
      intro r t; unfold polyMatInv; by_cases hk : k = 2 <;> simp [hk, and_comm, eq_comm]
    have hsum0 : ∑ r : Fin k, polyMat k r j * (∑ t : Fin k, g t * polyMatInv k r t) = 0 := by
      apply Finset.sum_eq_zero; intro r _; rw [hcoeff r, mul_zero]
    simp_rw [Finset.mul_sum] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hrew : ∀ t : Fin k, ∑ r : Fin k, polyMat k r j * (g t * polyMatInv k r t) =
        g t * (if t = j then 1 else 0) := by
      intro t
      have hf : ∀ r : Fin k, polyMat k r j * (g t * polyMatInv k r t) =
          g t * (polyMatInv k t r * polyMat k r j) := fun r => by rw [hinv_t r t]; ring
      simp_rw [hf, ← Finset.mul_sum, polyMatInv_mul_polyMat hk2 t j]
    simp_rw [hrew] at hsum0
    rw [Finset.sum_eq_single j] at hsum0
    · simpa using hsum0
    · intro t _ ht; simp [ht]
    · intro h; exact (h (Finset.mem_univ j)).elim
  -- 5. Distinct reconstruction maps: evaluate at `x = e_0` on coordinate `0` (`1` vs `0`)!
  have hnet_ne : net θ_mono ≠ net θ_poly := by
    intro heq
    let i0 : Fin m := ⟨0, by omega⟩
    let e0 : Fin m → ℝ := fun r => if r = i0 then 1 else 0
    have he0_mem : e0 ∈ unitCube m := fun r _ => by dsimp only [e0]; split_ifs <;> norm_num
    have h1 : net θ_mono e0 i0 = 1 := by
      have hilt : (i0 : ℕ) < k := by dsimp only [i0]; omega
      let j0 : Fin k := ⟨0, by omega⟩
      unfold net
      have hsum : ∑ j : Fin k, θ_mono.V i0 j * hidden θ_mono e0 j = 2 := by
        rw [Finset.sum_eq_single j0]
        · rw [hmono_hid e0 he0_mem j0]; simp [θ_mono, monoFullRankMin, Params.V, i0, j0, e0]; norm_num
        · intro j _ hj; simp [θ_mono, monoFullRankMin, Params.V, i0, show (0 : ℕ) ≠ (j : ℕ) from fun h => hj (Fin.ext h.symm)]
        · intro h; exact (h (Finset.mem_univ j0)).elim
      rw [hsum]; dsimp only [θ_mono, monoFullRankMin, Params.c]; rw [if_pos hilt]
      rw [relu_of_nonneg (by norm_num)]; norm_num
    have h2 : net θ_poly e0 i0 = 0 := by
      unfold net
      have hsum : ∑ j : Fin k, θ_poly.V i0 j * hidden θ_poly e0 j = 0 := by
        apply Finset.sum_eq_zero; intro j _
        dsimp only [θ_poly, polyFullRankMin, Params.V, i0]; rw [dif_neg (by omega), zero_mul]
      rw [hsum]; dsimp only [θ_poly, polyFullRankMin, Params.c, i0]; rw [dif_neg (by omega)]
      exact relu_of_nonpos (by norm_num)
    have := congrFun (congrFun heq e0) i0
    linarith
  have hdiff_lt : |loss m k S θ_mono - loss m k S θ_poly| < v S / 10 := by
    rw [hmono_res.1, hpoly_res.1, sub_self, abs_zero]
    have := v_pos hS0 hS1; linarith
  exact ⟨hmono_res.2, hpoly_res.2, hM_mono, hM_poly, hM_poly_le, hrow_poly,
    hli_mono_W, hli_poly_W, hli_mono_V, hli_poly_V, hnet_ne,
    hmono_res.1, hpoly_res.1, hdiff_lt⟩

/-- Theorem 5(b) (Unequal-Loss Variant at `(m, k, S) = (3, 2, 1/8)`):
Exhibits two local minima with `M = 1` (active full-rank) and `M = 1/3 ≤ 1/2` (all outputs active)
whose losses are STRICTLY DIFFERENT and differ by `(1/11) v(1/8) < v(1/8) / 10`. -/
theorem unequal_loss_local_min_pair_3_2 :
    let S : ℝ := 1 / 8
    ∃ θ₁ θ₂ : Params 3 2,
      IsLocalMin (loss 3 2 S) θ₁ ∧
      IsLocalMin (loss 3 2 S) θ₂ ∧
      monoIndex θ₁ = 1 ∧
      monoIndex θ₂ = 1 / 3 ∧
      monoIndex θ₂ ≤ 1 / 2 ∧
      loss 3 2 S θ₁ ≠ loss 3 2 S θ₂ ∧
      |loss 3 2 S θ₁ - loss 3 2 S θ₂| < v S / 10 := by
  intro S
  have hS0 : (0 : ℝ) < S := by norm_num [S]
  have hS1 : S < 1 := by norm_num [S]
  let θ₁ : Params 3 2 := monoFullRankMin 3 2
  let θ₂ : Params 3 2 := (fun _ _ => 1, fun _ => -4, fun _ _ => 0, fun _ => (1 - S) / 2)
  have h1 := full_rank_local_min_pair (m := 3) (k := 2) le_rfl (by omega) hS0 hS1
  have h2 := local_min_of_dead_hidden (m := 3) (k := 2) hS0.le hS1.le θ₂
    (by
      intro j x hx
      dsimp only [θ₂, Params.W, Params.β]
      have h0 := (hx 0 (Set.mem_univ _)).2
      have h1' := (hx 1 (Set.mem_univ _)).2
      have h2' := (hx 2 (Set.mem_univ _)).2
      rw [Fin.sum_univ_three]; linarith)
    (fun _ => rfl)
  have hM2 : monoIndex θ₂ = 1 / 3 := by
    have hnorm : ∀ j : Fin 2, rowNormSq θ₂.W j = 3 := fun j => by
      unfold rowNormSq θ₂ Params.W; dsimp only; rw [Fin.sum_univ_three]; norm_num
    have hmax : ∀ j : Fin 2, rowMaxSq θ₂.W j = 1 := fun j => by
      unfold rowMaxSq
      have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ _⟩
      rw [dif_pos hne]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro i _; dsimp only [θ₂, Params.W]; norm_num
      · have hle := Finset.le_sup' (f := fun i : Fin 3 => (θ₂.W j i) ^ 2) (Finset.mem_univ 0)
        have hval : (θ₂.W j 0) ^ 2 = 1 := by dsimp only [θ₂, Params.W]; norm_num
        linarith
    have hrow : ∀ j : Fin 2, rowAlign θ₂.W j = 1 / 3 := fun j => by
      unfold rowAlign; rw [if_neg (by rw [hnorm j]; norm_num), hmax j, hnorm j]
    have hfilt : (Finset.univ : Finset (Fin 2)).filter (fun j => rowNormSq θ₂.W j ≠ 0) = Finset.univ := by
      ext j; simp [hnorm j]
    unfold monoIndex; dsimp only; rw [hfilt]
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
    rw [dif_pos hne]
    apply le_antisymm
    · exact le_trans (Finset.inf'_le _ (Finset.mem_univ 0)) (hrow 0).le
    · rw [Finset.le_inf'_iff]; intro j _; exact (hrow j).ge
  rcases h1 with ⟨h1_loc, _, h1_M, _, _, _, _, _, _, _, _, h1_loss, _, _⟩
  refine ⟨θ₁, θ₂, h1_loc, h2.2, h1_M, hM2, by rw [hM2]; norm_num, ?_, ?_⟩
  · rw [h1_loss, h2.1]; unfold v; dsimp only [S]; norm_num
  · rw [h1_loss, h2.1]; unfold v; dsimp only [S]; norm_num

/-- Theorem 5(c) (Minimal-Dimension Unequal-Loss Pair at `(m, k, S) = (2, 1, 7/20)`):
Active-hidden monosemantic local minimum (`M = 1`, loss `13/60`) vs polysemantic local minimum
(`M = 1/2`, loss `533/2400`), strictly different losses differing by `(2/41) v(7/20) < v(7/20) / 10`. -/
theorem unequal_loss_local_min_pair_2_1 :
    let S : ℝ := 7 / 20
    ∃ θ₁ θ₂ : Params 2 1,
      IsLocalMin (loss 2 1 S) θ₁ ∧
      IsLocalMin (loss 2 1 S) θ₂ ∧
      monoIndex θ₁ = 1 ∧
      monoIndex θ₂ = 1 / 2 ∧
      loss 2 1 S θ₁ ≠ loss 2 1 S θ₂ ∧
      |loss 2 1 S θ₁ - loss 2 1 S θ₂| < v S / 10 := by
  intro S
  have hS0 : (0 : ℝ) < S := by norm_num [S]
  have hS1 : S < 1 := by norm_num [S]
  let θ₁ : Params 2 1 := monoFullRankMin 2 1
  let θ₂ : Params 2 1 := (fun _ _ => 1, fun _ => -3, fun _ _ => 0, fun _ => (1 - S) / 2)
  have h1 := local_min_of_exact_and_dead_outputs (m := 2) (k := 1) hS0.le hS1.le θ₁ {0}
    (by
      intro i hi x hx
      rw [Finset.mem_singleton] at hi; subst hi
      have hhid : hidden θ₁ x 0 = x 0 + 1 := by
        unfold hidden θ₁ monoFullRankMin Params.W Params.β; dsimp only
        rw [Fin.sum_univ_two]; simp only [Fin.val_zero, ↓reduceIte, one_mul, Fin.val_one,
          zero_ne_one, zero_mul, add_zero]
        exact relu_of_nonneg (by linarith [(hx 0 (Set.mem_univ _)).1])
      unfold net; rw [Fin.sum_univ_one, hhid]
      dsimp only [θ₁, monoFullRankMin, Params.V, Params.c]
      simp only [Fin.val_zero, ↓reduceIte, one_mul, Nat.zero_lt_one]
      have : x 0 + 1 + -1 = x 0 := by ring
      rw [this]; exact relu_of_nonneg (hx 0 (Set.mem_univ _)).1)
    (by
      intro i hi x _
      have hi1 : i = 1 := by fin_cases i <;> simp_all
      subst hi1
      rw [Fin.sum_univ_one]
      dsimp only [θ₁, monoFullRankMin, Params.V, Params.c]
      simp only [Fin.val_one, Fin.val_zero, one_ne_zero, ↓reduceIte, zero_mul, lt_self_iff_false, zero_add]
      norm_num)
  have h2 := local_min_of_dead_hidden (m := 2) (k := 1) hS0.le hS1.le θ₂
    (by
      intro j x hx
      dsimp only [θ₂, Params.W, Params.β]
      have h0 := (hx 0 (Set.mem_univ _)).2
      have h1' := (hx 1 (Set.mem_univ _)).2
      rw [Fin.sum_univ_two]; linarith)
    (fun _ => rfl)
  have hM1 : monoIndex θ₁ = 1 := by
    have hW_eq : θ₁.W = (monoBaseline 2 1 S).W := rfl
    unfold monoIndex; simp only [hW_eq]; exact monoIndex_monoBaseline (by omega) S
  have hM2 : monoIndex θ₂ = 1 / 2 := by
    have hnorm : rowNormSq θ₂.W 0 = 2 := by
      unfold rowNormSq θ₂ Params.W; dsimp only; rw [Fin.sum_univ_two]; norm_num
    have hmax : rowMaxSq θ₂.W 0 = 1 := by
      unfold rowMaxSq
      have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
      rw [dif_pos hne]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro i _; dsimp only [θ₂, Params.W]; norm_num
      · have hle := Finset.le_sup' (f := fun i : Fin 2 => (θ₂.W 0 i) ^ 2) (Finset.mem_univ 0)
        have hval : (θ₂.W 0 0) ^ 2 = 1 := by dsimp only [θ₂, Params.W]; norm_num
        linarith
    have hrow : rowAlign θ₂.W 0 = 1 / 2 := by
      unfold rowAlign; rw [if_neg (by rw [hnorm]; norm_num), hmax, hnorm]
    have hfilt : (Finset.univ : Finset (Fin 1)).filter (fun j => rowNormSq θ₂.W j ≠ 0) = {0} := by
      ext j; fin_cases j; simp [hnorm]
    unfold monoIndex; dsimp only; rw [hfilt]
    rw [dif_pos (Finset.singleton_nonempty 0), Finset.inf'_singleton, hrow]
  refine ⟨θ₁, θ₂, h1.2, h2.2, hM1, hM2, ?_, ?_⟩
  · rw [h1.1, h2.1]; unfold v; dsimp only [S]; norm_num
  · rw [h1.1, h2.1]; unfold v; dsimp only [S]; norm_num

end
end MAISO48
