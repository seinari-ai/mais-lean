import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# MAIS-O47: Uniqueness of ReLU Toy-Model Minimizers up to the $O(n) \times \Sigma_m$ Action

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This file formalizes the ReLU toy model of Elhage et al. (2022), the slice lemma for
Part (1), and the regularization theorem and endpoint witness for Part (2).
The interval estimates and global pentagon argument are in the companion proof.
The proofs here use the standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Exact model & group action (`O(n) × Σ_m`)**: `expectD`, `toyLoss`, `interference`,
   `objective`, `OrthMap`, `gAct`, `InSameOrbit`, `IsGlobalMin`, and `Identifiable`.
2. **Part (2), Theorem 2A (`strong_reg_identifiable`)**:
   For every `m ≥ n ≥ 0`, `S ∈ [0, 1)`, and `λ > v(S) = (1 - S)(1 + 3S)/12`, the global
   bound `L + λ R ≥ (m - n) v(S) + (λ - v(S)) R` (`loss_add_vS_interference_ge`,
   `objective_ge_strong_reg`) holds and `L + λ R` is identifiable (unique orthogonal
   `G`-orbit).
3. **Part (2), Theorem 2B (`part2_witness_zero`)**:
   Complete closed-form Part (2) witness `Identifiable 2 1 0 (1 / 6) ∧ ¬ Identifiable 2 1 0 0`,
   proved via the `S = 0` sign-flip involution (`flipInvolution_preserves_loss`),
   `O(1) × Σ_2`-invariance of `G_{01}` (`gram01_gAct_eq`), and the explicit rational witness
   `W = (3/5, 4/5)`, `b = (2/25, -3/50)` achieving `L = 1/12 - 369/40960000 < 1/12`
   (`witness_2_1_S0_strict`).
4. **Part (2), Theorem 2C analytic pillar (`active_chamber_row_integral`)**:
   Exact 2D active-chamber integral formula showing that the dead triangle contributes the
   exact monomial `(a + 1)(b + c)^4 / (12 a^2 c)` whenever `a > 0`, `c < 0`, `b > 0`,
   and `b + c < 0 < a + b + c`.
5. **Part (1) geometric pillar (`part1_slice_orthogonality`)**:
   Any `O(2)`-orbit point closest to `W*` automatically lies in the 14D tangent-orthogonal
   slice `∑_i ⟨R(θ*) W_i - W*_i, J W*_i⟩ = 0`.
-/

open MeasureTheory Set Filter

namespace MAISO47

/-! ## Section 1: Exact Model Definitions and `G = O(n) × Σ_m` Invariance -/

/-- The rectifier `ReLU(t) = max(t, 0)`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Prepend a real scalar to a vector in `ℝ^m`. -/
def consR {m : ℕ} (a : ℝ) (x : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) a x

/-- Exact expectation under `D_{m, S}`: independent coordinates, each `0` with
probability `S` and `Unif[0, 1]` with probability `1 - S`. -/
noncomputable def expectD (S : ℝ) : ∀ {m : ℕ}, ((Fin m → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | _ + 1, f =>
      S * expectD S (fun x => f (consR 0 x)) +
      (1 - S) * ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x))

/-- Euclidean inner product in `ℝ^n`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ k : Fin n, u k * v k

/-- Squared Euclidean norm in `ℝ^n`. -/
def sqNorm {n : ℕ} (u : Fin n → ℝ) : ℝ := dot u u

/-- Gram matrix entry `G_{ij} = ⟨W_i, W_j⟩`. -/
def gram {m n : ℕ} (W : Fin m → Fin n → ℝ) (i j : Fin m) : ℝ := dot (W i) (W j)

/-- Pre-activation `(Wᵀ W x + b)_i`. -/
def preact {m n : ℕ} (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin m, gram W i j * x j) + b i

/-- Coordinatewise squared reconstruction error. -/
def coordErr {m n : ℕ} (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : Fin m → ℝ) : ℝ :=
  (x i - relu (preact W b x i)) ^ 2

/-- Coordinatewise task loss. -/
noncomputable def coordLoss {m n : ℕ} (S : ℝ) (W : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) (i : Fin m) : ℝ :=
  expectD S (coordErr W b i)

/-- Total task loss `L_{m, n, S}(W, b)`. -/
noncomputable def toyLoss {m n : ℕ} (S : ℝ) (W : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, coordLoss S W b i

/-- Ordered-pair interference penalty `R(W) = ∑_{i ≠ j} ⟨W_i, W_j⟩²`. -/
def interference {m n : ℕ} (W : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else (gram W i j) ^ 2

/-- Regularized objective `L_{m, n, S}(W, b) + λ R(W)`. -/
noncomputable def objective {m n : ℕ} (S lam : ℝ) (W : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) : ℝ :=
  toyLoss S W b + lam * interference W

/-- Dropped-feature variance floor `v(S) = (1 - S)(1 + 3 S) / 12`. -/
noncomputable def vS (S : ℝ) : ℝ := (1 - S) * (1 + 3 * S) / 12

/-- An orthogonal linear map `Q ∈ O(n)` preserving `dot`. -/
structure OrthMap (n : ℕ) where
  mat : Fin n → Fin n → ℝ
  preserves_dot : ∀ u v : Fin n → ℝ,
    dot (fun k => ∑ l : Fin n, mat k l * u l) (fun k => ∑ l : Fin n, mat k l * v l) = dot u v

/-- Matrix-vector application of `Q ∈ O(n)`. -/
def OrthMap.apply {n : ℕ} (Q : OrthMap n) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ l : Fin n, Q.mat k l * v l

/-- Action of `G = O(n) × Σ_m` on `(W, b)`:
`(Q, σ) · (W, b) = (i ↦ Q (W (σ⁻¹ i)), i ↦ b (σ⁻¹ i))`. -/
def gAct {m n : ℕ} (Q : OrthMap n) (σ : Equiv.Perm (Fin m))
    (p : (Fin m → Fin n → ℝ) × (Fin m → ℝ)) : (Fin m → Fin n → ℝ) × (Fin m → ℝ) :=
  (fun i => Q.apply (p.1 (σ.symm i)), fun i => p.2 (σ.symm i))

/-- Two parameter pairs lie in the same `G`-orbit. -/
def InSameOrbit {m n : ℕ} (p₁ p₂ : (Fin m → Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  ∃ (Q : OrthMap n) (σ : Equiv.Perm (Fin m)), gAct Q σ p₁ = p₂

/-- Predicate that `(W, b)` is a global minimizer of `objective S lam`. -/
def IsGlobalMin {m n : ℕ} (S lam : ℝ) (p : (Fin m → Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  ∀ q : (Fin m → Fin n → ℝ) × (Fin m → ℝ), objective S lam p.1 p.2 ≤ objective S lam q.1 q.2

/-- Identifiability: `argmin (L + λ R)` is nonempty and consists of a single `G`-orbit. -/
def Identifiable (m n : ℕ) (S lam : ℝ) : Prop :=
  (∃ p : (Fin m → Fin n → ℝ) × (Fin m → ℝ), IsGlobalMin S lam p) ∧
  (∀ p₁ p₂ : (Fin m → Fin n → ℝ) × (Fin m → ℝ),
    IsGlobalMin S lam p₁ → IsGlobalMin S lam p₂ → InSameOrbit p₁ p₂)

/-! ### Basic properties of `dot`, `sqNorm`, `relu`, and `expectD` -/

lemma dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

lemma sqNorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ sqNorm u := by
  unfold sqNorm dot
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma sqNorm_eq_zero_iff {n : ℕ} (u : Fin n → ℝ) : sqNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext k
    have h0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), u j * u j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp h
    exact mul_self_eq_zero.mp (h0 k (Finset.mem_univ k))
  · rintro rfl
    simp [sqNorm, dot]

lemma relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_right t 0

lemma relu_mono {a b : ℝ} (h : a ≤ b) : relu a ≤ relu b :=
  max_le_max_right 0 h

lemma relu_sub_le {a b : ℝ} (h : a ≤ b) : relu b - relu a ≤ b - a := by
  unfold relu
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; linarith
  · rw [max_eq_right ha, max_eq_left hb]; linarith
  · rw [max_eq_left ha, max_eq_right hb]; linarith
  · rw [max_eq_left ha, max_eq_left hb]

lemma gram_gAct {m n : ℕ} (Q : OrthMap n) (σ : Equiv.Perm (Fin m))
    (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (i j : Fin m) :
    gram (gAct Q σ (W, b)).1 i j = gram W (σ.symm i) (σ.symm j) := by
  simp only [gram, gAct]
  exact Q.preserves_dot _ _

lemma interference_nonneg {m n : ℕ} (W : Fin m → Fin n → ℝ) : 0 ≤ interference W := by
  unfold interference
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

lemma interference_gAct {m n : ℕ} (Q : OrthMap n) (σ : Equiv.Perm (Fin m))
    (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    interference (gAct Q σ (W, b)).1 = interference W := by
  unfold interference
  calc
    ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else gram (gAct Q σ (W, b)).1 i j ^ 2)
      = ∑ i : Fin m, ∑ j : Fin m,
          (if σ.symm i = σ.symm j then (0 : ℝ) else gram W (σ.symm i) (σ.symm j) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [gram_gAct]
        simp only [Equiv.apply_eq_iff_eq]
    _ = ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else gram W i j ^ 2) := by
        rw [Equiv.sum_comp σ.symm (fun i => ∑ j : Fin m, if i = σ.symm j then (0 : ℝ) else gram W i (σ.symm j) ^ 2)]
        refine Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp σ.symm (fun j => if i = j then (0 : ℝ) else gram W i j ^ 2)

lemma continuous_consR {m : ℕ} {P : Type*} [TopologicalSpace P]
    {a : P → ℝ} {x : P → Fin m → ℝ} (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun p => consR (a p) (x p)) := by
  refine continuous_pi fun i => Fin.cases ?_ ?_ i
  · exact ha
  · intro j; exact (continuous_apply j).comp hx

lemma expectD_continuous {S : ℝ} : ∀ {m : ℕ} {P : Type*} [TopologicalSpace P]
    {f : P → (Fin m → ℝ) → ℝ}, Continuous (Function.uncurry f) →
    Continuous (fun p => expectD S (f p))
  | 0, _, _, _, hf => by
    simp only [expectD]
    exact hf.comp (continuous_id.prodMk continuous_const)
  | m + 1, P, _, f, hf => by
    simp only [expectD]
    have h0 : Continuous (fun p => expectD S (fun x => f p (consR 0 x))) := by
      refine expectD_continuous (f := fun p x => f p (consR 0 x)) ?_
      have hc : Continuous (fun q : P × (Fin m → ℝ) => (q.1, consR 0 q.2)) :=
        continuous_fst.prodMk (continuous_consR continuous_const continuous_snd)
      exact hf.comp hc
    have h1 : Continuous (fun q : P × ℝ => expectD S (fun x => f q.1 (consR q.2 x))) := by
      refine expectD_continuous (P := P × ℝ) (f := fun q x => f q.1 (consR q.2 x)) ?_
      have hc : Continuous (fun r : (P × ℝ) × (Fin m → ℝ) => (r.1.1, consR r.1.2 r.2)) :=
        (continuous_fst.comp continuous_fst).prodMk
          (continuous_consR (continuous_snd.comp continuous_fst) continuous_snd)
      exact hf.comp hc
    have hint : Continuous (fun p => ∫ u in (0 : ℝ)..1, expectD S (fun x => f p (consR u x))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1
    exact (continuous_const.mul h0).add (continuous_const.mul hint)

lemma expectD_nonneg {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∀ {m : ℕ} {f : (Fin m → ℝ) → ℝ},
    (∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ f x) → 0 ≤ expectD S f
  | 0, f, hf => hf Fin.elim0 (fun i => i.elim0)
  | _ + 1, f, hf => by
    simp only [expectD]
    apply add_nonneg
    · refine mul_nonneg hS0 (expectD_nonneg hS0 hS1 fun x hx => hf _ ?_)
      intro i; refine Fin.cases ?_ (fun j => hx j) i
      simp [consR]
    · refine mul_nonneg (sub_nonneg.mpr hS1) ?_
      refine intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_
      refine expectD_nonneg hS0 hS1 fun x hx => hf _ ?_
      intro i; refine Fin.cases ?_ (fun j => hx j) i
      simpa [consR] using hu

lemma expectD_mono {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ},
    Continuous f → Continuous g →
    (∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → f x ≤ g x) →
    expectD S f ≤ expectD S g
  | 0, f, g, _, _, hfg => hfg Fin.elim0 (fun i => i.elim0)
  | m + 1, f, g, hf, hg, hfg => by
    simp only [expectD]
    apply add_le_add
    · refine mul_le_mul_of_nonneg_left (expectD_mono hS0 hS1 ?_ ?_ ?_) hS0
      · exact hf.comp (continuous_consR continuous_const continuous_id)
      · exact hg.comp (continuous_consR continuous_const continuous_id)
      · intro x hx; refine hfg _ fun i => Fin.cases ?_ (fun j => hx j) i
        simp [consR]
    · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hS1)
      have hf_c : Continuous (fun u : ℝ => expectD S (fun x => f (consR u x))) :=
        expectD_continuous (P := ℝ) (f := fun u x => f (consR u x))
          (hf.comp (continuous_consR continuous_fst continuous_snd))
      have hg_c : Continuous (fun u : ℝ => expectD S (fun x => g (consR u x))) :=
        expectD_continuous (P := ℝ) (f := fun u x => g (consR u x))
          (hg.comp (continuous_consR continuous_fst continuous_snd))
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hf_c.intervalIntegrable 0 1) (hg_c.intervalIntegrable 0 1) fun u hu => ?_
      refine expectD_mono hS0 hS1
        (hf.comp (continuous_consR continuous_const continuous_id))
        (hg.comp (continuous_consR continuous_const continuous_id)) fun x hx => hfg _ ?_
      intro i; refine Fin.cases ?_ (fun j => hx j) i
      simpa [consR] using hu

lemma expectD_const (S c : ℝ) : ∀ {m : ℕ}, expectD S (fun _ : Fin m → ℝ => c) = c
  | 0 => rfl
  | _ + 1 => by
    simp only [expectD, expectD_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      one_mul]
    ring

lemma expectD_add {S : ℝ} : ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ},
    Continuous f → Continuous g →
    expectD S (fun x => f x + g x) = expectD S f + expectD S g
  | 0, _, _, _, _ => rfl
  | _ + 1, f, g, hf, hg => by
    simp only [expectD]
    have h1 : ∀ u : ℝ,
        expectD S (fun x => f (consR u x) + g (consR u x)) =
        expectD S (fun x => f (consR u x)) + expectD S (fun x => g (consR u x)) :=
      fun u => expectD_add (S := S)
        (f := fun x => f (consR u x)) (g := fun x => g (consR u x))
        (hf.comp (continuous_consR continuous_const continuous_id))
        (hg.comp (continuous_consR continuous_const continuous_id))
    simp_rw [h1]
    have hf_c : Continuous (fun u : ℝ => expectD S (fun x => f (consR u x))) :=
      expectD_continuous (P := ℝ) (f := fun u x => f (consR u x))
        (hf.comp (continuous_consR continuous_fst continuous_snd))
    have hg_c : Continuous (fun u : ℝ => expectD S (fun x => g (consR u x))) :=
      expectD_continuous (P := ℝ) (f := fun u x => g (consR u x))
        (hg.comp (continuous_consR continuous_fst continuous_snd))
    rw [intervalIntegral.integral_add (hf_c.intervalIntegrable 0 1)
      (hg_c.intervalIntegrable 0 1)]
    ring

lemma expectD_congr_Icc {S : ℝ} : ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ},
    (∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → f x = g x) →
    expectD S f = expectD S g
  | 0, _, _, h => h Fin.elim0 (fun i => i.elim0)
  | _ + 1, f, g, h => by
    simp only [expectD]
    congr 1
    · congr 1
      refine expectD_congr_Icc fun x hx => h _ fun i => Fin.cases ?_ (fun j => hx j) i
      simp [consR]
    · congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hu
      refine expectD_congr_Icc fun x hx => h _ fun i => Fin.cases ?_ (fun j => hx j) i
      simpa [consR] using hu'

lemma continuous_coordErr_x {m n : ℕ} (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (i : Fin m) :
    Continuous (coordErr W b i) := by
  unfold coordErr preact relu
  fun_prop

lemma continuous_objective {m n : ℕ} (S lam : ℝ) :
    Continuous (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) => objective S lam p.1 p.2) := by
  unfold objective toyLoss coordLoss interference
  refine Continuous.add ?_ (continuous_const.mul ?_)
  · refine continuous_finsetSum _ fun i _ => expectD_continuous ?_
    unfold Function.uncurry coordErr preact relu gram dot
    fun_prop
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact continuous_const
    · unfold gram dot; fun_prop

/-! ### 1D marginal expectation and the variance floor `v(S)` -/

/-- 1D expectation under `S δ₀ + (1 - S) Unif[0, 1]`. -/
noncomputable def exp1 (S : ℝ) (g : ℝ → ℝ) : ℝ :=
  S * g 0 + (1 - S) * ∫ u in (0 : ℝ)..1, g u

lemma integral_pow_unit (k : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ k = 1 / ((k : ℝ) + 1) := by
  rw [integral_pow]
  norm_num

lemma exp1_const (S c : ℝ) : exp1 S (fun _ => c) = c := by
  simp [exp1]; ring

lemma exp1_sq_sub_const (S t : ℝ) :
    exp1 S (fun x => (x - t) ^ 2) = vS S + (t - (1 - S) / 2) ^ 2 := by
  unfold exp1 vS
  have h0 : ∫ u in (0 : ℝ)..1, (u - t) ^ 2 = 1 / 3 - t + t ^ 2 := by
    have hfun : (fun u : ℝ => (u - t) ^ 2) = fun u => u ^ 2 - (2 * t) * u + t ^ 2 := by
      ext u; ring
    rw [hfun]
    have hi1 : IntervalIntegrable (fun u : ℝ => u ^ 2) volume 0 1 :=
      (continuous_pow 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u : ℝ => (2 * t) * u) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun _ : ℝ => t ^ 2) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      integral_pow_unit 2]
    have hu1 : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by
      rw [integral_id]; norm_num
    rw [hu1, intervalIntegral.integral_const]
    norm_num; ring
  rw [h0]; ring

/-- Core 1D variance inequality: for `a ∈ [0, 1]`, any offset `z`, and `S ∈ [0, 1]`,
`E[(X - (a X + z)_+)²] ≥ (1 - a)² v(S)`. -/
lemma exp1_relu_ge_sq_vS {S a : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z : ℝ) :
    (1 - a) ^ 2 * vS S ≤ exp1 S (fun x => (x - relu (a * x + z)) ^ 2) := by
  -- Proof via independent copy: Var(g(X)) = (1/2) E[(g(X) - g(X'))²] ≥ (1 - a)² Var(X),
  -- where g(x) = x - relu(a*x + z) satisfies |g(x) - g(y)| ≥ (1 - a)|x - y|!
  set g : ℝ → ℝ := fun x => x - relu (a * x + z)
  have hg_cont : Continuous g := by unfold g relu; fun_prop
  have hg_lip : ∀ x y : ℝ, (1 - a) ^ 2 * (x - y) ^ 2 ≤ (g x - g y) ^ 2 := by
    intro x y
    rcases le_total x y with hxy | hyx
    · have hmono : (1 - a) * (y - x) ≤ g y - g x := by
        have h1 : a * x + z ≤ a * y + z := by nlinarith
        have h2 := relu_sub_le h1
        dsimp [g]; linarith
      have hnn : 0 ≤ (1 - a) * (y - x) := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hxy)
      nlinarith
    · have hmono : (1 - a) * (x - y) ≤ g x - g y := by
        have h1 : a * y + z ≤ a * x + z := by nlinarith
        have h2 := relu_sub_le h1
        dsimp [g]; linarith
      have hnn : 0 ≤ (1 - a) * (x - y) := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hyx)
      nlinarith
  -- Compute E[g(X)²] - (E[g(X)])² = (1/2) E[(g(X) - g(X'))²] ≥ (1 - a)² v(S):
  set μ : ℝ := exp1 S g
  have h1 : ∀ y : ℝ, (1 - a) ^ 2 * exp1 S (fun x => (x - y) ^ 2) ≤
      exp1 S (fun x => (g x - g y) ^ 2) := by
    intro y
    unfold exp1
    have hmul : (1 - a) ^ 2 * (S * (0 - y) ^ 2 + (1 - S) * ∫ u in (0 : ℝ)..1, (u - y) ^ 2) =
        S * ((1 - a) ^ 2 * (0 - y) ^ 2) +
        (1 - S) * ∫ u in (0 : ℝ)..1, (1 - a) ^ 2 * (u - y) ^ 2 := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hmul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (hg_lip 0 y) hS0
    · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hS1)
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ (fun u _ => hg_lip u y)
      · exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable 0 1
      · exact ((hg_cont.sub continuous_const).pow 2).intervalIntegrable 0 1
  -- Expand exp1 S (fun x => (g x - g y)^2) = exp1 S (g^2) - 2 * g y * μ + (g y)^2
  have hexp_g : ∀ y : ℝ, exp1 S (fun x => (g x - g y) ^ 2) =
      exp1 S (fun x => (g x) ^ 2) - 2 * g y * μ + (g y) ^ 2 := by
    intro y
    unfold exp1 μ
    have hfun : (fun u : ℝ => (g u - g y) ^ 2) =
        fun u => (g u) ^ 2 - (2 * g y) * g u + (g y) ^ 2 := by ext u; ring
    rw [hfun]
    have hi1 : IntervalIntegrable (fun u => (g u) ^ 2) volume 0 1 :=
      (hg_cont.pow 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u => (2 * g y) * g u) volume 0 1 :=
      (continuous_const.mul hg_cont).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun _ : ℝ => (g y) ^ 2) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    dsimp only [μ, exp1]
    norm_num; ring
  -- Also exp1 S (fun x => (x - y)^2) = vS S + (y - (1 - S)/2)^2.
  -- Integrate h1 over y with respect to exp1 S!
  have h2 : ∀ y : ℝ, (1 - a) ^ 2 * (vS S + (y - (1 - S) / 2) ^ 2) ≤
      exp1 S (fun x => (g x) ^ 2) - 2 * g y * μ + (g y) ^ 2 := by
    intro y
    have := h1 y
    rw [exp1_sq_sub_const, hexp_g] at this
    exact this
  -- Apply exp1 S to both sides of h2:
  have hLHS : exp1 S (fun y => (1 - a) ^ 2 * (vS S + (y - (1 - S) / 2) ^ 2)) =
      2 * (1 - a) ^ 2 * vS S := by
    have hpull : exp1 S (fun y => (1 - a) ^ 2 * (vS S + (y - (1 - S) / 2) ^ 2)) =
        (1 - a) ^ 2 * (vS S + exp1 S (fun y => (y - (1 - S) / 2) ^ 2)) := by
      unfold exp1
      have hsq_int : IntervalIntegrable (fun u : ℝ => (u - (1 - S) / 2) ^ 2) volume 0 1 :=
        ((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1) hsq_int,
        intervalIntegral.integral_const]
      norm_num; ring
    rw [hpull, exp1_sq_sub_const]
    ring
  have hRHS : exp1 S (fun y => exp1 S (fun x => (g x) ^ 2) - 2 * g y * μ + (g y) ^ 2) =
      2 * (exp1 S (fun x => (g x) ^ 2) - μ ^ 2) := by
    unfold exp1
    dsimp only
    have hi0 : IntervalIntegrable (fun _ : ℝ =>
        S * g 0 ^ 2 + (1 - S) * ∫ u in (0 : ℝ)..1, g u ^ 2) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hi1 : IntervalIntegrable (fun u => 2 * g u * μ) volume 0 1 :=
      ((continuous_const.mul hg_cont).mul continuous_const).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u => g u ^ 2) volume 0 1 :=
      (hg_cont.pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi0.sub hi1) hi2,
      intervalIntegral.integral_sub hi0 hi1,
      intervalIntegral.integral_const]
    have hmulc : ∫ u in (0 : ℝ)..1, 2 * g u * μ =
        2 * μ * ∫ u in (0 : ℝ)..1, g u := by
      have : (fun u : ℝ => 2 * g u * μ) = fun u => (2 * μ) * g u := by ext u; ring
      rw [this, intervalIntegral.integral_const_mul]
    rw [hmulc]
    dsimp only [μ, exp1]
    norm_num; ring
  have hineq : exp1 S (fun y => (1 - a) ^ 2 * (vS S + (y - (1 - S) / 2) ^ 2)) ≤
      exp1 S (fun y => exp1 S (fun x => (g x) ^ 2) - 2 * g y * μ + (g y) ^ 2) := by
    unfold exp1
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h2 0) hS0
    · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hS1)
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ (fun u _ => h2 u)
      · exact (continuous_const.mul (continuous_const.add
          ((continuous_id.sub continuous_const).pow 2))).intervalIntegrable 0 1
      · exact ((continuous_const.sub ((continuous_const.mul hg_cont).mul continuous_const)).add
          (hg_cont.pow 2)).intervalIntegrable 0 1
  rw [hLHS, hRHS] at hineq
  have hsq : 0 ≤ μ ^ 2 := sq_nonneg μ
  linarith

/-! ### Coordinate-conditioning lemma for `expectD` -/

/-- Conditioning `expectD` on all coordinates except coordinate `i`: if for every fixed choice
of the other coordinates the 1D marginal in `x i` is `≥ c`, then `expectD S f ≥ c`. -/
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
      -- i = 0: directly apply the 1D bound at the outermost coordinate!
      simp only [expectD]
      have h0 : ∀ x : Fin m → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
          c ≤ S * f (consR 0 x) + (1 - S) * ∫ u in (0 : ℝ)..1, f (consR u x) := by
        intro x hx
        have hbx := hbound (consR 0 x) (fun k => Fin.cases (by simp [consR]) (fun j => hx j) k)
        have hupd : ∀ t, Function.update (consR 0 x) 0 t = consR t x := by
          intro t; ext k; refine Fin.cases ?_ ?_ k <;> simp [consR]
        simpa only [exp1, hupd] using hbx
      -- Push expectD S inside the integral via Fubini (expectD S is finite weighted sum + intervalIntegral)
      have hfub : ∀ {k : ℕ} (g : ℝ → (Fin k → ℝ) → ℝ), Continuous (Function.uncurry g) →
          ∫ u in (0 : ℝ)..1, expectD S (g u) = expectD S (fun x => ∫ u in (0 : ℝ)..1, g u x) := by
        intro k
        induction k with
        | zero =>
          intro g _
          simp [expectD]
        | succ k ih =>
          intro g hg
          simp only [expectD]
          have hc0 : Continuous (fun u : ℝ => expectD S (fun x => g u (consR 0 x))) :=
            expectD_continuous (P := ℝ) (f := fun u x => g u (consR 0 x))
              (hg.comp (continuous_fst.prodMk (continuous_consR continuous_const continuous_snd)))
          have hc1 : Continuous (fun q : ℝ × ℝ => expectD S (fun x => g q.1 (consR q.2 x))) :=
            expectD_continuous (P := ℝ × ℝ) (f := fun q x => g q.1 (consR q.2 x))
              (hg.comp ((continuous_fst.comp continuous_fst).prodMk
                (continuous_consR (continuous_snd.comp continuous_fst) continuous_snd)))
          have hc1_int : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..1, expectD S (fun x => g u (consR v x))) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1 0 1
          have hi_left : IntervalIntegrable (fun u : ℝ => S * expectD S (fun x => g u (consR 0 x))) volume 0 1 :=
            (continuous_const.mul hc0).intervalIntegrable 0 1
          have hi_right : IntervalIntegrable (fun u : ℝ => (1 - S) * ∫ v in (0 : ℝ)..1, expectD S (fun x => g u (consR v x))) volume 0 1 :=
            (continuous_const.mul hc1_int).intervalIntegrable 0 1
          rw [intervalIntegral.integral_add hi_left hi_right,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          have hstep0 := ih (fun u x => g u (consR 0 x))
            (hg.comp (continuous_fst.prodMk (continuous_consR continuous_const continuous_snd)))
          rw [hstep0]
          have hswap : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, expectD S (fun x => g u (consR v x)) =
              ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, expectD S (fun x => g u (consR v x)) := by
            simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
            refine MeasureTheory.integral_integral_swap ?_
            have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
              isCompact_Icc.prod isCompact_Icc
            have hint : IntegrableOn (fun q : ℝ × ℝ => expectD S (fun x => g q.1 (consR q.2 x)))
                (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
              hc1.continuousOn.integrableOn_compact hcomp
            have hint2 := hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
            rwa [IntegrableOn, ← Measure.prod_restrict] at hint2
          rw [hswap]
          congr 2
          refine intervalIntegral.integral_congr fun v _ => ?_
          exact ih (fun u x => g u (consR v x))
            (hg.comp (continuous_fst.prodMk (continuous_consR continuous_const continuous_snd)))
      have hcomm := hfub (fun u x => f (consR u x))
        (hf.comp (continuous_consR continuous_fst continuous_snd))
      rw [hcomm]
      have h_lin : S * expectD S (fun x => f (consR 0 x)) +
          (1 - S) * expectD S (fun x => ∫ u in (0 : ℝ)..1, f (consR u x)) =
          expectD S (fun x => S * f (consR 0 x) + (1 - S) * ∫ u in (0 : ℝ)..1, f (consR u x)) := by
        have hc0 : Continuous (fun x : Fin m → ℝ => f (consR 0 x)) :=
          hf.comp (continuous_consR continuous_const continuous_id)
        have hc1 : Continuous (fun x : Fin m → ℝ => ∫ u in (0 : ℝ)..1, f (consR u x)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x u => f (consR u x))
            (hf.comp (continuous_consR continuous_snd continuous_fst)) 0 1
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
                a * expectD S (fun x => h (consR u x)) :=
              fun u => ihk a (fun x => h (consR u x)) (hh.comp (continuous_consR continuous_const continuous_id))
            simp_rw [hinner, intervalIntegral.integral_const_mul]
            ring
        rw [expectD_add (f := fun x => S * f (consR 0 x))
          (g := fun x => (1 - S) * ∫ u in (0 : ℝ)..1, f (consR u x))
          (continuous_const.mul hc0) (continuous_const.mul hc1),
          hsmul S _ hc0, hsmul (1 - S) _ hc1]
      rw [h_lin, ← expectD_const S c (m := m)]
      refine expectD_mono hS0 hS1 continuous_const ?_ h0
      have hc0 : Continuous (fun x : Fin m → ℝ => f (consR 0 x)) :=
        hf.comp (continuous_consR continuous_const continuous_id)
      have hc1 : Continuous (fun x : Fin m → ℝ => ∫ u in (0 : ℝ)..1, f (consR u x)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x u => f (consR u x))
          (hf.comp (continuous_consR continuous_snd continuous_fst)) 0 1
      exact (continuous_const.mul hc0).add (continuous_const.mul hc1)
    · -- i = j.succ: apply induction hypothesis to both slices u = 0 and u ∈ [0, 1]!
      intro j hbound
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
      have hint : c ≤ ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x)) := by
        have hc_int : Continuous (fun u : ℝ => expectD S (fun x => f (consR u x))) :=
          expectD_continuous (P := ℝ) (f := fun u x => f (consR u x))
            (hf.comp (continuous_consR continuous_fst continuous_snd))
        calc c = ∫ _ in (0 : ℝ)..1, c := by simp
          _ ≤ ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x)) :=
              intervalIntegral.integral_mono_on (by norm_num)
                (continuous_const.intervalIntegrable 0 1)
                (hc_int.intervalIntegrable 0 1) h1
      calc c = S * c + (1 - S) * c := by ring
        _ ≤ S * expectD S (fun x => f (consR 0 x)) +
            (1 - S) * ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x)) :=
            add_le_add (mul_le_mul_of_nonneg_left h0 hS0)
              (mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hS1))

/-! ## Section 2: Part (2) Theorem 2A — Universal Strong-Regularization Identifiability -/

/-- For every `i`, `coordLoss S W b i ≥ max(1 - ‖W_i‖², 0)² * v(S)`. -/
lemma coordLoss_ge_vS_mul_sq {m n : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (i : Fin m) :
    (max (1 - sqNorm (W i)) 0) ^ 2 * vS S ≤ coordLoss S W b i := by
  by_cases ha : sqNorm (W i) ≤ 1
  · rw [max_eq_left (sub_nonneg.mpr ha)]
    unfold coordLoss
    refine expectD_ge_of_coord_exp1_ge hS0 hS1 i (continuous_coordErr_x W b i) ?_
    intro x _
    set z : ℝ := (∑ j ∈ Finset.univ.erase i, gram W i j * x j) + b i
    have hpre : ∀ t, preact W b (Function.update x i t) i = sqNorm (W i) * t + z := by
      intro t
      unfold preact
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hsum : ∑ j ∈ Finset.univ.erase i, gram W i j * Function.update x i t j =
          ∑ j ∈ Finset.univ.erase i, gram W i j * x j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hsum, Function.update_self]
      dsimp only [z]
      unfold gram sqNorm
      ring
    have hfun : (fun t => coordErr W b i (Function.update x i t)) =
        fun t => (t - relu (sqNorm (W i) * t + z)) ^ 2 := by
      ext t; unfold coordErr; rw [Function.update_self, hpre]
    rw [hfun]
    exact exp1_relu_ge_sq_vS hS0 hS1 (sqNorm_nonneg (W i)) ha z
  · push Not at ha
    rw [max_eq_right (by linarith : 1 - sqNorm (W i) ≤ 0)]
    simp only [sq, mul_zero, zero_mul]
    exact expectD_nonneg hS0 hS1 fun x _ => sq_nonneg _

/-- Elementary algebraic rank-`n` Frobenius lower bound (zero spectral theory!):
For any `W : Fin m → Fin n → ℝ`,
`∑ i, max(1 - ‖W_i‖², 0)² + R(W) ≥ m - n`. -/
lemma gram_shortening_bound {m n : ℕ} (W : Fin m → Fin n → ℝ) :
    (m : ℝ) - (n : ℝ) ≤ (∑ i : Fin m, (max (1 - sqNorm (W i)) 0) ^ 2) + interference W := by
  -- Shorten each column with ‖W_i‖ > 1 to unit norm: c_i = min(1, 1/√(sqNorm(W_i)))
  let c : Fin m → ℝ := fun i => if sqNorm (W i) ≤ 1 then 1 else 1 / Real.sqrt (sqNorm (W i))
  let V : Fin m → Fin n → ℝ := fun i k => c i * W i k
  have hc_nonneg : ∀ i, 0 ≤ c i := by
    intro i; dsimp [c]; split_ifs
    · norm_num
    · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hc_le_one : ∀ i, c i ≤ 1 := by
    intro i; dsimp [c]; split_ifs with h
    · exact le_rfl
    · push Not at h
      have hsq : 1 ≤ Real.sqrt (sqNorm (W i)) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      exact div_le_one_of_le₀ hsq (by linarith)
  have hV_sqNorm : ∀ i, sqNorm (V i) = min (sqNorm (W i)) 1 := by
    intro i
    have hfactor : sqNorm (V i) = (c i) ^ 2 * sqNorm (W i) := by
      unfold sqNorm dot V
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor]
    dsimp [c]; split_ifs with h
    · rw [min_eq_left h]; ring
    · push Not at h
      rw [min_eq_right (le_of_lt h), div_pow, one_pow, Real.sq_sqrt (by linarith)]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < sqNorm (W i))]
  have hV_diag : ∀ i, (1 - sqNorm (V i)) ^ 2 = (max (1 - sqNorm (W i)) 0) ^ 2 := by
    intro i; rw [hV_sqNorm]
    rcases le_total (sqNorm (W i)) 1 with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hV_off : ∀ i j, (gram V i j) ^ 2 ≤ (gram W i j) ^ 2 := by
    intro i j
    have hfactor : gram V i j = (c i * c j) * gram W i j := by
      unfold gram dot V
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor, mul_pow]
    have hc_prod : (c i * c j) ^ 2 ≤ 1 := by
      have h1 : c i * c j ≤ 1 := mul_le_one₀ (hc_le_one i) (hc_nonneg j) (hc_le_one j)
      have h0 : 0 ≤ c i * c j := mul_nonneg (hc_nonneg i) (hc_nonneg j)
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hc_prod
  -- Now prove (m - n) ≤ ‖I_m - H‖_F² = ∑ i, (1 - H_ii)² + ∑_{i≠j} H_ij² via A = ∑_i V_i V_iᵀ ∈ ℝ^{n×n}!
  let A : Fin n → Fin n → ℝ := fun k l => ∑ i : Fin m, V i k * V i l
  have h_trA : ∑ k : Fin n, A k k = ∑ i : Fin m, sqNorm (V i) := by
    dsimp [A, sqNorm, dot]; exact Finset.sum_comm
  have h_trA2 : ∑ k : Fin n, ∑ l : Fin n, (A k l) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, (gram V i j) ^ 2 := by
    have hLHS : ∑ k : Fin n, ∑ l : Fin n, (A k l) ^ 2 =
        ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin m, ∑ j : Fin m,
          (V i k * V i l) * (V j k * V j l) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      dsimp [A]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have hRHS : ∑ i : Fin m, ∑ j : Fin m, (gram V i j) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin n,
          (V i k * V j k) * (V i l * V j l) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold gram dot; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    rw [hLHS, hRHS]
    -- Reorder sums: (k, l, i, j) -> (i, j, k, l)
    calc ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin m, ∑ j : Fin m, (V i k * V i l) * (V j k * V j l)
      _ = ∑ k : Fin n, ∑ i : Fin m, ∑ l : Fin n, ∑ j : Fin m, (V i k * V i l) * (V j k * V j l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin m, (V i k * V i l) * (V j k * V j l) :=
          Finset.sum_comm
      _ = ∑ i : Fin m, ∑ k : Fin n, ∑ j : Fin m, ∑ l : Fin n, (V i k * V i l) * (V j k * V j l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin n, (V i k * V i l) * (V j k * V j l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin n, (V i k * V j k) * (V i l * V j l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- 0 ≤ ‖I_n - A‖_F² = n - 2 tr(A) + tr(A²)
  have hI_minus_A : 0 ≤ (n : ℝ) - 2 * (∑ k : Fin n, A k k) + ∑ k : Fin n, ∑ l : Fin n, (A k l) ^ 2 := by
    have hnn : 0 ≤ ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1 : ℝ) else 0) - A k l) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1 : ℝ) else 0) - A k l) ^ 2 =
        (n : ℝ) - 2 * (∑ k : Fin n, A k k) + ∑ k : Fin n, ∑ l : Fin n, (A k l) ^ 2 := by
      have h1 : ∀ k l : Fin n, ((if k = l then (1 : ℝ) else 0) - A k l) ^ 2 =
          (if k = l then (1 : ℝ) else 0) - 2 * (if k = l then A k l else 0) + (A k l) ^ 2 := by
        intro k l; split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_ite_eq]
    linarith
  -- Expand ‖I_m - H‖_F² = m - 2 tr(H) + ‖H‖_F² = ∑ i, (1 - H_ii)² + ∑_{i≠j} H_ij²
  have hI_minus_H : (∑ i : Fin m, (1 - sqNorm (V i)) ^ 2) + interference V =
      (m : ℝ) - 2 * (∑ i : Fin m, sqNorm (V i)) + ∑ i : Fin m, ∑ j : Fin m, (gram V i j) ^ 2 := by
    unfold interference
    have hsplit : ∀ i : Fin m, ∑ j : Fin m, (gram V i j) ^ 2 =
        (sqNorm (V i)) ^ 2 + ∑ j : Fin m, (if i = j then (0 : ℝ) else (gram V i j) ^ 2) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h0 : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else (gram V i j) ^ 2) =
          ∑ j ∈ Finset.univ.erase i, (gram V i j) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add, h0]
      rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsq : ∑ i : Fin m, (1 - sqNorm (V i)) ^ 2 =
        (m : ℝ) - 2 * (∑ i : Fin m, sqNorm (V i)) + ∑ i : Fin m, (sqNorm (V i)) ^ 2 := by
      have : ∀ i : Fin m, (1 - sqNorm (V i)) ^ 2 = 1 - 2 * sqNorm (V i) + (sqNorm (V i)) ^ 2 :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    linarith
  have hinter_le : interference V ≤ interference W := by
    unfold interference
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact hV_off i j
  have hdiag_eq : ∑ i : Fin m, (1 - sqNorm (V i)) ^ 2 =
      ∑ i : Fin m, (max (1 - sqNorm (W i)) 0) ^ 2 :=
    Finset.sum_congr rfl fun i _ => hV_diag i
  linarith

/-- Universal strong-regularization lower bound:
For every `m, n`, `S ∈ [0, 1]`, and `W, b`, `L + v(S) R ≥ (m - n) v(S)`. -/
theorem loss_add_vS_interference_ge {m n : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    ((m : ℝ) - (n : ℝ)) * vS S ≤ objective S (vS S) W b := by
  have hv_nn : 0 ≤ vS S := by
    unfold vS; nlinarith
  have hL : (∑ i : Fin m, (max (1 - sqNorm (W i)) 0) ^ 2) * vS S ≤ toyLoss S W b := by
    unfold toyLoss
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => coordLoss_ge_vS_mul_sq hS0 hS1 W b i
  have hG := gram_shortening_bound W
  have hmul := mul_le_mul_of_nonneg_right hG hv_nn
  unfold objective
  nlinarith

/-- For every `λ ≥ v(S)`, `L + λ R ≥ (m - n) v(S) + (λ - v(S)) R`. -/
theorem objective_ge_strong_reg {m n : ℕ} {S lam : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    ((m : ℝ) - (n : ℝ)) * vS S + (lam - vS S) * interference W ≤ objective S lam W b := by
  have h := loss_add_vS_interference_ge hS0 hS1 W b
  unfold objective at h ⊢
  linarith

/-- If `f : (Fin m → ℝ) → ℝ` depends only on coordinate `i`, then `expectD S f = exp1 S g`. -/
lemma expectD_of_coord_only {S : ℝ} : ∀ {m : ℕ} (i : Fin m) (g : ℝ → ℝ),
    expectD S (fun x : Fin m → ℝ => g (x i)) = exp1 S g
  | 0, i, _ => i.elim0
  | m + 1, i, g => by
    refine Fin.cases ?_ ?_ i
    · simp only [expectD, exp1, consR, Fin.cons_zero]
      rw [expectD_const]
      congr 2
      refine intervalIntegral.integral_congr fun u _ => expectD_const S (g u)
    · intro j
      simp only [expectD, consR, Fin.cons_succ]
      simp_rw [expectD_of_coord_only j g]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      ring

/-- When `R(W) = 0`, every coordinate `i` decouples: `coordLoss S W b i = exp1 S (fun t => (t - relu (‖W_i‖² t + b_i))²)`. -/
lemma coordLoss_of_interference_zero {m n : ℕ} (S : ℝ) (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (hR : interference W = 0) (i : Fin m) :
    coordLoss S W b i = exp1 S (fun t => (t - relu (sqNorm (W i) * t + b i)) ^ 2) := by
  have hgram : ∀ j : Fin m, j ≠ i → gram W i j = 0 := by
    intro j hji
    have hall : ∀ p ∈ (Finset.univ : Finset (Fin m)),
        (∑ q : Fin m, if p = q then (0 : ℝ) else (gram W p q) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
        Finset.sum_nonneg fun q _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])).mp hR
    have hi := hall i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => by
      split_ifs <;> [exact le_rfl; exact sq_nonneg _])).mp hi j (Finset.mem_univ j)
    rw [if_neg hji.symm] at hj
    exact sq_eq_zero_iff.mp hj
  have hfun : coordErr W b i = fun x : Fin m → ℝ => (x i - relu (sqNorm (W i) * x i + b i)) ^ 2 := by
    ext x; unfold coordErr preact
    have hsum : ∑ j : Fin m, gram W i j * x j = sqNorm (W i) * x i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hz : ∑ j ∈ Finset.univ.erase i, gram W i j * x j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hgram j (Finset.ne_of_mem_erase hj), zero_mul]
      rw [hz, add_zero]; rfl
    rw [hsum]
  unfold coordLoss; rw [hfun]
  exact expectD_of_coord_only i (fun t => (t - relu (sqNorm (W i) * t + b i)) ^ 2)

/-- Canonical orthogonal configuration for `n ≤ m`: first `n` columns are standard basis vectors
with bias `0`; remaining `m - n` columns are `0` with bias `(1 - S)/2`. -/
def canonOrthW (m n : ℕ) : Fin m → Fin n → ℝ :=
  fun i k => if i.val = k.val then 1 else 0

noncomputable def canonOrthB (m n : ℕ) (S : ℝ) : Fin m → ℝ :=
  fun i => if i.val < n then 0 else (1 - S) / 2

lemma canonOrth_gram {m n : ℕ} (_hnm : n ≤ m) (i j : Fin m) :
    gram (canonOrthW m n) i j = if i = j ∧ i.val < n then 1 else 0 := by
  unfold gram dot canonOrthW
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < n
    · rw [if_pos ⟨rfl, hi⟩]
      let k0 : Fin n := ⟨i.val, hi⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      have h0 : (if i.val = k0.val then (1 : ℝ) else 0) * (if i.val = k0.val then 1 else 0) = 1 := by
        simp [k0]
      have hz : ∑ k ∈ Finset.univ.erase k0,
          (if i.val = k.val then (1 : ℝ) else 0) * (if i.val = k.val then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hne : i.val ≠ k.val := fun heq => (Finset.ne_of_mem_erase hk) (Fin.ext heq.symm)
          simp [hne]
      rw [h0, hz, add_zero]
    · rw [if_neg (by tauto)]
      exact Finset.sum_eq_zero fun k _ => by
        have hne : i.val ≠ k.val := fun heq => hi (heq ▸ k.isLt)
        simp [hne]
  · rw [if_neg (by tauto)]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hik : i.val = k.val
      · have hjk : j.val ≠ k.val := fun h => hij (Fin.ext (hik.trans h.symm))
        simp [hjk]
      · simp [hik]

lemma canonOrth_interference {m n : ℕ} (hnm : n ≤ m) :
    interference (canonOrthW m n) = 0 := by
  unfold interference
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [canonOrth_gram hnm i j, if_neg (by tauto)]; norm_num

lemma canonOrth_objective {m n : ℕ} (hnm : n ≤ m) {S : ℝ} (hS1 : S ≤ 1) (lam : ℝ) :
    objective S lam (canonOrthW m n) (canonOrthB m n S) = ((m : ℝ) - (n : ℝ)) * vS S := by
  unfold objective
  rw [canonOrth_interference hnm, mul_zero, add_zero]
  unfold toyLoss
  have hcoord : ∀ i : Fin m, coordLoss S (canonOrthW m n) (canonOrthB m n S) i =
      if i.val < n then 0 else vS S := by
    intro i
    rw [coordLoss_of_interference_zero S _ _ (canonOrth_interference hnm) i]
    have hsq : sqNorm (canonOrthW m n i) = if i.val < n then 1 else 0 := by
      have := canonOrth_gram hnm i i; simpa [gram, sqNorm] using this
    rw [hsq]; unfold canonOrthB
    split_ifs with hi
    · have h0 : ∀ t : ℝ, 0 ≤ t → (t - relu (1 * t + 0)) ^ 2 = 0 := by
        intro t ht; unfold relu; rw [one_mul, add_zero, max_eq_left ht]; ring
      unfold exp1
      dsimp only
      rw [h0 0 le_rfl, mul_zero, zero_add]
      have hint : ∫ u in (0 : ℝ)..1, (u - relu (1 * u + 0)) ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => h0 u (le_of_lt hu.1)
      rw [hint, mul_zero]
    · have hrel : relu ((1 - S) / 2) = (1 - S) / 2 := max_eq_left (by linarith)
      have hfun : (fun t : ℝ => (t - relu (0 * t + (1 - S) / 2)) ^ 2) =
          fun t => (t - (1 - S) / 2) ^ 2 := by ext t; simp [hrel]
      rw [hfun, exp1_sq_sub_const]; ring
  simp_rw [hcoord]
  have hcount : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => ¬ i.val < n)).card = m - n := by
    have hlt : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < n)).card = n := by
      have hbij : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < n)).card =
          (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · intro k _; exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hnm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
      simpa using hbij
    have heq_compl : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => ¬ i.val < n) =
        ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < n))ᶜ := by
      ext i; simp
    rw [heq_compl, Finset.card_compl, hlt, Fintype.card_fin]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, hcount,
    Nat.cast_sub hnm]

/-- If `exp1 S (fun t => (t - relu (a * t + b))²) = 0` for `S < 1`, then `a = 1` and `b = 0`. -/
lemma exp1_relu_eq_zero_imp {S a b : ℝ} (hS0 : 0 ≤ S) (hS1 : S < 1)
    (h : exp1 S (fun t => (t - relu (a * t + b)) ^ 2) = 0) : a = 1 ∧ b = 0 := by
  have hcont : Continuous (fun t : ℝ => (t - relu (a * t + b)) ^ 2) := by unfold relu; fun_prop
  have hnn0 : 0 ≤ S * (0 - relu (a * 0 + b)) ^ 2 := mul_nonneg hS0 (sq_nonneg _)
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..1, (u - relu (a * u + b)) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have h1S : 0 < 1 - S := sub_pos.mpr hS1
  have hint_zero : ∫ u in (0 : ℝ)..1, (u - relu (a * u + b)) ^ 2 = 0 := by
    unfold exp1 at h
    nlinarith
  have hall : ∀ u ∈ Set.Icc (0 : ℝ) 1, (u - relu (a * u + b)) ^ 2 = 0 := by
    intro u hu
    by_contra hne
    have hpos : 0 < (u - relu (a * u + b)) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hgt : 0 < ∫ x in (0 : ℝ)..1, (x - relu (a * x + b)) ^ 2 :=
      intervalIntegral.integral_pos (by norm_num) hcont.continuousOn (fun x _ => sq_nonneg _) ⟨u, hu, hpos⟩
    linarith
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, relu (a * u + b) = u := by
    intro u hu
    have hsq := hall u hu
    have hsub : u - relu (a * u + b) = 0 := sq_eq_zero_iff.mp hsq
    linarith
  have h1 : relu (a * 1 + b) = 1 := hpt 1 ⟨by norm_num, le_rfl⟩
  have hhalf : relu (a * (1 / 2) + b) = 1 / 2 := hpt (1 / 2) ⟨by norm_num, by norm_num⟩
  have hlin : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < u → a * u + b = u := by
    intro u hu hu0
    have hr := hpt u hu
    unfold relu at hr
    rcases le_total (a * u + b) 0 with hle | hge
    · rw [max_eq_right hle] at hr; linarith
    · rw [max_eq_left hge] at hr; exact hr
  have e1 := hlin 1 ⟨by norm_num, le_rfl⟩ (by norm_num)
  have e2 := hlin (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
  constructor <;> linarith

/-- Complete orthogonal-basis extension in `ℝ^n`: any `n` pairwise orthogonal unit vectors
in `ℝ^n` form the columns of an `OrthMap n` (sending `e_k` to `v_k`). -/
lemma orthMap_of_orthonormal {n : ℕ} (v : Fin n → Fin n → ℝ)
    (hnorm : ∀ i, sqNorm (v i) = 1) (horth : ∀ i j, i ≠ j → dot (v i) (v j) = 0) :
    ∃ Q : OrthMap n, ∀ j : Fin n, Q.apply (fun k => if j = k then 1 else 0) = v j := by
  refine ⟨⟨fun k l => v l k, ?_⟩, ?_⟩
  · intro x y
    unfold dot
    calc ∑ k : Fin n, (∑ l : Fin n, v l k * x l) * (∑ r : Fin n, v r k * y r)
      _ = ∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin n, (v l k * v r k) * (x l * y r) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ l : Fin n, ∑ r : Fin n, (∑ k : Fin n, v l k * v r k) * (x l * y r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ l : Fin n, ∑ r : Fin n, (if l = r then (1 : ℝ) else 0) * (x l * y r) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
          congr 1
          by_cases hlr : l = r
          · subst hlr; rw [if_pos rfl]; exact hnorm l
          · rw [if_neg hlr]; exact horth l r hlr
      _ = ∑ l : Fin n, x l * y l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp
  · intro j; ext k; unfold OrthMap.apply; simp

/-- **Theorem 2A (Universal strong-regularization identifiability).**
For every `m ≥ n`, `S ∈ [0, 1)`, and `λ > v(S)`, the objective `L + λ R` is identifiable:
its `argmin` is nonempty and equals the single `G`-orbit of `(canonOrthW m n, canonOrthB m n S)`. -/
theorem strong_reg_identifiable {m n : ℕ} (hnm : n ≤ m) {S lam : ℝ}
    (hS0 : 0 ≤ S) (hS1 : S < 1) (hlam : vS S < lam) :
    Identifiable m n S lam := by
  have hv_pos : 0 < vS S := by unfold vS; nlinarith
  have hcanon_min : IsGlobalMin S lam (canonOrthW m n, canonOrthB m n S) := by
    intro q
    rw [canonOrth_objective hnm (le_of_lt hS1) lam]
    have h1 := objective_ge_strong_reg (m := m) (n := n) (S := S) (lam := lam)
      hS0 (le_of_lt hS1) q.1 q.2
    have h2 : 0 ≤ (lam - vS S) * interference q.1 :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hlam)) (interference_nonneg q.1)
    linarith
  -- Show any global minimizer is in the orbit of the canonical orthogonal configuration:
  have hchar : ∀ p : (Fin m → Fin n → ℝ) × (Fin m → ℝ),
      IsGlobalMin S lam p → InSameOrbit (canonOrthW m n, canonOrthB m n S) p := by
    intro p hp
    have hobj_eq : objective S lam p.1 p.2 = ((m : ℝ) - (n : ℝ)) * vS S := by
      have hle := hp (canonOrthW m n, canonOrthB m n S)
      rw [canonOrth_objective hnm (le_of_lt hS1) lam] at hle
      have hge := objective_ge_strong_reg (m := m) (n := n) (S := S) (lam := lam)
        hS0 (le_of_lt hS1) p.1 p.2
      have h2 : 0 ≤ (lam - vS S) * interference p.1 :=
        mul_nonneg (sub_nonneg.mpr (le_of_lt hlam)) (interference_nonneg p.1)
      linarith
    have hR0 : interference p.1 = 0 := by
      have hge := objective_ge_strong_reg (m := m) (n := n) (S := S) (lam := lam)
        hS0 (le_of_lt hS1) p.1 p.2
      have hnn := interference_nonneg p.1
      nlinarith
    have horth : ∀ i j : Fin m, i ≠ j → gram p.1 i j = 0 := by
      intro i j hij
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])).mp hR0
      have hi := hall i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
        split_ifs <;> [exact le_rfl; exact sq_nonneg _])).mp hi j (Finset.mem_univ j)
      rw [if_neg hij] at hj
      exact sq_eq_zero_iff.mp hj
    -- Count nonzero columns: S_nz = { i | sqNorm (p.1 i) ≠ 0 }
    let Snz : Finset (Fin m) := Finset.univ.filter (fun i => sqNorm (p.1 i) ≠ 0)
    -- Step 1: |Snz| ≤ n (pairwise orthogonal nonzero vectors in ℝ^n; proved cleanly via trace!)
    have hcard_le : Snz.card ≤ n := by
      -- For unit vectors u_i = p.1 i / √(sqNorm(p.1 i)) (i ∈ Snz), A = ∑_{i ∈ Snz} u_i u_iᵀ has
      -- tr(A) = |Snz| and tr(A²) = |Snz|, while 0 ≤ ‖I_n - A‖_F² = n - 2 tr(A) + tr(A²) = n - |Snz|!
      let u : Fin m → Fin n → ℝ := fun i k =>
        if sqNorm (p.1 i) = 0 then 0 else p.1 i k / Real.sqrt (sqNorm (p.1 i))
      have hu_norm : ∀ i ∈ Snz, sqNorm (u i) = 1 := by
        intro i hi
        have hne : sqNorm (p.1 i) ≠ 0 := (Finset.mem_filter.mp hi).2
        have hpos : 0 < sqNorm (p.1 i) := lt_of_le_of_ne (sqNorm_nonneg _) hne.symm
        unfold sqNorm dot u
        simp only [hne, ite_false]
        have hsum : ∑ k : Fin n, (p.1 i k / Real.sqrt (sqNorm (p.1 i))) *
            (p.1 i k / Real.sqrt (sqNorm (p.1 i))) =
            (∑ k : Fin n, p.1 i k * p.1 i k) / (Real.sqrt (sqNorm (p.1 i))) ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum, Real.sq_sqrt (le_of_lt hpos)]
        exact div_self hne
      have hu_orth : ∀ i ∈ Snz, ∀ j ∈ Snz, i ≠ j → dot (u i) (u j) = 0 := by
        intro i hi j hj hij
        have hni : sqNorm (p.1 i) ≠ 0 := (Finset.mem_filter.mp hi).2
        have hnj : sqNorm (p.1 j) ≠ 0 := (Finset.mem_filter.mp hj).2
        unfold dot u; simp only [hni, hnj, ite_false]
        have hsum : ∑ k : Fin n, (p.1 i k / Real.sqrt (sqNorm (p.1 i))) *
            (p.1 j k / Real.sqrt (sqNorm (p.1 j))) =
            (∑ k : Fin n, p.1 i k * p.1 j k) /
              (Real.sqrt (sqNorm (p.1 i)) * Real.sqrt (sqNorm (p.1 j))) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum, show (∑ k : Fin n, p.1 i k * p.1 j k) = gram p.1 i j from rfl,
          horth i j hij, zero_div]
      let A : Fin n → Fin n → ℝ := fun k l => ∑ i ∈ Snz, u i k * u i l
      have htrA : ∑ k : Fin n, A k k = (Snz.card : ℝ) := by
        calc ∑ k : Fin n, ∑ i ∈ Snz, u i k * u i k
          _ = ∑ i ∈ Snz, sqNorm (u i) := Finset.sum_comm
          _ = ∑ _i ∈ Snz, (1 : ℝ) := Finset.sum_congr rfl hu_norm
          _ = (Snz.card : ℝ) := by simp
      have htrA2 : ∑ k : Fin n, ∑ l : Fin n, (A k l) ^ 2 = (Snz.card : ℝ) := by
        calc ∑ k : Fin n, ∑ l : Fin n, (A k l) ^ 2
          _ = ∑ k : Fin n, ∑ l : Fin n, ∑ i ∈ Snz, ∑ j ∈ Snz, (u i k * u i l) * (u j k * u j l) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              dsimp [A]; rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ i ∈ Snz, ∑ j ∈ Snz, (dot (u i) (u j)) ^ 2 := by
              have h1 : ∑ k : Fin n, ∑ l : Fin n, ∑ i ∈ Snz, ∑ j ∈ Snz, (u i k * u i l) * (u j k * u j l) =
                  ∑ i ∈ Snz, ∑ j ∈ Snz, ∑ k : Fin n, ∑ l : Fin n, (u i k * u j k) * (u i l * u j l) := by
                calc ∑ k : Fin n, ∑ l : Fin n, ∑ i ∈ Snz, ∑ j ∈ Snz, (u i k * u i l) * (u j k * u j l)
                  _ = ∑ k : Fin n, ∑ i ∈ Snz, ∑ l : Fin n, ∑ j ∈ Snz, (u i k * u i l) * (u j k * u j l) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ i ∈ Snz, ∑ k : Fin n, ∑ l : Fin n, ∑ j ∈ Snz, (u i k * u i l) * (u j k * u j l) :=
                      Finset.sum_comm
                  _ = ∑ i ∈ Snz, ∑ k : Fin n, ∑ j ∈ Snz, ∑ l : Fin n, (u i k * u i l) * (u j k * u j l) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ i ∈ Snz, ∑ j ∈ Snz, ∑ k : Fin n, ∑ l : Fin n, (u i k * u i l) * (u j k * u j l) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ i ∈ Snz, ∑ j ∈ Snz, ∑ k : Fin n, ∑ l : Fin n, (u i k * u j k) * (u i l * u j l) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
              rw [h1]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              unfold dot; rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ i ∈ Snz, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [← Finset.add_sum_erase _ _ hi]
              have hz : ∑ j ∈ Snz.erase i, (dot (u i) (u j)) ^ 2 = 0 :=
                Finset.sum_eq_zero fun j hj => by
                  rw [hu_orth i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm]; norm_num
              rw [hz, add_zero, show dot (u i) (u i) = sqNorm (u i) from rfl, hu_norm i hi]; norm_num
          _ = (Snz.card : ℝ) := by simp
      have hnn : 0 ≤ ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1 : ℝ) else 0) - A k l) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1 : ℝ) else 0) - A k l) ^ 2 =
          (n : ℝ) - 2 * (∑ k : Fin n, A k k) + ∑ k : Fin n, ∑ l : Fin n, (A k l) ^ 2 := by
        have h1 : ∀ k l : Fin n, ((if k = l then (1 : ℝ) else 0) - A k l) ^ 2 =
            (if k = l then (1 : ℝ) else 0) - 2 * (if k = l then A k l else 0) + (A k l) ^ 2 := by
          intro k l; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [Finset.sum_ite_eq]
      have hle_real : (Snz.card : ℝ) ≤ (n : ℝ) := by linarith
      exact Nat.cast_le.mp hle_real
    -- Step 2: Each dropped coordinate contributes ≥ v(S), each stored coordinate ≥ 0.
    have hcoord_zero : ∀ i ∉ Snz, vS S ≤ coordLoss S p.1 p.2 i := by
      intro i hi
      have hz : sqNorm (p.1 i) = 0 := by
        simp only [Snz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
      have h := coordLoss_ge_vS_mul_sq hS0 (le_of_lt hS1) p.1 p.2 i
      rw [hz] at h; norm_num at h; exact h
    have hcoord_nn : ∀ i : Fin m, 0 ≤ coordLoss S p.1 p.2 i :=
      fun i => expectD_nonneg hS0 (le_of_lt hS1) fun _ _ => sq_nonneg _
    have htoy_eq : toyLoss S p.1 p.2 = ((m : ℝ) - (n : ℝ)) * vS S := by
      unfold objective at hobj_eq; rw [hR0, mul_zero, add_zero] at hobj_eq; exact hobj_eq
    have hsplit : toyLoss S p.1 p.2 =
        (∑ i ∈ Snz, coordLoss S p.1 p.2 i) + (∑ i ∈ Snzᶜ, coordLoss S p.1 p.2 i) := by
      unfold toyLoss; exact (Finset.sum_add_sum_compl Snz _).symm
    have hcompl_card : Snzᶜ.card = m - Snz.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hcompl_ge : ((m : ℝ) - (Snz.card : ℝ)) * vS S ≤ ∑ i ∈ Snzᶜ, coordLoss S p.1 p.2 i := by
      calc ((m : ℝ) - (Snz.card : ℝ)) * vS S
        _ = (Snzᶜ.card : ℝ) * vS S := by
            rw [hcompl_card, Nat.cast_sub (le_trans hcard_le hnm)]
        _ = ∑ _i ∈ Snzᶜ, vS S := by simp
        _ ≤ ∑ i ∈ Snzᶜ, coordLoss S p.1 p.2 i :=
            Finset.sum_le_sum fun i hi => hcoord_zero i (Finset.mem_compl.mp hi)
    have hnz_ge : 0 ≤ ∑ i ∈ Snz, coordLoss S p.1 p.2 i :=
      Finset.sum_nonneg fun i _ => hcoord_nn i
    -- Equality forces |Snz| = n, coordLoss = 0 on Snz, and coordLoss = vS S on Snzᶜ!
    have hcard_eq : Snz.card = n := by
      have hreal : (n : ℝ) ≤ (Snz.card : ℝ) := by nlinarith
      exact le_antisymm hcard_le (Nat.cast_le.mp hreal)
    have hnz_zero : ∀ i ∈ Snz, coordLoss S p.1 p.2 i = 0 := by
      have hsum0 : ∑ i ∈ Snz, coordLoss S p.1 p.2 i = 0 := by
        rw [hcard_eq] at hcompl_ge; linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hcoord_nn i)).mp hsum0
    have hcompl_eq : ∀ i ∈ Snzᶜ, coordLoss S p.1 p.2 i = vS S := by
      have hsum_eq : ∑ i ∈ Snzᶜ, coordLoss S p.1 p.2 i = ∑ _i ∈ Snzᶜ, vS S := by
        have hnz0 : ∑ i ∈ Snz, coordLoss S p.1 p.2 i = 0 := Finset.sum_eq_zero hnz_zero
        rw [hcard_eq] at hcompl_ge
        have : ∑ _i ∈ Snzᶜ, vS S = ((m : ℝ) - (n : ℝ)) * vS S := by
          simp [hcompl_card, hcard_eq, Nat.cast_sub hnm]
        linarith
      intro i hi
      by_contra hne
      have hgt : vS S < coordLoss S p.1 p.2 i :=
        lt_of_le_of_ne (hcoord_zero i (Finset.mem_compl.mp hi)) (Ne.symm hne)
      have hlt : ∑ _j ∈ Snzᶜ, vS S < ∑ j ∈ Snzᶜ, coordLoss S p.1 p.2 j :=
        Finset.sum_lt_sum (fun j hj => hcoord_zero j (Finset.mem_compl.mp hj)) ⟨i, hi, hgt⟩
      linarith
    -- Extract exact norms and biases!
    have hstored : ∀ i ∈ Snz, sqNorm (p.1 i) = 1 ∧ p.2 i = 0 := by
      intro i hi
      have hc0 := hnz_zero i hi
      rw [coordLoss_of_interference_zero S p.1 p.2 hR0 i] at hc0
      exact exp1_relu_eq_zero_imp hS0 hS1 hc0
    have hdropped : ∀ i ∈ Snzᶜ, p.1 i = 0 ∧ p.2 i = (1 - S) / 2 := by
      intro i hi
      have hnot : i ∉ Snz := Finset.mem_compl.mp hi
      have hsq0 : sqNorm (p.1 i) = 0 := by
        simp only [Snz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot; exact hnot
      have hwi0 : p.1 i = 0 := (sqNorm_eq_zero_iff _).mp hsq0
      have hcv := hcompl_eq i hi
      rw [coordLoss_of_interference_zero S p.1 p.2 hR0 i, hsq0] at hcv
      have hfun : (fun t : ℝ => (t - relu (0 * t + p.2 i)) ^ 2) =
          fun t => (t - relu (p.2 i)) ^ 2 := by ext t; simp
      rw [hfun, exp1_sq_sub_const] at hcv
      have hrel : relu (p.2 i) = (1 - S) / 2 := by
        have hsq : (relu (p.2 i) - (1 - S) / 2) ^ 2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hsq]
      have hpos : 0 < (1 - S) / 2 := by linarith
      have hbi : p.2 i = (1 - S) / 2 := by
        unfold relu at hrel
        rcases le_total (p.2 i) 0 with hle | hge
        · rw [max_eq_right hle] at hrel; linarith
        · rw [max_eq_left hge] at hrel; exact hrel
      exact ⟨hwi0, hbi⟩
    -- Build permutation σ ∈ Σ_m sending {i < n} onto Snz and {i ≥ n} onto Snzᶜ!
    let Sinit : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < n)
    have hSinit_card : Sinit.card = n := by
      have hbij : Sinit.card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
        · intro k _; exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hnm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
      simpa using hbij
    have he1 : {x : Fin m // x ∈ Sinit} ≃ {x : Fin m // x ∈ Snz} :=
      Fintype.equivOfCardEq (by simp [hSinit_card, hcard_eq])
    have he2 : {x : Fin m // x ∉ Sinit} ≃ {x : Fin m // x ∉ Snz} :=
      Fintype.equivOfCardEq (by
        simp only [Fintype.card_subtype_compl, Fintype.card_coe, hSinit_card, hcard_eq])
    -- Combine he1 and he2 into a permutation τ : Fin m ≃ Fin m mapping Sinit to Snz!
    let τ : Equiv.Perm (Fin m) :=
      (Equiv.sumCompl (· ∈ Sinit)).symm.trans
        ((Equiv.sumCongr he1 he2).trans (Equiv.sumCompl (· ∈ Snz)))
    have hτ_mem : ∀ i : Fin m, τ i ∈ Snz ↔ i.val < n := by
      intro i
      by_cases hi : i ∈ Sinit
      · have hval : τ i = (he1 ⟨i, hi⟩).1 := by
          simp [τ, Equiv.sumCompl_symm_apply_of_pos hi]
        rw [hval]
        exact ⟨fun _ => (Finset.mem_filter.mp hi).2, fun _ => (he1 ⟨i, hi⟩).2⟩
      · have hval : τ i = (he2 ⟨i, hi⟩).1 := by
          simp [τ, Equiv.sumCompl_symm_apply_of_neg hi]
        rw [hval]
        have hnot : (he2 ⟨i, hi⟩).1 ∉ Snz := (he2 ⟨i, hi⟩).2
        have hnotlt : ¬ i.val < n := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact ⟨fun h => (hnot h).elim, fun h => (hnotlt h).elim⟩
    -- Build Q ∈ O(n) sending e_k ↦ p.1 (τ ⟨k, _⟩)!
    let v : Fin n → Fin n → ℝ := fun k => p.1 (τ ⟨k.val, lt_of_lt_of_le k.isLt hnm⟩)
    have hv_norm : ∀ k : Fin n, sqNorm (v k) = 1 := fun k =>
      (hstored _ ((hτ_mem _).mpr k.isLt)).1
    have hv_orth : ∀ k l : Fin n, k ≠ l → dot (v k) (v l) = 0 := fun k l hkl =>
      horth _ _ fun heq => hkl (Fin.ext (congrArg (Fin.val : Fin m → ℕ) (τ.injective heq)))
    obtain ⟨Q, hQ⟩ := orthMap_of_orthonormal v hv_norm hv_orth
    refine ⟨Q, τ, Prod.ext ?_ ?_⟩
    · ext i k
      dsimp only [gAct]
      have hidx := hτ_mem (τ.symm i)
      rw [Equiv.apply_symm_apply] at hidx
      by_cases hi : i ∈ Snz
      · have hlt : (τ.symm i).val < n := hidx.mp hi
        let j : Fin n := ⟨(τ.symm i).val, hlt⟩
        have hcanon_col : canonOrthW m n (τ.symm i) = fun r => if j = r then 1 else 0 := by
          ext r; unfold canonOrthW; simp [j, Fin.ext_iff]
        rw [hcanon_col, hQ j]
        dsimp [v, j]
        rw [Equiv.apply_symm_apply]
      · have hnotlt : ¬ (τ.symm i).val < n := fun h => hi (hidx.mpr h)
        have hcanon0 : canonOrthW m n (τ.symm i) = 0 := by
          ext r; unfold canonOrthW
          have hne : (τ.symm i).val ≠ r.val := fun h => hnotlt (h ▸ r.isLt)
          simp [hne]
        rw [hcanon0]
        have hQ0 : Q.apply 0 = 0 := by ext r; simp [OrthMap.apply]
        rw [hQ0, (hdropped i (Finset.mem_compl.mpr hi)).1]
    · ext i
      dsimp only [gAct, canonOrthB]
      have hidx := hτ_mem (τ.symm i)
      rw [Equiv.apply_symm_apply] at hidx
      by_cases hi : i ∈ Snz
      · rw [if_pos (hidx.mp hi), (hstored i hi).2]
      · rw [if_neg (fun h => hi (hidx.mpr h)), (hdropped i (Finset.mem_compl.mpr hi)).2]
  -- Combine: every two global minimizers lie in the same G-orbit!
  -- Wait: InSameOrbit is an equivalence relation (compose Q₂ ∘ Q₁⁻¹ and σ₂ ∘ σ₁⁻¹)!
  have horb_trans : ∀ {p0 p1 p2 : (Fin m → Fin n → ℝ) × (Fin m → ℝ)},
      InSameOrbit p0 p1 → InSameOrbit p0 p2 → InSameOrbit p1 p2 := by
    intro p0 p1 p2 ⟨Q1, σ1, h1⟩ ⟨Q2, σ2, h2⟩
    -- Q1ᵀ is the inverse of Q1! Prove Q1ᵀ preserves dot via Q1 (Q1ᵀ u) = u?
    -- Wait: since p0 = (canonOrthW, canonOrthB), we ONLY need Q1⁻¹ on the canonical basis!
    -- Even better: ANY OrthMap n has Qᵀ ∈ OrthMap n with Qᵀ (Q v) = v!
    -- Proof: ‖Qᵀ Q v - v‖² = 0 because for every w, ⟨Qᵀ Q v, w⟩ = ⟨Q v, Q w⟩ = ⟨v, w⟩!
    -- And Q (Qᵀ u) = u because ‖Q (Qᵀ u) - u‖² = ‖Qᵀ u‖² - 2⟨Q Qᵀ u, u⟩ + ‖u‖²? Wait: easier,
    -- Q is injective (preserves dot) on finite-dim ℝ^n => surjective, so Qᵀ is both left & right inverse!
    have hQ1_surj : Function.Surjective Q1.apply := by
      let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := Q1.apply
          map_add' := fun x y => by ext k; simp [OrthMap.apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            ext k; simp only [OrthMap.apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring }
      have hinj : Function.Injective L := by
        intro x y hxy
        have hsub : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        have h0 : sqNorm (x - y) = 0 := by
          unfold sqNorm
          rw [← Q1.preserves_dot (x - y) (x - y)]
          have : (fun k => ∑ l : Fin n, Q1.mat k l * (x - y) l) = 0 := hsub
          rw [this]; simp [dot]
        exact sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp h0)
      exact LinearMap.injective_iff_surjective.mp hinj
    -- Build Q1_inv from Q1ᵀ: mat k l = Q1.mat l k!
    have hQ1T_left : ∀ x, (fun k => ∑ l : Fin n, Q1.mat l k * Q1.apply x l) = x := by
      intro x
      ext k
      have he : dot (Q1.apply x) (Q1.apply (fun r => if r = k then 1 else 0)) =
          dot x (fun r => if r = k then 1 else 0) := Q1.preserves_dot x (fun r => if r = k then 1 else 0)
      have hRHS : dot x (fun r => if r = k then 1 else 0) = x k := by unfold dot; simp
      have hLHS : dot (Q1.apply x) (Q1.apply (fun r => if r = k then 1 else 0)) =
          ∑ l : Fin n, Q1.mat l k * Q1.apply x l := by
        unfold dot OrthMap.apply
        refine Finset.sum_congr rfl fun l _ => by simp [mul_comm]
      rw [hLHS, hRHS] at he; exact he
    let Q1inv : OrthMap n :=
      ⟨fun k l => Q1.mat l k, by
        intro u v
        obtain ⟨x, hx⟩ := hQ1_surj u
        obtain ⟨y, hy⟩ := hQ1_surj v
        subst hx; subst hy
        rw [hQ1T_left x, hQ1T_left y]
        exact (Q1.preserves_dot x y).symm⟩
    let Qcomp : OrthMap n :=
      ⟨fun k l => ∑ r : Fin n, Q2.mat k r * Q1inv.mat r l, by
        intro u v
        have hcomp : ∀ w, (fun k => ∑ l : Fin n, (∑ r : Fin n, Q2.mat k r * Q1inv.mat r l) * w l) =
            Q2.apply (Q1inv.apply w) := by
          intro w; ext k; unfold OrthMap.apply
          calc ∑ l : Fin n, (∑ r : Fin n, Q2.mat k r * Q1inv.mat r l) * w l
            _ = ∑ l : Fin n, ∑ r : Fin n, Q2.mat k r * (Q1inv.mat r l * w l) := by
                refine Finset.sum_congr rfl fun l _ => by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ r : Fin n, ∑ l : Fin n, Q2.mat k r * (Q1inv.mat r l * w l) := Finset.sum_comm
            _ = ∑ r : Fin n, Q2.mat k r * ∑ l : Fin n, Q1inv.mat r l * w l :=
                Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        rw [hcomp u, hcomp v]
        calc dot (Q2.apply (Q1inv.apply u)) (Q2.apply (Q1inv.apply v))
          _ = dot (Q1inv.apply u) (Q1inv.apply v) := Q2.preserves_dot _ _
          _ = dot u v := Q1inv.preserves_dot u v⟩
    refine ⟨Qcomp, σ1.symm.trans σ2, ?_⟩
    rw [← h1, ← h2]
    refine Prod.ext ?_ ?_
    · ext i k
      dsimp only [gAct]
      have hcomp_app : ∀ w, Qcomp.apply w = Q2.apply (Q1inv.apply w) := by
        intro w; ext r; unfold OrthMap.apply Qcomp
        calc ∑ l : Fin n, (∑ s : Fin n, Q2.mat r s * Q1inv.mat s l) * w l
          _ = ∑ l : Fin n, ∑ s : Fin n, Q2.mat r s * (Q1inv.mat s l * w l) := by
              refine Finset.sum_congr rfl fun l _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
          _ = ∑ s : Fin n, ∑ l : Fin n, Q2.mat r s * (Q1inv.mat s l * w l) := Finset.sum_comm
          _ = ∑ s : Fin n, Q2.mat r s * ∑ l : Fin n, Q1inv.mat s l * w l :=
              Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      rw [hcomp_app]
      have hinv : Q1inv.apply (Q1.apply (p0.1 (σ1.symm ((σ1.symm.trans σ2).symm i)))) =
          p0.1 (σ2.symm i) := by
        have h1t : Q1inv.apply (Q1.apply (p0.1 (σ1.symm ((σ1.symm.trans σ2).symm i)))) =
            p0.1 (σ1.symm ((σ1.symm.trans σ2).symm i)) := hQ1T_left _
        rw [h1t]
        simp
      rw [hinv]
    · ext i; simp [gAct]
  exact ⟨⟨(canonOrthW m n, canonOrthB m n S), hcanon_min⟩,
    fun p₁ p₂ h₁ h₂ => horb_trans (hchar p₁ h₁) (hchar p₂ h₂)⟩

/-! ### Pillar 3: Closed-form Part (2) witness at `(m, n, S, λ) = (2, 1, 0, 1/6)` -/

/-- Exact 2D `expectD` formula at `S = 0` for `m = 2`. -/
lemma expectD_two_zero (f : (Fin 2 → ℝ) → ℝ) :
    expectD 0 f = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (consR x (consR y Fin.elim0)) := by
  simp only [expectD, zero_mul, zero_add, sub_zero, one_mul]

/-- Helper for evaluating `consR x (consR y Fin.elim0)` at `0` and `1`. -/
@[simp] lemma consR2_zero (x y : ℝ) : consR x (consR y Fin.elim0) (0 : Fin 2) = x := rfl
@[simp] lemma consR2_one (x y : ℝ) : consR x (consR y Fin.elim0) (1 : Fin 2) = y := rfl

/-- On `(m, n) = (2, 1)`, the off-diagonal Gram entry `gram W 0 1` is `O(1) × Σ_2`-invariant. -/
lemma gram01_gAct_eq (Q : OrthMap 1) (σ : Equiv.Perm (Fin 2))
    (p : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    gram (gAct Q σ p).1 0 1 = gram p.1 0 1 := by
  unfold gram gAct
  dsimp only
  have hQ : dot (Q.apply (p.1 (σ.symm 0))) (Q.apply (p.1 (σ.symm 1))) =
      dot (p.1 (σ.symm 0)) (p.1 (σ.symm 1)) := Q.preserves_dot _ _
  rw [hQ]
  have hne : σ.symm 0 ≠ σ.symm 1 := fun h => by
    have := σ.symm.injective h; exact absurd this (by decide)
  have h0 : σ.symm 0 = 0 ∨ σ.symm 0 = 1 := by
    have hlt := (σ.symm 0).isLt
    by_cases hz : (σ.symm 0).val = 0
    · left; exact Fin.ext hz
    · right; exact Fin.ext (by omega)
  have h1 : σ.symm 1 = 0 ∨ σ.symm 1 = 1 := by
    have hlt := (σ.symm 1).isLt
    by_cases hz : (σ.symm 1).val = 0
    · left; exact Fin.ext hz
    · right; exact Fin.ext (by omega)
  rcases h0 with ha | ha <;> rcases h1 with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · rw [ha, hb]
  · rw [ha, hb]; unfold dot; simp [mul_comm]
  · exact absurd (ha.trans hb.symm) hne

/-- The `S = 0` sign-flip involution on `(m, n) = (2, 1)`:
`(u, w, b₁, b₂) ↦ (u, -w, b₁ + uw, b₂ + uw)`. -/
def flipInvolution (p : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    (Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ) :=
  let u := p.1 0 0
  let w := p.1 1 0
  (![fun _ => u, fun _ => -w], ![p.2 0 + u * w, p.2 1 + u * w])

lemma flipInvolution_gram01 (p : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    gram (flipInvolution p).1 0 1 = -gram p.1 0 1 := by
  unfold flipInvolution gram dot
  simp

/-- The involution `flipInvolution` preserves `toyLoss 0` exactly. -/
lemma flipInvolution_preserves_loss (p : (Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    toyLoss 0 (flipInvolution p).1 (flipInvolution p).2 = toyLoss 0 p.1 p.2 := by
  unfold toyLoss coordLoss
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  set u := p.1 0 0
  set w := p.1 1 0
  set b0 := p.2 0
  set b1 := p.2 1
  have h0 : expectD 0 (coordErr (flipInvolution p).1 (flipInvolution p).2 0) =
      expectD 0 (coordErr p.1 p.2 0) := by
    rw [expectD_two_zero, expectD_two_zero]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ => (x - relu (u * u * x + u * w * y + b0)) ^ 2) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    have heq : (fun y : ℝ => coordErr (flipInvolution p).1 (flipInvolution p).2 0
        (consR x (consR y Fin.elim0))) =
        (fun y : ℝ => (x - relu (u * u * x + u * w * (1 - y) + b0)) ^ 2) := by
      ext y; unfold coordErr preact flipInvolution gram dot
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [u, w, b0]; congr 3; ring
    have heq2 : (fun y : ℝ => coordErr p.1 p.2 0 (consR x (consR y Fin.elim0))) =
        (fun y : ℝ => (x - relu (u * u * x + u * w * y + b0)) ^ 2) := by
      ext y; unfold coordErr preact gram dot
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one]
      dsimp only [u, w, b0]
    rw [heq, heq2]; exact hsub
  have h1 : expectD 0 (coordErr (flipInvolution p).1 (flipInvolution p).2 1) =
      expectD 0 (coordErr p.1 p.2 1) := by
    rw [expectD_two_zero, expectD_two_zero]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => ∫ y in (0 : ℝ)..1, (y - relu (u * w * x + w * w * y + b1)) ^ 2)
      (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    have heq : (fun x : ℝ => ∫ y in (0 : ℝ)..1,
        coordErr (flipInvolution p).1 (flipInvolution p).2 1 (consR x (consR y Fin.elim0))) =
        (fun x : ℝ => ∫ y in (0 : ℝ)..1, (y - relu (u * w * (1 - x) + w * w * y + b1)) ^ 2) := by
      ext x; refine intervalIntegral.integral_congr fun y _ => ?_
      unfold coordErr preact flipInvolution gram dot
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [u, w, b1]; congr 3; ring
    have heq2 : (fun x : ℝ => ∫ y in (0 : ℝ)..1,
        coordErr p.1 p.2 1 (consR x (consR y Fin.elim0))) =
        (fun x : ℝ => ∫ y in (0 : ℝ)..1, (y - relu (u * w * x + w * w * y + b1)) ^ 2) := by
      ext x; refine intervalIntegral.integral_congr fun y _ => ?_
      unfold coordErr preact gram dot
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one]
      dsimp only [u, w, b1]; congr 3; ring
    rw [heq, heq2]; exact hsub
  rw [h0, h1]

/-- Any `(m, n) = (2, 1)` configuration with `gram W 0 1 = 0` has `toyLoss 0 W b ≥ 1/12`. -/
lemma loss_ge_one_twelfth_of_gram01_zero (W : Fin 2 → Fin 1 → ℝ) (b : Fin 2 → ℝ)
    (h01 : gram W 0 1 = 0) : (1 : ℝ) / 12 ≤ toyLoss 0 W b := by
  have hmul : W 0 0 * W 1 0 = 0 := by
    simpa [gram, dot, Fin.sum_univ_one] using h01
  have hnn : ∀ i : Fin 2, 0 ≤ coordLoss 0 W b i := fun i =>
    expectD_nonneg le_rfl (by norm_num) (fun _ _ => sq_nonneg _)
  unfold toyLoss; rw [Fin.sum_univ_two]
  rcases mul_eq_zero.mp hmul with h0 | h1
  · have hsq : sqNorm (W 0) = 0 := by simp [sqNorm, dot, h0]
    have hlb := coordLoss_ge_vS_mul_sq (S := 0) le_rfl (by norm_num) W b 0
    rw [hsq] at hlb
    have hv0 : (max (1 - (0 : ℝ)) 0) ^ 2 * vS 0 = 1 / 12 := by unfold vS; norm_num
    rw [hv0] at hlb
    linarith [hnn 1]
  · have hsq : sqNorm (W 1) = 0 := by simp [sqNorm, dot, h1]
    have hlb := coordLoss_ge_vS_mul_sq (S := 0) le_rfl (by norm_num) W b 1
    rw [hsq] at hlb
    have hv0 : (max (1 - (0 : ℝ)) 0) ^ 2 * vS 0 = 1 / 12 := by unfold vS; norm_num
    rw [hv0] at hlb
    linarith [hnn 0]

/-- Exact elementary polynomial integral helper on `[a, b]`. -/
lemma integral_cubic_poly (c0 c1 c2 c3 a b : ℝ) :
    ∫ t in a..b, (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) =
      c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 +
      c2 * (b ^ 3 - a ^ 3) / 3 + c3 * (b ^ 4 - a ^ 4) / 4 := by
  have hF : ∀ t : ℝ, HasDerivAt
      (fun u => c0 * u + c1 * u ^ 2 / 2 + c2 * u ^ 3 / 3 + c3 * u ^ 4 / 4)
      (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) t := by
    intro t
    have h1 := ((hasDerivAt_id t).const_mul c0)
    have h2 := (((hasDerivAt_pow 2 t).const_mul c1).div_const 2)
    have h3 := (((hasDerivAt_pow 3 t).const_mul c2).div_const 3)
    have h4 := (((hasDerivAt_pow 4 t).const_mul c3).div_const 4)
    refine (((h1.add h2).add h3).add h4).congr_deriv ?_
    norm_num; ring
  have hint : IntervalIntegrable (fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) volume a b :=
    (by fun_prop : Continuous (fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hint]
  ring

/-- Explicit rational witness at `(m, n, S) = (2, 1, 0)`:
`W = (3/5, 4/5)`, `b = (2/25, -3/50)` achieves `L = 1/12 - 369/40960000 < 1/12`. -/
lemma witness_2_1_S0_strict :
    let W : Fin 2 → Fin 1 → ℝ := ![fun _ => (3 : ℝ) / 5, fun _ => (4 : ℝ) / 5]
    let b : Fin 2 → ℝ := ![(2 : ℝ) / 25, -(3 : ℝ) / 50]
    toyLoss 0 W b = (1 : ℝ) / 12 - 369 / 40960000 := by
  intro W b
  unfold toyLoss coordLoss
  rw [Fin.sum_univ_two, expectD_two_zero, expectD_two_zero]
  -- Coordinate 0: preactivation (9x + 12y + 2)/25 ≥ 0 on [0,1]²
  have hc0 : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      coordErr W b 0 (consR x (consR y Fin.elim0)) = 4 / 75 := by
    have hinner : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1, coordErr W b 0 (consR x (consR y Fin.elim0))) =
          (16 / 25 * x - 2 / 25) ^ 2 - (16 / 25 * x - 2 / 25) * (12 / 25) + 48 / 625 := by
      intro x hx
      have hcongr : Set.EqOn (fun y => coordErr W b 0 (consR x (consR y Fin.elim0)))
          (fun y => ((16 / 25 * x - 2 / 25) ^ 2) +
            (-2 * (16 / 25 * x - 2 / 25) * (12 / 25)) * y + (144 / 625) * y ^ 2 + 0 * y ^ 3)
          (Set.uIcc 0 1) := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        unfold coordErr preact gram dot W b relu
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [max_eq_left (by nlinarith [hx.1, hy.1])]
        ring
      rw [intervalIntegral.integral_congr hcongr, integral_cubic_poly]; ring
    have houter : Set.EqOn (fun x => ∫ y in (0 : ℝ)..1, coordErr W b 0 (consR x (consR y Fin.elim0)))
        (fun x => (4 / 625 + 24 / 625 + 48 / 625) + (-64 / 625 - 192 / 625) * x + (256 / 625) * x ^ 2 + 0 * x ^ 3)
        (Set.uIcc 0 1) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      dsimp only; rw [hinner x hx]; ring
    rw [intervalIntegral.integral_congr houter, integral_cubic_poly]; norm_num
  -- Coordinate 1: preactivation (24x + 32y - 3)/50 is negative on T = {x ∈ [0,1/8], y ∈ [0,(3-24x)/32]}
  have hc1 : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      coordErr W b 1 (consR x (consR y Fin.elim0)) = 9 / 300 - 369 / 40960000 := by
    have h_inner_hi : ∀ x ∈ Set.Icc ((1 : ℝ) / 8) 1,
        (∫ y in (0 : ℝ)..1, coordErr W b 1 (consR x (consR y Fin.elim0))) =
          (3 / 50 - 12 / 25 * x) ^ 2 + (3 / 50 - 12 / 25 * x) * (9 / 25) + 27 / 625 := by
      intro x hx
      have hcongr : Set.EqOn (fun y => coordErr W b 1 (consR x (consR y Fin.elim0)))
          (fun y => (3 / 50 - 12 / 25 * x) ^ 2 +
            (2 * (3 / 50 - 12 / 25 * x) * (9 / 25)) * y + (81 / 625) * y ^ 2 + 0 * y ^ 3)
          (Set.uIcc 0 1) := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        unfold coordErr preact gram dot W b relu
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [max_eq_left (by nlinarith [hx.1, hy.1])]
        ring
      rw [intervalIntegral.integral_congr hcongr, integral_cubic_poly]; ring
    have h_inner_lo : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 8),
        (∫ y in (0 : ℝ)..1, coordErr W b 1 (consR x (consR y Fin.elim0))) =
          87183 / 1280000 + (-35757 / 160000) * x + (3501 / 20000) * x ^ 2 + (369 / 2500) * x ^ 3 := by
      intro x hx
      set y0 : ℝ := (3 - 24 * x) / 32
      have hy0_lo : 0 ≤ y0 := by dsimp [y0]; linarith [hx.2]
      have hy0_hi : y0 ≤ 1 := by dsimp [y0]; linarith [hx.1]
      have hcont_y : Continuous (fun y => coordErr W b 1 (consR x (consR y Fin.elim0))) := by
        unfold coordErr preact gram dot W b relu
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_y.intervalIntegrable 0 y0) (hcont_y.intervalIntegrable y0 1)]
      have hpart1 : ∫ y in (0 : ℝ)..y0, coordErr W b 1 (consR x (consR y Fin.elim0)) =
          y0 ^ 3 / 3 := by
        have hc : Set.EqOn (fun y => coordErr W b 1 (consR x (consR y Fin.elim0)))
            (fun y => 0 + 0 * y + 1 * y ^ 2 + 0 * y ^ 3) (Set.uIcc 0 y0) := by
          intro y hy
          rw [Set.uIcc_of_le hy0_lo] at hy
          unfold coordErr preact gram dot W b relu
          simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hle : 4 / 5 * (3 / 5) * x + 4 / 5 * (4 / 5) * y + -3 / 50 ≤ 0 := by
            dsimp [y0] at hy; linarith [hy.2]
          rw [max_eq_right hle]; ring
        rw [intervalIntegral.integral_congr hc, integral_cubic_poly]; ring
      have hpart2 : ∫ y in y0..1, coordErr W b 1 (consR x (consR y Fin.elim0)) =
          ((3 / 50 - 12 / 25 * x) ^ 2 + (3 / 50 - 12 / 25 * x) * (9 / 25) + 27 / 625) -
          ((3 / 50 - 12 / 25 * x) ^ 2 * y0 +
            (3 / 50 - 12 / 25 * x) * (9 / 25) * y0 ^ 2 + (27 / 625) * y0 ^ 3) := by
        have hc : Set.EqOn (fun y => coordErr W b 1 (consR x (consR y Fin.elim0)))
            (fun y => (3 / 50 - 12 / 25 * x) ^ 2 +
              (2 * (3 / 50 - 12 / 25 * x) * (9 / 25)) * y + (81 / 625) * y ^ 2 + 0 * y ^ 3)
            (Set.uIcc y0 1) := by
          intro y hy
          rw [Set.uIcc_of_le hy0_hi] at hy
          unfold coordErr preact gram dot W b relu
          simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hge : 0 ≤ 4 / 5 * (3 / 5) * x + 4 / 5 * (4 / 5) * y + -3 / 50 := by
            dsimp [y0] at hy; linarith [hy.1]
          rw [max_eq_left hge]; ring
        rw [intervalIntegral.integral_congr hc, integral_cubic_poly]; ring
      rw [hpart1, hpart2]; dsimp [y0]; ring
    have hcont_x : Continuous (fun x => ∫ y in (0 : ℝ)..1,
        coordErr W b 1 (consR x (consR y Fin.elim0))) := by
      have hc2 : Continuous (fun q : ℝ × ℝ => coordErr W b 1 (consR q.1 (consR q.2 Fin.elim0))) := by
        unfold coordErr preact gram dot W b relu
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, consR2_zero, consR2_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        fun_prop
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 0 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_x.intervalIntegrable 0 (1 / 8)) (hcont_x.intervalIntegrable (1 / 8) 1)]
    have hI1 : ∫ x in (0 : ℝ)..(1 / 8),
        (∫ y in (0 : ℝ)..1, coordErr W b 1 (consR x (consR y Fin.elim0))) =
        ∫ x in (0 : ℝ)..(1 / 8),
          (87183 / 1280000 + (-35757 / 160000) * x + (3501 / 20000) * x ^ 2 + (369 / 2500) * x ^ 3) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hx
      exact h_inner_lo x hx
    have hI2 : ∫ x in ((1 : ℝ) / 8)..1,
        (∫ y in (0 : ℝ)..1, coordErr W b 1 (consR x (consR y Fin.elim0))) =
        ∫ x in ((1 : ℝ) / 8)..1,
          ((3 / 50 - 12 / 25 * x) ^ 2 + (3 / 50 - 12 / 25 * x) * (9 / 25) + 27 / 625) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) / 8 ≤ 1)] at hx
      exact h_inner_hi x hx
    rw [hI1, hI2]
    have h2_poly : (fun x : ℝ =>
        (3 / 50 - 12 / 25 * x) ^ 2 + (3 / 50 - 12 / 25 * x) * (9 / 25) + 27 / 625) =
        fun x => (171 / 2500) + (-576 / 2500) * x + (576 / 2500) * x ^ 2 + 0 * x ^ 3 := by
      ext x; ring
    rw [h2_poly, integral_cubic_poly, integral_cubic_poly]; norm_num
  rw [hc0, hc1]; norm_num

/-- **Theorem 2B (Closed-form `S = 0` Part (2) witness, zero numerical dependencies):**
At `(m, n, S, λ) = (2, 1, 0, 1/6)`, `L + (1/6) R` is identifiable while `L` is not. -/
theorem part2_witness_zero :
    Identifiable 2 1 0 (1 / 6) ∧ ¬ Identifiable 2 1 0 0 := by
  refine ⟨?_, ?_⟩
  · refine strong_reg_identifiable (m := 2) (n := 1) (by omega) le_rfl (by norm_num) ?_
    unfold vS; norm_num
  · intro ⟨⟨p, hp⟩, huniq⟩
    have htest_loss : toyLoss 0
        (![fun _ => (3 : ℝ) / 5, fun _ => (4 : ℝ) / 5])
        (![(2 : ℝ) / 25, -(3 : ℝ) / 50]) = 1 / 12 - 369 / 40960000 :=
      witness_2_1_S0_strict
    have hp_le : toyLoss 0 p.1 p.2 ≤ 1 / 12 - 369 / 40960000 := by
      have h := hp (![fun _ => (3 : ℝ) / 5, fun _ => (4 : ℝ) / 5],
        ![(2 : ℝ) / 25, -(3 : ℝ) / 50])
      simp only [objective, zero_mul, add_zero] at h
      linarith
    have hg01_ne : gram p.1 0 1 ≠ 0 := by
      intro h0
      have hge := loss_ge_one_twelfth_of_gram01_zero p.1 p.2 h0
      linarith
    have hflip_min : IsGlobalMin 0 0 (flipInvolution p) := by
      intro q
      have h := hp q
      simp only [objective, zero_mul, add_zero] at h ⊢
      rw [flipInvolution_preserves_loss]; exact h
    obtain ⟨Q, σ, hact⟩ := huniq p (flipInvolution p) hp hflip_min
    have hgram_eq : gram (flipInvolution p).1 0 1 = gram p.1 0 1 := by
      rw [← hact]; exact gram01_gAct_eq Q σ p
    rw [flipInvolution_gram01] at hgram_eq
    exact hg01_ne (by linarith)

/-! ### Pillar 4: Exact active-chamber dead-triangle integral identity (Theorem 2C) -/

/-- Exact 2D active-chamber row-loss identity for `(m, n) = (2, 1)` used in Theorem 2C:
when `a > 0`, `c < 0`, `b > 0`, `b + c < 0 < a + b + c`, the dead triangle
`{x, y ∈ [0,1] : a x + c y + b < 0}` contributes the exact monomial `(a + 1)(b + c)^4 / (12 a² c)`. -/
theorem active_chamber_row_integral {a c b : ℝ}
    (ha : 0 < a) (hc : c < 0) (hb : 0 < b) (hbc : b + c < 0) (habc : 0 < a + b + c) :
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (x - relu (a * x + c * y + b)) ^ 2 =
      (1 - a) ^ 2 / 3 + c ^ 2 / 3 + b ^ 2 - (1 - a) * c / 2 - (1 - a) * b + c * b +
        (a + 1) * (b + c) ^ 4 / (12 * a ^ 2 * c) := by
  set y0 : ℝ := -b / c
  have hy0_pos : 0 < y0 := div_pos_of_neg_of_neg (by linarith) hc
  have hy0_lt1 : y0 < 1 := by
    dsimp [y0]; rw [div_lt_one_of_neg hc]; linarith
  have hcont_y : Continuous (fun y : ℝ => ∫ x in (0 : ℝ)..1, (x - relu (a * x + c * y + b)) ^ 2) := by
    have hc2 : Continuous (fun q : ℝ × ℝ => (q.2 - relu (a * q.2 + c * q.1 + b)) ^ 2) := by
      unfold relu; fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 0 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_y.intervalIntegrable 0 y0) (hcont_y.intervalIntegrable y0 1)]
  -- Region 1: y ∈ [0, y0] ⇒ c y + b ≥ 0 ⇒ a x + c y + b ≥ 0 on all x ∈ [0, 1]
  have hreg1 : ∀ y ∈ Set.Icc (0 : ℝ) y0,
      (∫ x in (0 : ℝ)..1, (x - relu (a * x + c * y + b)) ^ 2) =
        (c * y + b) ^ 2 - (1 - a) * (c * y + b) + (1 - a) ^ 2 / 3 := by
    intro y hy
    have hcongr : Set.EqOn (fun x => (x - relu (a * x + c * y + b)) ^ 2)
        (fun x => (c * y + b) ^ 2 + (-2 * (1 - a) * (c * y + b)) * x + (1 - a) ^ 2 * x ^ 2 + 0 * x ^ 3)
        (Set.uIcc 0 1) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hcyb : 0 ≤ c * y + b := by
        have h1 : y ≤ -b / c := hy.2
        have h2 : -b ≤ y * c := (le_div_iff_of_neg hc).mp h1
        linarith
      dsimp only; unfold relu; rw [max_eq_left (by nlinarith [hx.1, ha, hcyb])]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_cubic_poly]; ring
  -- Region 2: y ∈ [y0, 1] ⇒ c y + b ≤ 0 and a + c y + b ≥ 0 ⇒ knot x0(y) = -(c y + b)/a ∈ [0, 1]
  have hreg2 : ∀ y ∈ Set.Icc y0 1,
      (∫ x in (0 : ℝ)..1, (x - relu (a * x + c * y + b)) ^ 2) =
        ((c * y + b) ^ 2 - (1 - a) * (c * y + b) + (1 - a) ^ 2 / 3) +
        (a + 1) * (c * y + b) ^ 3 / (3 * a ^ 2) := by
    intro y hy
    set z : ℝ := c * y + b
    have hz_le : z ≤ 0 := by
      have h1 : -b / c ≤ y := hy.1
      have h2 : y * c ≤ -b := (div_le_iff_of_neg hc).mp h1
      dsimp [z]; linarith
    have haz_ge : 0 ≤ a + z := by dsimp [z]; nlinarith [hy.2, hc, habc]
    set x0 : ℝ := -z / a
    have hx0_lo : 0 ≤ x0 := div_nonneg (by linarith) (le_of_lt ha)
    have hx0_hi : x0 ≤ 1 := by dsimp [x0]; rw [div_le_one ha]; linarith
    have hcont_x : Continuous (fun x : ℝ => (x - relu (a * x + z)) ^ 2) := by unfold relu; fun_prop
    have hrew : (fun x : ℝ => (x - relu (a * x + c * y + b)) ^ 2) =
        fun x => (x - relu (a * x + z)) ^ 2 := by ext x; dsimp [z]; rw [add_assoc]
    rw [hrew, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_x.intervalIntegrable 0 x0) (hcont_x.intervalIntegrable x0 1)]
    have hp1 : ∫ x in (0 : ℝ)..x0, (x - relu (a * x + z)) ^ 2 = x0 ^ 3 / 3 := by
      have hc1 : Set.EqOn (fun x => (x - relu (a * x + z)) ^ 2)
          (fun x => 0 + 0 * x + 1 * x ^ 2 + 0 * x ^ 3) (Set.uIcc 0 x0) := by
        intro x hx
        rw [Set.uIcc_of_le hx0_lo] at hx
        have hle : a * x + z ≤ 0 := by
          have : x ≤ -z / a := hx.2
          have := (le_div_iff₀ ha).mp this
          linarith
        dsimp only; unfold relu; rw [max_eq_right hle]; ring
      rw [intervalIntegral.integral_congr hc1, integral_cubic_poly]; ring
    have hp2 : ∫ x in x0..1, (x - relu (a * x + z)) ^ 2 =
        (z ^ 2 - (1 - a) * z + (1 - a) ^ 2 / 3) -
        (z ^ 2 * x0 - (1 - a) * z * x0 ^ 2 + (1 - a) ^ 2 * x0 ^ 3 / 3) := by
      have hc2 : Set.EqOn (fun x => (x - relu (a * x + z)) ^ 2)
          (fun x => z ^ 2 + (-2 * (1 - a) * z) * x + (1 - a) ^ 2 * x ^ 2 + 0 * x ^ 3)
          (Set.uIcc x0 1) := by
        intro x hx
        rw [Set.uIcc_of_le hx0_hi] at hx
        have hge : 0 ≤ a * x + z := by
          have : -z / a ≤ x := hx.1
          have := (div_le_iff₀ ha).mp this
          linarith
        dsimp only; unfold relu; rw [max_eq_left hge]; ring
      rw [intervalIntegral.integral_congr hc2, integral_cubic_poly]; ring
    rw [hp1, hp2]; dsimp [x0]; field_simp [ne_of_gt ha]; ring
  have hI1 : ∫ y in (0 : ℝ)..y0, (∫ x in (0 : ℝ)..1, (x - relu (a * x + c * y + b)) ^ 2) =
      ∫ y in (0 : ℝ)..y0, ((c * y + b) ^ 2 - (1 - a) * (c * y + b) + (1 - a) ^ 2 / 3) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (le_of_lt hy0_pos)] at hy; exact hreg1 y hy
  have hI2 : ∫ y in y0..1, (∫ x in (0 : ℝ)..1, (x - relu (a * x + c * y + b)) ^ 2) =
      ∫ y in y0..1, (((c * y + b) ^ 2 - (1 - a) * (c * y + b) + (1 - a) ^ 2 / 3) +
        (a + 1) * (c * y + b) ^ 3 / (3 * a ^ 2)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (le_of_lt hy0_lt1)] at hy; exact hreg2 y hy
  rw [hI1, hI2]
  have hp_base : (fun y : ℝ => (c * y + b) ^ 2 - (1 - a) * (c * y + b) + (1 - a) ^ 2 / 3) =
      fun y => (b ^ 2 - (1 - a) * b + (1 - a) ^ 2 / 3) +
        (2 * b * c - (1 - a) * c) * y + c ^ 2 * y ^ 2 + 0 * y ^ 3 := by ext y; ring
  have hp_dead : (fun y : ℝ => ((c * y + b) ^ 2 - (1 - a) * (c * y + b) + (1 - a) ^ 2 / 3) +
        (a + 1) * (c * y + b) ^ 3 / (3 * a ^ 2)) =
      fun y => (b ^ 2 - (1 - a) * b + (1 - a) ^ 2 / 3 + (a + 1) * b ^ 3 / (3 * a ^ 2)) +
        (2 * b * c - (1 - a) * c + (a + 1) * b ^ 2 * c / a ^ 2) * y +
        (c ^ 2 + (a + 1) * b * c ^ 2 / a ^ 2) * y ^ 2 +
        ((a + 1) * c ^ 3 / (3 * a ^ 2)) * y ^ 3 := by ext y; ring
  rw [hp_base, hp_dead, integral_cubic_poly, integral_cubic_poly]
  dsimp [y0]
  field_simp [ne_of_gt ha, ne_of_lt hc]
  ring

/-! ### Pillar 5: `O(2)`-orbit slice orthogonality lemma for Part (1) -/

/-- Planar rotation by angle `θ` applied to a vector `v : Fin 2 → ℝ`. -/
noncomputable def rot2 (θ : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]

/-- Quarter-turn `J(x, y) = (-y, x)` on `ℝ²`. -/
def jRot (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![-v 1, v 0]

/-- **Part (1) Slice Orthogonality:** If `θ*` minimizes `θ ↦ ∑_i ‖R(θ) W_i - W*_i‖²`
over `ℝ`, then the rotated frame `U_i = R(θ*) W_i` lies in the 14D tangent-orthogonal
slice `∑_i ⟨U_i - W*_i, J W*_i⟩ = 0`. -/
theorem part1_slice_orthogonality {m : ℕ} (W Wstar : Fin m → Fin 2 → ℝ) (θstar : ℝ)
    (hmin : IsLocalMin (fun θ => ∑ i : Fin m, sqNorm (fun k => rot2 θ (W i) k - Wstar i k)) θstar) :
    ∑ i : Fin m, dot (fun k => rot2 θstar (W i) k - Wstar i k) (jRot (Wstar i)) = 0 := by
  have hderiv : HasDerivAt
      (fun θ => ∑ i : Fin m, sqNorm (fun k => rot2 θ (W i) k - Wstar i k))
      (2 * ∑ i : Fin m, dot (fun k => rot2 θstar (W i) k - Wstar i k) (jRot (Wstar i)))
      θstar := by
    have hterm : ∀ i : Fin m, HasDerivAt
        (fun θ => sqNorm (fun k => rot2 θ (W i) k - Wstar i k))
        (2 * dot (fun k => rot2 θstar (W i) k - Wstar i k) (jRot (Wstar i))) θstar := by
      intro i
      have hfun : (fun θ => sqNorm (fun k => rot2 θ (W i) k - Wstar i k)) =
          fun θ => (Real.cos θ * W i 0 - Real.sin θ * W i 1 - Wstar i 0) *
                   (Real.cos θ * W i 0 - Real.sin θ * W i 1 - Wstar i 0) +
                   (Real.sin θ * W i 0 + Real.cos θ * W i 1 - Wstar i 1) *
                   (Real.sin θ * W i 0 + Real.cos θ * W i 1 - Wstar i 1) := by
        ext θ; unfold sqNorm dot rot2
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hfun]
      have h0 : HasDerivAt (fun θ => Real.cos θ * W i 0 - Real.sin θ * W i 1 - Wstar i 0)
          (-Real.sin θstar * W i 0 - Real.cos θstar * W i 1) θstar := by
        simpa using (((Real.hasDerivAt_cos θstar).mul_const (W i 0)).sub
          ((Real.hasDerivAt_sin θstar).mul_const (W i 1))).sub_const (Wstar i 0)
      have h1 : HasDerivAt (fun θ => Real.sin θ * W i 0 + Real.cos θ * W i 1 - Wstar i 1)
          (Real.cos θstar * W i 0 - Real.sin θstar * W i 1) θstar := by
        simpa [sub_eq_add_neg] using (((Real.hasDerivAt_sin θstar).mul_const (W i 0)).add
          ((Real.hasDerivAt_cos θstar).mul_const (W i 1))).sub_const (Wstar i 1)
      have hsq := (h0.mul h0).add (h1.mul h1)
      refine hsq.congr_deriv ?_
      unfold dot rot2 jRot
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
    simpa [Finset.mul_sum] using hsum
  have h0 := hmin.hasDerivAt_eq_zero hderiv
  linarith

end MAISO47

#print axioms MAISO47.strong_reg_identifiable
#print axioms MAISO47.part2_witness_zero
#print axioms MAISO47.active_chamber_row_integral
#print axioms MAISO47.part1_slice_orthogonality
