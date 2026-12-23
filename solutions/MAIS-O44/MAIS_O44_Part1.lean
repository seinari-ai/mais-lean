import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# MAIS-O44 Part (1): End-to-End Formal Proof of Strict Coherence Separation

We formalize the ReLU toy model of Elhage et al. (2022) and prove an end-to-end
affirmative solution to MAIS-O44 Part (1): for `(m, n) = (3, 2)`, every activation
probability `q = 1 - S` with `0 < q ≤ 10⁻⁸`, and penalty `λ = q / 6`:

1. Both `argmin L_{3,2,S}` and `argmin (L_{3,2,S} + λ R)` are nonempty.
2. Every regularized global minimizer satisfies `L(W, b) < v(S) = (3 - 2) v(S)`,
   strictly beating the orthogonality price.
3. Every regularized global minimizer satisfies `μ(W) ≤ 51 / 100`, while every
   unregularized global minimizer satisfies `μ(W) ≥ 55 / 100`, hence
   `sSup {μ(W) : (W, b) ∈ argmin (L + λ R)} < sInf {μ(W) : (W, b) ∈ argmin L}`.
-/

open MeasureTheory Set Filter

namespace MAISO44Part1

/-! ## 1. Exact Model Definitions -/

/-- The rectifier `ReLU(t) = max(t, 0)`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Prepend a real scalar to a vector in `ℝ^m`. -/
def consR {m : ℕ} (a : ℝ) (x : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) a x

/-- Exact expectation under the product distribution `D_{m, S}` whose `m` coordinates
are independent, each equal to `0` with probability `S` and `Unif[0, 1]` with
probability `1 - S`. -/
noncomputable def expectD (S : ℝ) : ∀ {m : ℕ}, ((Fin m → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | _ + 1, f =>
      S * expectD S (fun x => f (consR 0 x)) +
      (1 - S) * ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x))

/-- Inner product in `ℝ^n`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ k : Fin n, u k * v k

/-- Squared Euclidean norm in `ℝ^n`. -/
def sqNorm {n : ℕ} (u : Fin n → ℝ) : ℝ := dot u u

/-- Euclidean norm in `ℝ^n`. -/
noncomputable def vecNorm {n : ℕ} (u : Fin n → ℝ) : ℝ := Real.sqrt (sqNorm u)

/-- Gram matrix entry `G_{ij} = ⟨W_i, W_j⟩`. -/
def gram {m n : ℕ} (W : Fin m → Fin n → ℝ) (i j : Fin m) : ℝ := dot (W i) (W j)

/-- Pre-activation `(Wᵀ W x + b)_i`. -/
def preact {m n : ℕ} (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (∑ j : Fin m, gram W i j * x j) + b i

/-- Coordinatewise squared reconstruction error for coordinate `i`. -/
def coordErr {m n : ℕ} (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : Fin m → ℝ) : ℝ :=
  (x i - relu (preact W b x i)) ^ 2

/-- Coordinatewise task loss `L_i(W, b) = E[(x_i - ReLU((Wᵀ W x + b)_i))^2]`. -/
noncomputable def coordLoss {m n : ℕ} (S : ℝ) (W : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) (i : Fin m) : ℝ :=
  expectD S (coordErr W b i)

/-- Total task loss `L_{m, n, S}(W, b) = E[‖x - ReLU(Wᵀ W x + b)‖₂²]`. -/
noncomputable def toyLoss {m n : ℕ} (S : ℝ) (W : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, coordLoss S W b i

/-- Ordered-pair interference penalty `R(W) = ∑_{i ≠ j} ⟨W_i, W_j⟩²`. -/
def interference {m n : ℕ} (W : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else (gram W i j) ^ 2

/-- Regularized objective `F_λ(W, b) = L_{m, n, S}(W, b) + λ R(W)`. -/
noncomputable def objective {m n : ℕ} (S lam : ℝ) (W : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) : ℝ :=
  toyLoss S W b + lam * interference W

/-- Dropped-feature variance floor `v(S) = (1 - S)(1 + 3 S) / 12`. -/
noncomputable def vS (S : ℝ) : ℝ := (1 - S) * (1 + 3 * S) / 12

/-- Normalized pairwise correlation `|⟨Ŵ_i, Ŵ_j⟩|` for distinct nonzero columns (`0` otherwise). -/
noncomputable def pairCorr {m n : ℕ} (W : Fin m → Fin n → ℝ) (i j : Fin m) : ℝ :=
  if i ≠ j ∧ sqNorm (W i) ≠ 0 ∧ sqNorm (W j) ≠ 0 then
    |gram W i j| / (vecNorm (W i) * vecNorm (W j))
  else 0

/-- Coherence `μ(W) = max_{i ≠ j, W_i ≠ 0, W_j ≠ 0} |⟨Ŵ_i, Ŵ_j⟩|` (and `0` if `≤ 1` nonzero column). -/
noncomputable def coherence {m n : ℕ} [NeZero m] (W : Fin m → Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ (fun p : Fin m × Fin m => pairCorr W p.1 p.2)

/-- Predicate that `(W, b)` is a global minimizer of `objective S lam`. -/
def IsGlobalMin {m n : ℕ} (S lam : ℝ) (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Prop :=
  ∀ (W' : Fin m → Fin n → ℝ) (b' : Fin m → ℝ), objective S lam W b ≤ objective S lam W' b'

/-- Set of global minimizers of `objective S lam`. -/
def argminObj {m n : ℕ} (S lam : ℝ) : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
  { p | IsGlobalMin S lam p.1 p.2 }

/-! ## 2. Basic Properties of `dot`, `sqNorm`, `relu`, and `expectD` -/

lemma dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

lemma sqNorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ sqNorm u := by
  unfold sqNorm dot
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg (u k))

lemma vecNorm_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecNorm u := Real.sqrt_nonneg _

lemma vecNorm_sq {n : ℕ} (u : Fin n → ℝ) : (vecNorm u) ^ 2 = sqNorm u :=
  Real.sq_sqrt (sqNorm_nonneg u)

lemma relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_right t 0

lemma relu_eq_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_left ht

lemma relu_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_right ht

lemma abs_relu_sub_relu (x y : ℝ) : |relu x - relu y| ≤ |x - y| := by
  unfold relu
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

lemma cauchy_schwarz_dot {n : ℕ} (u v : Fin n → ℝ) :
    (dot u v) ^ 2 ≤ sqNorm u * sqNorm v := by
  simpa [dot, sqNorm, sq] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u v)

lemma pairCorr_nonneg {m n : ℕ} (W : Fin m → Fin n → ℝ) (i j : Fin m) :
    0 ≤ pairCorr W i j := by
  unfold pairCorr
  split_ifs
  · exact div_nonneg (abs_nonneg _) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
  · exact le_rfl

lemma pairCorr_le_one {m n : ℕ} (W : Fin m → Fin n → ℝ) (i j : Fin m) :
    pairCorr W i j ≤ 1 := by
  unfold pairCorr
  split_ifs with h
  · rcases h with ⟨_, hi, hj⟩
    have hi_pos : 0 < sqNorm (W i) := lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hi)
    have hj_pos : 0 < sqNorm (W j) := lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hj)
    have hden : 0 < vecNorm (W i) * vecNorm (W j) :=
      mul_pos (Real.sqrt_pos.mpr hi_pos) (Real.sqrt_pos.mpr hj_pos)
    rw [div_le_one hden]
    have hcs := cauchy_schwarz_dot (W i) (W j)
    have hsq : |gram W i j| ^ 2 ≤ (vecNorm (W i) * vecNorm (W j)) ^ 2 := by
      rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
      exact hcs
    nlinarith [abs_nonneg (gram W i j), le_of_lt hden]
  · exact zero_le_one

lemma coherence_nonneg {m n : ℕ} [NeZero m] (W : Fin m → Fin n → ℝ) :
    0 ≤ coherence W := by
  unfold coherence
  exact le_trans (pairCorr_nonneg W 0 0)
    (Finset.le_sup' (fun p : Fin m × Fin m => pairCorr W p.1 p.2) (Finset.mem_univ (0, 0)))

lemma le_coherence {m n : ℕ} [NeZero m] (W : Fin m → Fin n → ℝ) (i j : Fin m) :
    pairCorr W i j ≤ coherence W := by
  unfold coherence
  exact Finset.le_sup' (fun p : Fin m × Fin m => pairCorr W p.1 p.2) (Finset.mem_univ (i, j))

lemma coherence_le_iff {m n : ℕ} [NeZero m] {W : Fin m → Fin n → ℝ} {c : ℝ} :
    coherence W ≤ c ↔ ∀ i j : Fin m, pairCorr W i j ≤ c := by
  constructor
  · intro h i j
    exact le_trans (le_coherence W i j) h
  · intro h
    unfold coherence
    exact Finset.sup'_le _ _ (fun p _ => h p.1 p.2)

lemma coherence_le_one {m n : ℕ} [NeZero m] (W : Fin m → Fin n → ℝ) :
    coherence W ≤ 1 :=
  coherence_le_iff.mpr (fun i j => pairCorr_le_one W i j)

lemma interference_nonneg {m n : ℕ} (W : Fin m → Fin n → ℝ) :
    0 ≤ interference W := by
  unfold interference
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

lemma continuous_consR {m : ℕ} {P : Type*} [TopologicalSpace P]
    {a : P → ℝ} {b : P → Fin m → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p : P => consR (a p) (b p)) := by
  refine continuous_pi (fun i => ?_)
  refine Fin.cases ?_ ?_ i
  · simpa [consR] using ha
  · intro j
    change Continuous (fun p : P => b p j)
    exact (continuous_apply j).comp hb

lemma expectD_continuous {S : ℝ} : ∀ {m : ℕ} {P : Type*} [TopologicalSpace P]
    {f : P → (Fin m → ℝ) → ℝ}, Continuous (fun px : P × (Fin m → ℝ) => f px.1 px.2) →
    Continuous (fun p : P => expectD S (f p))
  | 0, P, _, f, hf => by
      simp only [expectD]
      exact hf.comp (continuous_id.prodMk continuous_const)
  | m + 1, P, _, f, hf => by
      simp only [expectD]
      have h0 : Continuous (fun p : P => expectD S (fun x => f p (consR 0 x))) := by
        apply expectD_continuous
        exact hf.comp (continuous_fst.prodMk (continuous_consR continuous_const continuous_snd))
      have h1 : Continuous (fun pu : P × ℝ => expectD S (fun x => f pu.1 (consR pu.2 x))) := by
        apply expectD_continuous (P := P × ℝ)
        have hmap : Continuous (fun pux : (P × ℝ) × (Fin m → ℝ) => (pux.1.1, consR pux.1.2 pux.2)) :=
          (continuous_fst.comp continuous_fst).prodMk
            (continuous_consR (continuous_snd.comp continuous_fst) continuous_snd)
        exact hf.comp hmap
      have hint : Continuous (fun p : P => ∫ u in (0 : ℝ)..1, expectD S (fun x => f p (consR u x))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1
      exact (continuous_const.mul h0).add (continuous_const.mul hint)

lemma expectD_nonneg {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∀ {m : ℕ} {f : (Fin m → ℝ) → ℝ},
      (∀ x, (∀ i, x i ∈ Icc (0 : ℝ) 1) → 0 ≤ f x) →
      Continuous f → 0 ≤ expectD S f
  | 0, f, hf, _ => hf Fin.elim0 (fun i => Fin.elim0 i)
  | m + 1, f, hf, hfc => by
      simp only [expectD]
      have h0 : 0 ≤ expectD S (fun x => f (consR 0 x)) := by
        apply expectD_nonneg hS0 hS1
        · intro x hx
          apply hf
          intro i
          refine Fin.cases ?_ ?_ i
          · exact ⟨le_rfl, zero_le_one⟩
          · intro j; exact hx j
        · exact hfc.comp (continuous_consR continuous_const continuous_id)
      have h1 : 0 ≤ ∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x)) := by
        apply intervalIntegral.integral_nonneg zero_le_one
        intro u hu
        apply expectD_nonneg hS0 hS1
        · intro x hx
          apply hf
          intro i
          refine Fin.cases ?_ ?_ i
          · exact hu
          · intro j; exact hx j
        · exact hfc.comp (continuous_consR continuous_const continuous_id)
      exact add_nonneg (mul_nonneg hS0 h0) (mul_nonneg (by linarith) h1)

lemma expectD_mono {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ},
      (∀ x, (∀ i, x i ∈ Icc (0 : ℝ) 1) → f x ≤ g x) →
      Continuous f → Continuous g → expectD S f ≤ expectD S g
  | 0, f, g, hfg, _, _ => hfg Fin.elim0 (fun i => Fin.elim0 i)
  | m + 1, f, g, hfg, hfc, hgc => by
      simp only [expectD]
      have h0 : expectD S (fun x => f (consR 0 x)) ≤ expectD S (fun x => g (consR 0 x)) := by
        apply expectD_mono hS0 hS1
        · intro x hx
          apply hfg
          intro i
          refine Fin.cases ?_ ?_ i
          · exact ⟨le_rfl, zero_le_one⟩
          · intro j; exact hx j
        · exact hfc.comp (continuous_consR continuous_const continuous_id)
        · exact hgc.comp (continuous_consR continuous_const continuous_id)
      have hcontF : Continuous (fun u : ℝ => expectD S (fun x => f (consR u x))) :=
        expectD_continuous (P := ℝ) (hfc.comp (continuous_consR continuous_fst continuous_snd))
      have hcontG : Continuous (fun u : ℝ => expectD S (fun x => g (consR u x))) :=
        expectD_continuous (P := ℝ) (hgc.comp (continuous_consR continuous_fst continuous_snd))
      have h1 : (∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x))) ≤
          ∫ u in (0 : ℝ)..1, expectD S (fun x => g (consR u x)) := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (hcontF.intervalIntegrable 0 1) (hcontG.intervalIntegrable 0 1)
        intro u hu
        apply expectD_mono hS0 hS1
        · intro x hx
          apply hfg
          intro i
          refine Fin.cases ?_ ?_ i
          · exact hu
          · intro j; exact hx j
        · exact hfc.comp (continuous_consR continuous_const continuous_id)
        · exact hgc.comp (continuous_consR continuous_const continuous_id)
      exact add_le_add (mul_le_mul_of_nonneg_left h0 hS0)
        (mul_le_mul_of_nonneg_left h1 (by linarith))

lemma expectD_congr_Icc {S : ℝ} :
    ∀ {m : ℕ} {f g : (Fin m → ℝ) → ℝ},
      (∀ x, (∀ i, x i ∈ Icc (0 : ℝ) 1) → f x = g x) →
      expectD S f = expectD S g
  | 0, f, g, hfg => hfg Fin.elim0 (fun i => Fin.elim0 i)
  | m + 1, f, g, hfg => by
      simp only [expectD]
      have h0 : expectD S (fun x => f (consR 0 x)) = expectD S (fun x => g (consR 0 x)) := by
        apply expectD_congr_Icc
        intro x hx
        apply hfg
        intro i
        refine Fin.cases ?_ ?_ i
        · exact ⟨le_rfl, zero_le_one⟩
        · intro j; exact hx j
      have h1 : (∫ u in (0 : ℝ)..1, expectD S (fun x => f (consR u x))) =
          ∫ u in (0 : ℝ)..1, expectD S (fun x => g (consR u x)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        apply expectD_congr_Icc
        intro x hx
        apply hfg
        intro i
        refine Fin.cases ?_ ?_ i
        · exact hu
        · intro j; exact hx j
      rw [h0, h1]

lemma expectD_const (S c : ℝ) : ∀ {m : ℕ}, expectD S (fun _ : Fin m → ℝ => c) = c
  | 0 => rfl
  | m + 1 => by
      simp only [expectD, expectD_const S c (m := m), intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, one_mul]
      ring

lemma continuous_coordErr {m n : ℕ} (i : Fin m) :
    Continuous (fun px : ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) × (Fin m → ℝ) =>
      coordErr px.1.1 px.1.2 i px.2) := by
  unfold coordErr preact relu gram dot
  fun_prop

lemma continuous_coordErr_x {m n : ℕ} (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (i : Fin m) :
    Continuous (coordErr W b i) := by
  unfold coordErr preact relu gram dot
  fun_prop

lemma continuous_objective {m n : ℕ} (S lam : ℝ) :
    Continuous (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) => objective S lam p.1 p.2) := by
  unfold objective toyLoss coordLoss interference gram dot
  refine Continuous.add ?_ ?_
  · refine continuous_finsetSum _ (fun i _ => ?_)
    exact expectD_continuous (continuous_coordErr i)
  · refine continuous_const.mul (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_)))
    split_ifs
    · exact continuous_const
    · fun_prop

lemma coordLoss_nonneg {m n : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (i : Fin m) :
    0 ≤ coordLoss S W b i :=
  expectD_nonneg hS0 hS1 (fun _ _ => sq_nonneg _) (continuous_coordErr_x W b i)

lemma toyLoss_nonneg {m n : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    0 ≤ toyLoss S W b :=
  Finset.sum_nonneg (fun i _ => coordLoss_nonneg hS0 hS1 W b i)

/-! ## 3. Exact 1D and 2D Integrals -/

/-- Exact 1D diagonal error `D(a, b) = ∫₀¹ (u - ReLU(a u + b))² du`. -/
noncomputable def diagInt (a b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (u - relu (a * u + b)) ^ 2

/-- Exact 1D cross error `C(g, b) = ∫₀¹ ReLU(g u + b)² du`. -/
noncomputable def crossInt (g b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (relu (g * u + b)) ^ 2

lemma int_pow_unit (k : ℕ) : ∫ u in (0 : ℝ)..1, u ^ k = (1 : ℝ) / (k + 1) := by
  rw [integral_pow]
  norm_num

lemma int_poly2_unit (c0 c1 c2 : ℝ) :
    ∫ u in (0 : ℝ)..1, (c0 + c1 * u + c2 * u ^ 2) = c0 + c1 / 2 + c2 / 3 := by
  have h1 : IntervalIntegrable (fun u : ℝ => c0) volume 0 1 := continuous_const.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ => c1 * u) volume 0 1 := (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun u : ℝ => c2 * u ^ 2) volume 0 1 := (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hu1 : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by rw [integral_id]; norm_num
  have hu2 : ∫ u in (0 : ℝ)..1, u ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
  rw [hu1, hu2]
  simp only [sub_zero, smul_eq_mul, one_mul]
  ring

lemma diagInt_of_nonneg_bias {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    diagInt a b = (1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2 := by
  unfold diagInt
  have hcongr : ∫ u in (0 : ℝ)..1, (u - relu (a * u + b)) ^ 2 =
      ∫ u in (0 : ℝ)..1, (b ^ 2 + (-2 * (1 - a) * b) * u + (1 - a) ^ 2 * u ^ 2) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    dsimp only
    have hnn : 0 ≤ a * u + b := by nlinarith [hu.1]
    rw [relu_eq_self_of_nonneg hnn]
    ring
  rw [hcongr, int_poly2_unit]
  ring

lemma diagInt_zero_bias (a : ℝ) (ha : 0 ≤ a) : diagInt a 0 = (1 - a) ^ 2 / 3 := by
  rw [diagInt_of_nonneg_bias ha le_rfl]
  ring

lemma diagInt_ge_of_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : b ≤ 0) :
    (1 - a) ^ 2 / 3 ≤ diagInt a b := by
  rw [← diagInt_zero_bias a ha0]
  unfold diagInt
  apply intervalIntegral.integral_mono_on zero_le_one
  · have hc : Continuous (fun u : ℝ => (u - relu (a * u + 0)) ^ 2) := by unfold relu; fun_prop
    exact hc.intervalIntegrable 0 1
  · have hc : Continuous (fun u : ℝ => (u - relu (a * u + b)) ^ 2) := by unfold relu; fun_prop
    exact hc.intervalIntegrable 0 1
  · intro u hu
    have h1 : relu (a * u + b) ≤ a * u := by
      unfold relu
      exact max_le (by linarith) (by nlinarith [hu.1])
    have h2 : relu (a * u + 0) = a * u := by
      rw [add_zero]
      exact relu_eq_self_of_nonneg (by nlinarith [hu.1])
    rw [h2]
    have h3 : 0 ≤ u - a * u := by nlinarith [hu.1]
    have h4 : u - a * u ≤ u - relu (a * u + b) := by linarith
    nlinarith

lemma diagInt_neg_bias_exact {a b : ℝ} (ha : 0 < a) (hb : b ≤ 0) (hba : -b ≤ a) :
    let t := -b / a
    diagInt a b = 1 / 3 - a * (1 - t) ^ 2 * (2 + t) / 3 + a ^ 2 * (1 - t) ^ 3 / 3 := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt ha)
  have ht1 : t ≤ 1 := (div_le_one ha).mpr hba
  have hb_eq : b = -a * t := by
    dsimp only [t]
    field_simp
  unfold diagInt
  have hcont : Continuous (fun u : ℝ => (u - relu (a * u + b)) ^ 2) := by
    unfold relu; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)]
  have hleft : ∫ u in (0 : ℝ)..t, (u - relu (a * u + b)) ^ 2 = t ^ 3 / 3 := by
    have hc : ∫ u in (0 : ℝ)..t, (u - relu (a * u + b)) ^ 2 = ∫ u in (0 : ℝ)..t, u ^ 2 := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ht0] at hu
      dsimp only
      have hnp : a * u + b ≤ 0 := by rw [hb_eq]; nlinarith [hu.2]
      rw [relu_eq_zero_of_nonpos hnp, sub_zero]
    rw [hc, integral_pow]
    ring
  have hright : ∫ u in t..1, (u - relu (a * u + b)) ^ 2 =
      ((1 - t ^ 3) / 3 - a * (1 - t) ^ 2 * (2 + t) / 3 + a ^ 2 * (1 - t) ^ 3 / 3) := by
    have hc : ∫ u in t..1, (u - relu (a * u + b)) ^ 2 =
        ∫ u in t..1, ((a * t) ^ 2 + (2 * (1 - a) * (a * t)) * u + (1 - a) ^ 2 * u ^ 2) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ht1] at hu
      dsimp only
      have hnn : 0 ≤ a * u + b := by rw [hb_eq]; nlinarith [hu.1]
      rw [relu_eq_self_of_nonneg hnn, hb_eq]
      ring
    rw [hc]
    have i0 : IntervalIntegrable (fun _ : ℝ => (a * t) ^ 2) volume t 1 := continuous_const.intervalIntegrable _ _
    have i1 : IntervalIntegrable (fun u : ℝ => (2 * (1 - a) * (a * t)) * u) volume t 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u : ℝ => (1 - a) ^ 2 * u ^ 2) volume t 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    simp only [smul_eq_mul]
    ring
  rw [hleft, hright]
  ring

/-- Universal diagonal floor for `a ≥ 1` and ANY `b : ℝ`:
`diagInt a b ≥ (a - 1)^2 / (3 * (a + 1)^2)`. -/
lemma diagInt_ge_of_ge_one {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    (a - 1) ^ 2 / (3 * (a + 1) ^ 2) ≤ diagInt a b := by
  have ha0 : 0 < a := by linarith
  have hap : 0 < a + 1 := by linarith
  rcases le_or_gt 0 b with hb | hb
  · rw [diagInt_of_nonneg_bias (le_of_lt ha0) hb]
    have h1 : (a - 1) ^ 2 / 12 ≤ (1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2 := by
      have : (1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2 - (a - 1) ^ 2 / 12 = (b - (1 - a) / 2) ^ 2 := by ring
      nlinarith [sq_nonneg (b - (1 - a) / 2)]
    have h2 : (a - 1) ^ 2 / (3 * (a + 1) ^ 2) ≤ (a - 1) ^ 2 / 12 := by
      have hden : 12 ≤ 3 * (a + 1) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    exact le_trans h2 h1
  · rcases le_or_gt (-b) a with hba | hba
    · rw [diagInt_neg_bias_exact ha0 (le_of_lt hb) hba]
      set t := -b / a
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt ha0)
      have ht1 : t ≤ 1 := (div_le_one ha0).mpr hba
      set s := 1 - t
      have hs0 : 0 ≤ s := by linarith
      have hdiff :
          (1 / 3 - a * (1 - t) ^ 2 * (2 + t) / 3 + a ^ 2 * (1 - t) ^ 3 / 3) -
          (a - 1) ^ 2 / (3 * (a + 1) ^ 2) =
          a * ((a + 1) * s - 2) ^ 2 * ((a + 1) * s + 1) / (3 * (a + 1) ^ 2) := by
        have ht_eq : 1 - t = s := rfl
        have ht2 : 2 + t = 3 - s := by dsimp only [s]; ring
        rw [ht_eq, ht2]
        field_simp
        ring
      have hnn : 0 ≤ a * ((a + 1) * s - 2) ^ 2 * ((a + 1) * s + 1) / (3 * (a + 1) ^ 2) := by
        positivity
      linarith
    · have hval : diagInt a b = 1 / 3 := by
        unfold diagInt
        have hc : ∫ u in (0 : ℝ)..1, (u - relu (a * u + b)) ^ 2 = ∫ u in (0 : ℝ)..1, u ^ 2 := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le zero_le_one] at hu
          dsimp only
          have hnp : a * u + b ≤ 0 := by nlinarith [hu.2]
          rw [relu_eq_zero_of_nonpos hnp, sub_zero]
        rw [hc, int_pow_unit 2]
        norm_num
      rw [hval]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

/-- Lower bound on `diagInt a b` for `0 ≤ a` and `b ≤ 0`: `t^3 / 3 ≤ diagInt a b`
where `t = min 1 (-b / a)` (for `a > 0`). -/
lemma diagInt_ge_cutoff_cube {a b : ℝ} (ha : 0 < a) (hb : b ≤ 0) (hba : -b ≤ a) :
    (-b / a) ^ 3 / 3 ≤ diagInt a b := by
  set t := -b / a
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt ha)
  have ht1 : t ≤ 1 := (div_le_one ha).mpr hba
  have hb_eq : b = -a * t := by dsimp only [t]; field_simp
  unfold diagInt
  have hcont : Continuous (fun u : ℝ => (u - relu (a * u + b)) ^ 2) := by unfold relu; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)]
  have hleft : ∫ u in (0 : ℝ)..t, (u - relu (a * u + b)) ^ 2 = t ^ 3 / 3 := by
    have hc : ∫ u in (0 : ℝ)..t, (u - relu (a * u + b)) ^ 2 = ∫ u in (0 : ℝ)..t, u ^ 2 := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ht0] at hu
      dsimp only
      have hnp : a * u + b ≤ 0 := by rw [hb_eq]; nlinarith [hu.2]
      rw [relu_eq_zero_of_nonpos hnp, sub_zero]
    rw [hc, integral_pow]; ring
  have hright : 0 ≤ ∫ u in t..1, (u - relu (a * u + b)) ^ 2 :=
    intervalIntegral.integral_nonneg ht1 (fun _ _ => sq_nonneg _)
  linarith

/-- Exact `crossInt g b` for `g > 0`, `b ≤ 0`, `g + b ≥ 0`: `(g + b)^3 / (3 * g)`. -/
lemma crossInt_pos_neg {g b : ℝ} (hg : 0 < g) (hb : b ≤ 0) (hgb : 0 ≤ g + b) :
    crossInt g b = (g + b) ^ 3 / (3 * g) := by
  set t := -b / g
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hg)
  have ht1 : t ≤ 1 := (div_le_one hg).mpr (by linarith)
  have hb_eq : b = -g * t := by dsimp only [t]; field_simp
  unfold crossInt
  have hcont : Continuous (fun u : ℝ => (relu (g * u + b)) ^ 2) := by unfold relu; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)]
  have hleft : ∫ u in (0 : ℝ)..t, (relu (g * u + b)) ^ 2 = 0 := by
    have hc : ∫ u in (0 : ℝ)..t, (relu (g * u + b)) ^ 2 = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ht0] at hu
      dsimp only
      have hnp : g * u + b ≤ 0 := by rw [hb_eq]; nlinarith [hu.2]
      rw [relu_eq_zero_of_nonpos hnp]; ring
    rw [hc, intervalIntegral.integral_zero]
  have hright : ∫ u in t..1, (relu (g * u + b)) ^ 2 = (g + b) ^ 3 / (3 * g) := by
    have hc : ∫ u in t..1, (relu (g * u + b)) ^ 2 =
        ∫ u in t..1, (b ^ 2 + (2 * g * b) * u + g ^ 2 * u ^ 2) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ht1] at hu
      dsimp only
      have hnn : 0 ≤ g * u + b := by rw [hb_eq]; nlinarith [hu.1]
      rw [relu_eq_self_of_nonneg hnn]; ring
    rw [hc]
    have i0 : IntervalIntegrable (fun _ : ℝ => b ^ 2) volume t 1 := continuous_const.intervalIntegrable _ _
    have i1 : IntervalIntegrable (fun u : ℝ => (2 * g * b) * u) volume t 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u : ℝ => g ^ 2 * u ^ 2) volume t 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    simp only [smul_eq_mul, hb_eq]
    field_simp
    ring
  rw [hleft, hright, zero_add]

lemma crossInt_pos_nonneg {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) :
    g ^ 2 / 3 ≤ crossInt g b := by
  unfold crossInt
  have hc : g ^ 2 / 3 = ∫ u in (0 : ℝ)..1, g ^ 2 * u ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  rw [hc]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  · have h : Continuous (fun u : ℝ => (relu (g * u + b)) ^ 2) := by unfold relu; fun_prop
    exact h.intervalIntegrable 0 1
  · intro u hu
    have hnn : 0 ≤ g * u + b := by nlinarith [hu.1]
    have hgu : 0 ≤ g * u := mul_nonneg hg hu.1
    rw [relu_eq_self_of_nonneg hnn]
    nlinarith

/-- Exact 1D-then-1D integral for 2-active antipodal/negative-correlation crosstalk:
`∫ v in 0..1, ∫ u in 0..1, (u - relu (u - γ * v)) ^ 2 = γ ^ 2 * (1 / 3 - γ / 6)` for `γ ∈ [0, 1]`. -/
lemma pairMin_integral {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (u - relu (u - γ * v)) ^ 2 =
      γ ^ 2 * (1 / 3 - γ / 6) := by
  have hinner : ∀ v ∈ Icc (0 : ℝ) 1,
      ∫ u in (0 : ℝ)..1, (u - relu (u - γ * v)) ^ 2 = (γ * v) ^ 2 - 2 / 3 * (γ * v) ^ 3 := by
    intro v hv
    set t := γ * v
    have ht0 : 0 ≤ t := mul_nonneg hγ0 hv.1
    have ht1 : t ≤ 1 := by nlinarith [hv.1, hv.2]
    have hcont : Continuous (fun u : ℝ => (u - relu (u - t)) ^ 2) := by unfold relu; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)]
    have h1 : ∫ u in (0 : ℝ)..t, (u - relu (u - t)) ^ 2 = t ^ 3 / 3 := by
      have hc : ∫ u in (0 : ℝ)..t, (u - relu (u - t)) ^ 2 = ∫ u in (0 : ℝ)..t, u ^ 2 := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le ht0] at hu
        dsimp only
        rw [relu_eq_zero_of_nonpos (by linarith [hu.2]), sub_zero]
      rw [hc, integral_pow]; ring
    have h2 : ∫ u in t..1, (u - relu (u - t)) ^ 2 = t ^ 2 * (1 - t) := by
      have hc : ∫ u in t..1, (u - relu (u - t)) ^ 2 = ∫ _ in t..1, t ^ 2 := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le ht1] at hu
        dsimp only
        rw [relu_eq_self_of_nonneg (by linarith [hu.1])]
        ring
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [h1, h2]; ring
  have hcongr : (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (u - relu (u - γ * v)) ^ 2) =
      ∫ v in (0 : ℝ)..1, (γ ^ 2 * v ^ 2 + (-2 / 3 * γ ^ 3) * v ^ 3) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    dsimp only
    rw [hinner v hv]
    ring
  rw [hcongr]
  have i2 : IntervalIntegrable (fun v : ℝ => γ ^ 2 * v ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun v : ℝ => (-2 / 3 * γ ^ 3) * v ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i2 i3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num
  ring

/-! ## 4. Exact 8-Term Expansion for `m = 3` and Compactness / Attainment -/

/-- Construct a vector in `ℝ^3`. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ := consR a (consR b (consR c Fin.elim0))

@[simp] lemma vec3_0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] lemma vec3_1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] lemma vec3_2 (a b c : ℝ) : vec3 a b c 2 = c := rfl

lemma continuous_vec3 {P : Type*} [TopologicalSpace P] {a b c : P → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun p : P => vec3 (a p) (b p) (c p)) :=
  continuous_consR ha (continuous_consR hb (continuous_consR hc continuous_const))

/-- Exact expansion of `expectD S f` for `m = 3` into the 8 support subsets. -/
lemma expectD_three (S : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    let q := 1 - S
    expectD S f =
      S ^ 3 * f (vec3 0 0 0) +
      S ^ 2 * q * (∫ u in (0 : ℝ)..1, f (vec3 u 0 0)) +
      S ^ 2 * q * (∫ u in (0 : ℝ)..1, f (vec3 0 u 0)) +
      S ^ 2 * q * (∫ u in (0 : ℝ)..1, f (vec3 0 0 u)) +
      S * q ^ 2 * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (vec3 u v 0)) +
      S * q ^ 2 * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (vec3 u 0 v)) +
      S * q ^ 2 * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (vec3 0 u v)) +
      q ^ 3 * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (vec3 u v w)) := by
  intro q
  simp only [expectD, vec3]
  -- Simplify integrals of sums and constants cleanly
  have hc_u00 : Continuous (fun u : ℝ => f (consR u (consR 0 (consR 0 Fin.elim0)))) :=
    hf.comp (continuous_vec3 continuous_id continuous_const continuous_const)
  have hc_u0w : Continuous (fun p : ℝ × ℝ => f (consR p.1 (consR 0 (consR p.2 Fin.elim0)))) :=
    hf.comp (continuous_vec3 continuous_fst continuous_const continuous_snd)
  have hc_uv0 : Continuous (fun p : ℝ × ℝ => f (consR p.1 (consR p.2 (consR 0 Fin.elim0)))) :=
    hf.comp (continuous_vec3 continuous_fst continuous_snd continuous_const)
  have hc_uvw : Continuous (fun p : (ℝ × ℝ) × ℝ => f (consR p.1.1 (consR p.1.2 (consR p.2 Fin.elim0)))) :=
    hf.comp (continuous_vec3 (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) continuous_snd)
  have hc_0v0 : Continuous (fun v : ℝ => f (consR 0 (consR v (consR 0 Fin.elim0)))) :=
    hf.comp (continuous_vec3 continuous_const continuous_id continuous_const)
  have hc_0vw : Continuous (fun p : ℝ × ℝ => f (consR 0 (consR p.1 (consR p.2 Fin.elim0)))) :=
    hf.comp (continuous_vec3 continuous_const continuous_fst continuous_snd)
  have hi_0vw : Continuous (fun v : ℝ => ∫ w in (0 : ℝ)..1, f (consR 0 (consR v (consR w Fin.elim0)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_0vw 0 1
  have hi_u0w : Continuous (fun u : ℝ => ∫ w in (0 : ℝ)..1, f (consR u (consR 0 (consR w Fin.elim0)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_u0w 0 1
  have hi_uv0 : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..1, f (consR u (consR v (consR 0 Fin.elim0)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_uv0 0 1
  have hi_uvw_w : Continuous (fun p : ℝ × ℝ => ∫ w in (0 : ℝ)..1, f (consR p.1 (consR p.2 (consR w Fin.elim0)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_uvw 0 1
  have hi_uvw_vw : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hi_uvw_w 0 1
  -- Expand middle integral (for x0 = 0):
  have hmid0 : (∫ v in (0 : ℝ)..1, (S * f (consR 0 (consR v (consR 0 Fin.elim0))) +
      q * ∫ w in (0 : ℝ)..1, f (consR 0 (consR v (consR w Fin.elim0))))) =
      S * (∫ v in (0 : ℝ)..1, f (consR 0 (consR v (consR 0 Fin.elim0)))) +
      q * (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (consR 0 (consR v (consR w Fin.elim0)))) := by
    rw [intervalIntegral.integral_add
      ((hc_0v0.const_mul S).intervalIntegrable 0 1)
      ((hi_0vw.const_mul q).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Expand inner integral for arbitrary u:
  have hmidu : ∀ u : ℝ,
      (∫ v in (0 : ℝ)..1, (S * f (consR u (consR v (consR 0 Fin.elim0))) +
        q * ∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0))))) =
      S * (∫ v in (0 : ℝ)..1, f (consR u (consR v (consR 0 Fin.elim0)))) +
      q * (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0)))) := by
    intro u
    have h1 : Continuous (fun v : ℝ => f (consR u (consR v (consR 0 Fin.elim0)))) :=
      hc_uv0.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun v : ℝ => ∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0)))) :=
      hi_uvw_w.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_add
      ((h1.const_mul S).intervalIntegrable 0 1)
      ((h2.const_mul q).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Expand outer integral over u:
  have houter :
      (∫ u in (0 : ℝ)..1, (S * (S * f (consR u (consR 0 (consR 0 Fin.elim0))) +
          q * ∫ w in (0 : ℝ)..1, f (consR u (consR 0 (consR w Fin.elim0)))) +
        q * ∫ v in (0 : ℝ)..1, (S * f (consR u (consR v (consR 0 Fin.elim0))) +
          q * ∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0)))))) =
      S * S * (∫ u in (0 : ℝ)..1, f (consR u (consR 0 (consR 0 Fin.elim0)))) +
      S * q * (∫ u in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (consR u (consR 0 (consR w Fin.elim0)))) +
      q * S * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (consR u (consR v (consR 0 Fin.elim0)))) +
      q * q * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0)))) := by
    have hcongr :
        (∫ u in (0 : ℝ)..1, (S * (S * f (consR u (consR 0 (consR 0 Fin.elim0))) +
            q * (∫ w in (0 : ℝ)..1, f (consR u (consR 0 (consR w Fin.elim0))))) +
          q * (∫ v in (0 : ℝ)..1, (S * f (consR u (consR v (consR 0 Fin.elim0))) +
            q * (∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0)))))))) =
        ∫ u in (0 : ℝ)..1, ((S * S * f (consR u (consR 0 (consR 0 Fin.elim0))) +
            S * q * (∫ w in (0 : ℝ)..1, f (consR u (consR 0 (consR w Fin.elim0))))) +
          (q * S * (∫ v in (0 : ℝ)..1, f (consR u (consR v (consR 0 Fin.elim0)))) +
            q * q * (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0)))))) := by
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only
      rw [hmidu u]
      ring
    rw [hcongr]
    have t1 : IntervalIntegrable (fun u => S * S * f (consR u (consR 0 (consR 0 Fin.elim0)))) volume 0 1 :=
      (hc_u00.const_mul (S * S)).intervalIntegrable _ _
    have t2 : IntervalIntegrable (fun u => S * q * (∫ w in (0 : ℝ)..1, f (consR u (consR 0 (consR w Fin.elim0))))) volume 0 1 :=
      (hi_u0w.const_mul (S * q)).intervalIntegrable _ _
    have t3 : IntervalIntegrable (fun u => q * S * (∫ v in (0 : ℝ)..1, f (consR u (consR v (consR 0 Fin.elim0))))) volume 0 1 :=
      (hi_uv0.const_mul (q * S)).intervalIntegrable _ _
    have t4 : IntervalIntegrable (fun u => q * q * (∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0))))) volume 0 1 :=
      (hi_uvw_vw.const_mul (q * q)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (t1.add t2) (t3.add t4),
      intervalIntegral.integral_add t1 t2, intervalIntegral.integral_add t3 t4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  change S * (S * (S * f (consR 0 (consR 0 (consR 0 Fin.elim0))) +
      q * ∫ u in (0 : ℝ)..1, f (consR 0 (consR 0 (consR u Fin.elim0)))) +
      q * ∫ v in (0 : ℝ)..1, (S * f (consR 0 (consR v (consR 0 Fin.elim0))) +
      q * ∫ w in (0 : ℝ)..1, f (consR 0 (consR v (consR w Fin.elim0))))) +
      q * ∫ u in (0 : ℝ)..1, (S * (S * f (consR u (consR 0 (consR 0 Fin.elim0))) +
      q * ∫ w in (0 : ℝ)..1, f (consR u (consR 0 (consR w Fin.elim0)))) +
      q * ∫ v in (0 : ℝ)..1, (S * f (consR u (consR v (consR 0 Fin.elim0))) +
      q * ∫ w in (0 : ℝ)..1, f (consR u (consR v (consR w Fin.elim0))))) = _
  rw [hmid0, houter]
  ring

/-- Nonnegativity of each of the 8 subset integrals for `coordErr W b i`, and extraction
of the 0-active, 1-active, and 2-active terms directly from `expectD_three`. -/
lemma coordLoss_ge_zero_active {n : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin 3 → Fin n → ℝ) (b : Fin 3 → ℝ) (i : Fin 3) :
    S ^ 3 * (relu (b i)) ^ 2 ≤ coordLoss S W b i := by
  unfold coordLoss
  rw [expectD_three S (continuous_coordErr_x W b i)]
  have hq : 0 ≤ 1 - S := by linarith
  have h000 : coordErr W b i (vec3 0 0 0) = (relu (b i)) ^ 2 := by
    unfold coordErr preact
    have hxi : vec3 (0 : ℝ) 0 0 i = 0 := by fin_cases i <;> rfl
    have hsum : ∑ j : Fin 3, gram W i j * vec3 (0 : ℝ) 0 0 j = 0 := by
      simp [Fin.sum_univ_three]
    rw [hxi, hsum, zero_add, zero_sub, neg_sq]
  have hnn1 : 0 ≤ ∫ u in (0 : ℝ)..1, coordErr W b i (vec3 u 0 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hnn2 : 0 ≤ ∫ u in (0 : ℝ)..1, coordErr W b i (vec3 0 u 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hnn3 : 0 ≤ ∫ u in (0 : ℝ)..1, coordErr W b i (vec3 0 0 u) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hnn4 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b i (vec3 u v 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
  have hnn5 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b i (vec3 u 0 v) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
  have hnn6 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b i (vec3 0 u v) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
  have hnn7 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W b i (vec3 u v w) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)))
  rw [h000]
  have p1 : 0 ≤ S ^ 2 * (1 - S) := by positivity
  have p2 : 0 ≤ S * (1 - S) ^ 2 := by positivity
  have p3 : 0 ≤ (1 - S) ^ 3 := by positivity
  nlinarith

lemma coordLoss_ge_zero_and_diag {n : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin 3 → Fin n → ℝ) (b : Fin 3 → ℝ) (i : Fin 3) :
    S ^ 3 * (relu (b i)) ^ 2 + S ^ 2 * (1 - S) * diagInt (sqNorm (W i)) (b i) ≤
      coordLoss S W b i := by
  have hq : 0 ≤ 1 - S := by linarith
  have p1 : 0 ≤ S ^ 2 * (1 - S) := by positivity
  have p2 : 0 ≤ S * (1 - S) ^ 2 := by positivity
  have p3 : 0 ≤ (1 - S) ^ 3 := by positivity
  have hbase : ∀ (k : Fin 3),
      S ^ 3 * (relu (b k)) ^ 2 +
      S ^ 2 * (1 - S) * (∫ u in (0 : ℝ)..1, coordErr W b k (vec3 u 0 0)) +
      S ^ 2 * (1 - S) * (∫ u in (0 : ℝ)..1, coordErr W b k (vec3 0 u 0)) +
      S ^ 2 * (1 - S) * (∫ u in (0 : ℝ)..1, coordErr W b k (vec3 0 0 u)) ≤
      coordLoss S W b k := by
    intro k
    unfold coordLoss
    rw [expectD_three S (continuous_coordErr_x W b k)]
    have h000 : coordErr W b k (vec3 0 0 0) = (relu (b k)) ^ 2 := by
      unfold coordErr preact
      have hxk : vec3 (0 : ℝ) 0 0 k = 0 := by fin_cases k <;> rfl
      have hsum : ∑ j : Fin 3, gram W k j * vec3 (0 : ℝ) 0 0 j = 0 := by
        simp [Fin.sum_univ_three]
      rw [hxk, hsum, zero_add, zero_sub, neg_sq]
    have hnn4 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b k (vec3 u v 0) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
    have hnn5 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b k (vec3 u 0 v) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
    have hnn6 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b k (vec3 0 u v) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
    have hnn7 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W b k (vec3 u v w) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
          intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)))
    rw [h000]; nlinarith
  have h1 : 0 ≤ ∫ u in (0 : ℝ)..1, coordErr W b i (vec3 u 0 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∫ u in (0 : ℝ)..1, coordErr W b i (vec3 0 u 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have h3 : 0 ≤ ∫ u in (0 : ℝ)..1, coordErr W b i (vec3 0 0 u) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hb := hbase i
  match i with
  | ⟨0, _⟩ =>
    have hd : (∫ u in (0 : ℝ)..1, coordErr W b ⟨0, by omega⟩ (vec3 u 0 0)) = diagInt (sqNorm (W ⟨0, by omega⟩)) (b ⟨0, by omega⟩) := by
      unfold diagInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, mul_zero, add_zero]; rfl
    rw [hd] at hb; nlinarith
  | ⟨1, _⟩ =>
    have hd : (∫ u in (0 : ℝ)..1, coordErr W b ⟨1, by omega⟩ (vec3 0 u 0)) = diagInt (sqNorm (W ⟨1, by omega⟩)) (b ⟨1, by omega⟩) := by
      unfold diagInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, mul_zero, zero_add, add_zero]; rfl
    rw [hd] at hb; nlinarith
  | ⟨2, _⟩ =>
    have hd : (∫ u in (0 : ℝ)..1, coordErr W b ⟨2, by omega⟩ (vec3 0 0 u)) = diagInt (sqNorm (W ⟨2, by omega⟩)) (b ⟨2, by omega⟩) := by
      unfold diagInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, mul_zero, zero_add]; rfl
    rw [hd] at hb; nlinarith

lemma coordLoss_ge_cross {n : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin 3 → Fin n → ℝ) (b : Fin 3 → ℝ) (i j : Fin 3) (hij : i ≠ j) :
    S ^ 2 * (1 - S) * crossInt (gram W i j) (b i) ≤ coordLoss S W b i := by
  have hq : 0 ≤ 1 - S := by linarith
  have p0 : 0 ≤ S ^ 3 := by positivity
  have p1 : 0 ≤ S ^ 2 * (1 - S) := by positivity
  have p2 : 0 ≤ S * (1 - S) ^ 2 := by positivity
  have p3 : 0 ≤ (1 - S) ^ 3 := by positivity
  have hbase :
      S ^ 2 * (1 - S) * (∫ u in (0 : ℝ)..1, coordErr W b i (vec3 u 0 0)) +
      S ^ 2 * (1 - S) * (∫ u in (0 : ℝ)..1, coordErr W b i (vec3 0 u 0)) +
      S ^ 2 * (1 - S) * (∫ u in (0 : ℝ)..1, coordErr W b i (vec3 0 0 u)) ≤
      coordLoss S W b i := by
    unfold coordLoss
    rw [expectD_three S (continuous_coordErr_x W b i)]
    have h0 : 0 ≤ coordErr W b i (vec3 0 0 0) := sq_nonneg _
    have h4 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b i (vec3 u v 0) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
    have h5 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b i (vec3 u 0 v) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
    have h6 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b i (vec3 0 u v) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
    have h7 : 0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W b i (vec3 u v w) :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
          intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)))
    nlinarith
  have h1 : 0 ≤ ∫ u in (0 : ℝ)..1, coordErr W b i (vec3 u 0 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∫ u in (0 : ℝ)..1, coordErr W b i (vec3 0 u 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have h3 : 0 ≤ ∫ u in (0 : ℝ)..1, coordErr W b i (vec3 0 0 u) :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  match i, j with
  | ⟨0, _⟩, ⟨1, _⟩ =>
    have hc : (∫ u in (0 : ℝ)..1, coordErr W b ⟨0, by omega⟩ (vec3 0 u 0)) = crossInt (gram W ⟨0, by omega⟩ ⟨1, by omega⟩) (b ⟨0, by omega⟩) := by
      unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, mul_zero, zero_add, add_zero]
      change (0 - relu (gram W ⟨0, by omega⟩ ⟨1, by omega⟩ * u + b ⟨0, by omega⟩)) ^ 2 = _; rw [zero_sub, neg_sq]
    rw [hc] at hbase; nlinarith
  | ⟨0, _⟩, ⟨2, _⟩ =>
    have hc : (∫ u in (0 : ℝ)..1, coordErr W b ⟨0, by omega⟩ (vec3 0 0 u)) = crossInt (gram W ⟨0, by omega⟩ ⟨2, by omega⟩) (b ⟨0, by omega⟩) := by
      unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, mul_zero, zero_add]
      change (0 - relu (gram W ⟨0, by omega⟩ ⟨2, by omega⟩ * u + b ⟨0, by omega⟩)) ^ 2 = _; rw [zero_sub, neg_sq]
    rw [hc] at hbase; nlinarith
  | ⟨1, _⟩, ⟨0, _⟩ =>
    have hc : (∫ u in (0 : ℝ)..1, coordErr W b ⟨1, by omega⟩ (vec3 u 0 0)) = crossInt (gram W ⟨1, by omega⟩ ⟨0, by omega⟩) (b ⟨1, by omega⟩) := by
      unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, mul_zero, add_zero]
      change (0 - relu (gram W ⟨1, by omega⟩ ⟨0, by omega⟩ * u + b ⟨1, by omega⟩)) ^ 2 = _; rw [zero_sub, neg_sq]
    rw [hc] at hbase; nlinarith
  | ⟨1, _⟩, ⟨2, _⟩ =>
    have hc : (∫ u in (0 : ℝ)..1, coordErr W b ⟨1, by omega⟩ (vec3 0 0 u)) = crossInt (gram W ⟨1, by omega⟩ ⟨2, by omega⟩) (b ⟨1, by omega⟩) := by
      unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, mul_zero, zero_add]
      change (0 - relu (gram W ⟨1, by omega⟩ ⟨2, by omega⟩ * u + b ⟨1, by omega⟩)) ^ 2 = _; rw [zero_sub, neg_sq]
    rw [hc] at hbase; nlinarith
  | ⟨2, _⟩, ⟨0, _⟩ =>
    have hc : (∫ u in (0 : ℝ)..1, coordErr W b ⟨2, by omega⟩ (vec3 u 0 0)) = crossInt (gram W ⟨2, by omega⟩ ⟨0, by omega⟩) (b ⟨2, by omega⟩) := by
      unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, mul_zero, add_zero]
      change (0 - relu (gram W ⟨2, by omega⟩ ⟨0, by omega⟩ * u + b ⟨2, by omega⟩)) ^ 2 = _; rw [zero_sub, neg_sq]
    rw [hc] at hbase; nlinarith
  | ⟨2, _⟩, ⟨1, _⟩ =>
    have hc : (∫ u in (0 : ℝ)..1, coordErr W b ⟨2, by omega⟩ (vec3 0 u 0)) = crossInt (gram W ⟨2, by omega⟩ ⟨1, by omega⟩) (b ⟨2, by omega⟩) := by
      unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
      simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, mul_zero, zero_add, add_zero]
      change (0 - relu (gram W ⟨2, by omega⟩ ⟨1, by omega⟩ * u + b ⟨2, by omega⟩)) ^ 2 = _; rw [zero_sub, neg_sq]
    rw [hc] at hbase; nlinarith
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij

/-- Attainment from a witness in the sublevel set `{F_λ ≤ (1 - S) / 4}` for `m = 3` and `S ≥ 9 / 10`. -/
theorem exists_global_min_three {n : ℕ} {S lam : ℝ} (hS9 : (9 : ℝ) / 10 ≤ S) (hS1 : S < 1)
    (hlam : 0 ≤ lam) (W0 : Fin 3 → Fin n → ℝ) (b0 : Fin 3 → ℝ)
    (hW0 : objective S lam W0 b0 ≤ (1 - S) / 4) :
    ∃ (W : Fin 3 → Fin n → ℝ) (b : Fin 3 → ℝ), IsGlobalMin S lam W b := by
  have hS0 : 0 ≤ S := by linarith
  have hS1' : S ≤ 1 := le_of_lt hS1
  have hq_pos : 0 < 1 - S := by linarith
  -- Define compact box K = {W : ∀ i k, |W i k| ≤ 7} × {b : ∀ i, b i ∈ [-120, 1]}
  let KW : Set (Fin 3 → Fin n → ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Icc (-10 : ℝ) 10))
  let Kb : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Icc (-300 : ℝ) 1)
  let K : Set ((Fin 3 → Fin n → ℝ) × (Fin 3 → ℝ)) := KW ×ˢ Kb
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).prod
      (isCompact_univ_pi (fun _ => isCompact_Icc))
  -- Helper: any (W, b) with objective ≤ (1 - S)/4 can be projected into K without increasing objective
  have hproj : ∀ (W : Fin 3 → Fin n → ℝ) (b : Fin 3 → ℝ),
      objective S lam W b ≤ (1 - S) / 4 →
      ∃ p ∈ K, objective S lam p.1 p.2 ≤ objective S lam W b := by
    intro W b hle
    have hsq : ∀ i : Fin 3, sqNorm (W i) ≤ 99 := by
      intro i
      by_contra hgt
      push Not at hgt
      have ha1 : 1 ≤ sqNorm (W i) := by linarith
      have hd := diagInt_ge_of_ge_one ha1 (b i)
      have hci : S ^ 2 * (1 - S) * diagInt (sqNorm (W i)) (b i) ≤ coordLoss S W b i := by
        have := coordLoss_ge_zero_and_diag hS0 hS1' W b i
        have h0 : 0 ≤ S ^ 3 * (relu (b i)) ^ 2 := by positivity
        linarith
      have hci_le : coordLoss S W b i ≤ objective S lam W b := by
        unfold objective toyLoss
        have hsum : coordLoss S W b i ≤ ∑ j : Fin 3, coordLoss S W b j :=
          Finset.single_le_sum (fun j _ => coordLoss_nonneg hS0 hS1' W b j) (Finset.mem_univ i)
        have hR : 0 ≤ lam * interference W := mul_nonneg hlam (interference_nonneg W)
        linarith
      have h1 : S ^ 2 * (1 - S) * ((sqNorm (W i) - 1) ^ 2 / (3 * (sqNorm (W i) + 1) ^ 2)) ≤ (1 - S) / 4 := by
        have hp : 0 ≤ S ^ 2 * (1 - S) := by positivity
        linarith [mul_le_mul_of_nonneg_left hd hp]
      have h2 : S ^ 2 * ((sqNorm (W i) - 1) ^ 2 / (3 * (sqNorm (W i) + 1) ^ 2)) ≤ 1 / 4 := by
        nlinarith
      have h3 : (98 : ℝ) ^ 2 / (3 * 100 ^ 2) < (sqNorm (W i) - 1) ^ 2 / (3 * (sqNorm (W i) + 1) ^ 2) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have h4 : (81 : ℝ) / 100 ≤ S ^ 2 := by nlinarith
      have h5 : (1 : ℝ) / 4 < (81 : ℝ) / 100 * ((98 : ℝ) ^ 2 / (3 * 100 ^ 2)) := by norm_num
      have h6 : (81 : ℝ) / 100 * ((98 : ℝ) ^ 2 / (3 * 100 ^ 2)) <
          S ^ 2 * ((sqNorm (W i) - 1) ^ 2 / (3 * (sqNorm (W i) + 1) ^ 2)) := by
        nlinarith [div_nonneg (sq_nonneg (98 : ℝ)) (show (0 : ℝ) ≤ 3 * 100 ^ 2 by norm_num)]
      linarith
    have hW_mem : W ∈ KW := by
      intro i _ k _
      have hksq : (W i k) ^ 2 ≤ sqNorm (W i) := by
        unfold sqNorm dot
        have := Finset.single_le_sum (fun j _ => mul_self_nonneg (W i j)) (Finset.mem_univ k)
        linarith [sq (W i k)]
      have hle100 : (W i k) ^ 2 ≤ 100 := by linarith [hsq i]
      constructor <;> nlinarith
    have hb_up : ∀ i : Fin 3, b i ≤ 1 := by
      intro i
      have hz := coordLoss_ge_zero_active hS0 hS1' W b i
      have hci_le : coordLoss S W b i ≤ objective S lam W b := by
        unfold objective toyLoss
        have hsum : coordLoss S W b i ≤ ∑ j : Fin 3, coordLoss S W b j :=
          Finset.single_le_sum (fun j _ => coordLoss_nonneg hS0 hS1' W b j) (Finset.mem_univ i)
        have hR : 0 ≤ lam * interference W := mul_nonneg hlam (interference_nonneg W)
        linarith
      have hrb : S ^ 3 * (relu (b i)) ^ 2 ≤ (1 - S) / 4 := by linarith
      have hS2 : (81 : ℝ) / 100 ≤ S ^ 2 := by nlinarith
      have hS3 : (729 : ℝ) / 1000 ≤ S ^ 3 := by nlinarith
      have hq1 : (1 - S) / 4 ≤ 1 / 40 := by linarith
      have hr1 : (relu (b i)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (relu (b i))]
      have hle_r : b i ≤ relu (b i) := le_max_left _ _
      nlinarith [relu_nonneg (b i)]
    let b' : Fin 3 → ℝ := fun i => max (b i) (-300)
    have hb'_mem : b' ∈ Kb := by
      intro i _
      exact ⟨le_max_right _ _, max_le (hb_up i) (by norm_num)⟩
    have hobj_eq : objective S lam W b' = objective S lam W b := by
      unfold objective toyLoss coordLoss
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply expectD_congr_Icc
      intro x hx
      unfold coordErr
      congr 2
      by_cases hbi : b i ≤ -300
      · have hbi' : b' i = -300 := max_eq_right hbi
        have hsum_le : ∑ j : Fin 3, gram W i j * x j ≤ 297 := by
          have hterm : ∀ j : Fin 3, gram W i j * x j ≤ 99 := by
            intro j
            have hcs : (gram W i j) ^ 2 ≤ sqNorm (W i) * sqNorm (W j) := cauchy_schwarz_dot (W i) (W j)
            have hg : gram W i j ≤ 99 := by
              have : (gram W i j) ^ 2 ≤ 99 * 99 := by
                have := hsq i; have := hsq j; nlinarith [sqNorm_nonneg (W i), sqNorm_nonneg (W j)]
              nlinarith
            have hx0 := (hx j).1; have hx1 := (hx j).2
            nlinarith
          rw [Fin.sum_univ_three]
          linarith [hterm 0, hterm 1, hterm 2]
        have hp1 : preact W b' x i ≤ 0 := by unfold preact; rw [hbi']; linarith
        have hp2 : preact W b x i ≤ 0 := by unfold preact; linarith
        rw [relu_eq_zero_of_nonpos hp1, relu_eq_zero_of_nonpos hp2]
      · push Not at hbi
        have hbi' : b' i = b i := max_eq_left (le_of_lt hbi)
        unfold preact; rw [hbi']
    exact ⟨(W, b'), ⟨hW_mem, hb'_mem⟩, le_of_eq hobj_eq⟩
  obtain ⟨p0, hp0K, hp0_le⟩ := hproj W0 b0 hW0
  have hK_ne : K.Nonempty := ⟨p0, hp0K⟩
  obtain ⟨pmin, hpminK, hpmin⟩ := hK_compact.exists_isMinOn hK_ne (continuous_objective S lam).continuousOn
  refine ⟨pmin.1, pmin.2, fun W' b' => ?_⟩
  by_cases hle : objective S lam W' b' ≤ (1 - S) / 4
  · obtain ⟨q', hq'K, hq'_le⟩ := hproj W' b' hle
    exact le_trans (hpmin hq'K) hq'_le
  · push Not at hle
    exact le_trans (le_trans (hpmin hp0K) hp0_le) (le_trans hW0 (le_of_lt hle))

/-! ## 5. Regularized Analysis for `(m, n) = (3, 2)`, `λ = q / 6` -/

/-- The equilateral-triangle trial dictionary `W_tri ∈ ℝ^{2 × 3}` with squared norms `4 / 5`
and off-diagonal inner products `-2 / 5`. -/
noncomputable def W_tri : Fin 3 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => Real.sqrt (4 / 5)
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => -Real.sqrt (4 / 5) / 2
  | ⟨1, _⟩, ⟨1, _⟩ => Real.sqrt (3 / 5)
  | ⟨2, _⟩, ⟨0, _⟩ => -Real.sqrt (4 / 5) / 2
  | ⟨2, _⟩, ⟨1, _⟩ => -Real.sqrt (3 / 5)

lemma gram_W_tri (i j : Fin 3) :
    gram W_tri i j = if i = j then 4 / 5 else -2 / 5 := by
  have h4 : Real.sqrt (4 / 5) * Real.sqrt (4 / 5) = 4 / 5 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt (3 / 5) * Real.sqrt (3 / 5) = 3 / 5 := Real.mul_self_sqrt (by norm_num)
  unfold gram dot
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp only [Fin.sum_univ_two, W_tri, ite_true]; nlinarith only [h4]
  | ⟨0, _⟩, ⟨1, _⟩ => simp only [Fin.sum_univ_two, W_tri]; rw [if_neg (by intro h; injection h; omega)]; nlinarith only [h4]
  | ⟨0, _⟩, ⟨2, _⟩ => simp only [Fin.sum_univ_two, W_tri]; rw [if_neg (by intro h; injection h; omega)]; nlinarith only [h4]
  | ⟨1, _⟩, ⟨0, _⟩ => simp only [Fin.sum_univ_two, W_tri]; rw [if_neg (by intro h; injection h; omega)]; nlinarith only [h4]
  | ⟨1, _⟩, ⟨1, _⟩ => simp only [Fin.sum_univ_two, W_tri, ite_true]; nlinarith only [h4, h3]
  | ⟨1, _⟩, ⟨2, _⟩ => simp only [Fin.sum_univ_two, W_tri]; rw [if_neg (by intro h; injection h; omega)]; nlinarith only [h4, h3]
  | ⟨2, _⟩, ⟨0, _⟩ => simp only [Fin.sum_univ_two, W_tri]; rw [if_neg (by intro h; injection h; omega)]; nlinarith only [h4]
  | ⟨2, _⟩, ⟨1, _⟩ => simp only [Fin.sum_univ_two, W_tri]; rw [if_neg (by intro h; injection h; omega)]; nlinarith only [h4, h3]
  | ⟨2, _⟩, ⟨2, _⟩ => simp only [Fin.sum_univ_two, W_tri, ite_true]; nlinarith only [h4, h3]

lemma interference_W_tri : interference W_tri = 24 / 25 := by
  unfold interference
  simp only [Fin.sum_univ_three, gram_W_tri, Fin.reduceEq, ite_true, ite_false]
  norm_num

lemma objective_W_tri_le {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    objective S ((1 - S) / 6) W_tri 0 ≤ (1 - S) / 5 + 2 * (1 - S) ^ 2 := by
  set q := 1 - S
  have hq0 : 0 ≤ q := by linarith
  have hcoord : ∀ i : Fin 3, coordLoss S W_tri 0 i ≤ S ^ 2 * q / 75 + 2 / 3 * S * q ^ 2 + q ^ 3 / 3 := by
    intro i
    unfold coordLoss
    rw [expectD_three S (continuous_coordErr_x W_tri 0 i)]
    -- Universal bound on [0,1]^3: 0 ≤ relu (preact W_tri 0 x i) ≤ x i, so coordErr ≤ (x i)^2
    have herr_le : ∀ x : Fin 3 → ℝ, (∀ k, x k ∈ Icc (0 : ℝ) 1) →
        coordErr W_tri 0 i x ≤ (x i) ^ 2 := by
      intro x hx
      unfold coordErr preact
      have hpre_le : (∑ j : Fin 3, gram W_tri i j * x j) + (0 : Fin 3 → ℝ) i ≤ x i := by
        have hsum : ∑ j : Fin 3, gram W_tri i j * x j ≤ (4 / 5) * x i := by
          have hterm : ∀ j : Fin 3, gram W_tri i j * x j ≤ if i = j then (4 / 5) * x i else 0 := by
            intro j
            rw [gram_W_tri]
            split_ifs with hij
            · subst hij; exact le_rfl
            · have := (hx j).1; nlinarith
          calc ∑ j : Fin 3, gram W_tri i j * x j
              ≤ ∑ j : Fin 3, (if i = j then (4 / 5) * x i else 0) :=
                Finset.sum_le_sum (fun j _ => hterm j)
            _ = (4 / 5) * x i := by simp
        have hxi := (hx i).1
        simp only [Pi.zero_apply, add_zero]
        linarith
      have hr0 : 0 ≤ relu ((∑ j : Fin 3, gram W_tri i j * x j) + (0 : Fin 3 → ℝ) i) := relu_nonneg _
      have hr1 : relu ((∑ j : Fin 3, gram W_tri i j * x j) + (0 : Fin 3 → ℝ) i) ≤ x i :=
        max_le hpre_le (hx i).1
      nlinarith
    have herr0 : coordErr W_tri 0 i (vec3 0 0 0) = 0 := by
      have hle := herr_le (vec3 0 0 0) (fun k => by fin_cases k <;> exact ⟨le_rfl, zero_le_one⟩)
      have hx0 : vec3 (0 : ℝ) 0 0 i = 0 := by fin_cases i <;> rfl
      have hnn : 0 ≤ coordErr W_tri 0 i (vec3 0 0 0) := sq_nonneg _
      rw [hx0] at hle
      linarith
    have h3 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W_tri 0 i (vec3 u v w)) ≤ 1 / 3 := by
      have hi3 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
          (∫ w in (0 : ℝ)..1, coordErr W_tri 0 i (vec3 u v w)) ≤
          if i = 0 then u ^ 2 else if i = 1 then v ^ 2 else 1 / 3 := by
        intro u hu v hv
        fin_cases i
        · simp only
          calc ∫ w in (0 : ℝ)..1, coordErr W_tri 0 0 (vec3 u v w)
              ≤ ∫ _ in (0 : ℝ)..1, u ^ 2 := by
                apply intervalIntegral.integral_mono_on zero_le_one
                · exact ((continuous_coordErr_x W_tri 0 0).comp
                    (continuous_vec3 continuous_const continuous_const continuous_id)).intervalIntegrable 0 1
                · exact continuous_const.intervalIntegrable 0 1
                · intro w hw
                  exact herr_le (vec3 u v w) (fun k => by fin_cases k <;> assumption)
            _ = u ^ 2 := by rw [intervalIntegral.integral_const]; norm_num
        · simp only [Fin.mk_one, one_ne_zero, ite_false, ite_true]
          calc ∫ w in (0 : ℝ)..1, coordErr W_tri 0 1 (vec3 u v w)
              ≤ ∫ _ in (0 : ℝ)..1, v ^ 2 := by
                apply intervalIntegral.integral_mono_on zero_le_one
                · exact ((continuous_coordErr_x W_tri 0 1).comp
                    (continuous_vec3 continuous_const continuous_const continuous_id)).intervalIntegrable 0 1
                · exact continuous_const.intervalIntegrable 0 1
                · intro w hw
                  exact herr_le (vec3 u v w) (fun k => by fin_cases k <;> assumption)
            _ = v ^ 2 := by rw [intervalIntegral.integral_const]; norm_num
        · simp only
          calc ∫ w in (0 : ℝ)..1, coordErr W_tri 0 2 (vec3 u v w)
              ≤ ∫ w in (0 : ℝ)..1, w ^ 2 := by
                apply intervalIntegral.integral_mono_on zero_le_one
                · exact ((continuous_coordErr_x W_tri 0 2).comp
                    (continuous_vec3 continuous_const continuous_const continuous_id)).intervalIntegrable 0 1
                · exact (continuous_pow 2).intervalIntegrable 0 1
                · intro w hw
                  exact herr_le (vec3 u v w) (fun k => by fin_cases k <;> assumption)
            _ = 1 / 3 := by rw [integral_pow]; norm_num
      have hc_uvw : Continuous (fun p : (ℝ × ℝ) × ℝ => coordErr W_tri 0 i (vec3 p.1.1 p.1.2 p.2)) :=
        (continuous_coordErr_x W_tri 0 i).comp
          (continuous_vec3 (continuous_fst.comp continuous_fst)
            (continuous_snd.comp continuous_fst) continuous_snd)
      have hi_w : Continuous (fun p : ℝ × ℝ => ∫ w in (0 : ℝ)..1, coordErr W_tri 0 i (vec3 p.1 p.2 w)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_uvw 0 1
      have hi_vw : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W_tri 0 i (vec3 u v w)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hi_w 0 1
      fin_cases i
      · calc ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W_tri 0 0 (vec3 u v w)
            ≤ ∫ u in (0 : ℝ)..1, u ^ 2 := by
              apply intervalIntegral.integral_mono_on zero_le_one (hi_vw.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1)
              intro u hu
              calc ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W_tri 0 0 (vec3 u v w)
                  ≤ ∫ _ in (0 : ℝ)..1, u ^ 2 := by
                    apply intervalIntegral.integral_mono_on zero_le_one
                      ((hi_w.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
                      (continuous_const.intervalIntegrable 0 1)
                    intro v hv; simpa using hi3 u hu v hv
                _ = u ^ 2 := by rw [intervalIntegral.integral_const]; norm_num
          _ = 1 / 3 := by rw [integral_pow]; norm_num
      · calc ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W_tri 0 1 (vec3 u v w)
            ≤ ∫ _ in (0 : ℝ)..1, (1 / 3 : ℝ) := by
              apply intervalIntegral.integral_mono_on zero_le_one (hi_vw.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
              intro u hu
              calc ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W_tri 0 1 (vec3 u v w)
                  ≤ ∫ v in (0 : ℝ)..1, v ^ 2 := by
                    apply intervalIntegral.integral_mono_on zero_le_one
                      ((hi_w.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
                      ((continuous_pow 2).intervalIntegrable 0 1)
                    intro v hv; simpa using hi3 u hu v hv
                _ = 1 / 3 := by rw [integral_pow]; norm_num
          _ = 1 / 3 := by rw [intervalIntegral.integral_const]; norm_num
      · calc ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W_tri 0 2 (vec3 u v w)
            ≤ ∫ _ in (0 : ℝ)..1, (1 / 3 : ℝ) := by
              apply intervalIntegral.integral_mono_on zero_le_one (hi_vw.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
              intro u hu
              calc ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W_tri 0 2 (vec3 u v w)
                  ≤ ∫ _ in (0 : ℝ)..1, (1 / 3 : ℝ) := by
                    apply intervalIntegral.integral_mono_on zero_le_one
                      ((hi_w.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
                      (continuous_const.intervalIntegrable 0 1)
                    intro v hv; simpa using hi3 u hu v hv
                _ = 1 / 3 := by rw [intervalIntegral.integral_const]; norm_num
          _ = 1 / 3 := by rw [intervalIntegral.integral_const]; norm_num
    -- Now bound 1-active and 2-active terms for each i ∈ {0, 1, 2}
    have hdiag_val : diagInt (4 / 5) 0 = 1 / 75 := by rw [diagInt_zero_bias _ (by norm_num)]; norm_num
    have hcross_val : crossInt (-2 / 5) 0 = 0 := by
      unfold crossInt
      have hc : ∫ u in (0 : ℝ)..1, relu (-2 / 5 * u + 0) ^ 2 = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr; intro u hu; rw [Set.uIcc_of_le zero_le_one] at hu; dsimp only
        rw [relu_eq_zero_of_nonpos (by linarith [hu.1])]; ring
      rw [hc, intervalIntegral.integral_zero]
    have h2_le : ∀ (f2 : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => f2 p.1 p.2) →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, f2 u v ≤ u ^ 2) →
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f2 u v) ≤ 1 / 3 := by
      intro f2 hf2 hle
      have hi : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..1, f2 u v) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf2 0 1
      calc ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f2 u v
          ≤ ∫ u in (0 : ℝ)..1, u ^ 2 := by
            apply intervalIntegral.integral_mono_on zero_le_one (hi.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1)
            intro u hu
            calc ∫ v in (0 : ℝ)..1, f2 u v
                ≤ ∫ _ in (0 : ℝ)..1, u ^ 2 := by
                  apply intervalIntegral.integral_mono_on zero_le_one
                    ((hf2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
                    (continuous_const.intervalIntegrable 0 1)
                  intro v hv; exact hle u hu v hv
              _ = u ^ 2 := by rw [intervalIntegral.integral_const]; norm_num
        _ = 1 / 3 := by rw [integral_pow]; norm_num
    have h2_le_v : ∀ (f2 : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => f2 p.1 p.2) →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, f2 u v ≤ v ^ 2) →
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f2 u v) ≤ 1 / 3 := by
      intro f2 hf2 hle
      have hi : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..1, f2 u v) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf2 0 1
      calc ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f2 u v
          ≤ ∫ _ in (0 : ℝ)..1, (1 / 3 : ℝ) := by
            apply intervalIntegral.integral_mono_on zero_le_one (hi.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
            intro u hu
            calc ∫ v in (0 : ℝ)..1, f2 u v
                ≤ ∫ v in (0 : ℝ)..1, v ^ 2 := by
                  apply intervalIntegral.integral_mono_on zero_le_one
                    ((hf2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
                    ((continuous_pow 2).intervalIntegrable 0 1)
                  intro v hv; exact hle u hu v hv
              _ = 1 / 3 := by rw [integral_pow]; norm_num
        _ = 1 / 3 := by rw [intervalIntegral.integral_const]; norm_num
    have h2_zero : ∀ (f2 : ℝ → ℝ → ℝ),
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, f2 u v = 0) →
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f2 u v) = 0 := by
      intro f2 h0
      have hi : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f2 u v) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr; intro u hu; rw [Set.uIcc_of_le zero_le_one] at hu; dsimp only
        have : (∫ v in (0 : ℝ)..1, f2 u v) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr; intro v hv; rw [Set.uIcc_of_le zero_le_one] at hv
          exact h0 u hu v hv
        rw [this, intervalIntegral.integral_zero]
      rw [hi, intervalIntegral.integral_zero]
    have p1 : 0 ≤ S ^ 2 * q := by positivity
    have p2 : 0 ≤ S * q ^ 2 := by positivity
    have p3 : 0 ≤ q ^ 3 := by positivity
    rw [herr0]
    match i with
    | ⟨0, _⟩ =>
      have e1 : ∫ u in (0 : ℝ)..1, coordErr W_tri 0 ⟨0, by omega⟩ (vec3 u 0 0) = 1 / 75 := by
        refine Eq.trans ?_ hdiag_val; unfold diagInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
        simp [Fin.sum_univ_three, gram_W_tri, vec3_0, vec3_1, vec3_2]
      have e2 : ∫ u in (0 : ℝ)..1, coordErr W_tri 0 ⟨0, by omega⟩ (vec3 0 u 0) = 0 := by
        refine Eq.trans ?_ hcross_val; unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
        simp [Fin.sum_univ_three, gram_W_tri, vec3_0, vec3_1, vec3_2]
      have e3 : ∫ u in (0 : ℝ)..1, coordErr W_tri 0 ⟨0, by omega⟩ (vec3 0 0 u) = 0 := by
        refine Eq.trans ?_ hcross_val; unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
        simp [Fin.sum_univ_three, gram_W_tri, vec3_0, vec3_1, vec3_2]
      have e4 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W_tri 0 ⟨0, by omega⟩ (vec3 u v 0)) ≤ 1 / 3 :=
        h2_le _ ((continuous_coordErr_x W_tri 0 ⟨0, by omega⟩).comp (continuous_vec3 continuous_fst continuous_snd continuous_const))
          (fun u hu v hv => herr_le (vec3 u v 0) (fun k => by fin_cases k; exact hu; exact hv; exact ⟨le_rfl, zero_le_one⟩))
      have e5 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W_tri 0 ⟨0, by omega⟩ (vec3 u 0 v)) ≤ 1 / 3 :=
        h2_le _ ((continuous_coordErr_x W_tri 0 ⟨0, by omega⟩).comp (continuous_vec3 continuous_fst continuous_const continuous_snd))
          (fun u hu v hv => herr_le (vec3 u 0 v) (fun k => by fin_cases k; exact hu; exact ⟨le_rfl, zero_le_one⟩; exact hv))
      have e6 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W_tri 0 ⟨0, by omega⟩ (vec3 0 u v)) = 0 :=
        h2_zero _ (fun u hu v hv => by
          have hle := herr_le (vec3 0 u v) (fun k => by fin_cases k; exact ⟨le_rfl, zero_le_one⟩; exact hu; exact hv)
          have h0 : (vec3 (0 : ℝ) u v ⟨0, by omega⟩) ^ 2 = 0 := by change (0 : ℝ) ^ 2 = 0; ring
          have hnn : 0 ≤ coordErr W_tri 0 ⟨0, by omega⟩ (vec3 0 u v) := sq_nonneg _
          linarith)
      rw [e1, e2, e3, e6]; nlinarith
    | ⟨1, _⟩ =>
      have e1 : ∫ u in (0 : ℝ)..1, coordErr W_tri 0 ⟨1, by omega⟩ (vec3 u 0 0) = 0 := by
        refine Eq.trans ?_ hcross_val; unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
        simp [Fin.sum_univ_three, gram_W_tri, vec3_0, vec3_1, vec3_2]
      have e2 : ∫ u in (0 : ℝ)..1, coordErr W_tri 0 ⟨1, by omega⟩ (vec3 0 u 0) = 1 / 75 := by
        refine Eq.trans ?_ hdiag_val; unfold diagInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
        simp [Fin.sum_univ_three, gram_W_tri, vec3_0, vec3_1, vec3_2]
      have e3 : ∫ u in (0 : ℝ)..1, coordErr W_tri 0 ⟨1, by omega⟩ (vec3 0 0 u) = 0 := by
        refine Eq.trans ?_ hcross_val; unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
        simp [Fin.sum_univ_three, gram_W_tri, vec3_0, vec3_1, vec3_2]
      have e4 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W_tri 0 ⟨1, by omega⟩ (vec3 u v 0)) ≤ 1 / 3 :=
        h2_le_v _ ((continuous_coordErr_x W_tri 0 ⟨1, by omega⟩).comp (continuous_vec3 continuous_fst continuous_snd continuous_const))
          (fun u hu v hv => herr_le (vec3 u v 0) (fun k => by fin_cases k; exact hu; exact hv; exact ⟨le_rfl, zero_le_one⟩))
      have e5 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W_tri 0 ⟨1, by omega⟩ (vec3 u 0 v)) = 0 :=
        h2_zero _ (fun u hu v hv => by
          have hle := herr_le (vec3 u 0 v) (fun k => by fin_cases k; exact hu; exact ⟨le_rfl, zero_le_one⟩; exact hv)
          have h0 : (vec3 u (0 : ℝ) v ⟨1, by omega⟩) ^ 2 = 0 := by change (0 : ℝ) ^ 2 = 0; ring
          have hnn : 0 ≤ coordErr W_tri 0 ⟨1, by omega⟩ (vec3 u 0 v) := sq_nonneg _
          linarith)
      have e6 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W_tri 0 ⟨1, by omega⟩ (vec3 0 u v)) ≤ 1 / 3 :=
        h2_le _ ((continuous_coordErr_x W_tri 0 ⟨1, by omega⟩).comp (continuous_vec3 continuous_const continuous_fst continuous_snd))
          (fun u hu v hv => herr_le (vec3 0 u v) (fun k => by fin_cases k; exact ⟨le_rfl, zero_le_one⟩; exact hu; exact hv))
      rw [e1, e2, e3, e5]; nlinarith
    | ⟨2, _⟩ =>
      have e1 : ∫ u in (0 : ℝ)..1, coordErr W_tri 0 ⟨2, by omega⟩ (vec3 u 0 0) = 0 := by
        refine Eq.trans ?_ hcross_val; unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
        simp [Fin.sum_univ_three, gram_W_tri, vec3_0, vec3_1, vec3_2]
      have e2 : ∫ u in (0 : ℝ)..1, coordErr W_tri 0 ⟨2, by omega⟩ (vec3 0 u 0) = 0 := by
        refine Eq.trans ?_ hcross_val; unfold crossInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
        simp [Fin.sum_univ_three, gram_W_tri, vec3_0, vec3_1, vec3_2]
      have e3 : ∫ u in (0 : ℝ)..1, coordErr W_tri 0 ⟨2, by omega⟩ (vec3 0 0 u) = 1 / 75 := by
        refine Eq.trans ?_ hdiag_val; unfold diagInt coordErr preact; apply intervalIntegral.integral_congr; intro u _
        simp [Fin.sum_univ_three, gram_W_tri, vec3_0, vec3_1, vec3_2]
      have e4 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W_tri 0 ⟨2, by omega⟩ (vec3 u v 0)) = 0 :=
        h2_zero _ (fun u hu v hv => by
          have hle := herr_le (vec3 u v 0) (fun k => by fin_cases k; exact hu; exact hv; exact ⟨le_rfl, zero_le_one⟩)
          have h0 : (vec3 u v (0 : ℝ) ⟨2, by omega⟩) ^ 2 = 0 := by change (0 : ℝ) ^ 2 = 0; ring
          have hnn : 0 ≤ coordErr W_tri 0 ⟨2, by omega⟩ (vec3 u v 0) := sq_nonneg _
          linarith)
      have e5 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W_tri 0 ⟨2, by omega⟩ (vec3 u 0 v)) ≤ 1 / 3 :=
        h2_le_v _ ((continuous_coordErr_x W_tri 0 ⟨2, by omega⟩).comp (continuous_vec3 continuous_fst continuous_const continuous_snd))
          (fun u hu v hv => herr_le (vec3 u 0 v) (fun k => by fin_cases k; exact hu; exact ⟨le_rfl, zero_le_one⟩; exact hv))
      have e6 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W_tri 0 ⟨2, by omega⟩ (vec3 0 u v)) ≤ 1 / 3 :=
        h2_le_v _ ((continuous_coordErr_x W_tri 0 ⟨2, by omega⟩).comp (continuous_vec3 continuous_const continuous_fst continuous_snd))
          (fun u hu v hv => herr_le (vec3 0 u v) (fun k => by fin_cases k; exact ⟨le_rfl, zero_le_one⟩; exact hu; exact hv))
      rw [e1, e2, e3, e4]; nlinarith
  unfold objective toyLoss
  rw [Fin.sum_univ_three, interference_W_tri]
  have hS_sq : S ^ 2 ≤ 1 := by nlinarith
  have hS2q : S ^ 2 * q ≤ q := by nlinarith
  have hSq : 2 * S * q ^ 2 + q ^ 3 ≤ 2 * q ^ 2 := by
    have : 2 * S * q ^ 2 + q ^ 3 = (2 - q) * q ^ 2 := by dsimp only [q]; ring
    nlinarith [sq_nonneg q]
  linarith [hcoord 0, hcoord 1, hcoord 2]

/-- Clipped 0/1-active coordinate lower bound: for any `a ≥ 0` and `b : ℝ`,
`S^3 (ReLU b)^2 + S^2 q diagInt(a, b) ≥ q (1/3 - q) (1 - min(a, 1))^2`. -/
lemma clipped_zero_diag_bound {S a b : ℝ} (hS9 : (9 : ℝ) / 10 ≤ S) (hS1 : S ≤ 1) (ha : 0 ≤ a) :
    let q := 1 - S
    let at_ := min a 1
    q * (1 / 3 - q) * (1 - at_) ^ 2 ≤ S ^ 3 * (relu b) ^ 2 + S ^ 2 * q * diagInt a b := by
  intro q at_
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 / 10 := by linarith
  have hS0 : 0 ≤ S := by linarith
  rcases le_or_gt a 1 with ha1 | ha1
  · have hat : at_ = a := min_eq_left ha1
    rw [hat]
    have hcoeff : q * (1 / 3 - q) ≤ S ^ 2 * q * (1 / 3 - q / 4) := by
      have hsub : S ^ 2 * (1 / 3 - q / 4) - (1 / 3 - q) = q * (1 / 12 + q * (5 / 6 - q / 4)) := by
        have hS : S = 1 - q := by dsimp only [q]; ring
        rw [hS]; ring
      have h56 : 0 ≤ 5 / 6 - q / 4 := by linarith
      have hnn : 0 ≤ q * (1 / 12 + q * (5 / 6 - q / 4)) := by positivity
      have hle : 1 / 3 - q ≤ S ^ 2 * (1 / 3 - q / 4) := by linarith
      calc q * (1 / 3 - q) ≤ q * (S ^ 2 * (1 / 3 - q / 4)) := mul_le_mul_of_nonneg_left hle hq0
        _ = S ^ 2 * q * (1 / 3 - q / 4) := by ring
    rcases le_or_gt b 0 with hb | hb
    · have hd := diagInt_ge_of_le_one ha ha1 hb
      have hnn1 : 0 ≤ S ^ 3 * (relu b) ^ 2 := by positivity
      have hS2q : 0 ≤ S ^ 2 * q := by positivity
      have h1 : S ^ 2 * q * ((1 - a) ^ 2 / 3) ≤ S ^ 2 * q * diagInt a b :=
        mul_le_mul_of_nonneg_left hd hS2q
      have h2 : q * (1 / 3 - q) * (1 - a) ^ 2 ≤ S ^ 2 * q * ((1 - a) ^ 2 / 3) := by
        have hle2 : S ^ 2 * q * (1 / 3 - q / 4) ≤ S ^ 2 * q * (1 / 3) := by
          have : 1 / 3 - q / 4 ≤ 1 / 3 := by linarith
          exact mul_le_mul_of_nonneg_left this hS2q
        have hle3 : q * (1 / 3 - q) ≤ S ^ 2 * q * (1 / 3) := le_trans hcoeff hle2
        have hmul := mul_le_mul_of_nonneg_right hle3 (sq_nonneg (1 - a))
        linarith
      linarith
    · rw [diagInt_of_nonneg_bias ha (le_of_lt hb), relu_eq_self_of_nonneg (le_of_lt hb)]
      have hsq : S ^ 3 * b ^ 2 + S ^ 2 * q * ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) -
          S ^ 2 * q * (1 / 3 - q / 4) * (1 - a) ^ 2 =
          S ^ 2 * (b - q * (1 - a) / 2) ^ 2 := by
        have hS : S + q = 1 := by dsimp only [q]; ring
        calc S ^ 3 * b ^ 2 + S ^ 2 * q * ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) -
              S ^ 2 * q * (1 / 3 - q / 4) * (1 - a) ^ 2
            = S ^ 2 * (S + q) * b ^ 2 - S ^ 2 * q * (1 - a) * b + S ^ 2 * q ^ 2 / 4 * (1 - a) ^ 2 := by ring
          _ = S ^ 2 * 1 * b ^ 2 - S ^ 2 * q * (1 - a) * b + S ^ 2 * q ^ 2 / 4 * (1 - a) ^ 2 := by rw [hS]
          _ = S ^ 2 * (b - q * (1 - a) / 2) ^ 2 := by ring
      have hnn : 0 ≤ S ^ 2 * (b - q * (1 - a) / 2) ^ 2 := by positivity
      nlinarith [sq_nonneg (1 - a)]
  · have hat : at_ = 1 := min_eq_right (le_of_lt ha1)
    rw [hat]
    have hnn1 : 0 ≤ S ^ 3 * (relu b) ^ 2 := by positivity
    have hnn2 : 0 ≤ diagInt a b := by
      unfold diagInt
      exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
    have hnn3 : 0 ≤ S ^ 2 * q * diagInt a b := by positivity
    nlinarith

/-- Exact `2 × 2` frame potential and traceless-excess identities for any 3 vectors in `ℝ^2`. -/
lemma frame_identity_three_two (W : Fin 3 → Fin 2 → ℝ) :
    let a0 := gram W 0 0
    let a1 := gram W 1 1
    let a2 := gram W 2 2
    let A := a0 + a1 + a2
    let m00 := W 0 0 ^ 2 + W 1 0 ^ 2 + W 2 0 ^ 2
    let m11 := W 0 1 ^ 2 + W 1 1 ^ 2 + W 2 1 ^ 2
    let m01 := W 0 0 * W 0 1 + W 1 0 * W 1 1 + W 2 0 * W 2 1
    let e00 := (m00 - m11) / 2
    let e01 := m01
    let E2 := 2 * (e00 ^ 2 + e01 ^ 2)
    interference W = A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + E2 := by
  dsimp only
  unfold interference gram dot
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.reduceEq, ite_true, ite_false]
  ring

/-- Exact 1-line pairwise inner-product identity in terms of the traceless Gram excess `E`:
`2 * (gram W i j)^2 = (a_k^2 - (a_i - a_j)^2) / 2 - 2 * (W_k^T E W_k) + ‖E‖_F^2`. -/
lemma pair_gram_sq_identity_three_two (W : Fin 3 → Fin 2 → ℝ) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let m00 := W 0 0 ^ 2 + W 1 0 ^ 2 + W 2 0 ^ 2
    let m11 := W 0 1 ^ 2 + W 1 1 ^ 2 + W 2 1 ^ 2
    let m01 := W 0 0 * W 0 1 + W 1 0 * W 1 1 + W 2 0 * W 2 1
    let e00 := (m00 - m11) / 2
    let e01 := m01
    let E2 := 2 * (e00 ^ 2 + e01 ^ 2)
    let quad := e00 * (W k 0 ^ 2 - W k 1 ^ 2) + 2 * e01 * (W k 0 * W k 1)
    2 * (gram W i j) ^ 2 =
      ((gram W k k) ^ 2 - (gram W i i - gram W j j) ^ 2) / 2 - 2 * quad + E2 := by
  dsimp only
  unfold gram dot
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
  have hij' : i ≠ j := fun h => hij (Fin.ext h)
  have hik' : i ≠ k := fun h => hik (Fin.ext h)
  have hjk' : j ≠ k := fun h => hjk (Fin.ext h)
  have h0 : ∀ h : 0 < 3, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
  have h1 : ∀ h : 1 < 3, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
  have h2 : ∀ h : 2 < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    (try omega) <;>
    (simp only [Fin.sum_univ_two, h0, h1, h2]; ring)

/-- Cauchy-Schwarz bound for a traceless self-adjoint `2 × 2` quadratic form:
`(e00 * (v0^2 - v1^2) + 2 * e01 * v0 * v1)^2 ≤ (e00^2 + e01^2) * (v0^2 + v1^2)^2`. -/
lemma traceless_quad_sq_le (e00 e01 v0 v1 : ℝ) :
    (e00 * (v0 ^ 2 - v1 ^ 2) + 2 * e01 * (v0 * v1)) ^ 2 ≤
      (e00 ^ 2 + e01 ^ 2) * (v0 ^ 2 + v1 ^ 2) ^ 2 := by
  have h : (e00 ^ 2 + e01 ^ 2) * (v0 ^ 2 + v1 ^ 2) ^ 2 -
      (e00 * (v0 ^ 2 - v1 ^ 2) + 2 * e01 * (v0 * v1)) ^ 2 =
      (e01 * (v0 ^ 2 - v1 ^ 2) - 2 * e00 * (v0 * v1)) ^ 2 := by ring
  nlinarith [sq_nonneg (e01 * (v0 ^ 2 - v1 ^ 2) - 2 * e00 * (v0 * v1))]

/-- Clipped dictionary `clipDict W`: rescales any column with `‖W_i‖^2 > 1` to unit norm,
preserving `coherence` while making `gram (clipDict W) i i = min (gram W i i) 1` and
`interference (clipDict W) ≤ interference W`. -/
noncomputable def clipScale {m n : ℕ} (W : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  if gram W i i ≤ 1 then 1 else 1 / Real.sqrt (gram W i i)

noncomputable def clipDict {m n : ℕ} (W : Fin m → Fin n → ℝ) (i : Fin m) (k : Fin n) : ℝ :=
  clipScale W i * W i k

lemma clipScale_pos {m n : ℕ} (W : Fin m → Fin n → ℝ) (i : Fin m) :
    0 < clipScale W i := by
  unfold clipScale
  split_ifs with h
  · norm_num
  · have hgt : 1 < gram W i i := lt_of_not_ge h
    exact div_pos one_pos (Real.sqrt_pos.mpr (by linarith))

lemma clipScale_le_one {m n : ℕ} (W : Fin m → Fin n → ℝ) (i : Fin m) :
    clipScale W i ≤ 1 := by
  unfold clipScale
  split_ifs with h
  · exact le_rfl
  · have hgt : 1 < gram W i i := lt_of_not_ge h
    have hsq : 1 ≤ Real.sqrt (gram W i i) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_of_lt hgt)
    exact (div_le_one (by linarith)).mpr hsq

lemma gram_clipDict {m n : ℕ} (W : Fin m → Fin n → ℝ) (i j : Fin m) :
    gram (clipDict W) i j = clipScale W i * clipScale W j * gram W i j := by
  unfold gram dot clipDict
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma gram_clipDict_diag {m n : ℕ} (W : Fin m → Fin n → ℝ) (i : Fin m) :
    gram (clipDict W) i i = min (gram W i i) 1 := by
  rw [gram_clipDict]
  unfold clipScale
  split_ifs with h
  · rw [min_eq_left h]; ring
  · have hgt : 1 < gram W i i := lt_of_not_ge h
    rw [min_eq_right (le_of_lt hgt)]
    have hsq : Real.sqrt (gram W i i) * Real.sqrt (gram W i i) = gram W i i :=
      Real.mul_self_sqrt (by linarith)
    have hne : Real.sqrt (gram W i i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    field_simp
    linarith

lemma interference_clipDict_le {m n : ℕ} (W : Fin m → Fin n → ℝ) :
    interference (clipDict W) ≤ interference W := by
  unfold interference
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  split_ifs
  · exact le_rfl
  · rw [gram_clipDict]
    have hci0 : 0 ≤ clipScale W i := le_of_lt (clipScale_pos W i)
    have hcj0 : 0 ≤ clipScale W j := le_of_lt (clipScale_pos W j)
    have hci1 : clipScale W i ≤ 1 := clipScale_le_one W i
    have hcj1 : clipScale W j ≤ 1 := clipScale_le_one W j
    have hprod1 : clipScale W i * clipScale W j ≤ 1 := mul_le_one₀ hci1 hcj0 hcj1
    have hprod0 : 0 ≤ clipScale W i * clipScale W j := mul_nonneg hci0 hcj0
    have hprod : (clipScale W i * clipScale W j) ^ 2 ≤ 1 := by nlinarith only [hprod0, hprod1]
    have hEq : (clipScale W i * clipScale W j * gram W i j) ^ 2 =
        (clipScale W i * clipScale W j) ^ 2 * (gram W i j) ^ 2 := by ring
    rw [hEq]
    nlinarith only [hprod, sq_nonneg (gram W i j)]

lemma vecNorm_clipDict {m n : ℕ} (W : Fin m → Fin n → ℝ) (i : Fin m) :
    vecNorm (clipDict W i) = clipScale W i * vecNorm (W i) := by
  unfold vecNorm sqNorm
  have h1 : dot (clipDict W i) (clipDict W i) = (clipScale W i) ^ 2 * dot (W i) (W i) := by
    change gram (clipDict W) i i = (clipScale W i) ^ 2 * gram W i i
    rw [gram_clipDict]; ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (clipScale_pos W i))]

lemma pairCorr_clipDict {m n : ℕ} (W : Fin m → Fin n → ℝ) (i j : Fin m) :
    pairCorr (clipDict W) i j = pairCorr W i j := by
  unfold pairCorr
  have hci : 0 < clipScale W i := clipScale_pos W i
  have hcj : 0 < clipScale W j := clipScale_pos W j
  have hsi : sqNorm (clipDict W i) = (clipScale W i) ^ 2 * sqNorm (W i) := by
    change gram (clipDict W) i i = (clipScale W i) ^ 2 * gram W i i
    rw [gram_clipDict]; ring
  have hsj : sqNorm (clipDict W j) = (clipScale W j) ^ 2 * sqNorm (W j) := by
    change gram (clipDict W) j j = (clipScale W j) ^ 2 * gram W j j
    rw [gram_clipDict]; ring
  have hni : sqNorm (clipDict W i) ≠ 0 ↔ sqNorm (W i) ≠ 0 := by
    rw [hsi]; simp [ne_of_gt hci]
  have hnj : sqNorm (clipDict W j) ≠ 0 ↔ sqNorm (W j) ≠ 0 := by
    rw [hsj]; simp [ne_of_gt hcj]
  have hiff : (i ≠ j ∧ sqNorm (clipDict W i) ≠ 0 ∧ sqNorm (clipDict W j) ≠ 0) ↔
      (i ≠ j ∧ sqNorm (W i) ≠ 0 ∧ sqNorm (W j) ≠ 0) := by
    rw [hni, hnj]
  by_cases h : i ≠ j ∧ sqNorm (W i) ≠ 0 ∧ sqNorm (W j) ≠ 0
  · rw [if_pos (hiff.mpr h), if_pos h]
    rw [gram_clipDict, vecNorm_clipDict, vecNorm_clipDict, abs_mul, abs_mul,
      abs_of_pos hci, abs_of_pos hcj]
    have hci_ne : clipScale W i ≠ 0 := ne_of_gt hci
    have hcj_ne : clipScale W j ≠ 0 := ne_of_gt hcj
    have hsi_nn : 0 ≤ sqNorm (W i) := by unfold sqNorm dot; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hsj_nn : 0 ≤ sqNorm (W j) := by unfold sqNorm dot; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hsi_pos : 0 < sqNorm (W i) := lt_of_le_of_ne hsi_nn (Ne.symm h.2.1)
    have hsj_pos : 0 < sqNorm (W j) := lt_of_le_of_ne hsj_nn (Ne.symm h.2.2)
    have hwi_ne : vecNorm (W i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsi_pos)
    have hwj_ne : vecNorm (W j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsj_pos)
    field_simp
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]

lemma coherence_clipDict {m n : ℕ} [NeZero m] (W : Fin m → Fin n → ℝ) :
    coherence (clipDict W) = coherence W := by
  unfold coherence
  congr 1
  ext p
  exact pairCorr_clipDict W p.1 p.2

/-- Regularized minimizer theorem for `(3, 2)` at `λ = (1 - S) / 6` and `1 - S ∈ (0, 10⁻⁸]`:
every global minimizer satisfies `toyLoss < vS S` and `coherence W ≤ 51 / 100`. -/
theorem reg_min_bounds_three_two {S : ℝ} (hS0 : 1 - (1 : ℝ) / 10 ^ 8 ≤ S) (hS1 : S < 1)
    {W : Fin 3 → Fin 2 → ℝ} {b : Fin 3 → ℝ}
    (hmin : IsGlobalMin S ((1 - S) / 6) W b) :
    toyLoss S W b < vS S ∧ coherence W ≤ 51 / 100 := by
  set q := 1 - S
  have hq0 : 0 < q := by linarith
  have hq8 : q ≤ (1 : ℝ) / 10 ^ 8 := by linarith
  have hS9 : (9 : ℝ) / 10 ≤ S := by linarith
  have hS_le : S ≤ 1 := le_of_lt hS1
  have hS_nn : 0 ≤ S := by linarith
  have hobj_le : objective S (q / 6) W b ≤ q / 5 + 2 * q ^ 2 :=
    le_trans (hmin W_tri 0) (objective_W_tri_le hS_nn hS_le)
  have hR_nn : 0 ≤ interference W := by
    unfold interference
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
  have hloss_lt : toyLoss S W b < vS S := by
    have h1 : toyLoss S W b ≤ objective S (q / 6) W b := by
      unfold objective; nlinarith
    have hv : vS S = q / 3 - q ^ 2 / 4 := by unfold vS; dsimp only [q]; ring
    rw [hv]
    nlinarith
  refine ⟨hloss_lt, ?_⟩
  rw [← coherence_clipDict W]
  set Wt := clipDict W
  set a0 := gram Wt 0 0
  set a1 := gram Wt 1 1
  set a2 := gram Wt 2 2
  set A := a0 + a1 + a2
  set m00 := Wt 0 0 ^ 2 + Wt 1 0 ^ 2 + Wt 2 0 ^ 2
  set m11 := Wt 0 1 ^ 2 + Wt 1 1 ^ 2 + Wt 2 1 ^ 2
  set m01 := Wt 0 0 * Wt 0 1 + Wt 1 0 * Wt 1 1 + Wt 2 0 * Wt 2 1
  set e00 := (m00 - m11) / 2
  set e01 := m01
  set E2 := 2 * (e00 ^ 2 + e01 ^ 2)
  have ha_ge : ∀ i : Fin 3, 0 ≤ gram W i i := fun i => by
    unfold gram dot; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have ha_eq : ∀ i : Fin 3, gram Wt i i = min (gram W i i) 1 := gram_clipDict_diag W
  have ha_in : ∀ i : Fin 3, 0 ≤ gram Wt i i ∧ gram Wt i i ≤ 1 := fun i => by
    rw [ha_eq i]; exact ⟨le_min (ha_ge i) zero_le_one, min_le_right _ _⟩
  have hL_ge : q * (1 / 3 - q) * ((1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2) ≤ toyLoss S W b := by
    unfold toyLoss
    rw [Fin.sum_univ_three]
    have h0 := le_trans (clipped_zero_diag_bound hS9 hS_le (ha_ge 0) (b := b 0))
      (coordLoss_ge_zero_and_diag hS_nn hS_le W b 0)
    have h1 := le_trans (clipped_zero_diag_bound hS9 hS_le (ha_ge 1) (b := b 1))
      (coordLoss_ge_zero_and_diag hS_nn hS_le W b 1)
    have h2 := le_trans (clipped_zero_diag_bound hS9 hS_le (ha_ge 2) (b := b 2))
      (coordLoss_ge_zero_and_diag hS_nn hS_le W b 2)
    rw [← ha_eq 0] at h0; rw [← ha_eq 1] at h1; rw [← ha_eq 2] at h2
    linarith
  have hR_ge : A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + E2 ≤ interference W := by
    calc A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + E2
        = interference Wt := (frame_identity_three_two Wt).symm
      _ ≤ interference W := interference_clipDict_le W
  have hsum_sq_le : (1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2 ≤ 3 := by
    have h0 := ha_in 0; have h1 := ha_in 1; have h2 := ha_in 2
    nlinarith only [h0, h1, h2]
  have hSOS_q : q * ((5 / 36) * (A - 12 / 5) ^ 2 +
      (1 / 6) * ((a0 - A / 3) ^ 2 + (a1 - A / 3) ^ 2 + (a2 - A / 3) ^ 2) +
      (1 / 6) * E2) ≤ 5 * q ^ 2 := by
    have hid : (1 / 3) * ((1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2) +
        (1 / 6) * (A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + E2) =
        1 / 5 + (5 / 36) * (A - 12 / 5) ^ 2 +
        (1 / 6) * ((a0 - A / 3) ^ 2 + (a1 - A / 3) ^ 2 + (a2 - A / 3) ^ 2) +
        (1 / 6) * E2 := by dsimp only [A]; ring
    have hobj_ge : q * (1 / 3 - q) * ((1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2) +
        (q / 6) * (A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + E2) ≤ q / 5 + 2 * q ^ 2 := by
      unfold objective at hobj_le
      have hR_mul : (q / 6) * (A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + E2) ≤ (q / 6) * interference W :=
        mul_le_mul_of_nonneg_left hR_ge (by linarith)
      linarith
    have hq2_le : q ^ 2 * ((1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2) ≤ 3 * q ^ 2 := by
      calc q ^ 2 * ((1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2)
          ≤ q ^ 2 * 3 := mul_le_mul_of_nonneg_left hsum_sq_le (sq_nonneg q)
        _ = 3 * q ^ 2 := by ring
    have hexpand : q * ((1 / 3) * ((1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2) +
        (1 / 6) * (A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + E2)) =
        q * (1 / 3 - q) * ((1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2) +
        (q / 6) * (A ^ 2 / 2 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + E2) +
        q ^ 2 * ((1 - a0) ^ 2 + (1 - a1) ^ 2 + (1 - a2) ^ 2) := by ring
    rw [hid] at hexpand
    linarith
  have hSOS : (5 / 36) * (A - 12 / 5) ^ 2 +
      (1 / 6) * ((a0 - A / 3) ^ 2 + (a1 - A / 3) ^ 2 + (a2 - A / 3) ^ 2) +
      (1 / 6) * E2 ≤ 5 * q := by
    have h5q : q * ((5 / 36) * (A - 12 / 5) ^ 2 +
        (1 / 6) * ((a0 - A / 3) ^ 2 + (a1 - A / 3) ^ 2 + (a2 - A / 3) ^ 2) +
        (1 / 6) * E2) ≤ q * (5 * q) := by linarith
    exact le_of_mul_le_mul_left h5q hq0
  have hE2_nn : 0 ≤ E2 := by dsimp only [E2]; positivity
  have hA_sq : (A - 12 / 5) ^ 2 ≤ 36 * q := by
    linarith [sq_nonneg (a0 - A / 3), sq_nonneg (a1 - A / 3), sq_nonneg (a2 - A / 3)]
  have hE2_le : E2 ≤ 30 * q := by
    linarith [sq_nonneg (A - 12 / 5), sq_nonneg (a0 - A / 3), sq_nonneg (a1 - A / 3), sq_nonneg (a2 - A / 3)]
  have hd0_sq : (a0 - A / 3) ^ 2 ≤ 30 * q := by
    linarith [sq_nonneg (A - 12 / 5), sq_nonneg (a1 - A / 3), sq_nonneg (a2 - A / 3)]
  have hd1_sq : (a1 - A / 3) ^ 2 ≤ 30 * q := by
    linarith [sq_nonneg (A - 12 / 5), sq_nonneg (a0 - A / 3), sq_nonneg (a2 - A / 3)]
  have hd2_sq : (a2 - A / 3) ^ 2 ≤ 30 * q := by
    linarith [sq_nonneg (A - 12 / 5), sq_nonneg (a0 - A / 3), sq_nonneg (a1 - A / 3)]
  have hA_abs : |A - 12 / 5| ≤ 6 / 10000 := by
    rw [abs_le]; constructor <;> nlinarith only [hA_sq, hq8]
  have ha_bounds : ∀ i : Fin 3, (799 : ℝ) / 1000 ≤ gram Wt i i ∧ gram Wt i i ≤ 801 / 1000 := by
    intro i
    have hdi : (gram Wt i i - A / 3) ^ 2 ≤ 30 * q := by fin_cases i; exact hd0_sq; exact hd1_sq; exact hd2_sq
    have hdi_abs : |gram Wt i i - A / 3| ≤ 6 / 10000 := by rw [abs_le]; constructor <;> nlinarith only [hdi, hq8]
    rw [abs_le] at hA_abs hdi_abs
    constructor <;> linarith
  -- Bound every pairwise correlation of Wt by 51/100
  have hpair : ∀ i j : Fin 3, pairCorr Wt i j ≤ 51 / 100 := by
    intro i j
    by_cases hij : i = j
    · unfold pairCorr; simp [hij]; norm_num
    · have hk_ex : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
        fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij)
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
      rcases hk_ex with ⟨k, hik, hjk⟩
      have hid := pair_gram_sq_identity_three_two Wt i j k hij hik hjk
      set quad := e00 * (Wt k 0 ^ 2 - Wt k 1 ^ 2) + 2 * e01 * (Wt k 0 * Wt k 1)
      have hq_sq : quad ^ 2 ≤ (e00 ^ 2 + e01 ^ 2) * (gram Wt k k) ^ 2 := by
        have hwk : Wt k 0 ^ 2 + Wt k 1 ^ 2 = gram Wt k k := by
          unfold gram dot; simp [Fin.sum_univ_two]; ring
        rw [← hwk]
        exact traceless_quad_sq_le e00 e01 (Wt k 0) (Wt k 1)
      have hgk_pos : 0 < gram Wt k k := by linarith [(ha_bounds k).1]
      have hquad_lin : -2 * quad ≤ (1 / 100) * (gram Wt k k) ^ 2 + 50 * E2 := by
        have hsq : 0 ≤ (gram Wt k k ^ 2 / 10 + 10 * quad) ^ 2 := sq_nonneg _
        have hE2_eq : E2 = 2 * (e00 ^ 2 + e01 ^ 2) := rfl
        have hmul : (-2 * quad) * (gram Wt k k) ^ 2 ≤
            ((1 / 100) * (gram Wt k k) ^ 2 + 50 * E2) * (gram Wt k k) ^ 2 := by
          nlinarith only [hsq, hq_sq, hE2_eq]
        exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hgk_pos)
      have h2g : 2 * (gram Wt i j) ^ 2 ≤ (51 / 100) * (gram Wt k k) ^ 2 + 51 * E2 := by
        have hid' : 2 * (gram Wt i j) ^ 2 =
            ((gram Wt k k) ^ 2 - (gram Wt i i - gram Wt j j) ^ 2) / 2 - 2 * quad + E2 := hid
        linarith [hid', hquad_lin, sq_nonneg (gram Wt i i - gram Wt j j)]
      have hgi := ha_bounds i
      have hgj := ha_bounds j
      have hgk := ha_bounds k
      have hgram_sq : (gram Wt i j) ^ 2 ≤ (51 / 100) ^ 2 * (gram Wt i i * gram Wt j j) := by
        nlinarith only [h2g, hgi, hgj, hgk, hE2_le, hq8]
      have hsi_pos : 0 < sqNorm (Wt i) := by change 0 < gram Wt i i; linarith [hgi.1]
      have hsj_pos : 0 < sqNorm (Wt j) := by change 0 < gram Wt j j; linarith [hgj.1]
      have hni_pos : 0 < vecNorm (Wt i) := Real.sqrt_pos.mpr hsi_pos
      have hnj_pos : 0 < vecNorm (Wt j) := Real.sqrt_pos.mpr hsj_pos
      unfold pairCorr
      rw [if_pos ⟨hij, ne_of_gt hsi_pos, ne_of_gt hsj_pos⟩]
      rw [div_le_iff₀ (mul_pos hni_pos hnj_pos)]
      have hsq_rhs : ((51 / 100) * (vecNorm (Wt i) * vecNorm (Wt j))) ^ 2 =
          (51 / 100) ^ 2 * (gram Wt i i * gram Wt j j) := by
        have hi2 : vecNorm (Wt i) ^ 2 = gram Wt i i := Real.sq_sqrt (le_of_lt hsi_pos)
        have hj2 : vecNorm (Wt j) ^ 2 = gram Wt j j := Real.sq_sqrt (le_of_lt hsj_pos)
        calc ((51 / 100) * (vecNorm (Wt i) * vecNorm (Wt j))) ^ 2
            = (51 / 100) ^ 2 * (vecNorm (Wt i) ^ 2 * vecNorm (Wt j) ^ 2) := by ring
          _ = (51 / 100) ^ 2 * (gram Wt i i * gram Wt j j) := by rw [hi2, hj2]
      have hnn_rhs : 0 ≤ (51 / 100) * (vecNorm (Wt i) * vecNorm (Wt j)) := by positivity
      have habs_sq : |gram Wt i j| ^ 2 = (gram Wt i j) ^ 2 := sq_abs _
      nlinarith only [hgram_sq, hsq_rhs, hnn_rhs, habs_sq, abs_nonneg (gram Wt i j)]
  unfold coherence
  exact Finset.sup'_le _ _ (fun p _ => hpair p.1 p.2)

/-! ## 6. Unregularized Analysis for `(m, n) = (3, 2)`, `λ = 0` -/

lemma integral_swap_unit {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f u v) =
    (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, f u v) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hint : MeasureTheory.Integrable (Function.uncurry f)
      ((MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

lemma abs_relu_sub_relu_le (x y : ℝ) : |relu x - relu y| ≤ |x - y| := by
  unfold relu
  rw [abs_le]
  rcases le_or_gt x 0 with hx | hx <;> rcases le_or_gt y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left (le_of_lt hy)]
    constructor
    · have : -|x - y| ≤ x - y := neg_abs_le (x - y)
      linarith
    · have : 0 ≤ |x - y| := abs_nonneg _
      linarith
  · rw [max_eq_left (le_of_lt hx), max_eq_right hy]
    constructor
    · have : 0 ≤ |x - y| := abs_nonneg _
      linarith
    · have : x - y ≤ |x - y| := le_abs_self (x - y)
      linarith
  · rw [max_eq_left (le_of_lt hx), max_eq_left (le_of_lt hy)]
    exact ⟨neg_abs_le _, le_abs_self _⟩

/-- Antipodal-plus-orthogonal trial dictionary `W_ao3 = (e₁, -e₁, e₂) ∈ ℝ^{2 × 3}`. -/
def W_ao3 : Fin 3 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 1

lemma gram_W_ao3 (i j : Fin 3) :
    gram W_ao3 i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
      else 0 := by
  unfold gram dot
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [Fin.sum_univ_two, W_ao3]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [Fin.sum_univ_two, W_ao3]
  | ⟨0, _⟩, ⟨2, _⟩ => simp [Fin.sum_univ_two, W_ao3]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [Fin.sum_univ_two, W_ao3]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [Fin.sum_univ_two, W_ao3]
  | ⟨1, _⟩, ⟨2, _⟩ => simp [Fin.sum_univ_two, W_ao3]
  | ⟨2, _⟩, ⟨0, _⟩ => simp [Fin.sum_univ_two, W_ao3]
  | ⟨2, _⟩, ⟨1, _⟩ => simp [Fin.sum_univ_two, W_ao3]
  | ⟨2, _⟩, ⟨2, _⟩ => simp [Fin.sum_univ_two, W_ao3]

lemma toyLoss_W_ao3 {S : ℝ} : toyLoss S W_ao3 0 = (1 - S) ^ 2 / 3 := by
  set q := 1 - S
  have hzero_1 : ∀ (f : ℝ → ℝ), (∀ u ∈ Icc (0 : ℝ) 1, f u = 0) →
      ∫ u in (0 : ℝ)..1, f u = 0 := by
    intro f hf
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
      (fun u hu => by rw [Set.uIcc_of_le zero_le_one] at hu; exact hf u hu)]
    exact intervalIntegral.integral_zero
  have hzero_2 : ∀ (f : ℝ → ℝ → ℝ),
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, f u v = 0) →
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f u v = 0 := by
    intro f hf
    apply hzero_1; intro u hu; apply hzero_1; intro v hv; exact hf u hu v hv
  have hzero_3 : ∀ (f : ℝ → ℝ → ℝ → ℝ),
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, f u v w = 0) →
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f u v w = 0 := by
    intro f hf
    apply hzero_1; intro u hu; apply hzero_2; intro v hv w hw; exact hf u hu v hv w hw
  have hpair1 : ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (u - relu (u - v)) ^ 2 = 1 / 6 := by
    have h := pairMin_integral (γ := 1) zero_le_one le_rfl
    simp only [one_mul, one_pow] at h
    linarith
  have hpair1_sw : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (u - relu (u - v)) ^ 2 = 1 / 6 := by
    rw [integral_swap_unit (by unfold relu; fun_prop)]; exact hpair1
  have h0_eq : ∀ u v w : ℝ, coordErr W_ao3 0 0 (vec3 u v w) = (u - relu (u - v)) ^ 2 := by
    intro u v w; unfold coordErr preact
    simp [Fin.sum_univ_three, gram_W_ao3, vec3_0, vec3_1, sub_eq_add_neg]
  have h1_eq : ∀ u v w : ℝ, coordErr W_ao3 0 1 (vec3 u v w) = (v - relu (v - u)) ^ 2 := by
    intro u v w; unfold coordErr preact
    simp [Fin.sum_univ_three, gram_W_ao3, vec3_0, vec3_1]; ring_nf
  have h2_eq : ∀ u v w : ℝ, coordErr W_ao3 0 2 (vec3 u v w) = (w - relu w) ^ 2 := by
    intro u v w; unfold coordErr preact
    simp [gram_W_ao3, vec3_2]
  have hc0 : coordLoss S W_ao3 0 0 = q ^ 2 / 6 := by
    unfold coordLoss
    rw [expectD_three S (continuous_coordErr_x W_ao3 0 0)]
    simp only [h0_eq]
    have t0 : ((0 : ℝ) - relu (0 - 0)) ^ 2 = 0 := by rw [sub_self, relu_eq_zero_of_nonpos le_rfl]; ring
    have t1 : ∫ u in (0 : ℝ)..1, (u - relu (u - 0)) ^ 2 = 0 := hzero_1 _ (fun u hu => by
      rw [sub_zero, relu_eq_self_of_nonneg hu.1]; ring)
    have t2 : ∫ u in (0 : ℝ)..1, ((0 : ℝ) - relu (0 - u)) ^ 2 = 0 := hzero_1 _ (fun u hu => by
      rw [relu_eq_zero_of_nonpos (by linarith [hu.1])]; ring)
    have t5 : ∫ u in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, (u - relu (u - 0)) ^ 2 = 0 := hzero_2 _ (fun u hu _ _ => by
      rw [sub_zero, relu_eq_self_of_nonneg hu.1]; ring)
    have t6 : ∫ u in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, ((0 : ℝ) - relu (0 - u)) ^ 2 = 0 := hzero_2 _ (fun u hu _ _ => by
      rw [relu_eq_zero_of_nonpos (by linarith [hu.1])]; ring)
    have t7 : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, (u - relu (u - v)) ^ 2 = 1 / 6 := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      exact hpair1_sw
    rw [t0, t1, t2, intervalIntegral.integral_zero, hpair1_sw, t5, t6, t7]
    dsimp only [q]; ring
  have hc1 : coordLoss S W_ao3 0 1 = q ^ 2 / 6 := by
    unfold coordLoss
    rw [expectD_three S (continuous_coordErr_x W_ao3 0 1)]
    simp only [h1_eq]
    have t0 : ((0 : ℝ) - relu (0 - 0)) ^ 2 = 0 := by rw [sub_self, relu_eq_zero_of_nonpos le_rfl]; ring
    have t1 : ∫ u in (0 : ℝ)..1, ((0 : ℝ) - relu (0 - u)) ^ 2 = 0 := hzero_1 _ (fun u hu => by
      rw [relu_eq_zero_of_nonpos (by linarith [hu.1])]; ring)
    have t2 : ∫ u in (0 : ℝ)..1, (u - relu (u - 0)) ^ 2 = 0 := hzero_1 _ (fun u hu => by
      rw [sub_zero, relu_eq_self_of_nonneg hu.1]; ring)
    have t5 : ∫ u in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, ((0 : ℝ) - relu (0 - u)) ^ 2 = 0 := hzero_2 _ (fun u hu _ _ => by
      rw [relu_eq_zero_of_nonpos (by linarith [hu.1])]; ring)
    have t6 : ∫ u in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, (u - relu (u - 0)) ^ 2 = 0 := hzero_2 _ (fun u hu _ _ => by
      rw [sub_zero, relu_eq_self_of_nonneg hu.1]; ring)
    have t7 : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, (v - relu (v - u)) ^ 2 = 1 / 6 := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      exact hpair1
    rw [t0, t1, t2, intervalIntegral.integral_zero, hpair1, t5, t6, t7]
    dsimp only [q]; ring
  have hc2 : coordLoss S W_ao3 0 2 = 0 := by
    unfold coordLoss
    rw [expectD_three S (continuous_coordErr_x W_ao3 0 2)]
    simp only [h2_eq]
    have t0 : ((0 : ℝ) - relu 0) ^ 2 = 0 := by rw [relu_eq_zero_of_nonpos le_rfl]; ring
    have t3 : ∫ u in (0 : ℝ)..1, (u - relu u) ^ 2 = 0 := hzero_1 _ (fun u hu => by
      rw [relu_eq_self_of_nonneg hu.1]; ring)
    rw [t0, t3]
    simp only [intervalIntegral.integral_zero]
    ring
  unfold toyLoss
  rw [Fin.sum_univ_three, hc0, hc1, hc2]
  dsimp only [q]; ring

/-- Welch bound for 3 nonzero vectors in `ℝ^2`: `∑_{i, j} (pairCorr W i j)^2 ≥ 3 / 2`. -/
lemma welch_bound_three_two (W : Fin 3 → Fin 2 → ℝ)
    (hpos : ∀ i : Fin 3, 0 < gram W i i) :
    (3 : ℝ) / 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (pairCorr W i j) ^ 2 := by
  let U : Fin 3 → Fin 2 → ℝ := fun i k => (1 / vecNorm (W i)) * W i k
  have hni : ∀ i : Fin 3, 0 < vecNorm (W i) := fun i => Real.sqrt_pos.mpr (hpos i)
  have hgramU : ∀ i j : Fin 3, gram U i j = gram W i j / (vecNorm (W i) * vecNorm (W j)) := by
    intro i j; unfold U gram dot
    simp only [Fin.sum_univ_two]; ring
  have hdiagU : ∀ i : Fin 3, gram U i i = 1 := by
    intro i; rw [hgramU]
    have hsq : vecNorm (W i) * vecNorm (W i) = gram W i i := Real.mul_self_sqrt (le_of_lt (hpos i))
    rw [hsq, div_self (ne_of_gt (hpos i))]
  have hframe := frame_identity_three_two U
  dsimp only at hframe
  rw [hdiagU 0, hdiagU 1, hdiagU 2] at hframe
  have hR_ge : (3 : ℝ) / 2 ≤ interference U := by
    have hnn : 0 ≤ 2 * (((U 0 0 ^ 2 + U 1 0 ^ 2 + U 2 0 ^ 2 -
        (U 0 1 ^ 2 + U 1 1 ^ 2 + U 2 1 ^ 2)) / 2) ^ 2 +
        (U 0 0 * U 0 1 + U 1 0 * U 1 1 + U 2 0 * U 2 1) ^ 2) := by positivity
    linarith
  have hR_eq : interference U = ∑ i : Fin 3, ∑ j : Fin 3, (pairCorr W i j) ^ 2 := by
    unfold interference
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases hij : i = j
    · rw [if_pos hij]; unfold pairCorr; simp [hij]
    · rw [if_neg hij]
      unfold pairCorr
      rw [if_pos ⟨hij, ne_of_gt (hpos i), ne_of_gt (hpos j)⟩, hgramU i j]
      rw [div_pow, div_pow, sq_abs]
  linarith

/-- Perturbed 2-active lower bound: if `|a - 1| + |b| ≤ δ` and `γ ∈ [0, 1]`, then
`∫ v in 0..1, ∫ u in 0..1, (u - relu (a * u - γ * v + b))^2 ≥ γ^2 * (1/3 - γ/6) - δ * γ`. -/
lemma pair_integral_lower {a b γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hδ : |a - 1| + |b| ≤ δ) :
    γ ^ 2 * (1 / 3 - γ / 6) - δ * γ ≤
      ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (u - relu (a * u - γ * v + b)) ^ 2 := by
  have hpt : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (u - relu (u - γ * v)) ^ 2 - 2 * δ * γ * v ≤ (u - relu (a * u - γ * v + b)) ^ 2 := by
    intro v hv u hu
    set h0 := u - relu (u - γ * v)
    set h := u - relu (a * u - γ * v + b)
    have hh0_nn : 0 ≤ h0 := by
      dsimp only [h0, relu]
      have : max (u - γ * v) 0 ≤ u := max_le (by nlinarith [hγ0, hv.1]) hu.1
      linarith
    have hh0_le : h0 ≤ γ * v := by
      dsimp only [h0, relu]
      have : u - γ * v ≤ max (u - γ * v) 0 := le_max_left _ _
      linarith
    have hdiff_abs : |h - h0| ≤ δ := by
      have heq : h - h0 = relu (u - γ * v) - relu (a * u - γ * v + b) := by dsimp only [h, h0]; ring
      rw [heq]
      have h1 := abs_relu_sub_relu_le (u - γ * v) (a * u - γ * v + b)
      have h2 : |(u - γ * v) - (a * u - γ * v + b)| = |-(a - 1) * u - b| := by ring_nf
      have h3 : |-(a - 1) * u - b| ≤ |a - 1| * u + |b| := by
        calc |-(a - 1) * u - b| = |-(a - 1) * u + (-b)| := by ring_nf
          _ ≤ |-(a - 1) * u| + |-b| := abs_add_le _ _
          _ = |a - 1| * u + |b| := by rw [abs_neg, abs_mul, abs_neg, abs_of_nonneg hu.1]
      have h4 : |a - 1| * u ≤ |a - 1| := by nlinarith [abs_nonneg (a - 1), hu.2]
      linarith
    have hdiff_ge : -δ ≤ h - h0 := (abs_le.mp hdiff_abs).1
    have hδ0 : 0 ≤ δ := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hδ
    have hmul : -2 * δ * γ * v ≤ 2 * (h - h0) * h0 := by
      have h1 : -δ * h0 ≤ (h - h0) * h0 := mul_le_mul_of_nonneg_right hdiff_ge hh0_nn
      have h2 : δ * h0 ≤ δ * (γ * v) := mul_le_mul_of_nonneg_left hh0_le hδ0
      linarith
    have hsq : h ^ 2 - h0 ^ 2 = (h - h0) ^ 2 + 2 * (h - h0) * h0 := by ring
    nlinarith [sq_nonneg (h - h0)]
  have hc_lhs : Continuous (fun p : ℝ × ℝ => (p.2 - relu (p.2 - γ * p.1)) ^ 2 - 2 * δ * γ * p.1) := by
    unfold relu; fun_prop
  have hc_rhs : Continuous (fun p : ℝ × ℝ => (p.2 - relu (a * p.2 - γ * p.1 + b)) ^ 2) := by
    unfold relu; fun_prop
  have hmono : (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        ((u - relu (u - γ * v)) ^ 2 - 2 * δ * γ * v)) ≤
      ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (u - relu (a * u - γ * v + b)) ^ 2 := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_lhs 0 1).intervalIntegrable 0 1
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_rhs 0 1).intervalIntegrable 0 1
    · intro v hv
      apply intervalIntegral.integral_mono_on zero_le_one
      · exact (hc_lhs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      · exact (hc_rhs.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      · intro u hu; exact hpt v hv u hu
  have hlhs_val : (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        ((u - relu (u - γ * v)) ^ 2 - 2 * δ * γ * v)) =
      γ ^ 2 * (1 / 3 - γ / 6) - δ * γ := by
    have hinner : ∀ v : ℝ, (∫ u in (0 : ℝ)..1, ((u - relu (u - γ * v)) ^ 2 - 2 * δ * γ * v)) =
        (∫ u in (0 : ℝ)..1, (u - relu (u - γ * v)) ^ 2) - 2 * δ * γ * v := by
      intro v
      have i1 : IntervalIntegrable (fun u : ℝ => (u - relu (u - γ * v)) ^ 2) volume 0 1 := by
        have : Continuous (fun u : ℝ => (u - relu (u - γ * v)) ^ 2) := by unfold relu; fun_prop
        exact this.intervalIntegrable 0 1
      have i2 : IntervalIntegrable (fun _ : ℝ => 2 * δ * γ * v) volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const]; norm_num
    simp_rw [hinner]
    have iA : IntervalIntegrable (fun v : ℝ => ∫ u in (0 : ℝ)..1, (u - relu (u - γ * v)) ^ 2) volume 0 1 := by
      have hc : Continuous (fun p : ℝ × ℝ => (p.2 - relu (p.2 - γ * p.1)) ^ 2) := by unfold relu; fun_prop
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1).intervalIntegrable 0 1
    have iB : IntervalIntegrable (fun v : ℝ => 2 * δ * γ * v) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub iA iB, pairMin_integral hγ0 hγ1,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  linarith

/-- Lower bound on `toyLoss` for `m = 3` retaining only the 6 two-active ordered pairs `(i, j)`. -/
lemma toyLoss_ge_six_pairs {n : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (W : Fin 3 → Fin n → ℝ) (b : Fin 3 → ℝ) :
    let q := 1 - S
    let pairI (i j : Fin 3) : ℝ :=
      ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (u - relu (gram W i i * u + gram W i j * v + b i)) ^ 2
    S * q ^ 2 * (pairI 0 1 + pairI 0 2 + pairI 1 0 + pairI 1 2 + pairI 2 0 + pairI 2 1) ≤
      toyLoss S W b := by
  intro q pairI
  have hq0 : 0 ≤ q := by linarith
  have hnn1 : ∀ (f : ℝ → ℝ), (∀ u, 0 ≤ f u) → 0 ≤ ∫ u in (0 : ℝ)..1, f u :=
    fun f hf => intervalIntegral.integral_nonneg zero_le_one (fun u _ => hf u)
  have hnn2 : ∀ (f : ℝ → ℝ → ℝ), (∀ u v, 0 ≤ f u v) →
      0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f u v :=
    fun f hf => hnn1 _ (fun u => hnn1 _ (fun v => hf u v))
  have hnn3 : ∀ (f : ℝ → ℝ → ℝ → ℝ), (∀ u v w, 0 ≤ f u v w) →
      0 ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f u v w :=
    fun f hf => hnn1 _ (fun u => hnn2 _ (fun v w => hf u v w))
  have hc0 : S * q ^ 2 * (pairI 0 1 + pairI 0 2) ≤ coordLoss S W b 0 := by
    unfold coordLoss
    rw [expectD_three S (continuous_coordErr_x W b 0)]
    have e01 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b 0 (vec3 u v 0)) = pairI 0 1 := by
      rw [integral_swap_unit ((continuous_coordErr_x W b 0).comp
        (continuous_vec3 continuous_fst continuous_snd continuous_const))]
      dsimp only [pairI]; apply intervalIntegral.integral_congr; intro v _
      apply intervalIntegral.integral_congr; intro u _
      unfold coordErr preact; simp [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]
    have e02 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b 0 (vec3 u 0 v)) = pairI 0 2 := by
      rw [integral_swap_unit ((continuous_coordErr_x W b 0).comp
        (continuous_vec3 continuous_fst continuous_const continuous_snd))]
      dsimp only [pairI]; apply intervalIntegral.integral_congr; intro v _
      apply intervalIntegral.integral_congr; intro u _
      unfold coordErr preact; simp [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]
    rw [e01, e02]
    have h0 : 0 ≤ S ^ 3 * coordErr W b 0 (vec3 0 0 0) := mul_nonneg (by positivity) (sq_nonneg _)
    have h1 : 0 ≤ S ^ 2 * q * ∫ u in (0 : ℝ)..1, coordErr W b 0 (vec3 u 0 0) :=
      mul_nonneg (by positivity) (hnn1 _ (fun _ => sq_nonneg _))
    have h2 : 0 ≤ S ^ 2 * q * ∫ u in (0 : ℝ)..1, coordErr W b 0 (vec3 0 u 0) :=
      mul_nonneg (by positivity) (hnn1 _ (fun _ => sq_nonneg _))
    have h3 : 0 ≤ S ^ 2 * q * ∫ u in (0 : ℝ)..1, coordErr W b 0 (vec3 0 0 u) :=
      mul_nonneg (by positivity) (hnn1 _ (fun _ => sq_nonneg _))
    have h6 : 0 ≤ S * q ^ 2 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b 0 (vec3 0 u v) :=
      mul_nonneg (by positivity) (hnn2 _ (fun _ _ => sq_nonneg _))
    have h7 : 0 ≤ q ^ 3 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W b 0 (vec3 u v w) :=
      mul_nonneg (by positivity) (hnn3 _ (fun _ _ _ => sq_nonneg _))
    linarith
  have hc1 : S * q ^ 2 * (pairI 1 0 + pairI 1 2) ≤ coordLoss S W b 1 := by
    unfold coordLoss
    rw [expectD_three S (continuous_coordErr_x W b 1)]
    have e10 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b 1 (vec3 u v 0)) = pairI 1 0 := by
      dsimp only [pairI]; apply intervalIntegral.integral_congr; intro v _
      apply intervalIntegral.integral_congr; intro u _
      unfold coordErr preact; simp [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, add_comm]
    have e12 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b 1 (vec3 0 u v)) = pairI 1 2 := by
      rw [integral_swap_unit ((continuous_coordErr_x W b 1).comp
        (continuous_vec3 continuous_const continuous_fst continuous_snd))]
      dsimp only [pairI]; apply intervalIntegral.integral_congr; intro v _
      apply intervalIntegral.integral_congr; intro u _
      unfold coordErr preact; simp [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2]
    rw [e10, e12]
    have h0 : 0 ≤ S ^ 3 * coordErr W b 1 (vec3 0 0 0) := mul_nonneg (by positivity) (sq_nonneg _)
    have h1 : 0 ≤ S ^ 2 * q * ∫ u in (0 : ℝ)..1, coordErr W b 1 (vec3 u 0 0) :=
      mul_nonneg (by positivity) (hnn1 _ (fun _ => sq_nonneg _))
    have h2 : 0 ≤ S ^ 2 * q * ∫ u in (0 : ℝ)..1, coordErr W b 1 (vec3 0 u 0) :=
      mul_nonneg (by positivity) (hnn1 _ (fun _ => sq_nonneg _))
    have h3 : 0 ≤ S ^ 2 * q * ∫ u in (0 : ℝ)..1, coordErr W b 1 (vec3 0 0 u) :=
      mul_nonneg (by positivity) (hnn1 _ (fun _ => sq_nonneg _))
    have h5 : 0 ≤ S * q ^ 2 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b 1 (vec3 u 0 v) :=
      mul_nonneg (by positivity) (hnn2 _ (fun _ _ => sq_nonneg _))
    have h7 : 0 ≤ q ^ 3 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W b 1 (vec3 u v w) :=
      mul_nonneg (by positivity) (hnn3 _ (fun _ _ _ => sq_nonneg _))
    linarith
  have hc2 : S * q ^ 2 * (pairI 2 0 + pairI 2 1) ≤ coordLoss S W b 2 := by
    unfold coordLoss
    rw [expectD_three S (continuous_coordErr_x W b 2)]
    have e20 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b 2 (vec3 u 0 v)) = pairI 2 0 := by
      dsimp only [pairI]; apply intervalIntegral.integral_congr; intro v _
      apply intervalIntegral.integral_congr; intro u _
      unfold coordErr preact; simp [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, add_comm]
    have e21 : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b 2 (vec3 0 u v)) = pairI 2 1 := by
      dsimp only [pairI]; apply intervalIntegral.integral_congr; intro v _
      apply intervalIntegral.integral_congr; intro u _
      unfold coordErr preact; simp [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, add_comm]
    rw [e20, e21]
    have h0 : 0 ≤ S ^ 3 * coordErr W b 2 (vec3 0 0 0) := mul_nonneg (by positivity) (sq_nonneg _)
    have h1 : 0 ≤ S ^ 2 * q * ∫ u in (0 : ℝ)..1, coordErr W b 2 (vec3 u 0 0) :=
      mul_nonneg (by positivity) (hnn1 _ (fun _ => sq_nonneg _))
    have h2 : 0 ≤ S ^ 2 * q * ∫ u in (0 : ℝ)..1, coordErr W b 2 (vec3 0 u 0) :=
      mul_nonneg (by positivity) (hnn1 _ (fun _ => sq_nonneg _))
    have h3 : 0 ≤ S ^ 2 * q * ∫ u in (0 : ℝ)..1, coordErr W b 2 (vec3 0 0 u) :=
      mul_nonneg (by positivity) (hnn1 _ (fun _ => sq_nonneg _))
    have h4 : 0 ≤ S * q ^ 2 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, coordErr W b 2 (vec3 u v 0) :=
      mul_nonneg (by positivity) (hnn2 _ (fun _ _ => sq_nonneg _))
    have h7 : 0 ≤ q ^ 3 * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, coordErr W b 2 (vec3 u v w) :=
      mul_nonneg (by positivity) (hnn3 _ (fun _ _ _ => sq_nonneg _))
    linarith
  unfold toyLoss
  rw [Fin.sum_univ_three]
  linarith

/-- Unregularized minimizer theorem for `(3, 2)` at `λ = 0` and `1 - S ∈ (0, 10⁻⁸]`:
every global minimizer satisfies `55 / 100 ≤ coherence W`. -/
theorem unreg_min_coherence_ge {S : ℝ} (hS0 : 1 - (1 : ℝ) / 10 ^ 8 ≤ S) (hS1 : S < 1)
    {W : Fin 3 → Fin 2 → ℝ} {b : Fin 3 → ℝ}
    (hmin : IsGlobalMin S 0 W b) :
    (55 : ℝ) / 100 ≤ coherence W := by
  set q := 1 - S
  have hq0 : 0 < q := by linarith
  have hq8 : q ≤ (1 : ℝ) / 10 ^ 8 := by linarith
  have hS_le : S ≤ 1 := le_of_lt hS1
  have hS_nn : 0 ≤ S := by linarith
  have hS9 : (9 : ℝ) / 10 ≤ S := by linarith
  have hL_le : toyLoss S W b ≤ q ^ 2 / 3 := by
    have h1 := hmin W_ao3 0
    unfold objective at h1
    rw [zero_mul, add_zero, zero_mul, add_zero, toyLoss_W_ao3] at h1
    exact h1
  have hcoord_le : ∀ i : Fin 3, coordLoss S W b i ≤ q ^ 2 / 3 := by
    intro i
    have hnn : ∀ j : Fin 3, 0 ≤ coordLoss S W b j := fun j =>
      expectD_nonneg hS_nn hS_le (fun _ _ => sq_nonneg _) (continuous_coordErr_x W b j)
    unfold toyLoss at hL_le
    rw [Fin.sum_univ_three] at hL_le
    match i with
    | 0 => linarith [hnn 1, hnn 2]
    | 1 => linarith [hnn 0, hnn 2]
    | 2 => linarith [hnn 0, hnn 1]
  have hb_ub : ∀ i : Fin 3, b i ≤ q := by
    intro i
    have h0 := le_trans (coordLoss_ge_zero_active hS_nn hS_le W b i) (hcoord_le i)
    have hS2 : (81 : ℝ) / 100 ≤ S ^ 2 := by nlinarith only [hS9]
    have hS3 : (1 : ℝ) ≤ 3 * S ^ 3 := by nlinarith only [hS9, hS2]
    have hsq : (relu (b i)) ^ 2 ≤ q ^ 2 := by nlinarith only [h0, hS3, sq_nonneg (relu (b i))]
    have hrb : relu (b i) ≤ q := by nlinarith only [hsq, relu_nonneg (b i), hq0]
    exact le_trans (le_max_left _ _) hrb
  have hdiag_le : ∀ i : Fin 3, diagInt (gram W i i) (b i) ≤ q / 2 := by
    intro i
    have h0 := le_trans (coordLoss_ge_zero_and_diag hS_nn hS_le W b i) (hcoord_le i)
    have h0' : S ^ 3 * (relu (b i)) ^ 2 + S ^ 2 * q * diagInt (gram W i i) (b i) ≤ q ^ 2 / 3 := h0
    have hnn : 0 ≤ S ^ 3 * (relu (b i)) ^ 2 := by positivity
    have h1 : S ^ 2 * q * diagInt (gram W i i) (b i) ≤ q ^ 2 / 3 := by linarith
    have h2 : S ^ 2 * diagInt (gram W i i) (b i) ≤ q / 3 := by
      have hmul : q * (S ^ 2 * diagInt (gram W i i) (b i)) ≤ q * (q / 3) := by linarith
      exact le_of_mul_le_mul_left hmul hq0
    have hS2 : (2 : ℝ) / 3 ≤ S ^ 2 := by nlinarith only [hS9]
    have hdnn : 0 ≤ diagInt (gram W i i) (b i) := by
      unfold diagInt; exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
    nlinarith only [h2, hS2, hdnn]
  have ha_abs : ∀ i : Fin 3, |gram W i i - 1| ≤ 5 / 10000 := by
    intro i
    set a := gram W i i
    have ha0 : 0 ≤ a := by unfold a gram dot; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have hd := hdiag_le i
    rcases le_or_gt a 1 with ha1 | ha1
    · rcases le_or_gt (b i) 0 with hb | hb
      · have hlo := diagInt_ge_of_le_one ha0 ha1 hb
        rw [abs_le]; constructor <;> nlinarith only [hlo, hd, hq8, ha1]
      · have hlo := diagInt_of_nonneg_bias ha0 (le_of_lt hb)
        have hbi_ub := hb_ub i
        have h1 : (1 - a) * b i ≤ q := by nlinarith only [ha0, ha1, hb, hbi_ub]
        rw [abs_le]; constructor <;> nlinarith only [hlo, hd, h1, hq8, ha1, sq_nonneg (b i)]
    · have hlo := diagInt_ge_of_ge_one (le_of_lt ha1) (b i)
      have hden : 0 < 3 * (a + 1) ^ 2 := by positivity
      have hmul : (a - 1) ^ 2 ≤ (q / 2) * (3 * (a + 1) ^ 2) := by
        have := (div_le_iff₀ hden).mp (le_trans hlo hd)
        linarith
      have hq_sq : (q / 2) * 3 ≤ (2 / 10000 : ℝ) ^ 2 := by linarith [hq8]
      have hsq : (a - 1) ^ 2 ≤ ((2 / 10000) * (a + 1)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hq_sq (sq_nonneg (a + 1))
        linarith
      have hlin : a - 1 ≤ (2 / 10000) * (a + 1) := by nlinarith only [hsq, ha1]
      rw [abs_le]; constructor <;> linarith
  have hb_abs : ∀ i : Fin 3, |b i| ≤ 4 / 1000 := by
    intro i
    have hub := hb_ub i
    have ha_i := abs_le.mp (ha_abs i)
    have ha_pos : 0 < gram W i i := by linarith [ha_i.1]
    have hd := hdiag_le i
    rw [abs_le]
    refine ⟨?_, by linarith [hq8]⟩
    rcases le_or_gt 0 (b i) with hb | hb
    · linarith
    · have hba : -b i ≤ gram W i i := by
        by_contra hgt; push Not at hgt
        have hval : diagInt (gram W i i) (b i) = 1 / 3 := by
          unfold diagInt
          have hc : ∫ u in (0 : ℝ)..1, (u - relu (gram W i i * u + b i)) ^ 2 = ∫ u in (0 : ℝ)..1, u ^ 2 := by
            apply intervalIntegral.integral_congr; intro u hu; rw [Set.uIcc_of_le zero_le_one] at hu
            dsimp only; rw [relu_eq_zero_of_nonpos (by nlinarith only [hu.2, hgt, ha_pos]), sub_zero]
          rw [hc, integral_pow]; norm_num
        linarith [hval, hd, hq8]
      have hcube := le_trans (diagInt_ge_cutoff_cube ha_pos (le_of_lt hb) hba) hd
      have ht_le : -b i / gram W i i ≤ 3 / 1000 := by
        by_contra hlt; push Not at hlt
        have hpow : ((3 : ℝ) / 1000) ^ 3 < (-b i / gram W i i) ^ 3 :=
          pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
        linarith [hcube, hq8]
      have hmul : -b i ≤ (3 / 1000) * gram W i i := (div_le_iff₀ ha_pos).mp ht_le
      linarith [ha_i.2]
  have hgram_cs : ∀ i j : Fin 3, (gram W i j) ^ 2 ≤ gram W i i * gram W j j := by
    intro i j; unfold gram dot; simp only [Fin.sum_univ_two]
    have : (W i 0 * W i 0 + W i 1 * W i 1) * (W j 0 * W j 0 + W j 1 * W j 1) -
        (W i 0 * W j 0 + W i 1 * W j 1) ^ 2 = (W i 0 * W j 1 - W i 1 * W j 0) ^ 2 := by ring
    nlinarith only [this, sq_nonneg (W i 0 * W j 1 - W i 1 * W j 0)]
  have hgram_ub : ∀ i j : Fin 3, i ≠ j → gram W i j ≤ 8 / 1000 := by
    intro i j hij
    rcases le_or_gt (gram W i j) 0 with hg | hg
    · linarith
    · have hc0 := le_trans (coordLoss_ge_cross hS_nn hS_le W b i j hij) (hcoord_le i)
      have h1 : S ^ 2 * crossInt (gram W i j) (b i) ≤ q / 3 := by
        have hmul : q * (S ^ 2 * crossInt (gram W i j) (b i)) ≤ q * (q / 3) := by linarith
        exact le_of_mul_le_mul_left hmul hq0
      have hS2 : (2 : ℝ) / 3 ≤ S ^ 2 := by nlinarith only [hS9]
      have hcnn : 0 ≤ crossInt (gram W i j) (b i) := by
        unfold crossInt; exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
      have hcross_le : crossInt (gram W i j) (b i) ≤ q / 2 := by nlinarith only [h1, hS2, hcnn]
      rcases le_or_gt 0 (b i) with hb | hb
      · have hlo := crossInt_pos_nonneg (le_of_lt hg) hb
        nlinarith only [hlo, hcross_le, hq8]
      · rcases le_or_gt (gram W i j + b i) 0 with hgb | hgb
        · linarith [(abs_le.mp (hb_abs i)).1]
        · have hlo := crossInt_pos_neg hg (le_of_lt hb) (le_of_lt hgb)
          have hden : 0 < 3 * gram W i j := by linarith
          have hcs := hgram_cs i j
          have hai := abs_le.mp (ha_abs i)
          have haj := abs_le.mp (ha_abs j)
          have hg2 : gram W i j ≤ 2 := by nlinarith only [hcs, hai.1, hai.2, haj.1, haj.2]
          have hcube : (gram W i j + b i) ^ 3 ≤ (q / 2) * (3 * gram W i j) := by
            have := (div_le_iff₀ hden).mp (le_trans (le_of_eq hlo.symm) hcross_le)
            linarith
          have hgb_le : gram W i j + b i ≤ 4 / 1000 := by
            by_contra hlt; push Not at hlt
            have hpow : ((4 : ℝ) / 1000) ^ 3 < (gram W i j + b i) ^ 3 :=
              pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
            nlinarith only [hcube, hpow, hq8, hg2, hq0]
          linarith [(abs_le.mp (hb_abs i)).1]
  -- Now prove coherence W ≥ 55 / 100 by contradiction
  by_contra hcoh_lt
  push Not at hcoh_lt
  have ha_pos : ∀ i : Fin 3, 0 < gram W i i := fun i => by linarith [(abs_le.mp (ha_abs i)).1]
  have hpair_lt : ∀ i j : Fin 3, pairCorr W i j < 55 / 100 := fun i j =>
    lt_of_le_of_lt (Finset.le_sup' (f := fun p : Fin 3 × Fin 3 => pairCorr W p.1 p.2)
      (Finset.mem_univ (i, j))) hcoh_lt
  let pairI (i j : Fin 3) : ℝ :=
    ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (u - relu (gram W i i * u + gram W i j * v + b i)) ^ 2
  have hpairI_ge : ∀ i j : Fin 3, i ≠ j →
      (235 / 1000) * (pairCorr W i j) ^ 2 - 26 / 10000 ≤ pairI i j := by
    intro i j hij
    have hai := abs_le.mp (ha_abs i)
    have haj := abs_le.mp (ha_abs j)
    have hni_pos : 0 < vecNorm (W i) := Real.sqrt_pos.mpr (ha_pos i)
    have hnj_pos : 0 < vecNorm (W j) := Real.sqrt_pos.mpr (ha_pos j)
    have hni_sq : vecNorm (W i) ^ 2 = gram W i i := Real.sq_sqrt (le_of_lt (ha_pos i))
    have hnj_sq : vecNorm (W j) ^ 2 = gram W j j := Real.sq_sqrt (le_of_lt (ha_pos j))
    have hpc_eq : pairCorr W i j = |gram W i j| / (vecNorm (W i) * vecNorm (W j)) := by
      unfold pairCorr; rw [if_pos ⟨hij, ne_of_gt (ha_pos i), ne_of_gt (ha_pos j)⟩]
    rcases le_or_gt 0 (gram W i j) with hg | hg
    · have hI_nn : 0 ≤ pairI i j :=
        intervalIntegral.integral_nonneg zero_le_one (fun _ _ =>
          intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))
      have hpc_sq : (pairCorr W i j) ^ 2 = (gram W i j) ^ 2 / (gram W i i * gram W j j) := by
        rw [hpc_eq, div_pow, sq_abs, mul_pow, hni_sq, hnj_sq]
      have hg_ub := hgram_ub i j hij
      have hnum : (gram W i j) ^ 2 ≤ (8 / 1000 : ℝ) ^ 2 := by nlinarith only [hg, hg_ub]
      have hden_ge : (99 / 100 : ℝ) ≤ gram W i i * gram W j j := by nlinarith only [hai.1, haj.1]
      have hpc_le : (pairCorr W i j) ^ 2 ≤ 1 / 10000 := by
        rw [hpc_sq, div_le_iff₀ (mul_pos (ha_pos i) (ha_pos j))]
        nlinarith only [hnum, hden_ge]
      linarith
    · set γ := -gram W i j
      have hγ_pos : 0 < γ := by linarith
      have hpc_sq : (pairCorr W i j) ^ 2 * (gram W i i * gram W j j) = γ ^ 2 := by
        rw [hpc_eq, div_pow, sq_abs, mul_pow, hni_sq, hnj_sq]
        have hden_ne : gram W i i * gram W j j ≠ 0 := ne_of_gt (mul_pos (ha_pos i) (ha_pos j))
        rw [div_mul_cancel₀ _ hden_ne]
        dsimp only [γ]; ring
      have hγ_ub : γ ≤ 56 / 100 := by
        have h1 : pairCorr W i j < 55 / 100 := hpair_lt i j
        have h2 : 0 ≤ pairCorr W i j := by rw [hpc_eq]; positivity
        have h3 : gram W i i * gram W j j ≤ 1002 / 1000 := by nlinarith only [hai.1, hai.2, haj.1, haj.2]
        nlinarith only [hpc_sq, h1, h2, h3, hγ_pos]
      have hγ_sq_ge : (999 / 1000) * (pairCorr W i j) ^ 2 ≤ γ ^ 2 := by
        have h3 : (999 / 1000 : ℝ) ≤ gram W i i * gram W j j := by nlinarith only [hai.1, haj.1]
        nlinarith only [hpc_sq, h3, sq_nonneg (pairCorr W i j)]
      have hδ : |gram W i i - 1| + |b i| ≤ 45 / 10000 := by
        linarith [ha_abs i, hb_abs i]
      have hlo := pair_integral_lower (a := gram W i i) (b := b i) (le_of_lt hγ_pos) (by linarith) hδ
      have hpair_eq : pairI i j =
          ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, (u - relu (gram W i i * u - γ * v + b i)) ^ 2 := by
        dsimp only [pairI, γ]; congr 1; ext v; congr 1; ext u; ring_nf
      rw [hpair_eq]
      have hcoef : (24 / 100 : ℝ) ≤ 1 / 3 - γ / 6 := by linarith
      have hterm1 : (235 / 1000) * (pairCorr W i j) ^ 2 ≤ γ ^ 2 * (1 / 3 - γ / 6) := by
        nlinarith only [hγ_sq_ge, hcoef, sq_nonneg (pairCorr W i j), sq_nonneg γ]
      have hterm2 : (45 / 10000) * γ ≤ 26 / 10000 := by linarith
      linarith
  have hwelch := welch_bound_three_two W ha_pos
  have hsum_pc : ∑ i : Fin 3, ∑ j : Fin 3, (pairCorr W i j) ^ 2 =
      pairCorr W 0 1 ^ 2 + pairCorr W 0 2 ^ 2 + pairCorr W 1 0 ^ 2 +
      pairCorr W 1 2 ^ 2 + pairCorr W 2 0 ^ 2 + pairCorr W 2 1 ^ 2 := by
    have hdiag : ∀ i : Fin 3, pairCorr W i i = 0 := fun i => by unfold pairCorr; simp
    simp only [Fin.sum_univ_three, hdiag]; ring
  have h6_ge : (3369 / 10000 : ℝ) ≤
      pairI 0 1 + pairI 0 2 + pairI 1 0 + pairI 1 2 + pairI 2 0 + pairI 2 1 := by
    have h01 := hpairI_ge 0 1 (by decide)
    have h02 := hpairI_ge 0 2 (by decide)
    have h10 := hpairI_ge 1 0 (by decide)
    have h12 := hpairI_ge 1 2 (by decide)
    have h20 := hpairI_ge 2 0 (by decide)
    have h21 := hpairI_ge 2 1 (by decide)
    linarith [hwelch, hsum_pc]
  have htoy := toyLoss_ge_six_pairs hS_nn hS_le W b
  have hSq2_pos : 0 < S * q ^ 2 := by positivity
  have hL_ge : S * q ^ 2 * (3369 / 10000) ≤ toyLoss S W b := by
    have := mul_le_mul_of_nonneg_left h6_ge (le_of_lt hSq2_pos)
    exact le_trans this htoy
  have hcontra : q ^ 2 / 3 < S * q ^ 2 * (3369 / 10000) := by
    have hS_hi : (9999 / 10000 : ℝ) ≤ S := by linarith [hS0]
    have hcoef : (1 / 3 : ℝ) < S * (3369 / 10000) := by linarith
    have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
    nlinarith only [hcoef, hq2_pos]
  linarith

/-! ## 7. Master Theorem for MAIS-O44 Part (1) -/

/-- **MAIS-O44 Part (1) (full interval `1 - S ∈ (0, 10⁻⁸]`)**:
For `(m, n) = (3, 2)`, any `S ∈ [1 - 10⁻⁸, 1)`, and `λ = (1 - S) / 6 > 0`:
1. Both `argmin(L + λ R)` and `argmin(L)` are nonempty.
2. Every `(W, b) ∈ argmin(L + λ R)` has task loss strictly below the orthogonality price `(3 - 2) * v(S)`.
3. Every regularized minimizer has `coherence W ≤ 51 / 100` while every unregularized minimizer has
   `coherence W ≥ 55 / 100`; in particular `sSup μ(argmin(L + λ R)) < sInf μ(argmin L)`. -/
theorem MAIS_O44_part1 {S : ℝ} (hS0 : 1 - (1 : ℝ) / 10 ^ 8 ≤ S) (hS1 : S < 1) :
    let lam := (1 - S) / 6
    (0 < lam) ∧
    (argminObj (m := 3) (n := 2) S lam).Nonempty ∧
    (argminObj (m := 3) (n := 2) S 0).Nonempty ∧
    (∀ W b, IsGlobalMin (m := 3) (n := 2) S lam W b → toyLoss S W b < ((3 : ℝ) - 2) * vS S) ∧
    sSup { μ : ℝ | ∃ W b, IsGlobalMin (m := 3) (n := 2) S lam W b ∧ μ = coherence W } <
      sInf { μ : ℝ | ∃ W b, IsGlobalMin (m := 3) (n := 2) S 0 W b ∧ μ = coherence W } := by
  intro lam
  have hS9 : (9 : ℝ) / 10 ≤ S := by linarith
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hne_reg : (argminObj (m := 3) (n := 2) S lam).Nonempty := by
    have hw : objective S lam W_tri 0 ≤ (1 - S) / 4 := by
      have h1 := objective_W_tri_le (by linarith : 0 ≤ S) (le_of_lt hS1)
      have hq : 1 - S ≤ (1 : ℝ) / 10 ^ 8 := by linarith
      have hq0 : 0 ≤ 1 - S := by linarith
      dsimp only [lam]; nlinarith only [h1, hq, hq0]
    rcases exists_global_min_three (n := 2) hS9 hS1 (le_of_lt hlam) W_tri 0 hw with ⟨W, b, hmin⟩
    exact ⟨(W, b), hmin⟩
  have hne_unreg : (argminObj (m := 3) (n := 2) S 0).Nonempty := by
    have hw : objective S 0 W_ao3 0 ≤ (1 - S) / 4 := by
      unfold objective; rw [zero_mul, add_zero, toyLoss_W_ao3]
      have hq : 1 - S ≤ (1 : ℝ) / 10 ^ 8 := by linarith
      have hq0 : 0 ≤ 1 - S := by linarith
      nlinarith only [hq, hq0]
    rcases exists_global_min_three (n := 2) hS9 hS1 le_rfl W_ao3 0 hw with ⟨W, b, hmin⟩
    exact ⟨(W, b), hmin⟩
  have hloss : ∀ W b, IsGlobalMin (m := 3) (n := 2) S lam W b → toyLoss S W b < ((3 : ℝ) - 2) * vS S := by
    intro W b hmin
    have h1 := (reg_min_bounds_three_two hS0 hS1 hmin).1
    linarith
  have hsup_le : sSup { μ : ℝ | ∃ W b, IsGlobalMin (m := 3) (n := 2) S lam W b ∧ μ = coherence W } ≤ 51 / 100 := by
    apply csSup_le
    · rcases hne_reg with ⟨⟨W, b⟩, hmin⟩; exact ⟨coherence W, W, b, hmin, rfl⟩
    · rintro μ ⟨W, b, hmin, rfl⟩; exact (reg_min_bounds_three_two hS0 hS1 hmin).2
  have hinf_ge : (55 : ℝ) / 100 ≤
      sInf { μ : ℝ | ∃ W b, IsGlobalMin (m := 3) (n := 2) S 0 W b ∧ μ = coherence W } := by
    apply le_csInf
    · rcases hne_unreg with ⟨⟨W, b⟩, hmin⟩; exact ⟨coherence W, W, b, hmin, rfl⟩
    · rintro μ ⟨W, b, hmin, rfl⟩; exact unreg_min_coherence_ge hS0 hS1 hmin
  exact ⟨hlam, hne_reg, hne_unreg, hloss, by linarith⟩

/-- Explicit quadruple instantiation `(m, n, S, λ) = (3, 2, 1 - 10⁻⁸, 10⁻⁸ / 6)`. -/
theorem MAIS_O44_part1_explicit :
    let S : ℝ := 1 - (1 : ℝ) / 10 ^ 8
    let lam : ℝ := (1 - S) / 6
    (0 < S ∧ S < 1 ∧ 0 < lam) ∧
    (argminObj (m := 3) (n := 2) S lam).Nonempty ∧
    (argminObj (m := 3) (n := 2) S 0).Nonempty ∧
    (∀ W b, IsGlobalMin (m := 3) (n := 2) S lam W b → toyLoss S W b < ((3 : ℝ) - 2) * vS S) ∧
    sSup { μ : ℝ | ∃ W b, IsGlobalMin (m := 3) (n := 2) S lam W b ∧ μ = coherence W } <
      sInf { μ : ℝ | ∃ W b, IsGlobalMin (m := 3) (n := 2) S 0 W b ∧ μ = coherence W } := by
  have h := MAIS_O44_part1 (S := 1 - (1 : ℝ) / 10 ^ 8) le_rfl (by norm_num)
  refine ⟨⟨by norm_num, by norm_num, h.1⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

#print axioms MAIS_O44_part1
#print axioms MAIS_O44_part1_explicit

end MAISO44Part1


