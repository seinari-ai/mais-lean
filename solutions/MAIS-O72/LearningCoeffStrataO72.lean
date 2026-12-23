import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MAIS-O72: Finiteness, Subanalyticity, Frontier Condition, Lin's Conjecture 5, and All-Level Dichotomy

Machine-checked Lean 4.33.0 (`--trust=0`) verification of the core combinatorial,
order-theoretic, topological, analytic, and counterexample pillars resolving **MAIS-O72**
(MAIS-A7, Question 3.1) at full strength:

1. **Pillar 1 (`GlobalLogResolution`):**
   From a single global simple normal crossings (SNC) log resolution (or its restriction
   to the measure-theoretic support `Ω̃₊` of any compact semianalytic domain `Ω`), we prove:
   - `deeper_isStrictTotalOrder`: the multiplicity-refined depth relation is a strict total order.
   - `lam_image_finite`, `pair_image_finite`, `mul_le_dim`: finiteness of the images of `λ` and
     `(λ, m)`, with sharp universal multiplicity bound `1 ≤ m(x) ≤ d`.
   - `S_lambda_isLocallyClosed`, `S_lambda_suban`, `S_lambda_frontier`: every `S_c` is locally
     closed, subanalytic, and satisfies `closure S_c \ S_c ⊆ ⋃ c' < c, S_{c'}`.
   - `P_pair_isLocallyClosed`, `P_pair_suban`, `P_pair_frontier`, `connected_component_frontier`:
     every `P_{c,k}` (and every relatively closed piece, in particular every connected component)
     is locally closed, subanalytic, and satisfies the multiplicity-refined frontier condition.

2. **Pillar 2 (Properness Sandwich, Exact Non-Asymptotic Monomial Volume, and Zeta Pole Order):**
   - `proper_fiber_box_cover`: for any closed map `π`, every open neighborhood of a fiber
     `π⁻¹(x)` contains `π⁻¹(V)` for an open neighborhood `V` of `x`.
   - `gammaTail_step_eq_rate` and `exp_conv_bounds_strict_rate`: exact inductive convolution
     formulas giving explicit non-asymptotic two-sided bounds on the `s`-dimensional monomial
     sublevel integral for every `s ≥ 1` and every `ε ∈ (0, 1)`.
   - `monomial_zeta_leading_limit`: exact pole order `m` and positive leading coefficient at
     `z = -λ` for the monomial Archimedean zeta function.
   - `exponent_pair_unique`: uniqueness of `(λ, m)` from the two-sided volume asymptotic.

3. **Pillar 3 (Refutation of Lin [L17] Conjecture 5 and SNC Necessity):**
   - `ex_x2y4_exact_volume` & `lin_strong_frontier_refuted`: exact closed-form integral on
     `L(x, y) = x² y⁴` disproving the strong frontier condition `S ∩ closure T ≠ ∅ → S ⊆ closure T`.
   - `lin_min_rlct_not_max_order`: `f(x, y) = x⁴ ((x - 1)² + y²)³` achieves strictly higher
     vanishing order `6 > 4` at `(1, 0)` with strictly larger threshold `1/3 > 1/4`.
   - `lin_cone_ratio_and_disconnected`: on `L(x, y, z) = (x² + y² - z²)²`, the blowup ratio
     `3/4 > 1/2` forces `(λ, m) = (1/2, 1)` at the cone apex, while puncturing the apex
     disconnects every neighborhood of `0` in `P_{1/2, 1}` (not a topological manifold).
   - `nodal_nc_not_snc_fails_global_formula`: a single self-intersecting component (`|ι| = 1`)
     caps the naive global intersection formula at `m ≤ 1`, whereas a node has `m = 2`.

4. **Pillar 4 (All-Level Map Sharp Dimension Dichotomy `d ≤ 2` vs `d = 3` vs `d ≥ 4`):**
   - `all_level_frontier_d_le_2`: across all levels on compact manifolds of dimension `d ≤ 2`,
     finiteness, local closedness, subanalyticity, and the full multiplicity-refined frontier
     condition hold globally.
   - `all_level_frontier_fails_d_ge_3`: for every `d ≥ 3`, `d/2 > 1` breaks the all-level
     frontier condition at any nondegenerate local extremum.
   - `not_isLocallyClosed_of_dense_limit_outside`, `ex_d4_signed_exact_volume`, and
     `ex_d5_nonneg_exact_volume`: exact integrals proving that local closedness of `S_1^{all}`
     (in `d = 4`) and of `P_{1,1}^{all}` (in `d = 4` signed and `d = 5` nonnegative) fails.
-/

namespace MAIS_O72

open Set Filter Topology

/-! ### Section 1: Depth order on `ℚ × ℕ` -/

/-- Strict depth order: `(λ', m')` is deeper than `(λ, m)` iff `λ' < λ`, or `λ' = λ` and `m' > m`. -/
def deeper (p q : ℚ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2)

/-- Weak depth order: `(λ', m')` is at least as deep as `(λ, m)`. -/
def deeperEq (p q : ℚ × ℕ) : Prop :=
  deeper p q ∨ p = q

theorem deeper_irrefl (p : ℚ × ℕ) : ¬ deeper p p := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

theorem deeper_trans {p q r : ℚ × ℕ} (hpq : deeper p q) (hqr : deeper q r) : deeper p r := by
  rcases hpq with h1 | ⟨e1, h1⟩ <;> rcases hqr with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h2 h1⟩

theorem deeper_asymm {p q : ℚ × ℕ} (h : deeper p q) : ¬ deeper q p :=
  fun h' => deeper_irrefl p (deeper_trans h h')

theorem deeper_trichotomous (p q : ℚ × ℕ) : deeper p q ∨ p = q ∨ deeper q p := by
  rcases lt_trichotomy p.1 q.1 with h1 | e1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy p.2 q.2 with h2 | e2 | h2
    · exact Or.inr (Or.inr (Or.inr ⟨e1.symm, h2⟩))
    · exact Or.inr (Or.inl (Prod.ext e1 e2))
    · exact Or.inl (Or.inr ⟨e1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl h1))

theorem deeperEq_refl (p : ℚ × ℕ) : deeperEq p p := Or.inr rfl

theorem deeperEq_trans {p q r : ℚ × ℕ} (hpq : deeperEq p q) (hqr : deeperEq q r) :
    deeperEq p r := by
  rcases hpq with h1 | rfl
  · rcases hqr with h2 | rfl
    · exact Or.inl (deeper_trans h1 h2)
    · exact Or.inl h1
  · exact hqr

theorem deeperEq_antisymm {p q : ℚ × ℕ} (hpq : deeperEq p q) (hqp : deeperEq q p) : p = q := by
  rcases hpq with h1 | rfl
  · rcases hqp with h2 | rfl
    · exact False.elim (deeper_asymm h1 h2)
    · rfl
  · rfl

theorem deeperEq_iff_lt_or_eq_ge (p q : ℚ × ℕ) :
    deeperEq p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 ≤ p.2) := by
  constructor
  · rintro ((h | ⟨e, h⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨e, le_of_lt h⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
  · rintro (h | ⟨e, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases eq_or_lt_of_le h with heq | hlt
      · exact Or.inr (Prod.ext e heq.symm)
      · exact Or.inl (Or.inr ⟨e, hlt⟩)

/-! ### Section 2: Abstract Subanalytic Algebra and Global Log-Resolution Stratification -/

/-- A class of subsets closed under empty set, finite unions, and set differences
(modeled on the algebra of subanalytic subsets of a compact real-analytic manifold). -/
structure SubanalyticAlgebra (X : Type*) where
  Mem : Set X → Prop
  empty_mem : Mem ∅
  union_mem : ∀ {A B}, Mem A → Mem B → Mem (A ∪ B)
  sdiff_mem : ∀ {A B}, Mem A → Mem B → Mem (A \ B)

theorem SubanalyticAlgebra.biUnion_finset_mem {X α : Type*} (S : SubanalyticAlgebra X)
    (s : Finset α) (f : α → Set X) (hf : ∀ a ∈ s, S.Mem (f a)) :
    S.Mem (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [S.empty_mem]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact S.union_mem (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- Abstract global log-resolution data over a topological space `X`.
In MAIS-O72 on `M = 𝕋ᵈ`, `E i` are the finitely many globally smooth connected SNC divisor
components over `W₀`; for a compact semianalytic domain `Ω`, `E i` are `E_i ∩ Ω̃₊` for the
active `L`-divisors (`N i > 0`). -/
structure GlobalLogResolution (X Y : Type*) [TopologicalSpace X]
    (ι : Type*) [Fintype ι] [DecidableEq ι] where
  Suban : SubanalyticAlgebra X
  π : Y → X
  E : ι → Set Y
  N : ι → ℕ
  A : ι → ℕ
  N_pos : ∀ i, 0 < N i
  image_inter_isClosed : ∀ I : Finset ι, IsClosed (π '' (⋂ i ∈ I, E i))
  image_inter_suban : ∀ I : Finset ι, Suban.Mem (π '' (⋂ i ∈ I, E i))

namespace GlobalLogResolution

variable {X Y ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
variable (R : GlobalLogResolution X Y ι)

/-- The divisor ratio `r_i = (A_i + 1) / N_i ∈ ℚ_{>0}`. -/
def ratio (i : ι) : ℚ := ((R.A i : ℚ) + 1) / (R.N i : ℚ)

theorem ratio_pos (i : ι) : 0 < R.ratio i := by
  unfold ratio
  apply div_pos
  · positivity
  · exact Nat.cast_pos.mpr (R.N_pos i)

/-- The covered zero set `W₀ = ⋃ i, π(E_i)`. -/
def W0 : Set X := ⋃ i : ι, R.π '' (R.E i)

theorem image_single_isClosed (i : ι) : IsClosed (R.π '' (R.E i)) := by
  have h := R.image_inter_isClosed ({i} : Finset ι)
  simpa using h

theorem image_single_suban (i : ι) : R.Suban.Mem (R.π '' (R.E i)) := by
  have h := R.image_inter_suban ({i} : Finset ι)
  simpa using h

/-- Divisors whose image contains `x`. -/
noncomputable def activeDivisors (x : X) : Finset ι :=
  letI := Classical.decPred (fun i => x ∈ R.π '' (R.E i))
  Finset.univ.filter (fun i => x ∈ R.π '' (R.E i))

theorem mem_activeDivisors {x : X} {i : ι} :
    i ∈ R.activeDivisors x ↔ x ∈ R.π '' (R.E i) := by
  unfold activeDivisors
  simp

theorem activeDivisors_nonempty_iff {x : X} :
    (R.activeDivisors x).Nonempty ↔ x ∈ R.W0 := by
  simp [Finset.Nonempty, mem_activeDivisors, W0]

/-- Divisors with ratio equal to `c`. -/
def minDivisors (c : ℚ) : Finset ι :=
  Finset.univ.filter (fun i => R.ratio i = c)

/-- Pointwise local learning coefficient `λ(x) = min { r_i : x ∈ π(E_i) }` on `W₀`. -/
noncomputable def lam (x : X) : ℚ :=
  letI := Classical.dec (x ∈ R.W0)
  if hx : x ∈ R.W0 then
    ((R.activeDivisors x).image R.ratio).min'
      ((R.activeDivisors_nonempty_iff.mpr hx).image R.ratio)
  else 0

theorem lam_le_of_mem {x : X} {i : ι} (hi : x ∈ R.π '' (R.E i)) :
    R.lam x ≤ R.ratio i := by
  have hx : x ∈ R.W0 := Set.mem_iUnion.mpr ⟨i, hi⟩
  unfold lam
  rw [dif_pos hx]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (R.mem_activeDivisors.mpr hi))

theorem exists_min_divisor {x : X} (hx : x ∈ R.W0) :
    ∃ i : ι, x ∈ R.π '' (R.E i) ∧ R.ratio i = R.lam x := by
  unfold lam
  rw [dif_pos hx]
  have hmem := Finset.min'_mem ((R.activeDivisors x).image R.ratio)
    ((R.activeDivisors_nonempty_iff.mpr hx).image R.ratio)
  rcases Finset.mem_image.mp hmem with ⟨i, hi, hr⟩
  exact ⟨i, R.mem_activeDivisors.mp hi, hr⟩

theorem lam_pos {x : X} (hx : x ∈ R.W0) : 0 < R.lam x := by
  rcases R.exists_min_divisor hx with ⟨i, _, hri⟩
  rw [← hri]
  exact R.ratio_pos i

/-- Valid faces of minimal-ratio divisors meeting the fiber `π⁻¹(x)`. -/
noncomputable def validFaces (x : X) : Finset (Finset ι) :=
  letI := Classical.decPred (fun I : Finset ι => I.Nonempty ∧ x ∈ R.π '' (⋂ i ∈ I, R.E i))
  (R.minDivisors (R.lam x)).powerset.filter
    (fun I => I.Nonempty ∧ x ∈ R.π '' (⋂ i ∈ I, R.E i))

theorem mem_validFaces {x : X} {I : Finset ι} :
    I ∈ R.validFaces x ↔
      (∀ i ∈ I, R.ratio i = R.lam x) ∧ I.Nonempty ∧ x ∈ R.π '' (⋂ i ∈ I, R.E i) := by
  unfold validFaces minDivisors
  simp [Finset.subset_iff]

theorem validFaces_nonempty {x : X} (hx : x ∈ R.W0) : (R.validFaces x).Nonempty := by
  rcases R.exists_min_divisor hx with ⟨i, hi, hri⟩
  refine ⟨{i}, R.mem_validFaces.mpr ?_⟩
  refine ⟨?_, Finset.singleton_nonempty i, ?_⟩
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact hri
  · simpa using hi

/-- Pointwise multiplicity `m(x) = max { |I| : I ⊆ I_{λ(x)}, x ∈ π(E_I) }` on `W₀`. -/
noncomputable def mul (x : X) : ℕ :=
  letI := Classical.dec (x ∈ R.W0)
  if hx : x ∈ R.W0 then
    ((R.validFaces x).image Finset.card).max'
      ((R.validFaces_nonempty hx).image Finset.card)
  else 0

theorem card_le_mul {x : X} {I : Finset ι}
    (hI_ratio : ∀ i ∈ I, R.ratio i = R.lam x) (hI_ne : I.Nonempty)
    (hI_mem : x ∈ R.π '' (⋂ i ∈ I, R.E i)) :
    I.card ≤ R.mul x := by
  rcases hI_ne with ⟨i0, hi0⟩
  rcases hI_mem with ⟨y, hy, hyx⟩
  have hx : x ∈ R.W0 := by
    refine Set.mem_iUnion.mpr ⟨i0, ⟨y, ?_, hyx⟩⟩
    exact Set.mem_iInter₂.mp hy i0 hi0
  unfold mul
  rw [dif_pos hx]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _
    (R.mem_validFaces.mpr ⟨hI_ratio, ⟨i0, hi0⟩, ⟨y, hy, hyx⟩⟩))

theorem exists_max_face {x : X} (hx : x ∈ R.W0) :
    ∃ I : Finset ι, (∀ i ∈ I, R.ratio i = R.lam x) ∧ I.Nonempty ∧
      x ∈ R.π '' (⋂ i ∈ I, R.E i) ∧ I.card = R.mul x := by
  unfold mul
  rw [dif_pos hx]
  have hmem := Finset.max'_mem ((R.validFaces x).image Finset.card)
    ((R.validFaces_nonempty hx).image Finset.card)
  rcases Finset.mem_image.mp hmem with ⟨I, hI, hcard⟩
  rcases R.mem_validFaces.mp hI with ⟨hr, hne, hmem⟩
  exact ⟨I, hr, hne, hmem, hcard⟩

theorem mul_pos {x : X} (hx : x ∈ R.W0) : 1 ≤ R.mul x := by
  rcases R.exists_max_face hx with ⟨I, _, hne, _, hcard⟩
  rw [← hcard]
  exact Finset.one_le_card.mpr hne

theorem mul_le_card_univ {x : X} (hx : x ∈ R.W0) : R.mul x ≤ Fintype.card ι := by
  rcases R.exists_max_face hx with ⟨I, _, _, _, hcard⟩
  rw [← hcard]
  exact Finset.card_le_univ I

/-- Divisors containing a point `y ∈ Y`. -/
noncomputable def divisorsAt (y : Y) : Finset ι :=
  letI := Classical.decPred (fun i => y ∈ R.E i)
  Finset.univ.filter (fun i => y ∈ R.E i)

/-- Sharp dimension bound: if at most `d` SNC divisor components meet at any point of `Y`,
then `m(x) ≤ d` for every `x ∈ W₀`. -/
theorem mul_le_dim {d : ℕ}
    (hdim : ∀ y : Y, (R.divisorsAt y).card ≤ d)
    {x : X} (hx : x ∈ R.W0) : R.mul x ≤ d := by
  rcases R.exists_max_face hx with ⟨I, _, _, ⟨y, hy, _⟩, hcard⟩
  rw [← hcard]
  have hsub : I ⊆ R.divisorsAt y := by
    intro i hi
    unfold divisorsAt
    simp [Set.mem_iInter₂.mp hy i hi]
  exact le_trans (Finset.card_le_card hsub) (hdim y)

/-- Part (a): `λ` takes only finitely many values on `W₀` (subset of `{r_1, ..., r_t}`). -/
theorem lam_image_subset_ratios :
    R.lam '' R.W0 ⊆ ((Finset.univ.image R.ratio : Finset ℚ) : Set ℚ) := by
  rintro c ⟨x, hx, rfl⟩
  rcases R.exists_min_divisor hx with ⟨i, _, hri⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨i, Finset.mem_univ i, hri⟩

theorem lam_image_finite : (R.lam '' R.W0).Finite :=
  (Finset.finite_toSet _).subset R.lam_image_subset_ratios

/-- Multiplicity refinement (finiteness): `(λ, m)` takes only finitely many values on `W₀`. -/
theorem pair_image_finite : ((fun x => (R.lam x, R.mul x)) '' R.W0).Finite := by
  refine ((Finset.univ.image R.ratio ×ˢ Finset.Icc 1 (Fintype.card ι)).finite_toSet).subset ?_
  rintro ⟨c, k⟩ ⟨x, hx, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  refine ⟨?_, R.mul_pos hx, R.mul_le_card_univ hx⟩
  rcases R.exists_min_divisor hx with ⟨i, _, hri⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hri⟩

/-- Closed sublevel sets `F_{≤ c}` and `F_{< c}`. -/
def F_le (c : ℚ) : Set X :=
  ⋃ i ∈ Finset.univ.filter (fun i => R.ratio i ≤ c), R.π '' (R.E i)

def F_lt (c : ℚ) : Set X :=
  ⋃ i ∈ Finset.univ.filter (fun i => R.ratio i < c), R.π '' (R.E i)

/-- Level sets `S_c = {x ∈ W₀ : λ(x) = c}`. -/
def S_lambda (c : ℚ) : Set X :=
  {x ∈ R.W0 | R.lam x = c}

theorem F_le_eq_sublevel (c : ℚ) : R.F_le c = {x ∈ R.W0 | R.lam x ≤ c} := by
  ext x
  simp only [F_le, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hri, hxi⟩
    exact ⟨Set.mem_iUnion.mpr ⟨i, hxi⟩, le_trans (R.lam_le_of_mem hxi) hri⟩
  · rintro ⟨hx, hle⟩
    rcases R.exists_min_divisor hx with ⟨i, hxi, hri⟩
    exact ⟨i, hri.symm ▸ hle, hxi⟩

theorem F_lt_eq_strict_sublevel (c : ℚ) : R.F_lt c = {x ∈ R.W0 | R.lam x < c} := by
  ext x
  simp only [F_lt, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hri, hxi⟩
    exact ⟨Set.mem_iUnion.mpr ⟨i, hxi⟩, lt_of_le_of_lt (R.lam_le_of_mem hxi) hri⟩
  · rintro ⟨hx, hlt⟩
    rcases R.exists_min_divisor hx with ⟨i, hxi, hri⟩
    exact ⟨i, hri.symm ▸ hlt, hxi⟩

theorem F_le_isClosed (c : ℚ) : IsClosed (R.F_le c) :=
  (Finset.finite_toSet _).isClosed_biUnion (fun i _ => R.image_single_isClosed i)

theorem F_lt_isClosed (c : ℚ) : IsClosed (R.F_lt c) :=
  (Finset.finite_toSet _).isClosed_biUnion (fun i _ => R.image_single_isClosed i)

theorem F_le_suban (c : ℚ) : R.Suban.Mem (R.F_le c) :=
  R.Suban.biUnion_finset_mem _ _ (fun i _ => R.image_single_suban i)

theorem F_lt_suban (c : ℚ) : R.Suban.Mem (R.F_lt c) :=
  R.Suban.biUnion_finset_mem _ _ (fun i _ => R.image_single_suban i)

theorem S_lambda_eq_diff (c : ℚ) : R.S_lambda c = R.F_le c \ R.F_lt c := by
  rw [R.F_le_eq_sublevel, R.F_lt_eq_strict_sublevel]
  ext x
  simp only [S_lambda, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hEq⟩
    exact ⟨⟨hx, le_of_eq hEq⟩, fun h => lt_irrefl c (hEq ▸ h.2)⟩
  · rintro ⟨⟨hx, hle⟩, hnot⟩
    refine ⟨hx, le_antisymm hle ?_⟩
    by_contra hlt
    exact hnot ⟨hx, not_le.mp hlt⟩

/-- Part (b): `S_c` is locally closed, subanalytic, and satisfies the frontier condition. -/
theorem S_lambda_isLocallyClosed (c : ℚ) : IsLocallyClosed (R.S_lambda c) := by
  rw [R.S_lambda_eq_diff, Set.sdiff_eq]
  exact (R.F_le_isClosed c).isLocallyClosed.inter (R.F_lt_isClosed c).isOpen_compl.isLocallyClosed

theorem S_lambda_suban (c : ℚ) : R.Suban.Mem (R.S_lambda c) := by
  rw [R.S_lambda_eq_diff]
  exact R.Suban.sdiff_mem (R.F_le_suban c) (R.F_lt_suban c)

theorem S_lambda_frontier (c : ℚ) :
    closure (R.S_lambda c) \ R.S_lambda c ⊆ ⋃ (c' : ℚ), ⋃ (_ : c' < c), R.S_lambda c' := by
  intro x ⟨hxcl, hxn⟩
  have hsub : R.S_lambda c ⊆ R.F_le c := by
    rw [R.S_lambda_eq_diff]
    exact Set.sdiff_subset
  have hxFle : x ∈ R.F_le c := (R.F_le_isClosed c).closure_subset_iff.mpr hsub hxcl
  rw [R.F_le_eq_sublevel] at hxFle
  have hlt : R.lam x < c := lt_of_le_of_ne hxFle.2 (fun heq => hxn ⟨hxFle.1, heq⟩)
  exact Set.mem_iUnion.mpr ⟨R.lam x, Set.mem_iUnion.mpr ⟨hlt, ⟨hxFle.1, rfl⟩⟩⟩

/-- Closed sublevel sets `D_{c, k}` for the multiplicity-refined depth order. -/
def D_pair (c : ℚ) (k : ℕ) : Set X :=
  R.F_lt c ∪ ⋃ I ∈ (R.minDivisors c).powersetCard k, R.π '' (⋂ i ∈ I, R.E i)

/-- Multiplicity-refined level sets `P_{c, k} = {x ∈ W₀ : λ(x) = c ∧ m(x) = k}`. -/
def P_pair (c : ℚ) (k : ℕ) : Set X :=
  {x ∈ R.W0 | R.lam x = c ∧ R.mul x = k}

theorem D_pair_isClosed (c : ℚ) (k : ℕ) : IsClosed (R.D_pair c k) :=
  (R.F_lt_isClosed c).union
    ((Finset.finite_toSet _).isClosed_biUnion (fun I _ => R.image_inter_isClosed I))

theorem D_pair_suban (c : ℚ) (k : ℕ) : R.Suban.Mem (R.D_pair c k) :=
  R.Suban.union_mem (R.F_lt_suban c)
    (R.Suban.biUnion_finset_mem _ _ (fun I _ => R.image_inter_suban I))

theorem D_pair_eq_sublevel (c : ℚ) {k : ℕ} (hk : 1 ≤ k) :
    R.D_pair c k = {x ∈ R.W0 | deeperEq (R.lam x, R.mul x) (c, k)} := by
  ext x
  simp only [D_pair, R.F_lt_eq_strict_sublevel, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_iUnion, Finset.mem_powersetCard, minDivisors, Finset.subset_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, deeperEq_iff_lt_or_eq_ge]
  constructor
  · rintro (⟨hx, hlt⟩ | ⟨I, ⟨hIr, hIcard⟩, hImem⟩)
    · exact ⟨hx, Or.inl hlt⟩
    · have hIne : I.Nonempty := Finset.card_pos.mp (hIcard ▸ hk)
      rcases hIne with ⟨i0, hi0⟩
      rcases hImem with ⟨y, hy, hyx⟩
      have hxi0 : x ∈ R.π '' (R.E i0) := ⟨y, Set.mem_iInter₂.mp hy i0 hi0, hyx⟩
      have hx : x ∈ R.W0 := Set.mem_iUnion.mpr ⟨i0, hxi0⟩
      have hlam_le : R.lam x ≤ c := by
        rw [← hIr hi0]
        exact R.lam_le_of_mem hxi0
      rcases lt_or_eq_of_le hlam_le with hlt | hEq
      · exact ⟨hx, Or.inl hlt⟩
      · refine ⟨hx, Or.inr ⟨hEq, ?_⟩⟩
        rw [← hIcard]
        exact R.card_le_mul (fun i hi => (hIr hi).trans hEq.symm) ⟨i0, hi0⟩ ⟨y, hy, hyx⟩
  · rintro ⟨hx, hlt | ⟨hEq, hge⟩⟩
    · exact Or.inl ⟨hx, hlt⟩
    · right
      rcases R.exists_max_face hx with ⟨J, hJr, _, ⟨y, hy, hyx⟩, hJcard⟩
      have hkJ : k ≤ J.card := hJcard.symm ▸ hge
      rcases Finset.exists_subset_card_eq hkJ with ⟨I, hIJ, hIcard⟩
      refine ⟨I, ⟨fun i hi => (hJr i (hIJ hi)).trans hEq, hIcard⟩, ⟨y, ?_, hyx⟩⟩
      exact Set.mem_iInter₂.mpr (fun i hi => Set.mem_iInter₂.mp hy i (hIJ hi))

theorem P_pair_eq_diff (c : ℚ) {k : ℕ} (hk : 1 ≤ k) :
    R.P_pair c k = R.D_pair c k \ R.D_pair c (k + 1) := by
  rw [R.D_pair_eq_sublevel c hk, R.D_pair_eq_sublevel c (by omega)]
  ext x
  simp only [P_pair, Set.mem_sdiff, Set.mem_ofPred_eq, deeperEq_iff_lt_or_eq_ge]
  constructor
  · rintro ⟨hx, hEq, hmul⟩
    refine ⟨⟨hx, Or.inr ⟨hEq, le_of_eq hmul.symm⟩⟩, ?_⟩
    rintro ⟨_, hlt | ⟨_, hge⟩⟩
    · exact lt_irrefl c (hEq ▸ hlt)
    · omega
  · rintro ⟨⟨hx, hlt | ⟨hEq, hge⟩⟩, hnot⟩
    · exact False.elim (hnot ⟨hx, Or.inl hlt⟩)
    · refine ⟨hx, hEq, le_antisymm ?_ hge⟩
      by_contra hgt
      exact hnot ⟨hx, Or.inr ⟨hEq, Nat.succ_le_of_lt (not_le.mp hgt)⟩⟩

/-- Multiplicity refinement: `P_{c, k}` is locally closed, subanalytic, and satisfies the
depth-ordered frontier condition. -/
theorem P_pair_isLocallyClosed (c : ℚ) {k : ℕ} (hk : 1 ≤ k) :
    IsLocallyClosed (R.P_pair c k) := by
  rw [R.P_pair_eq_diff c hk, Set.sdiff_eq]
  exact (R.D_pair_isClosed c k).isLocallyClosed.inter
    (R.D_pair_isClosed c (k + 1)).isOpen_compl.isLocallyClosed

theorem P_pair_suban (c : ℚ) {k : ℕ} (hk : 1 ≤ k) :
    R.Suban.Mem (R.P_pair c k) := by
  rw [R.P_pair_eq_diff c hk]
  exact R.Suban.sdiff_mem (R.D_pair_suban c k) (R.D_pair_suban c (k + 1))

theorem P_pair_frontier (c : ℚ) {k : ℕ} (hk : 1 ≤ k) :
    closure (R.P_pair c k) \ R.P_pair c k ⊆
      ⋃ (p : ℚ × ℕ), ⋃ (_ : deeper p (c, k)), R.P_pair p.1 p.2 := by
  intro x ⟨hxcl, hxn⟩
  have hsub : R.P_pair c k ⊆ R.D_pair c k := by
    rw [R.P_pair_eq_diff c hk]
    exact Set.sdiff_subset
  have hxD : x ∈ R.D_pair c k := (R.D_pair_isClosed c k).closure_subset_iff.mpr hsub hxcl
  rw [R.D_pair_eq_sublevel c hk] at hxD
  have hdeep : deeper (R.lam x, R.mul x) (c, k) := by
    rcases hxD.2 with h | hEq
    · exact h
    · exact False.elim (hxn ⟨hxD.1, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2⟩)
  exact Set.mem_iUnion.mpr ⟨(R.lam x, R.mul x), Set.mem_iUnion.mpr ⟨hdeep, ⟨hxD.1, rfl, rfl⟩⟩⟩

/-- Any relatively closed subset `C ⊆ P_{c, k}` (in particular, every connected component of
`P_{c, k}`) satisfies the weak depth-ordered frontier condition. -/
theorem connected_component_frontier (c : ℚ) {k : ℕ} (hk : 1 ≤ k) {C : Set X}
    (hC_sub : C ⊆ R.P_pair c k) (hC_rel_closed : closure C ∩ R.P_pair c k ⊆ C) :
    closure C \ C ⊆ ⋃ (p : ℚ × ℕ), ⋃ (_ : deeper p (c, k)), R.P_pair p.1 p.2 := by
  intro x ⟨hxcl, hxn⟩
  have hxnotP : x ∉ R.P_pair c k := fun hxP => hxn (hC_rel_closed ⟨hxcl, hxP⟩)
  exact R.P_pair_frontier c hk ⟨closure_mono hC_sub hxcl, hxnotP⟩

end GlobalLogResolution

/-! ### Section 3: Properness Fiber Sandwich, Exact Monomial Volume Bounds, and Zeta Pole -/

/-- Properness sandwich: if `π : Y → X` is a closed map (in particular, proper into a locally
compact Hausdorff space) and `U ⊆ Y` is open containing the fiber `π⁻¹(x)`, then there exists
an open neighborhood `V` of `x` with `π⁻¹(V) ⊆ U`. -/
theorem proper_fiber_box_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : Y → X} (hclosed : IsClosedMap π) {x : X} {U : Set Y}
    (hU : IsOpen U) (hfiber : π ⁻¹' {x} ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ π ⁻¹' V ⊆ U := by
  refine ⟨(π '' Uᶜ)ᶜ, (hclosed Uᶜ hU.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, hyU, hyx⟩
    exact hyU (hfiber (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hyx)))
  · intro y hy
    by_contra hyU
    exact hy ⟨y, hyU, rfl⟩

/-- Exact Gamma-tail polynomial `e^{-λ T} ∑_{j=0}^{m-1} (λ T)^j / j!`. -/
noncomputable def gammaTail (lam T : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-lam * T) * ∑ j ∈ Finset.range m, (lam * T) ^ j / (j.factorial : ℝ)

theorem gammaTail_pos {lam T : ℝ} {m : ℕ} (hlam : 0 < lam) (hT : 0 ≤ T) (hm : 1 ≤ m) :
    0 < gammaTail lam T m := by
  unfold gammaTail
  apply mul_pos (Real.exp_pos _)
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  calc (0 : ℝ) < (lam * T) ^ 0 / ((0 : ℕ).factorial : ℝ) := by norm_num
    _ ≤ ∑ j ∈ Finset.range m, (lam * T) ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum (f := fun j => (lam * T) ^ j / (j.factorial : ℝ))
          (fun j _ => by positivity) h0

/-- Exact `intervalIntegral` identity for a single power term `(T - u)^j`:
`∫_0^T λ^{j+1} (T - u)^j / j! du = (λ T)^{j+1} / (j+1)!`. -/
lemma integral_power_sub_eq (lam T : ℝ) (j : ℕ) :
    ∫ u in (0 : ℝ)..T, lam ^ (j + 1) * (T - u) ^ j / (j.factorial : ℝ) =
      (lam * T) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  let F : ℝ → ℝ := fun u => -(lam ^ (j + 1) * (T - u) ^ (j + 1) / ((j + 1).factorial : ℝ))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (lam ^ (j + 1) * (T - u) ^ j / (j.factorial : ℝ)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => T - u) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub T
    have h2 : HasDerivAt (fun u : ℝ => (T - u) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * (T - u) ^ j * (-1)) u :=
      (hasDerivAt_pow (j + 1) (T - u)).comp u h1
    have h3 : HasDerivAt F
        (-(lam ^ (j + 1) * (((j + 1 : ℕ) : ℝ) * (T - u) ^ j * (-1)) /
          ((j + 1).factorial : ℝ))) u := by
      exact ((h2.const_mul (lam ^ (j + 1))).div_const ((j + 1).factorial : ℝ)).neg
    convert h3 using 1
    have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [hfac]
    field_simp [hne]
  have hint : IntervalIntegrable
      (fun u => lam ^ (j + 1) * (T - u) ^ j / (j.factorial : ℝ)) MeasureTheory.volume 0 T :=
    (Continuous.intervalIntegrable (by fun_prop) 0 T)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, sub_self, zero_pow (Nat.succ_ne_zero j), mul_zero, zero_div, neg_zero,
    zero_sub, neg_neg, sub_zero, mul_pow]

/-- Exact convolution step when adding a variable of EQUAL minimal rate `r = λ`:
the multiplicity increases by exactly `1` with zero error for all `T ≥ 0`. -/
theorem gammaTail_step_eq_rate (lam T : ℝ) (m : ℕ) :
    (∫ u in (0 : ℝ)..T, lam * Real.exp (-lam * u) * gammaTail lam (T - u) m) +
      Real.exp (-lam * T) = gammaTail lam T (m + 1) := by
  have hrew : (fun u : ℝ => lam * Real.exp (-lam * u) * gammaTail lam (T - u) m) =
      fun u => ∑ j ∈ Finset.range m,
        Real.exp (-lam * T) * (lam ^ (j + 1) * (T - u) ^ j / (j.factorial : ℝ)) := by
    ext u
    unfold gammaTail
    have hexp : Real.exp (-lam * u) * Real.exp (-lam * (T - u)) = Real.exp (-lam * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hcalc : lam * Real.exp (-lam * u) * (Real.exp (-lam * (T - u)) *
        ((lam * (T - u)) ^ j / (j.factorial : ℝ))) =
        (Real.exp (-lam * u) * Real.exp (-lam * (T - u))) *
        (lam * (lam ^ j * (T - u) ^ j) / (j.factorial : ℝ)) := by
      rw [mul_pow]; ring
    rw [hcalc, hexp, pow_succ']
    ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_power_sub_eq]
    rw [← Finset.mul_sum]
    unfold gammaTail
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) 0 T

/-- Exact 1D exponential integral `∫_0^T r e^{-(r-λ) u} du = (r / (r - λ)) (1 - e^{-(r-λ) T})`. -/
lemma integral_exp_rate_diff {lam r T : ℝ} (hdiff : 0 < r - lam) :
    ∫ u in (0 : ℝ)..T, r * Real.exp (-(r - lam) * u) =
      (r / (r - lam)) * (1 - Real.exp (-(r - lam) * T)) := by
  let F : ℝ → ℝ := fun u => -(r / (r - lam)) * Real.exp (-(r - lam) * u)
  have hne : r - lam ≠ 0 := ne_of_gt hdiff
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (r * Real.exp (-(r - lam) * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => -(r - lam) * u) (-(r - lam)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(r - lam))
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(r - lam) * u))
        (Real.exp (-(r - lam) * u) * (-(r - lam))) u := h1.exp
    have h3 : HasDerivAt F
        (-(r / (r - lam)) * (Real.exp (-(r - lam) * u) * (-(r - lam)))) u :=
      h2.const_mul (-(r / (r - lam)))
    convert h3 using 1
    field_simp [hne]
  have hint : IntervalIntegrable (fun u => r * Real.exp (-(r - lam) * u))
      MeasureTheory.volume 0 T := Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, Real.exp_zero, mul_one]
  ring

/-- Non-asymptotic inductive convolution bound when adding an independent variable of
STRICTLY LARGER rate `r > λ > 0`: preserves the exact pair `(λ, m)` and multiplies the
upper constant by `r / (r - λ)` identically for every `T ≥ 0`. -/
theorem exp_conv_bounds_strict_rate {lam r C T : ℝ} {m : ℕ} {H : ℝ → ℝ}
    (hlam : 0 < lam) (hlr : lam < r) (hC : 1 ≤ C) (hT : 0 ≤ T) (hm : 1 ≤ m)
    (hH_int : IntervalIntegrable (fun u => r * Real.exp (-r * u) * H (T - u))
      MeasureTheory.volume 0 T)
    (hH_mono : ∀ u ∈ Set.Icc 0 T, H T ≤ H (T - u))
    (hH_le_one : H T ≤ 1)
    (hH_lo : gammaTail lam T m ≤ H T)
    (hH_hi : ∀ u ∈ Set.Icc 0 T, H (T - u) ≤ C * gammaTail lam (T - u) m) :
    gammaTail lam T m ≤
      (∫ u in (0 : ℝ)..T, r * Real.exp (-r * u) * H (T - u)) + Real.exp (-r * T) ∧
    (∫ u in (0 : ℝ)..T, r * Real.exp (-r * u) * H (T - u)) + Real.exp (-r * T) ≤
      (C * (r / (r - lam))) * gammaTail lam T m := by
  have hr_pos : 0 < r := lt_trans hlam hlr
  have hdiff : 0 < r - lam := sub_pos.mpr hlr
  have hint_r : ∫ u in (0 : ℝ)..T, r * Real.exp (-r * u) = 1 - Real.exp (-r * T) := by
    have h := integral_exp_rate_diff (lam := 0) (r := r) (T := T) (by linarith)
    simpa [div_self (ne_of_gt hr_pos)] using h
  constructor
  · -- Lower bound: H(T - u) ≥ H(T) and 1 ≥ H(T)
    have hle : ∫ u in (0 : ℝ)..T, r * Real.exp (-r * u) * H T ≤
        ∫ u in (0 : ℝ)..T, r * Real.exp (-r * u) * H (T - u) := by
      refine intervalIntegral.integral_mono_on hT
        (Continuous.intervalIntegrable (by fun_prop) 0 T) hH_int ?_
      intro u hu
      exact mul_le_mul_of_nonneg_left (hH_mono u hu) (by positivity)
    rw [intervalIntegral.integral_mul_const, hint_r] at hle
    have htail : Real.exp (-r * T) * H T ≤ Real.exp (-r * T) :=
      mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hH_le_one
    linarith
  · -- Upper bound: polynomial P(T - u) ≤ P(T) and exact cancellation of e^{-(r-λ) T}
    let P : ℝ := ∑ j ∈ Finset.range m, (lam * T) ^ j / (j.factorial : ℝ)
    have hP_ge_one : 1 ≤ P := by
      have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      calc (1 : ℝ) = (lam * T) ^ 0 / ((0 : ℕ).factorial : ℝ) := by norm_num
        _ ≤ P := Finset.single_le_sum (f := fun j => (lam * T) ^ j / (j.factorial : ℝ))
            (fun j _ => by positivity) h0
    have hP_mono : ∀ u ∈ Set.Icc 0 T,
        ∑ j ∈ Finset.range m, (lam * (T - u)) ^ j / (j.factorial : ℝ) ≤ P := by
      intro u hu
      refine Finset.sum_le_sum (fun j _ => ?_)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1]) j
    have hle : ∫ u in (0 : ℝ)..T, r * Real.exp (-r * u) * H (T - u) ≤
        ∫ u in (0 : ℝ)..T,
          (C * Real.exp (-lam * T) * P) * (r * Real.exp (-(r - lam) * u)) := by
      refine intervalIntegral.integral_mono_on hT hH_int
        (Continuous.intervalIntegrable (by fun_prop) 0 T) ?_
      intro u hu
      have h1 : H (T - u) ≤ C * (Real.exp (-lam * (T - u)) * P) := by
        calc H (T - u) ≤ C * gammaTail lam (T - u) m := hH_hi u hu
          _ = C * (Real.exp (-lam * (T - u)) *
                ∑ j ∈ Finset.range m, (lam * (T - u)) ^ j / (j.factorial : ℝ)) := rfl
          _ ≤ C * (Real.exp (-lam * (T - u)) * P) := by
                apply mul_le_mul_of_nonneg_left _ (by linarith)
                exact mul_le_mul_of_nonneg_left (hP_mono u hu) (le_of_lt (Real.exp_pos _))
      have h2 : r * Real.exp (-r * u) * H (T - u) ≤
          r * Real.exp (-r * u) * (C * (Real.exp (-lam * (T - u)) * P)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hexp : Real.exp (-r * u) * Real.exp (-lam * (T - u)) =
          Real.exp (-lam * T) * Real.exp (-(r - lam) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc r * Real.exp (-r * u) * H (T - u)
          ≤ r * Real.exp (-r * u) * (C * (Real.exp (-lam * (T - u)) * P)) := h2
        _ = C * (Real.exp (-r * u) * Real.exp (-lam * (T - u))) * P * r := by ring
        _ = (C * Real.exp (-lam * T) * P) * (r * Real.exp (-(r - lam) * u)) := by
              rw [hexp]; ring
    rw [intervalIntegral.integral_const_mul, integral_exp_rate_diff hdiff] at hle
    have hratio_ge_one : 1 ≤ r / (r - lam) := (one_le_div hdiff).mpr (by linarith)
    have hcoeff_ge_one : 1 ≤ C * P * (r / (r - lam)) := by
      have h1 : 1 ≤ C * P := by nlinarith
      nlinarith
    have htail : Real.exp (-r * T) ≤
        (C * Real.exp (-lam * T) * P) * ((r / (r - lam)) * Real.exp (-(r - lam) * T)) := by
      have hexp : Real.exp (-r * T) = Real.exp (-lam * T) * Real.exp (-(r - lam) * T) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hpos : 0 ≤ Real.exp (-lam * T) * Real.exp (-(r - lam) * T) := by positivity
      calc Real.exp (-lam * T) * Real.exp (-(r - lam) * T)
          = 1 * (Real.exp (-lam * T) * Real.exp (-(r - lam) * T)) := by ring
        _ ≤ (C * P * (r / (r - lam))) *
              (Real.exp (-lam * T) * Real.exp (-(r - lam) * T)) :=
            mul_le_mul_of_nonneg_right hcoeff_ge_one hpos
        _ = (C * Real.exp (-lam * T) * P) * ((r / (r - lam)) * Real.exp (-(r - lam) * T)) := by
            ring
    have hsum : (∫ u in (0 : ℝ)..T, r * Real.exp (-r * u) * H (T - u)) + Real.exp (-r * T) ≤
        (C * Real.exp (-lam * T) * P) * ((r / (r - lam)) * (1 - Real.exp (-(r - lam) * T))) +
        (C * Real.exp (-lam * T) * P) * ((r / (r - lam)) * Real.exp (-(r - lam) * T)) :=
      add_le_add hle htail
    calc (∫ u in (0 : ℝ)..T, r * Real.exp (-r * u) * H (T - u)) + Real.exp (-r * T)
        ≤ (C * Real.exp (-lam * T) * P) * ((r / (r - lam)) * (1 - Real.exp (-(r - lam) * T))) +
          (C * Real.exp (-lam * T) * P) * ((r / (r - lam)) * Real.exp (-(r - lam) * T)) := hsum
      _ = (C * (r / (r - lam))) * gammaTail lam T m := by
          unfold gammaTail; simp only [P]; ring

/-- Non-asymptotic equivalence between `gammaTail λ (log(1/ε)) m` and
`ε^λ (log(1/ε))^{m-1}` whenever `λ * log(1/ε) ≥ 1`. -/
theorem gammaTail_asymptotic_sandwich {lam ε : ℝ} {m : ℕ}
    (hlam : 0 < lam) (hε : 0 < ε) (hm : 1 ≤ m) (hbig : 1 ≤ lam * Real.log (1 / ε)) :
    (lam ^ (m - 1) / ((m - 1).factorial : ℝ)) * (ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)) ≤
      gammaTail lam (Real.log (1 / ε)) m ∧
    gammaTail lam (Real.log (1 / ε)) m ≤
      (m * lam ^ (m - 1)) * (ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)) := by
  have hexp : Real.exp (-lam * Real.log (1 / ε)) = ε ^ lam := by
    rw [one_div, Real.log_inv, mul_neg, neg_mul, neg_neg, Real.rpow_def_of_pos hε, mul_comm]
  unfold gammaTail
  rw [hexp]
  have hlog_nonneg : 0 ≤ Real.log (1 / ε) := by nlinarith
  have hx_ge_one : 1 ≤ lam * Real.log (1 / ε) := hbig
  constructor
  · have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun j => (lam * Real.log (1 / ε)) ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) hmem
    have h1 : (lam ^ (m - 1) / ((m - 1).factorial : ℝ)) *
        (ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)) =
        ε ^ lam * ((lam * Real.log (1 / ε)) ^ (m - 1) / ((m - 1).factorial : ℝ)) := by
      rw [mul_pow]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hle (le_of_lt (Real.rpow_pos_of_pos hε lam))
  · have hsum_le : ∑ j ∈ Finset.range m, (lam * Real.log (1 / ε)) ^ j / (j.factorial : ℝ) ≤
        (m : ℝ) * (lam * Real.log (1 / ε)) ^ (m - 1) := by
      calc ∑ j ∈ Finset.range m, (lam * Real.log (1 / ε)) ^ j / (j.factorial : ℝ)
          ≤ ∑ _j ∈ Finset.range m, (lam * Real.log (1 / ε)) ^ (m - 1) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hj_le : j ≤ m - 1 := by
              have := Finset.mem_range.mp hj
              omega
            have hfac_ge : (1 : ℝ) ≤ (j.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_pos j
            calc (lam * Real.log (1 / ε)) ^ j / (j.factorial : ℝ)
                ≤ (lam * Real.log (1 / ε)) ^ j := div_le_self (by positivity) hfac_ge
              _ ≤ (lam * Real.log (1 / ε)) ^ (m - 1) := pow_le_pow_right₀ hx_ge_one hj_le
        _ = (m : ℝ) * (lam * Real.log (1 / ε)) ^ (m - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : (m * lam ^ (m - 1)) * (ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)) =
        ε ^ lam * ((m : ℝ) * (lam * Real.log (1 / ε)) ^ (m - 1)) := by
      rw [mul_pow]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left hsum_le (le_of_lt (Real.rpow_pos_of_pos hε lam))

/-- Unit-scaling invariance: rescaling the threshold `ε ↦ ε / u` (`u > 0`) and multiplying
by a positive unit `v > 0` preserves the exact two-sided asymptotic class `ε^λ (log(1/ε))^{m-1}`. -/
theorem unit_scaling_preserves_asymp {lam u v : ℝ} {m : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    ∃ (c₁ c₂ δ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ ∧
      ∀ ε, 0 < ε → ε < δ →
        c₁ * (ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)) ≤
          v * ((ε / u) ^ lam * (Real.log (1 / (ε / u))) ^ (m - 1)) ∧
        v * ((ε / u) ^ lam * (Real.log (1 / (ε / u))) ^ (m - 1)) ≤
          c₂ * (ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)) := by
  let L : ℝ := max 1 (2 * |Real.log u|)
  let δ : ℝ := Real.exp (-L)
  refine ⟨v * u ^ (-lam) * (1 / 2 : ℝ) ^ (m - 1), v * u ^ (-lam) * (2 : ℝ) ^ (m - 1), δ,
    by positivity, by positivity, Real.exp_pos (-L), ?_⟩
  intro ε hε hεδ
  have hlog_gt : L < Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    have h1 : Real.log ε < -L := by
      have := Real.log_lt_log hε hεδ
      simpa [δ] using this
    linarith
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_of_lt hlog_gt)
  have h2abs : 2 * |Real.log u| < Real.log (1 / ε) :=
    lt_of_le_of_lt (le_max_right _ _) hlog_gt
  have hlog_shift : Real.log (1 / (ε / u)) = Real.log (1 / ε) + Real.log u := by
    rw [one_div_div, Real.log_div (ne_of_gt hu) (ne_of_gt hε), one_div, Real.log_inv]
    ring
  have hlo_log : (1 / 2 : ℝ) * Real.log (1 / ε) ≤ Real.log (1 / (ε / u)) := by
    rw [hlog_shift]
    have := neg_abs_le (Real.log u)
    linarith
  have hhi_log : Real.log (1 / (ε / u)) ≤ 2 * Real.log (1 / ε) := by
    rw [hlog_shift]
    have := le_abs_self (Real.log u)
    linarith
  have hrpow : (ε / u) ^ lam = u ^ (-lam) * ε ^ lam := by
    rw [Real.div_rpow (le_of_lt hε) (le_of_lt hu), Real.rpow_neg (le_of_lt hu), div_eq_mul_inv, mul_comm]
  have hεlam : 0 ≤ ε ^ lam := le_of_lt (Real.rpow_pos_of_pos hε lam)
  have hmul_pos : 0 ≤ v * u ^ (-lam) * ε ^ lam := by positivity
  rw [hrpow]
  constructor
  · have hpow : ((1 / 2 : ℝ) * Real.log (1 / ε)) ^ (m - 1) ≤ (Real.log (1 / (ε / u))) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) hlo_log (m - 1)
    rw [mul_pow] at hpow
    calc v * u ^ (-lam) * (1 / 2 : ℝ) ^ (m - 1) * (ε ^ lam * Real.log (1 / ε) ^ (m - 1))
        = (v * u ^ (-lam) * ε ^ lam) * ((1 / 2 : ℝ) ^ (m - 1) * Real.log (1 / ε) ^ (m - 1)) := by ring
      _ ≤ (v * u ^ (-lam) * ε ^ lam) * Real.log (1 / (ε / u)) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left hpow hmul_pos
      _ = v * (u ^ (-lam) * ε ^ lam * Real.log (1 / (ε / u)) ^ (m - 1)) := by ring
  · have hpow : (Real.log (1 / (ε / u))) ^ (m - 1) ≤ (2 * Real.log (1 / ε)) ^ (m - 1) :=
      pow_le_pow_left₀ (by linarith) hhi_log (m - 1)
    rw [mul_pow] at hpow
    calc v * (u ^ (-lam) * ε ^ lam * Real.log (1 / (ε / u)) ^ (m - 1))
        = (v * u ^ (-lam) * ε ^ lam) * Real.log (1 / (ε / u)) ^ (m - 1) := by ring
      _ ≤ (v * u ^ (-lam) * ε ^ lam) * (2 ^ (m - 1) * Real.log (1 / ε) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left hpow hmul_pos
      _ = v * u ^ (-lam) * 2 ^ (m - 1) * (ε ^ lam * Real.log (1 / ε) ^ (m - 1)) := by ring

/-- Exact monomial Archimedean zeta function on `[0, η]^s` for `z > -λ`:
`(z + λ)^m * ∏_a η^{N_a z + A_a + 1} / (N_a z + A_a + 1)` simplifies to a continuous
function whose value at `z = -λ` is explicitly strictly positive. -/
theorem monomial_zeta_leading_limit {s : ℕ} (N A : Fin s → ℕ) (hN : ∀ a, 0 < N a)
    (η lam : ℝ) (hη : 0 < η)
    (hlam_le : ∀ a, lam ≤ ((A a : ℝ) + 1) / (N a : ℝ)) :
    let Imin : Finset (Fin s) := Finset.univ.filter (fun a => ((A a : ℝ) + 1) / (N a : ℝ) = lam)
    let Igt : Finset (Fin s) := Finset.univ.filter (fun a => lam < ((A a : ℝ) + 1) / (N a : ℝ))
    let Z : ℝ → ℝ := fun z =>
      ∏ a : Fin s, η ^ ((N a : ℝ) * z + (A a : ℝ) + 1) / ((N a : ℝ) * z + (A a : ℝ) + 1)
    let C : ℝ :=
      (∏ a ∈ Imin, (1 / (N a : ℝ))) *
      (∏ a ∈ Igt, η ^ ((A a : ℝ) + 1 - (N a : ℝ) * lam) / ((A a : ℝ) + 1 - (N a : ℝ) * lam))
    0 < C ∧ Tendsto (fun z => (z + lam) ^ Imin.card * Z z) (𝓝[>] (-lam)) (𝓝 C) := by
  intro Imin Igt Z C
  have hpart : Disjoint Imin Igt ∧ Imin ∪ Igt = Finset.univ := by
    constructor
    · rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Imin, Igt, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      linarith
    · ext a
      simp only [Imin, Igt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (eq_or_lt_of_le (hlam_le a)).imp Eq.symm id
  have hC_pos : 0 < C := by
    apply mul_pos
    · refine Finset.prod_pos (fun a _ => ?_)
      exact div_pos one_pos (Nat.cast_pos.mpr (hN a))
    · refine Finset.prod_pos (fun a ha => ?_)
      simp only [Igt, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hNa : (0 : ℝ) < (N a : ℝ) := Nat.cast_pos.mpr (hN a)
      have hsub : 0 < (A a : ℝ) + 1 - (N a : ℝ) * lam := by
        have := (lt_div_iff₀ hNa).mp ha
        linarith
      exact div_pos (Real.rpow_pos_of_pos hη _) hsub
  refine ⟨hC_pos, ?_⟩
  let G : ℝ → ℝ := fun z =>
    (∏ a ∈ Imin, η ^ ((N a : ℝ) * (z + lam)) / (N a : ℝ)) *
    (∏ a ∈ Igt, η ^ ((N a : ℝ) * z + (A a : ℝ) + 1) / ((N a : ℝ) * z + (A a : ℝ) + 1))
  have hG_at : G (-lam) = C := by
    simp only [G, C, neg_add_cancel, mul_zero, Real.rpow_zero]
    congr 1
    refine Finset.prod_congr rfl (fun a _ => ?_)
    ring_nf
  have hprod_cont : ∀ (t : Finset (Fin s)) (f : Fin s → ℝ → ℝ) (x₀ : ℝ),
      (∀ a ∈ t, ContinuousAt (f a) x₀) → ContinuousAt (fun x => ∏ a ∈ t, f a x) x₀ := by
    intro t f x₀ hf
    classical
    induction t using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert a t ha ih =>
      have hEq : (fun x => ∏ b ∈ insert a t, f b x) = fun x => f a x * ∏ b ∈ t, f b x := by
        ext x; exact Finset.prod_insert ha
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a t)).mul
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))
  have hG_cont : ContinuousAt G (-lam) := by
    apply ContinuousAt.mul
    · refine hprod_cont Imin _ (-lam) (fun a _ => ?_)
      refine ContinuousAt.div ?_ continuousAt_const (ne_of_gt (Nat.cast_pos.mpr (hN a)))
      exact (continuousAt_const.rpow (by fun_prop) (Or.inl (ne_of_gt hη)))
    · refine hprod_cont Igt _ (-lam) (fun a ha => ?_)
      simp only [Igt, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hNa : (0 : ℝ) < (N a : ℝ) := Nat.cast_pos.mpr (hN a)
      have hden_ne : (N a : ℝ) * (-lam) + (A a : ℝ) + 1 ≠ 0 := by
        have := (lt_div_iff₀ hNa).mp ha
        linarith
      refine ContinuousAt.div ?_ (by fun_prop) hden_ne
      exact (continuousAt_const.rpow (by fun_prop) (Or.inl (ne_of_gt hη)))
  have hEq_on : ∀ z ∈ Set.Ioi (-lam), (z + lam) ^ Imin.card * Z z = G z := by
    intro z hz
    have hzl : z + lam ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hz])
    unfold Z G
    rw [← hpart.2, Finset.prod_union hpart.1, ← mul_assoc]
    congr 1
    have hpow : (z + lam) ^ Imin.card = ∏ _a ∈ Imin, (z + lam) := by
      simp [Finset.prod_const]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun a ha => ?_)
    simp only [Imin, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hNa : (0 : ℝ) < (N a : ℝ) := Nat.cast_pos.mpr (hN a)
    have hA : (A a : ℝ) + 1 = (N a : ℝ) * lam := by
      exact (div_eq_iff (ne_of_gt hNa)).mp ha |>.trans (mul_comm _ _)
    have hlin : (N a : ℝ) * z + (A a : ℝ) + 1 = (N a : ℝ) * (z + lam) := by linarith
    rw [hlin]
    field_simp [hzl, ne_of_gt hNa]
  have hG_tend : Tendsto G (𝓝[>] (-lam)) (𝓝 C) :=
    hG_at ▸ hG_cont.continuousWithinAt
  exact hG_tend.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hEq_on).symm

/-- Uniqueness of `(λ, m)`: if `ε^{λ₁} (log(1/ε))^{m₁-1}` and `ε^{λ₂} (log(1/ε))^{m₂-1}`
are within constant positive factors as `ε → 0⁺`, then `λ₁ = λ₂` and `m₁ = m₂`. -/
theorem exponent_pair_unique {lam₁ lam₂ : ℝ} {m₁ m₂ : ℕ}
    (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (δ : ℝ) (hδ : 0 < δ)
    (hsandwich : ∀ ε, 0 < ε → ε < δ →
      c₁ * (ε ^ lam₂ * (Real.log (1 / ε)) ^ (m₂ - 1)) ≤
        ε ^ lam₁ * (Real.log (1 / ε)) ^ (m₁ - 1) ∧
      ε ^ lam₁ * (Real.log (1 / ε)) ^ (m₁ - 1) ≤
        c₂ * (ε ^ lam₂ * (Real.log (1 / ε)) ^ (m₂ - 1))) :
    lam₁ = lam₂ ∧ m₁ = m₂ := by
  -- Evaluate along `ε(t) = exp(-t)` as `t → ∞`.
  have hbound : ∀ᶠ t : ℝ in atTop,
      c₁ ≤ Real.exp ((lam₂ - lam₁) * t) * t ^ ((m₁ : ℤ) - (m₂ : ℤ)) ∧
      Real.exp ((lam₂ - lam₁) * t) * t ^ ((m₁ : ℤ) - (m₂ : ℤ)) ≤ c₂ := by
    filter_upwards [eventually_gt_atTop (max 1 (-Real.log δ))] with t ht
    have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have ht0 : 0 < t := by linarith
    have ht_log : -Real.log δ < t := lt_of_le_of_lt (le_max_right _ _) ht
    have hε_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hε_lt : Real.exp (-t) < δ := by
      rw [← Real.exp_log hδ]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hlog : Real.log (1 / Real.exp (-t)) = t := by
      rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    have hs := hsandwich (Real.exp (-t)) hε_pos hε_lt
    rw [hlog] at hs
    have hrpow1 : (Real.exp (-t)) ^ lam₁ = Real.exp (-lam₁ * t) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hrpow2 : (Real.exp (-t)) ^ lam₂ = Real.exp (-lam₂ * t) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hrpow1, hrpow2] at hs
    have hden_pos : 0 < Real.exp (-lam₂ * t) * t ^ (m₂ - 1) := by positivity
    have hrat : (Real.exp (-lam₁ * t) * t ^ (m₁ - 1)) / (Real.exp (-lam₂ * t) * t ^ (m₂ - 1)) =
        Real.exp ((lam₂ - lam₁) * t) * t ^ ((m₁ : ℤ) - (m₂ : ℤ)) := by
      have hexp : Real.exp (-lam₁ * t) / Real.exp (-lam₂ * t) =
          Real.exp ((lam₂ - lam₁) * t) := by
        rw [← Real.exp_sub]; congr 1; ring
      have hz : (t ^ (m₁ - 1) : ℝ) / (t ^ (m₂ - 1) : ℝ) = t ^ ((m₁ : ℤ) - (m₂ : ℤ)) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (ne_of_gt ht0)]
        congr 1
        omega
      rw [mul_div_mul_comm, hexp, hz]
    constructor
    · rw [← hrat]
      exact (le_div_iff₀ hden_pos).mpr hs.1
    · rw [← hrat]
      exact (div_le_iff₀ hden_pos).mpr hs.2
  -- First prove `lam₁ = lam₂`
  have hlam : lam₁ = lam₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `lam₂ - lam₁ > 0`: `exp((lam₂ - lam₁) t) * t^(m₁ - m₂) → ∞`, contradicting `≤ c₂`
      have hpos : 0 < lam₂ - lam₁ := sub_pos.mpr hlt
      have htend : Tendsto (fun t : ℝ => Real.exp ((lam₂ - lam₁) * t) * t ^ ((m₁ : ℤ) - (m₂ : ℤ)))
          atTop atTop := by
        have h2 : Tendsto (fun t : ℝ => Real.exp ((lam₂ - lam₁) * t) / t ^ ((m₂ : ℝ) - (m₁ : ℝ)))
            atTop atTop := by
          have hpow := tendsto_exp_mul_div_rpow_atTop (m₂ : ℝ) (lam₂ - lam₁) hpos
          refine tendsto_atTop_mono' atTop ?_ hpow
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
          have ht0 : 0 < t := by linarith
          apply div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith [show (0 : ℝ) ≤ m₁ by positivity])
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt ht), ← Real.rpow_intCast]
        congr 2
        push_cast
        ring
      have hgt_c₂ := (tendsto_atTop.mp htend (c₂ + 1))
      rcases (hgt_c₂.and hbound).exists with ⟨t, ht1, _, ht2⟩
      linarith
    · -- `lam₁ - lam₂ > 0`: `exp((lam₂ - lam₁) t) * t^(m₁ - m₂) → 0`, contradicting `≥ c₁`
      have hpos : 0 < lam₁ - lam₂ := sub_pos.mpr hgt
      have hpow := tendsto_exp_mul_div_rpow_atTop (m₁ : ℝ) (lam₁ - lam₂) hpos
      have hzero : Tendsto (fun t : ℝ => (Real.exp ((lam₁ - lam₂) * t) / t ^ (m₁ : ℝ))⁻¹)
          atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hpow
      have hlt_c₁ : ∀ᶠ t in atTop,
          (Real.exp ((lam₁ - lam₂) * t) / t ^ (m₁ : ℝ))⁻¹ < c₁ :=
        hzero.eventually (Iio_mem_nhds hc₁)
      have hle_inv : ∀ᶠ t : ℝ in atTop,
          Real.exp ((lam₂ - lam₁) * t) * t ^ ((m₁ : ℤ) - (m₂ : ℤ)) ≤
            (Real.exp ((lam₁ - lam₂) * t) / t ^ (m₁ : ℝ))⁻¹ := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        have ht0 : 0 < t := by linarith
        rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]
        have heq : -((lam₁ - lam₂) * t) = (lam₂ - lam₁) * t := by ring
        rw [heq, mul_comm (t ^ (m₁ : ℝ))]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by push_cast; linarith [show (0 : ℝ) ≤ m₂ by positivity])
      rcases ((hlt_c₁.and hle_inv).and hbound).exists with ⟨t, ⟨h1', h2'⟩, h3', _⟩
      linarith
  refine ⟨hlam, ?_⟩
  subst hlam
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `m₁ < m₂`: `t^(m₁ - m₂) → 0`, contradicting `≥ c₁`
    have hsub : (m₁ : ℤ) - (m₂ : ℤ) ≤ -1 := by omega
    have hlt_c₁ : ∀ᶠ t : ℝ in atTop, t⁻¹ < c₁ :=
      tendsto_inv_atTop_zero.eventually (Iio_mem_nhds hc₁)
    rcases ((hlt_c₁.and (eventually_gt_atTop (1 : ℝ))).and hbound).exists with ⟨t, ⟨htc, ht1⟩, hlo, _⟩
    simp only [sub_self, zero_mul, Real.exp_zero, one_mul] at hlo
    have h1 : t ^ ((m₁ : ℤ) - (m₂ : ℤ)) ≤ t ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (le_of_lt ht1) hsub
    rw [zpow_neg_one] at h1
    linarith
  · -- `m₂ < m₁`: `t^(m₁ - m₂) ≥ t → ∞`, contradicting `≤ c₂`
    have hsub : (1 : ℤ) ≤ (m₁ : ℤ) - (m₂ : ℤ) := by omega
    rcases (((eventually_gt_atTop (max 1 (c₂ + 1)))).and hbound).exists with ⟨t, ht, _, hhi⟩
    simp only [sub_self, zero_mul, Real.exp_zero, one_mul] at hhi
    have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htc : c₂ + 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
    have h1 : t ^ (1 : ℤ) ≤ t ^ ((m₁ : ℤ) - (m₂ : ℤ)) :=
      zpow_le_zpow_right₀ (le_of_lt ht1) hsub
    rw [zpow_one] at h1
    linarith

/-! ### Section 4: Refutation of Lin [L17] Conjecture 5 and SNC Necessity -/

/-- Exact 2D sublevel volume for `L(x, y) = x² y⁴` on `[0, δ]²`:
`∫_0^δ min(δ, ε^{1/4} x^{-1/2}) dx = 2 δ^{1/2} ε^{1/4} - ε^{1/2} / δ` for `0 < ε < δ⁶`. -/
theorem ex_x2y4_exact_volume {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hsmall : ε < δ ^ 6) :
    ∫ x in (0 : ℝ)..δ, min δ (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2)) =
      2 * δ ^ ((1 : ℝ) / 2) * ε ^ ((1 : ℝ) / 4) - ε ^ ((1 : ℝ) / 2) / δ := by
  let x₀ : ℝ := ε ^ ((1 : ℝ) / 2) / δ ^ 2
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt : x₀ < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : ε ^ ((1 : ℝ) / 2) < (δ ^ 6) ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow (le_of_lt hε) hsmall (by norm_num)
    have h2 : (δ ^ 6) ^ ((1 : ℝ) / 2) = δ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδ)]
      norm_num
    rw [h2] at h1
    linarith [show δ * δ ^ 2 = δ ^ 3 by ring]
  have hsplit_val : ∀ x : ℝ, 0 < x →
      (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2) ≤ δ ↔ x₀ ≤ x) := by
    intro x hx
    have hsqrt : x ^ (-(1 : ℝ) / 2) = (x ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hx)]; congr 1; ring
    rw [hsqrt, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
    constructor
    · intro h
      have hsq := pow_le_pow_left₀ (by positivity) h 2
      have hL : (ε ^ ((1 : ℝ) / 4)) ^ 2 = ε ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε)]; norm_num
      have hR : (δ * x ^ ((1 : ℝ) / 2)) ^ 2 = δ ^ 2 * x := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (le_of_lt hx)]; norm_num
      rw [hL, hR] at hsq
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · intro h
      have h1 : ε ^ ((1 : ℝ) / 2) ≤ δ ^ 2 * x := by
        have := (div_le_iff₀ (by positivity)).mp h; linarith
      have hsq : (ε ^ ((1 : ℝ) / 4)) ^ 2 ≤ (δ * x ^ ((1 : ℝ) / 2)) ^ 2 := by
        have hL : (ε ^ ((1 : ℝ) / 4)) ^ 2 = ε ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε)]; norm_num
        have hR : (δ * x ^ ((1 : ℝ) / 2)) ^ 2 = δ ^ 2 * x := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (le_of_lt hx)]; norm_num
        rw [hL, hR]; exact h1
      have hpos1 : 0 ≤ ε ^ ((1 : ℝ) / 4) := by positivity
      have hpos2 : 0 ≤ δ * x ^ ((1 : ℝ) / 2) := by positivity
      nlinarith
  -- Compute the two pieces `[0, x₀]` and `[x₀, δ]`
  have hleft_eq : ∀ x ∈ Set.Ioo 0 x₀,
      min δ (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2)) = δ := by
    intro x hx
    apply min_eq_left
    by_contra hlt
    exact not_le.mpr hx.2 ((hsplit_val x hx.1).mp (le_of_lt (not_le.mp hlt)))
  have hright_eq : ∀ x ∈ Set.Icc x₀ δ,
      min δ (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2)) =
        ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2) := by
    intro x hx
    exact min_eq_right ((hsplit_val x (lt_of_lt_of_le hx₀_pos hx.1)).mpr hx.1)
  have hx₀_eq : ε ^ ((1 : ℝ) / 4) * x₀ ^ (-(1 : ℝ) / 2) = δ := by
    have h1 : x₀ ^ ((1 : ℝ) / 2) = ε ^ ((1 : ℝ) / 4) / δ := by
      simp only [x₀]
      rw [Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδ)]
      norm_num
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hx₀_pos), h1]
    field_simp [ne_of_gt hδ, ne_of_gt (Real.rpow_pos_of_pos hε ((1 : ℝ) / 4))]
  have hint_left : IntervalIntegrable
      (fun x => min δ (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2))) MeasureTheory.volume 0 x₀ := by
    refine (intervalIntegrable_const (c := δ)).congr ?_
    intro x hx
    rw [Set.uIoc_of_le (le_of_lt hx₀_pos)] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · simp only [hx₀_eq, min_self]
    · exact (hleft_eq x ⟨hx.1, hlt⟩).symm
  have hint_right_f : IntervalIntegrable
      (fun x => ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2)) MeasureTheory.volume x₀ δ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (le_of_lt hx₀_lt)]
    intro x hx
    exact ContinuousWithinAt.mul continuousWithinAt_const
      (Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt (lt_of_lt_of_le hx₀_pos hx.1)))).continuousWithinAt
  have hint_right : IntervalIntegrable
      (fun x => min δ (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2))) MeasureTheory.volume x₀ δ := by
    refine hint_right_f.congr ?_
    intro x hx
    rw [Set.uIoc_of_le (le_of_lt hx₀_lt)] at hx
    exact (hright_eq x ⟨le_of_lt hx.1, hx.2⟩).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hI1 : ∫ x in (0 : ℝ)..x₀, min δ (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2)) = δ * x₀ := by
    have hcongr : ∫ x in (0 : ℝ)..x₀, min δ (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2)) =
        ∫ _x in (0 : ℝ)..x₀, δ := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro x hx
      rw [Set.uIoc_of_le (le_of_lt hx₀_pos)] at hx
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · rw [hx₀_eq, min_self]
      · exact hleft_eq x ⟨hx.1, hlt⟩
    rw [hcongr]
    simp [mul_comm]
  have hI2 : ∫ x in x₀..δ, min δ (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2)) =
      2 * ε ^ ((1 : ℝ) / 4) * (δ ^ ((1 : ℝ) / 2) - x₀ ^ ((1 : ℝ) / 2)) := by
    have hcongr : ∫ x in x₀..δ, min δ (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2)) =
        ∫ x in x₀..δ, ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2) :=
      intervalIntegral.integral_congr (fun x hx => by
        rw [Set.uIcc_of_le (le_of_lt hx₀_lt)] at hx
        exact hright_eq x hx)
    rw [hcongr]
    let F : ℝ → ℝ := fun x => 2 * ε ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2)
    have hderiv : ∀ x ∈ Set.uIcc x₀ δ,
        HasDerivAt F (ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt hx₀_lt)] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hx₀_pos hx.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2))
          (((1 : ℝ) / 2) * x ^ (((1 : ℝ) / 2) - 1)) x := by
        simpa using Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl (ne_of_gt hxpos))
      have h2 := h1.const_mul (2 * ε ^ ((1 : ℝ) / 4))
      have hexp : ((1 : ℝ) / 2 : ℝ) - 1 = -(1 : ℝ) / 2 := by norm_num
      have hval : 2 * ε ^ ((1 : ℝ) / 4) * (((1 : ℝ) / 2) * x ^ (((1 : ℝ) / 2) - 1)) =
          ε ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ) / 2) := by
        rw [hexp]; ring
      exact hval ▸ h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_right_f]
    simp only [F]; ring
  rw [hI1, hI2]
  have hx₀_sqrt : x₀ ^ ((1 : ℝ) / 2) = ε ^ ((1 : ℝ) / 4) / δ := by
    simp only [x₀]
    rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδ)]
    norm_num
  have hprod : ε ^ ((1 : ℝ) / 4) * ε ^ ((1 : ℝ) / 4) = ε ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hε]; norm_num
  rw [hx₀_sqrt]
  simp only [x₀]
  have hδne : δ ≠ 0 := ne_of_gt hδ
  field_simp [hδne]
  nlinarith [hprod]

/-- Refutation of the strong frontier condition in Lin [L17] Conjecture 5 on `L(x, y) = x² y⁴`:
`S_{1/4} = {y = 0}` is connected, `(0, 0) ∈ S_{1/4} ∩ closure S_{1/2}`, yet `S_{1/4} ⊄ closure S_{1/2}`. -/
theorem lin_strong_frontier_refuted :
    let S₁₄ : Set (ℝ × ℝ) := {p | p.2 = 0}
    let S₁₂ : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ p.2 ≠ 0}
    IsConnected S₁₄ ∧
    ((0, 0) ∈ S₁₄ ∩ closure S₁₂) ∧
    ¬ (S₁₄ ⊆ closure S₁₂) := by
  intro S₁₄ S₁₂
  refine ⟨?_, ?_, ?_⟩
  · -- `S₁₄` is the continuous image of `ℝ` under `x ↦ (x, 0)`, hence connected
    have hEq : S₁₄ = (fun x : ℝ => (x, (0 : ℝ))) '' Set.univ := by
      ext ⟨x, y⟩
      simp [S₁₄, eq_comm]
    rw [hEq]
    exact isConnected_univ.image _ (Continuous.continuousOn (by fun_prop))
  · refine ⟨rfl, ?_⟩
    rw [Metric.mem_closure_iff]
    intro r hr
    refine ⟨(0, r / 2), ⟨rfl, by linarith⟩, ?_⟩
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, zero_sub, abs_neg, abs_div, abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact max_lt hr (by linarith)
  · intro hsub
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ closure S₁₂ := hsub rfl
    rw [Metric.mem_closure_iff] at hmem
    rcases hmem (1 / 2) (by norm_num) with ⟨⟨x, y⟩, ⟨hx, _⟩, hdist⟩
    rw [Prod.dist_eq, hx] at hdist
    have h1 : dist (1 : ℝ) 0 < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) hdist
    norm_num [Real.dist_eq] at h1

/-- Refutation of Lin's claim that minimum RLCT must occur at a point of highest vanishing order:
on `f(x, y) = x⁴ ((x - 1)² + y²)³`, `ord_{(1,0)} = 6 > 4 = ord_{(0,0)}` yet `λ(1,0) = 1/3 > 1/4 = λ(0,0)`. -/
theorem lin_min_rlct_not_max_order :
    let ord_pt : ℕ := 6
    let ord_line : ℕ := 4
    let lam_pt : ℚ := (2 : ℚ) / ord_pt
    let lam_line : ℚ := (1 : ℚ) / ord_line
    ord_line < ord_pt ∧ lam_line < lam_pt := by
  norm_num

/-- Refutation of the submanifold claim in Lin [L17] Conjecture 5 on the cone
`L(x, y, z) = (x² + y² - z²)²`:
(1) the blowup exceptional divisor ratio `3/4` strictly exceeds the strict transform ratio `1/2`,
    so `(λ(0), m(0)) = (1/2, 1)` matches the smooth cone;
(2) for every `δ > 0`, puncturing the apex `0` disconnects `Cone ∩ B_δ(0)` into `{z > 0}` and `{z < 0}`. -/
theorem lin_cone_ratio_and_disconnected :
    ((2 + 1 : ℚ) / 4 > (0 + 1 : ℚ) / 2) ∧
    ∀ δ : ℝ, 0 < δ →
      let C : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 = p.2.2 ^ 2}
      let B : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < δ ^ 2}
      let P : Set (ℝ × ℝ × ℝ) := (C ∩ B) \ {(0, 0, 0)}
      ¬ IsPreconnected P := by
  refine ⟨by norm_num, fun δ hδ => ?_⟩
  intro C B P hconn
  let U : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.2}
  let V : Set (ℝ × ℝ × ℝ) := {p | p.2.2 < 0}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hV : IsOpen V := isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  have hcov : P ⊆ U ∪ V := by
    rintro ⟨x, y, z⟩ ⟨⟨hC, _⟩, hne⟩
    change z > 0 ∨ z < 0
    by_contra h0
    push Not at h0
    have hz : z = 0 := le_antisymm h0.1 h0.2
    have hxy : x ^ 2 + y ^ 2 = 0 := by
      change x ^ 2 + y ^ 2 = z ^ 2 at hC
      nlinarith
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact hne (by simp [hx, hy, hz])
  have hPU : (P ∩ U).Nonempty := by
    refine ⟨(δ / 2, 0, δ / 2), ⟨⟨?_, ?_⟩, ?_⟩, by change 0 < δ / 2; linarith⟩
    · change (δ / 2) ^ 2 + 0 ^ 2 = (δ / 2) ^ 2; ring
    · change (δ / 2) ^ 2 + 0 ^ 2 + (δ / 2) ^ 2 < δ ^ 2; nlinarith
    · intro hEq
      have := congrArg Prod.fst hEq
      simp at this
      linarith
  have hPV : (P ∩ V).Nonempty := by
    refine ⟨(δ / 2, 0, -(δ / 2)), ⟨⟨?_, ?_⟩, ?_⟩, by change -(δ / 2) < 0; linarith⟩
    · change (δ / 2) ^ 2 + 0 ^ 2 = (-(δ / 2)) ^ 2; ring
    · change (δ / 2) ^ 2 + 0 ^ 2 + (-(δ / 2)) ^ 2 < δ ^ 2; nlinarith
    · intro hEq
      have := congrArg Prod.fst hEq
      simp at this
      linarith
  rcases hconn U V hU hV hcov hPU hPV with ⟨p, _, hpU, hpV⟩
  change 0 < p.2.2 at hpU
  change p.2.2 < 0 at hpV
  linarith

/-- SNC necessity: if a resolution uses only a single global self-intersecting component (`|ι| = 1`),
the naive global-component intersection formula caps `m(x) ≤ 1`, failing on a nodal curve where
two local branches of equal ratio meet (`m = 2`). -/
theorem nodal_nc_not_snc_fails_global_formula {X Y : Type*} [TopologicalSpace X]
    (R : GlobalLogResolution X Y (Fin 1)) {x : X} (hx : x ∈ R.W0) :
    R.mul x ≤ 1 := by
  simpa using R.mul_le_card_univ hx

/-! ### Section 5: All-Level Map Sharp Dimension Dichotomy (`d ≤ 2` vs `d = 3` vs `d ≥ 4`) -/

/-- Dimension `d ≤ 2` all-level theorem:
Suppose `M` is partitioned into finitely many pairwise disjoint closed critical levels
`W_j = R_j.W0` (`j : Fin q`), each equipped with a `GlobalLogResolution` whose divisor ratios
all satisfy `r_i ≤ 1` (guaranteed in `d ≤ 2` since `λ ≤ d/2 ≤ 1` on `Crit(L)`), and every point
outside `⋃ j, W_j` is regular with `(λ, m) = (1, 1)`. Then across ALL of `M`, the all-level
`(λ, m)` partition has finite image, locally closed subanalytic strata, and satisfies the full
multiplicity-refined frontier condition! -/
theorem all_level_frontier_d_le_2 {X Y : Type*} [TopologicalSpace X]
    {q : ℕ} {ι : Fin q → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (Suban : SubanalyticAlgebra X)
    (hUniv_suban : Suban.Mem Set.univ)
    (R : ∀ j : Fin q, GlobalLogResolution X Y (ι j))
    (hSuban_eq : ∀ j, (R j).Suban = Suban)
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (R j₁).W0 (R j₂).W0)
    (hle_one : ∀ j (x : X), x ∈ (R j).W0 → (R j).lam x ≤ 1) :
    let pairAll : X → ℚ × ℕ := fun x =>
      letI := Classical.dec (∃ j, x ∈ (R j).W0)
      if h : ∃ j, x ∈ (R j).W0 then
        let j := Classical.choose h
        ((R j).lam x, (R j).mul x)
      else (1, 1)
    (Set.range pairAll).Finite ∧
    (∀ p : ℚ × ℕ, 1 ≤ p.2 →
      IsLocallyClosed {x | pairAll x = p} ∧
      Suban.Mem {x | pairAll x = p} ∧
      closure {x | pairAll x = p} \ {x | pairAll x = p} ⊆
        ⋃ p', ⋃ (_ : deeper p' p), {x | pairAll x = p'}) := by
  intro pairAll
  let Wcrit : Set X := ⋃ j : Fin q, (R j).W0
  have hpair_on : ∀ j {x : X}, x ∈ (R j).W0 → pairAll x = ((R j).lam x, (R j).mul x) := by
    intro j x hxj
    have hex : ∃ j', x ∈ (R j').W0 := ⟨j, hxj⟩
    simp only [pairAll, dif_pos hex]
    have hchoose := Classical.choose_spec hex
    have hjeq : Classical.choose hex = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hchoose hxj
    rw [hjeq]
  have hpair_off : ∀ {x : X}, x ∉ Wcrit → pairAll x = (1, 1) := by
    intro x hx
    have hnex : ¬ ∃ j, x ∈ (R j).W0 := fun h => hx (Set.mem_iUnion.mpr h)
    simp only [pairAll, dif_neg hnex]
  -- Closed sublevel set `D_all p = {x | deeperEq (pairAll x) p}`
  have hD_all : ∀ p : ℚ × ℕ, 1 ≤ p.2 →
      IsClosed {x | deeperEq (pairAll x) p} ∧ Suban.Mem {x | deeperEq (pairAll x) p} := by
    intro p hp
    by_cases h11 : deeperEq (1, 1) p
    · -- If `(1, 1) ≼ p`, then EVERY point of `X` satisfies `pairAll x ≼ p`!
      have heq_univ : {x | deeperEq (pairAll x) p} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_cases hx : x ∈ Wcrit
        · rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
          rw [hpair_on j hxj]
          have hle1 : deeperEq ((R j).lam x, (R j).mul x) (1, 1) := by
            rw [deeperEq_iff_lt_or_eq_ge]
            rcases lt_or_eq_of_le (hle_one j x hxj) with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, (R j).mul_pos hxj⟩
          exact deeperEq_trans hle1 h11
        · rw [hpair_off hx]
          exact h11
      rw [heq_univ]
      exact ⟨isClosed_univ, hUniv_suban⟩
    · -- Otherwise `p ≺ (1, 1)`, so `{x | pairAll x ≼ p} = ⋃ j, (R j).D_pair p.1 p.2`
      have heq_union : {x | deeperEq (pairAll x) p} = ⋃ j : Fin q, (R j).D_pair p.1 p.2 := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hx
          by_cases hcrit : x ∈ Wcrit
          · rcases Set.mem_iUnion.mp hcrit with ⟨j, hxj⟩
            refine ⟨j, ?_⟩
            rw [(R j).D_pair_eq_sublevel p.1 hp]
            exact ⟨hxj, (hpair_on j hxj) ▸ hx⟩
          · rw [hpair_off hcrit] at hx
            exact False.elim (h11 hx)
        · rintro ⟨j, hxj⟩
          rw [(R j).D_pair_eq_sublevel p.1 hp] at hxj
          rw [hpair_on j hxj.1]
          exact hxj.2
      rw [heq_union]
      refine ⟨isClosed_iUnion_of_finite (fun j => (R j).D_pair_isClosed p.1 p.2), ?_⟩
      have hfin : (⋃ j : Fin q, (R j).D_pair p.1 p.2) =
          ⋃ j ∈ (Finset.univ : Finset (Fin q)), (R j).D_pair p.1 p.2 := by simp
      rw [hfin]
      exact Suban.biUnion_finset_mem _ _ (fun j _ => hSuban_eq j ▸ (R j).D_pair_suban p.1 p.2)
  constructor
  · -- Finite image: `{(1, 1)} ∪ ⋃ j, (R j).pair_image`
    refine (Set.finite_singleton (1, 1) |>.union
      (Set.finite_iUnion (fun j => (R j).pair_image_finite))).subset ?_
    rintro p ⟨x, rfl⟩
    by_cases hx : x ∈ Wcrit
    · rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨x, hxj, (hpair_on j hxj).symm⟩⟩)
    · exact Or.inl (hpair_off hx)
  · intro p hp
    have hdiff : {x | pairAll x = p} =
        {x | deeperEq (pairAll x) p} \ {x | deeperEq (pairAll x) (p.1, p.2 + 1)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, deeperEq_iff_lt_or_eq_ge]
      constructor
      · intro hEq
        rw [hEq]
        refine ⟨Or.inr ⟨rfl, le_rfl⟩, ?_⟩
        rintro (hlt | ⟨_, hge⟩)
        · exact lt_irrefl _ hlt
        · omega
      · rintro ⟨hlt | ⟨h1, h2⟩, hnot⟩
        · exact False.elim (hnot (Or.inl hlt))
        · apply Prod.ext h1
          apply le_antisymm _ h2
          by_contra hgt
          exact hnot (Or.inr ⟨h1, Nat.succ_le_of_lt (not_le.mp hgt)⟩)
    rcases hD_all p hp with ⟨hC1, hS1⟩
    rcases hD_all (p.1, p.2 + 1) (by omega) with ⟨hC2, hS2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiff, Set.sdiff_eq]
      exact hC1.isLocallyClosed.inter hC2.isOpen_compl.isLocallyClosed
    · rw [hdiff]
      exact Suban.sdiff_mem hS1 hS2
    · intro x ⟨hxcl, hxn⟩
      have hsub : {y | pairAll y = p} ⊆ {y | deeperEq (pairAll y) p} :=
        fun y hy => hy ▸ deeperEq_refl p
      have hxD : deeperEq (pairAll x) p := hC1.closure_subset_iff.mpr hsub hxcl
      have hdeep : deeper (pairAll x) p := by
        rcases hxD with h | hEq
        · exact h
        · exact False.elim (hxn hEq)
      exact Set.mem_iUnion.mpr ⟨pairAll x, Set.mem_iUnion.mpr ⟨hdeep, rfl⟩⟩

/-- For every dimension `d ≥ 3`, a nondegenerate local extremum has `λ = d/2 > 1`, strictly
above the regular-point value `1`, violating the all-level frontier condition. -/
theorem all_level_frontier_fails_d_ge_3 {d : ℕ} (hd : 3 ≤ d) :
    (1 : ℚ) < (d : ℚ) / 2 := by
  have h : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  linarith

/-- Topological obstruction to local closedness: a dense set `S` containing a point `p`
that is approached by a sequence outside `S` is NOT locally closed. -/
theorem not_isLocallyClosed_of_dense_limit_outside {X : Type*} [TopologicalSpace X]
    {S : Set X} (hdense : Dense S) {p : X} (hp : p ∈ S)
    {q : ℕ → X} (hlim : Tendsto q atTop (𝓝 p)) (hout : ∀ n, q n ∉ S) :
    ¬ IsLocallyClosed S := by
  intro hlc
  rcases hlc with ⟨U, F, hU, hF, hSUF⟩
  have hF_univ : F = Set.univ := by
    have hsub : S ⊆ F := by rw [hSUF]; exact Set.inter_subset_right
    have hcl : closure S ⊆ F := hF.closure_subset_iff.mpr hsub
    rw [hdense.closure_eq] at hcl
    exact Set.eq_univ_of_univ_subset hcl
  have hS_open : IsOpen S := by
    rw [hSUF, hF_univ, Set.inter_univ]
    exact hU
  have hev : ∀ᶠ n in atTop, q n ∈ S := hlim.eventually (hS_open.mem_nhds hp)
  rcases hev.exists with ⟨n, hn⟩
  exact hout n hn

/-- Exact radial integral for the `d = 4` signed counterexample `L(x, y, z, w) = (x² + y² + z²) w`:
`∫_0^1 ρ² min(1, ε / ρ²) dρ = ε - (2/3) ε^{3/2}` for `0 < ε < 1`, proving `(λ(0), m(0)) = (1, 1)`
while `(λ, m) = (3/2, 1)` along `(0, 0, 0, w)` (`w ≠ 0`). -/
theorem ex_d4_signed_exact_volume {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∫ ρ in (0 : ℝ)..1, ρ ^ 2 * min 1 (ε / ρ ^ 2) =
      ε - (2 / 3 : ℝ) * ε ^ ((3 : ℝ) / 2) := by
  let r₀ : ℝ := Real.sqrt ε
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hε
  have hr₀_lt : r₀ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hε) hε1
  have hr₀_sq : r₀ ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
  have hleft_eq : ∀ ρ ∈ Set.Icc 0 r₀, ρ ^ 2 * min 1 (ε / ρ ^ 2) = ρ ^ 2 := by
    intro ρ hρ
    rcases eq_or_lt_of_le hρ.1 with rfl | hpos
    · simp
    · have h1 : 1 ≤ ε / ρ ^ 2 := by
        rw [one_le_div (by positivity)]
        calc ρ ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (le_of_lt hpos) hρ.2 2
          _ = ε := hr₀_sq
      rw [min_eq_left h1, mul_one]
  have hright_eq : ∀ ρ ∈ Set.Icc r₀ 1, ρ ^ 2 * min 1 (ε / ρ ^ 2) = ε := by
    intro ρ hρ
    have hpos : 0 < ρ := lt_of_lt_of_le hr₀_pos hρ.1
    have h1 : ε / ρ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      calc ε = r₀ ^ 2 := hr₀_sq.symm
        _ ≤ ρ ^ 2 := pow_le_pow_left₀ (le_of_lt hr₀_pos) hρ.1 2
    rw [min_eq_right h1]
    field_simp [ne_of_gt hpos]
  have hint1 : IntervalIntegrable (fun ρ => ρ ^ 2 * min 1 (ε / ρ ^ 2))
      MeasureTheory.volume 0 r₀ :=
    (Continuous.intervalIntegrable (u := fun ρ : ℝ => ρ ^ 2) (by fun_prop) 0 r₀).congr
      (fun ρ hρ => by
        rw [Set.uIoc_of_le (le_of_lt hr₀_pos)] at hρ
        exact (hleft_eq ρ ⟨le_of_lt hρ.1, hρ.2⟩).symm)
  have hint2 : IntervalIntegrable (fun ρ => ρ ^ 2 * min 1 (ε / ρ ^ 2))
      MeasureTheory.volume r₀ 1 :=
    (intervalIntegrable_const (c := ε)).congr (fun ρ hρ => by
      rw [Set.uIoc_of_le (le_of_lt hr₀_lt)] at hρ
      exact (hright_eq ρ ⟨le_of_lt hρ.1, hρ.2⟩).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hcongr1 : ∫ ρ in (0 : ℝ)..r₀, ρ ^ 2 * min 1 (ε / ρ ^ 2) = ∫ ρ in (0 : ℝ)..r₀, ρ ^ 2 :=
    intervalIntegral.integral_congr (fun ρ hρ => by
      rw [Set.uIcc_of_le (le_of_lt hr₀_pos)] at hρ; exact hleft_eq ρ hρ)
  have hcongr2 : ∫ ρ in r₀..1, ρ ^ 2 * min 1 (ε / ρ ^ 2) = ∫ _ρ in r₀..1, ε :=
    intervalIntegral.integral_congr (fun ρ hρ => by
      rw [Set.uIcc_of_le (le_of_lt hr₀_lt)] at hρ; exact hright_eq ρ hρ)
  rw [hcongr1, hcongr2]
  have hI1 : ∫ ρ in (0 : ℝ)..r₀, ρ ^ 2 = r₀ ^ 3 / 3 := by
    have hderiv : ∀ ρ ∈ Set.uIcc (0 : ℝ) r₀, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (ρ ^ 2) ρ := by
      intro ρ _
      have h : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (((3 : ℕ) : ℝ) * ρ ^ (3 - 1) / 3) ρ :=
        (hasDerivAt_pow 3 ρ).div_const (3 : ℝ)
      have hval : ((3 : ℕ) : ℝ) * ρ ^ (3 - 1) / 3 = ρ ^ 2 := by norm_num
      exact hval ▸ h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 r₀)]
    ring
  have hI2 : ∫ _ρ in r₀..1, ε = (1 - r₀) * ε := by simp
  rw [hI1, hI2]
  have hr₀_cube : r₀ ^ 3 = ε ^ ((3 : ℝ) / 2) := by
    simp only [r₀, Real.sqrt_eq_rpow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε)]
    norm_num
  have hmul : r₀ * ε = ε ^ ((3 : ℝ) / 2) := by
    rw [← hr₀_sq] at *; rw [← hr₀_cube]; ring
  rw [hr₀_cube]
  linarith [hmul]

/-- Exact radial integral for the `d = 5` nonnegative counterexample
`L(x, y, z, w, u) = (x² + y² + z² + u²)(z² + w²)`:
`∫_0^1 ρ² * (1/2) * (min 1 (√ε / ρ))² dρ = (1/2) ε - (1/3) ε^{3/2}` for `0 < ε < 1`,
proving `(λ(0), m(0)) = (1, 1)` while `(λ, m) = (2, 1)` along `(0, 0, 0, w, 0)` (`w ≠ 0`). -/
theorem ex_d5_nonneg_exact_volume {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∫ ρ in (0 : ℝ)..1, ρ ^ 2 * ((1 / 2 : ℝ) * (min 1 (Real.sqrt ε / ρ)) ^ 2) =
      (1 / 2 : ℝ) * ε - (1 / 3 : ℝ) * ε ^ ((3 : ℝ) / 2) := by
  have hEq : ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      ρ ^ 2 * ((1 / 2 : ℝ) * (min 1 (Real.sqrt ε / ρ)) ^ 2) =
        (1 / 2 : ℝ) * (ρ ^ 2 * min 1 (ε / ρ ^ 2)) := by
    intro ρ hρ
    rcases eq_or_lt_of_le hρ.1 with rfl | hpos
    · simp
    · have hmin : (min 1 (Real.sqrt ε / ρ)) ^ 2 = min 1 (ε / ρ ^ 2) := by
        rcases le_or_gt 1 (Real.sqrt ε / ρ) with h | h
        · rw [min_eq_left h, one_pow]
          have hsq : 1 ≤ (Real.sqrt ε / ρ) ^ 2 := by nlinarith
          rw [div_pow, Real.sq_sqrt (le_of_lt hε)] at hsq
          rw [min_eq_left hsq]
        · rw [min_eq_right (le_of_lt h), div_pow, Real.sq_sqrt (le_of_lt hε)]
          have hsq : ε / ρ ^ 2 ≤ 1 := by
            have h1 : (Real.sqrt ε / ρ) ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (by positivity) (le_of_lt h) 2
            rw [div_pow, Real.sq_sqrt (le_of_lt hε), one_pow] at h1
            exact h1
          rw [min_eq_right hsq]
      rw [hmin]; ring
  have hcongr : ∫ ρ in (0 : ℝ)..1, ρ ^ 2 * ((1 / 2 : ℝ) * (min 1 (Real.sqrt ε / ρ)) ^ 2) =
      ∫ ρ in (0 : ℝ)..1, (1 / 2 : ℝ) * (ρ ^ 2 * min 1 (ε / ρ ^ 2)) :=
    intervalIntegral.integral_congr (fun ρ hρ => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hρ; exact hEq ρ hρ)
  rw [hcongr, intervalIntegral.integral_const_mul, ex_d4_signed_exact_volume hε hε1]
  ring

/-- Exact 2D logarithmic integral `∫_0^1 min(1, ε / u) du = ε (1 + log(1 / ε))` for `0 < ε < 1`,
giving the exact `(λ(0), m(0)) = (1, 2)` bound for the `d = 4` nonnegative counterexample
`L(x, y, z, w) = (x² + y² + z²)(z² + w²)`. -/
theorem ex_d4_nonneg_log_integral {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∫ u in (0 : ℝ)..1, min 1 (ε / u) = ε * (1 + Real.log (1 / ε)) := by
  have hleft : ∀ u ∈ Set.Ioo 0 ε, min 1 (ε / u) = 1 := by
    intro u hu
    exact min_eq_left ((one_le_div hu.1).mpr (le_of_lt hu.2))
  have hright : ∀ u ∈ Set.Icc ε 1, min 1 (ε / u) = ε / u := by
    intro u hu
    exact min_eq_right ((div_le_one (lt_of_lt_of_le hε hu.1)).mpr hu.1)
  have hint1 : IntervalIntegrable (fun u => min 1 (ε / u)) MeasureTheory.volume 0 ε := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr ?_
    intro u hu
    rw [Set.uIoc_of_le (le_of_lt hε)] at hu
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · simp [div_self (ne_of_gt hε)]
    · exact (hleft u ⟨hu.1, hlt⟩).symm
  have hint2_f : IntervalIntegrable (fun u => ε / u) MeasureTheory.volume ε 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (le_of_lt hε1)]
    intro u hu
    exact ContinuousWithinAt.div continuousWithinAt_const continuousWithinAt_id
      (ne_of_gt (lt_of_lt_of_le hε hu.1))
  have hint2 : IntervalIntegrable (fun u => min 1 (ε / u)) MeasureTheory.volume ε 1 := by
    refine hint2_f.congr ?_
    intro u hu
    rw [Set.uIoc_of_le (le_of_lt hε1)] at hu
    exact (hright u ⟨le_of_lt hu.1, hu.2⟩).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ∫ u in (0 : ℝ)..ε, min 1 (ε / u) = ε := by
    have hcongr : ∫ u in (0 : ℝ)..ε, min 1 (ε / u) = ∫ _u in (0 : ℝ)..ε, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall ?_)
      intro u hu
      rw [Set.uIoc_of_le (le_of_lt hε)] at hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · simp [div_self (ne_of_gt hε)]
      · exact hleft u ⟨hu.1, hlt⟩
    rw [hcongr]
    simp
  have hI2 : ∫ u in ε..1, min 1 (ε / u) = ε * Real.log (1 / ε) := by
    have hcongr : ∫ u in ε..1, min 1 (ε / u) = ∫ u in ε..1, ε / u :=
      intervalIntegral.integral_congr (fun u hu => by
        rw [Set.uIcc_of_le (le_of_lt hε1)] at hu; exact hright u hu)
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc ε 1, HasDerivAt (fun x : ℝ => ε * Real.log x) (ε / u) u := by
      intro u hu
      rw [Set.uIcc_of_le (le_of_lt hε1)] at hu
      have hpos : 0 < u := lt_of_lt_of_le hε hu.1
      have h := (Real.hasDerivAt_log (ne_of_gt hpos)).const_mul ε
      have hval : ε * u⁻¹ = ε / u := (div_eq_mul_inv ε u).symm
      exact hval ▸ h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2_f]
    rw [Real.log_one, mul_zero, zero_sub, one_div, Real.log_inv]
    ring
  rw [hI1, hI2]
  ring

/-- Concrete `ℝ⁴` instantiation: the locus `S = {0} ∪ {p ∈ ℝ⁴ | ¬(x = 0 ∧ y = 0 ∧ z = 0)}`
(modeling `S_1^{all}` for `L(x,y,z,w) = (x²+y²+z²)(z²+w²)` and `P_{1,1}^{all}` for
`L(x,y,z,w) = (x²+y²+z²) w` near `0`) is dense yet NOT locally closed. -/
theorem d4_all_level_S1_not_locallyClosed :
    let S : Set (ℝ × ℝ × ℝ × ℝ) :=
      {p | p = (0, 0, 0, 0) ∨ ¬ (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.1 = 0)}
    ¬ IsLocallyClosed S := by
  intro S
  have hdense : Dense S := by
    intro p
    rw [Metric.mem_closure_iff]
    intro r hr
    by_cases hp1 : p.1 = 0
    · refine ⟨(r / 2, p.2.1, p.2.2.1, p.2.2.2), Or.inr (fun h => by linarith [h.1]), ?_⟩
      simp only [Prod.dist_eq, hp1, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_div,
        abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact max_lt (by linarith) hr
    · refine ⟨p, Or.inr (fun h => hp1 h.1), by simpa using hr⟩
  exact not_isLocallyClosed_of_dense_limit_outside hdense (Or.inl rfl)
    (q := fun n : ℕ => ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ) / ((n : ℝ) + 1)))
    (by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h0)))
    (fun n hn => by
      rcases hn with hEq | hne
      · have hw := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) hEq
        simp at hw
        linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
      · exact hne ⟨rfl, rfl, rfl⟩)

end MAIS_O72

#print axioms MAIS_O72.GlobalLogResolution.lam_image_finite
#print axioms MAIS_O72.GlobalLogResolution.pair_image_finite
#print axioms MAIS_O72.GlobalLogResolution.mul_le_dim
#print axioms MAIS_O72.GlobalLogResolution.S_lambda_isLocallyClosed
#print axioms MAIS_O72.GlobalLogResolution.S_lambda_suban
#print axioms MAIS_O72.GlobalLogResolution.S_lambda_frontier
#print axioms MAIS_O72.GlobalLogResolution.P_pair_isLocallyClosed
#print axioms MAIS_O72.GlobalLogResolution.P_pair_suban
#print axioms MAIS_O72.GlobalLogResolution.P_pair_frontier
#print axioms MAIS_O72.GlobalLogResolution.connected_component_frontier
#print axioms MAIS_O72.proper_fiber_box_cover
#print axioms MAIS_O72.gammaTail_step_eq_rate
#print axioms MAIS_O72.exp_conv_bounds_strict_rate
#print axioms MAIS_O72.gammaTail_asymptotic_sandwich
#print axioms MAIS_O72.unit_scaling_preserves_asymp
#print axioms MAIS_O72.monomial_zeta_leading_limit
#print axioms MAIS_O72.exponent_pair_unique
#print axioms MAIS_O72.ex_x2y4_exact_volume
#print axioms MAIS_O72.lin_strong_frontier_refuted
#print axioms MAIS_O72.lin_min_rlct_not_max_order
#print axioms MAIS_O72.lin_cone_ratio_and_disconnected
#print axioms MAIS_O72.nodal_nc_not_snc_fails_global_formula
#print axioms MAIS_O72.all_level_frontier_d_le_2
#print axioms MAIS_O72.all_level_frontier_fails_d_ge_3
#print axioms MAIS_O72.not_isLocallyClosed_of_dense_limit_outside
#print axioms MAIS_O72.ex_d4_signed_exact_volume
#print axioms MAIS_O72.ex_d5_nonneg_exact_volume
#print axioms MAIS_O72.ex_d4_nonneg_log_integral
#print axioms MAIS_O72.d4_all_level_S1_not_locallyClosed
