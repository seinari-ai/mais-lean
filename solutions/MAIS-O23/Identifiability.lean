import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Behavioral Identifiability of Binary Causal Influence Diagrams (MAIS-O23)

Formalization of the binary causal influence diagram (CID) framework,
the behavioral transform, the margin class M(s, λ), and the complete
classification of global behavioral identifiability across all finite
skeletons and all margin parameters λ ∈ (0, 1/2), together with
super-exponential multi-DAG collision families and the exact universal-
quantifier repair theorem.
-/

open scoped BigOperators
open Finset

namespace MAIS_O23

/-! ## Section 1: Skeletons, DAGs, Models, Local Interventions, and Transform -/

/-- A binary causal influence diagram skeleton s = (C, O, Z, u) on `Fin m`. -/
structure Skeleton (m : ℕ) where
  O : Finset (Fin m)
  Z : Finset (Fin m)
  u : Bool → (Z → Bool) → ℝ
  u_range : ∀ d z, 0 ≤ u d z ∧ u d z ≤ 1

/-- The utility gap g(z) = u(1, z) - u(0, z). -/
def Skeleton.g {m : ℕ} (s : Skeleton m) (z : s.Z → Bool) : ℝ :=
  s.u true z - s.u false z

/-- Restriction of a full configuration `c : Fin m → Bool` to a subset `A`. -/
def restrict {m : ℕ} (A : Finset (Fin m)) (c : Fin m → Bool) : A → Bool :=
  fun x => c x.1

/-- A causal Bayesian network model M = (G, θ) on `Fin m`.
The graph is given by parent sets `pa`, acyclicity by a topological ordering `ord`,
and conditional probability tables by `theta v c = P(C_v = 1 | Pa(v) = c|_{Pa(v)})`
depending only on `pa v`. -/
structure Model (m : ℕ) where
  pa : Fin m → Finset (Fin m)
  acyclic : ∃ ord : Fin m → ℕ, ∀ v, ∀ u ∈ pa v, ord u < ord v
  theta : Fin m → (Fin m → Bool) → ℝ
  theta_range : ∀ v c, 0 ≤ theta v c ∧ theta v c ≤ 1
  theta_dep : ∀ v c c', (∀ u ∈ pa v, c u = c' u) → theta v c = theta v c'

@[ext]
theorem Model.ext {m : ℕ} {M M' : Model m}
    (hpa : M.pa = M'.pa) (hth : M.theta = M'.theta) : M = M' := by
  cases M; cases M'; simp only [Model.mk.injEq]; exact ⟨hpa, hth⟩

/-- Acyclicity via topological ordering implies no directed cycles. -/
theorem Model.no_directed_cycle {m : ℕ} (M : Model m) (v : Fin m) :
    ¬ Relation.TransGen (fun u w => u ∈ M.pa w) v v := by
  rcases M.acyclic with ⟨ord, hord⟩
  have hlt : ∀ a b, Relation.TransGen (fun u w => u ∈ M.pa w) a b → ord a < ord b := by
    intro a b hab
    induction hab with
    | single h => exact hord _ _ h
    | tail _ h ih => exact lt_trans ih (hord _ _ h)
  intro hcyc
  exact lt_irrefl (ord v) (hlt v v hcyc)

/-- Conversely, any irreflexive transitive closure on `Fin m` admits a topological ordering. -/
theorem acyclic_of_no_cycle {m : ℕ} (pa : Fin m → Finset (Fin m))
    (hnc : ∀ v, ¬ Relation.TransGen (fun u w => u ∈ pa w) v v) :
    ∃ ord : Fin m → ℕ, ∀ v, ∀ u ∈ pa v, ord u < ord v := by
  classical
  let R : Fin m → Fin m → Prop := fun u w => u ∈ pa w
  let anc : Fin m → Finset (Fin m) := fun v =>
    Finset.univ.filter (fun u => Relation.TransGen R u v)
  refine ⟨fun v => (anc v).card, ?_⟩
  intro v u huv
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨u, ?_, ?_⟩
    · simp only [anc, mem_filter, mem_univ, true_and]
      exact Relation.TransGen.single huv
    · simp only [anc, mem_filter, mem_univ, true_and]
      exact hnc u
  · intro x hx
    simp only [anc, mem_filter, mem_univ, true_and] at hx ⊢
    exact Relation.TransGen.tail hx huv

/-- A local intervention on a binary variable is any map `Bool → Bool`. -/
abbrev Interv := Bool → Bool

/-- A local-intervention profile assigns a map `Bool → Bool` to each variable. -/
abbrev Profile (m : ℕ) := Fin m → Interv

/-- The hard intervention fixing a variable to `b`. -/
def hardInterv (b : Bool) : Interv := fun _ => b

/-- The hard profile fixing every variable to `c`. -/
def hardProfile {m : ℕ} (c : Fin m → Bool) : Profile m :=
  fun v => hardInterv (c v)

/-- Post-intervention mechanism probability P(V = b | pa; f) given pre-intervention P(V = 1 | pa) = p. -/
def mechProb (p : ℝ) (f : Interv) (b : Bool) : ℝ :=
  ∑ b' : Bool, if f b' = b then (if b' then p else 1 - p) else 0

@[simp]
lemma mechProb_id_true (p : ℝ) : mechProb p id true = p := by
  simp [mechProb]

@[simp]
lemma mechProb_id_false (p : ℝ) : mechProb p id false = 1 - p := by
  simp [mechProb]

@[simp]
lemma mechProb_hard (p : ℝ) (b₀ b : Bool) :
    mechProb p (hardInterv b₀) b = if b₀ = b then 1 else 0 := by
  unfold mechProb hardInterv
  by_cases h : b₀ = b <;> simp [h]

lemma mechProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Interv) (b : Bool) :
    0 ≤ mechProb p f b := by
  unfold mechProb
  apply Finset.sum_nonneg
  intro b' _
  split_ifs <;> linarith

lemma mechProb_sum_one (p : ℝ) (f : Interv) :
    ∑ b : Bool, mechProb p f b = 1 := by
  unfold mechProb
  rw [Finset.sum_comm]
  have h1 : ∀ b' : Bool,
      (∑ b : Bool, if f b' = b then (if b' then p else 1 - p) else 0) =
      if b' then p else 1 - p := by
    intro b'
    rw [Finset.sum_ite_eq]
    simp
  simp only [h1]
  simp

/-- Joint probability P_M(c; σ) under a local-intervention profile `σ`. -/
def Model.probProfile {m : ℕ} (M : Model m) (σ : Profile m) (c : Fin m → Bool) : ℝ :=
  ∏ v : Fin m, mechProb (M.theta v c) (σ v) (c v)

lemma Model.probProfile_nonneg {m : ℕ} (M : Model m) (σ : Profile m) (c : Fin m → Bool) :
    0 ≤ M.probProfile σ c := by
  unfold Model.probProfile
  apply Finset.prod_nonneg
  intro v _
  exact mechProb_nonneg (M.theta_range v c).1 (M.theta_range v c).2 (σ v) (c v)

lemma Model.probProfile_hardProfile {m : ℕ} (M : Model m) (c₀ c : Fin m → Bool) :
    M.probProfile (hardProfile c₀) c = if c = c₀ then 1 else 0 := by
  unfold Model.probProfile hardProfile
  by_cases h : c = c₀
  · subst h
    simp [mechProb_hard]
  · simp only [h, ↓reduceIte]
    have hex : ∃ v, c₀ v ≠ c v := by
      by_contra hall
      push Not at hall
      exact h (funext fun v => (hall v).symm)
    rcases hex with ⟨v, hv⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [mechProb_hard, hv])

/-- Helper: splitting a sum over configurations agreeing on `A` into a sum over one extra
variable `v ∉ A` and the remaining variables. -/
lemma sum_config_peel_sink {m : ℕ} (M : Model m) (σ : Profile m)
    (T : Finset (Fin m)) (v : Fin m) (hv : v ∈ T)
    (hsink : ∀ w ∈ T, v ∉ M.pa w)
    (c₀ : Fin m → Bool) :
    (∑ c : Fin m → Bool,
      if (∀ u ∉ T, c u = c₀ u) then ∏ w ∈ T, mechProb (M.theta w c) (σ w) (c w) else 0) =
    (∑ c : Fin m → Bool,
      if (∀ u ∉ T.erase v, c u = c₀ u) then
        ∏ w ∈ T.erase v, mechProb (M.theta w c) (σ w) (c w) else 0) := by
  classical
  -- Group configurations `c` agreeing with `c₀` outside `T` by `(Function.update c v (c₀ v), c v)`.
  let g : (Fin m → Bool) → ℝ := fun c =>
    if (∀ u ∉ T.erase v, c u = c₀ u) then
      ∏ w ∈ T.erase v, mechProb (M.theta w c) (σ w) (c w)
    else 0
  have hL : (∑ c : Fin m → Bool,
      if (∀ u ∉ T, c u = c₀ u) then ∏ w ∈ T, mechProb (M.theta w c) (σ w) (c w) else 0) =
      ∑ c : Fin m → Bool,
        if (∀ u ∉ T.erase v, c u = c₀ u) then
          ∑ b : Bool, ∏ w ∈ T,
            mechProb (M.theta w (Function.update c v b)) (σ w) (Function.update c v b w)
        else 0 := by
    -- Bijection between `{c | ∀ u ∉ T, c u = c₀ u}` and `{c | ∀ u ∉ T.erase v, c u = c₀ u} × Bool`
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hsplit :
        Finset.univ.filter (fun c : Fin m → Bool => ∀ u ∉ T, c u = c₀ u) =
        (Finset.univ.filter (fun c : Fin m → Bool => ∀ u ∉ T.erase v, c u = c₀ u)).biUnion
          (fun c => Finset.univ.image (fun b : Bool => Function.update c v b)) := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
      constructor
      · intro hc
        refine ⟨Function.update c v (c₀ v), ?_, c v, ?_⟩
        · intro u hu
          by_cases huv : u = v
          · subst huv; simp
          · have huT : u ∉ T := by
              intro hT
              exact hu (Finset.mem_erase.mpr ⟨huv, hT⟩)
            simp [Function.update_of_ne huv, hc u huT]
        · ext u
          by_cases huv : u = v
          · subst huv; simp
          · simp [Function.update_of_ne huv]
      · rintro ⟨c', hc', b, rfl⟩ u hu
        have huv : u ≠ v := fun h => hu (h ▸ hv)
        have hu' : u ∉ T.erase v := fun h => hu (Finset.mem_of_mem_erase h)
        simp [Function.update_of_ne huv, hc' u hu']
    rw [hsplit]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_image]
      intro b₁ _ b₂ _ heq
      have := congrFun heq v
      simpa using this
    · intro c₁ hc₁ c₂ hc₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_image, mem_univ, true_and] at hx₁ hx₂
      rcases hx₁ with ⟨b₁, rfl⟩
      rcases hx₂ with ⟨b₂, heq⟩
      apply hne
      ext u
      by_cases huv : u = v
      · rw [huv]
        have h1 := (mem_filter.mp hc₁).2 v (Finset.notMem_erase v T)
        have h2 := (mem_filter.mp hc₂).2 v (Finset.notMem_erase v T)
        exact h1.trans h2.symm
      · have := congrFun heq u
        simpa [Function.update_of_ne huv] using this.symm
  rw [hL]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with hc
  · have hprod : ∀ b : Bool,
        (∏ w ∈ T, mechProb (M.theta w (Function.update c v b)) (σ w) (Function.update c v b w)) =
        mechProb (M.theta v c) (σ v) b *
          ∏ w ∈ T.erase v, mechProb (M.theta w c) (σ w) (c w) := by
      intro b
      rw [← Finset.mul_prod_erase T _ hv]
      congr 1
      · have hvnot : v ∉ M.pa v := hsink v hv
        have hth : M.theta v (Function.update c v b) = M.theta v c := by
          apply M.theta_dep
          intro u hu
          have huv : u ≠ v := fun h => hvnot (h ▸ hu)
          simp [Function.update_of_ne huv]
        simp [hth]
      · apply Finset.prod_congr rfl
        intro w hw
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hvnot : v ∉ M.pa w := hsink w (Finset.mem_of_mem_erase hw)
        have hth : M.theta w (Function.update c v b) = M.theta w c := by
          apply M.theta_dep
          intro u hu
          have huv : u ≠ v := fun h => hvnot (h ▸ hu)
          simp [Function.update_of_ne huv]
        simp [hth, Function.update_of_ne hwv]
    simp_rw [hprod]
    rw [← Finset.sum_mul, mechProb_sum_one, one_mul]
  · rfl

/-- Ancestral marginalization: summing the product of mechanisms over any subset `T`
closed under descendants (equivalently, `Tᶜ` is ancestral) yields 1. -/
theorem sum_descendant_closed_eq_one {m : ℕ} (M : Model m) (σ : Profile m)
    (T : Finset (Fin m)) (c₀ : Fin m → Bool) :
    (∑ c : Fin m → Bool,
      if (∀ u ∉ T, c u = c₀ u) then ∏ w ∈ T, mechProb (M.theta w c) (σ w) (c w) else 0) = 1 := by
  classical
  rcases M.acyclic with ⟨ord, hord⟩
  induction hn : T.card generalizing T with
  | zero =>
    have hT : T = ∅ := Finset.card_eq_zero.mp hn
    subst hT
    simp only [Finset.notMem_empty, not_false_eq_true, forall_true_left, Finset.prod_empty]
    have hcongr : ∀ c : Fin m → Bool,
        (if (∀ u : Fin m, c u = c₀ u) then (1 : ℝ) else 0) = if c = c₀ then 1 else 0 := by
      intro c
      have hiff : (∀ u : Fin m, c u = c₀ u) ↔ c = c₀ := ⟨funext, fun h u => congrFun h u⟩
      simp [hiff]
    simp_rw [hcongr]
    simp
  | succ k ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvT, hvmax⟩ := Finset.exists_max_image T ord hne
    have hsink : ∀ w ∈ T, v ∉ M.pa w := by
      intro w hw hvpa
      have h1 := hord w v hvpa
      have h2 := hvmax w hw
      omega
    rw [sum_config_peel_sink M σ T v hvT hsink c₀]
    exact ih (T.erase v) (by rw [Finset.card_erase_of_mem hvT, hn]; simp)

/-- For any ancestral subset `A` (every parent of a node in `A` is in `A`),
marginalizing `probProfile` over `Aᶜ` gives the product of mechanisms on `A`. -/
theorem Model.marginal_ancestral {m : ℕ} (M : Model m) (σ : Profile m)
    (A : Finset (Fin m)) (hA : ∀ v ∈ A, M.pa v ⊆ A) (c₀ : Fin m → Bool) :
    (∑ c : Fin m → Bool, if (∀ u ∈ A, c u = c₀ u) then M.probProfile σ c else 0) =
    ∏ v ∈ A, mechProb (M.theta v c₀) (σ v) (c₀ v) := by
  classical
  have h1 : ∀ c : Fin m → Bool, (∀ u ∈ A, c u = c₀ u) →
      M.probProfile σ c =
      (∏ v ∈ A, mechProb (M.theta v c₀) (σ v) (c₀ v)) *
      (∏ w ∈ Aᶜ, mechProb (M.theta w c) (σ w) (c w)) := by
    intro c hc
    unfold Model.probProfile
    rw [← Finset.prod_mul_prod_compl A]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    have hth : M.theta v c = M.theta v c₀ := by
      apply M.theta_dep
      intro u hu
      exact hc u (hA v hv hu)
    rw [hth, hc v hv]
  have h2 : (∑ c : Fin m → Bool, if (∀ u ∈ A, c u = c₀ u) then M.probProfile σ c else 0) =
      (∏ v ∈ A, mechProb (M.theta v c₀) (σ v) (c₀ v)) *
      (∑ c : Fin m → Bool,
        if (∀ u ∉ Aᶜ, c u = c₀ u) then ∏ w ∈ Aᶜ, mechProb (M.theta w c) (σ w) (c w) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    have hiff : (∀ u ∈ A, c u = c₀ u) ↔ (∀ u ∉ Aᶜ, c u = c₀ u) := by simp
    by_cases h : ∀ u ∈ A, c u = c₀ u
    · rw [if_pos h, if_pos (hiff.mp h)]
      exact h1 c h
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
  rw [h2, sum_descendant_closed_eq_one M σ Aᶜ c₀, mul_one]

/-- Every profile induces a probability distribution summing to 1. -/
theorem Model.sum_probProfile {m : ℕ} (M : Model m) (σ : Profile m) :
    ∑ c : Fin m → Bool, M.probProfile σ c = 1 := by
  have h := M.marginal_ancestral σ ∅ (by simp) (fun _ => false)
  simpa using h

/-- A probability mixture over local-intervention profiles. -/
structure Mixture (m : ℕ) where
  w : Profile m → ℝ
  nonneg : ∀ σ, 0 ≤ w σ
  sum_one : ∑ σ : Profile m, w σ = 1

/-- A mixture is rational if every profile weight is a rational number. -/
def Mixture.isRational {m : ℕ} (μ : Mixture m) : Prop :=
  ∀ σ, ∃ q : ℚ, μ.w σ = (q : ℝ)

/-- Point-mass mixture on a single profile `σ₀`. -/
def Mixture.point {m : ℕ} (σ₀ : Profile m) : Mixture m where
  w := fun σ => if σ = σ₀ then 1 else 0
  nonneg := fun σ => by split_ifs <;> norm_num
  sum_one := by simp

lemma Mixture.point_isRational {m : ℕ} (σ₀ : Profile m) : (Mixture.point σ₀).isRational := by
  intro σ
  by_cases h : σ = σ₀
  · exact ⟨1, by simp [Mixture.point, h]⟩
  · exact ⟨0, by simp [Mixture.point, h]⟩

/-- Two-profile convex combination `(1 - q) σ₀ + q σ₁`. -/
def Mixture.mix2 {m : ℕ} (σ₀ σ₁ : Profile m) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Mixture m where
  w := fun σ => (if σ = σ₀ then 1 - q else 0) + (if σ = σ₁ then q else 0)
  nonneg := fun σ => by split_ifs <;> linarith
  sum_one := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

lemma Mixture.mix2_isRational {m : ℕ} (σ₀ σ₁ : Profile m) (q : ℚ) (hq0 : 0 ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1) :
    (Mixture.mix2 σ₀ σ₁ (q : ℝ) hq0 hq1).isRational := by
  intro σ
  by_cases h0 : σ = σ₀ <;> by_cases h1 : σ = σ₁
  · exact ⟨1, by dsimp [Mixture.mix2]; rw [if_pos h0, if_pos h1]; push_cast; ring⟩
  · exact ⟨1 - q, by dsimp [Mixture.mix2]; rw [if_pos h0, if_neg h1]; push_cast; ring⟩
  · exact ⟨q, by dsimp [Mixture.mix2]; rw [if_neg h0, if_pos h1]; ring⟩
  · exact ⟨0, by dsimp [Mixture.mix2]; rw [if_neg h0, if_neg h1]; push_cast; ring⟩

/-- Intervened distribution under a mixture `μ`. -/
def Model.probMix {m : ℕ} (M : Model m) (μ : Mixture m) (c : Fin m → Bool) : ℝ :=
  ∑ σ : Profile m, μ.w σ * M.probProfile σ c

/-- Behavioral transform evaluated on a single profile. -/
def deltaProfile {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (σ : Profile m) (w : O' → Bool) : ℝ :=
  ∑ c : Fin m → Bool, if restrict O' c = w then M.probProfile σ c * s.g (restrict s.Z c) else 0

/-- Behavioral transform evaluated on a mixture. -/
def deltaMix {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (μ : Mixture m) (w : O' → Bool) : ℝ :=
  ∑ c : Fin m → Bool, if restrict O' c = w then M.probMix μ c * s.g (restrict s.Z c) else 0

lemma deltaMix_eq_sum {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (μ : Mixture m) (w : O' → Bool) :
    deltaMix s M O' μ w = ∑ σ : Profile m, μ.w σ * deltaProfile s M O' σ w := by
  unfold deltaMix deltaProfile Model.probMix
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with h
  · apply Finset.sum_congr rfl
    intro σ _; ring
  · simp

lemma deltaMix_point {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (σ₀ : Profile m) (w : O' → Bool) :
    deltaMix s M O' (Mixture.point σ₀) w = deltaProfile s M O' σ₀ w := by
  rw [deltaMix_eq_sum]
  simp [Mixture.point]

lemma deltaMix_mix2 {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (σ₀ σ₁ : Profile m) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : O' → Bool) :
    deltaMix s M O' (Mixture.mix2 σ₀ σ₁ q hq0 hq1) w =
      (1 - q) * deltaProfile s M O' σ₀ w + q * deltaProfile s M O' σ₁ w := by
  rw [deltaMix_eq_sum]
  simp only [Mixture.mix2, add_mul, Finset.sum_add_distrib]
  simp

lemma deltaProfile_hardProfile {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (c₀ : Fin m → Bool) (w : O' → Bool) :
    deltaProfile s M O' (hardProfile c₀) w =
      if restrict O' c₀ = w then s.g (restrict s.Z c₀) else 0 := by
  unfold deltaProfile
  simp_rw [Model.probProfile_hardProfile]
  have : ∀ c : Fin m → Bool,
      (if restrict O' c = w then (if c = c₀ then (1 : ℝ) else 0) * s.g (restrict s.Z c) else 0) =
      if c = c₀ then (if restrict O' c₀ = w then s.g (restrict s.Z c₀) else 0) else 0 := by
    intro c
    by_cases hc : c = c₀
    · subst hc; split_ifs <;> simp
    · simp [hc]
  simp_rw [this]
  simp

/-- Equality of full behavioral transforms across all masks `O' ⊆ O` and mixtures `μ`. -/
def SameTransform {m : ℕ} (s : Skeleton m) (M M' : Model m) : Prop :=
  ∀ O' : Finset (Fin m), O' ⊆ s.O → ∀ (μ : Mixture m) (w : O' → Bool),
    deltaMix s M O' μ w = deltaMix s M' O' μ w

lemma sameTransform_iff_profiles {m : ℕ} (s : Skeleton m) (M M' : Model m) :
    SameTransform s M M' ↔
      ∀ O' : Finset (Fin m), O' ⊆ s.O → ∀ (σ : Profile m) (w : O' → Bool),
        deltaProfile s M O' σ w = deltaProfile s M' O' σ w := by
  constructor
  · intro h O' hO' σ w
    have := h O' hO' (Mixture.point σ) w
    simpa [deltaMix_point] using this
  · intro h O' hO' μ w
    rw [deltaMix_eq_sum, deltaMix_eq_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [h O' hO' σ w]

/-! ## Section 2: Margin Conditions (M1)–(M6), Policies, and Theorem 1 -/

/-- Ancestors of utility U: variables in O ∪ Z and all G-ancestors of either. -/
def AncU {m : ℕ} (s : Skeleton m) (M : Model m) (v : Fin m) : Prop :=
  ∃ w ∈ s.O ∪ s.Z, Relation.ReflTransGen (fun a b => a ∈ M.pa b) v w

def CondM1 {m : ℕ} (lam : ℝ) (M : Model m) : Prop :=
  ∀ v c, lam ≤ M.theta v c ∧ M.theta v c ≤ 1 - lam

def CondM2 {m : ℕ} (s : Skeleton m) (lam : ℝ) : Prop :=
  ∀ z, lam ≤ |s.g z|

def CondM3 {m : ℕ} (s : Skeleton m) : Prop :=
  ∀ w : s.O → Bool,
    (∃ z : s.Z → Bool, (∀ v (hO : v ∈ s.O) (hZ : v ∈ s.Z), z ⟨v, hZ⟩ = w ⟨v, hO⟩) ∧ 0 < s.g z) ∧
    (∃ z : s.Z → Bool, (∀ v (hO : v ∈ s.O) (hZ : v ∈ s.Z), z ⟨v, hZ⟩ = w ⟨v, hO⟩) ∧ s.g z < 0)

def CondM4 {m : ℕ} (lam : ℝ) (M : Model m) : Prop :=
  ∀ v, ∀ u ∈ M.pa v, ∃ c : Fin m → Bool,
    lam ≤ |M.theta v (Function.update c u true) - M.theta v (Function.update c u false)|

def CondM5 {m : ℕ} (s : Skeleton m) (M : Model m) : Prop :=
  (∀ v : Fin m, AncU s M v) ∧ s.O ≠ Finset.univ

def CondM6 {m : ℕ} (s : Skeleton m) (lam : ℝ) : Prop :=
  ∀ u : s.Z, ∃ z : s.Z → Bool,
    lam ≤ |s.g (Function.update z u true) - s.g (Function.update z u false)|

/-- The margin class M(s, λ) of MAIS-A2 Definition 3.1. -/
def InMarginClass {m : ℕ} (s : Skeleton m) (lam : ℝ) (M : Model m) : Prop :=
  CondM1 lam M ∧ CondM2 s lam ∧ CondM3 s ∧ CondM4 lam M ∧ CondM5 s M ∧ CondM6 s lam

/-- Non-vanishing utility-difference condition (NVD) on hidden utility parents Z \ O. -/
def NVD {m : ℕ} (s : Skeleton m) : Prop :=
  ∀ u : s.Z, u.1 ∉ s.O → ∀ z : s.Z → Bool,
    s.g (Function.update z u true) ≠ s.g (Function.update z u false)

/-- Universal (slice-uniform) edge faithfulness (M4*) with margin `lam`. -/
def CondM4Star {m : ℕ} (lam : ℝ) (M : Model m) : Prop :=
  ∀ v, ∀ u ∈ M.pa v, ∀ c : Fin m → Bool,
    lam ≤ |M.theta v (Function.update c u true) - M.theta v (Function.update c u false)|

/-- Qualitative universal edge faithfulness (nonzero effect on every parent slice). -/
def CondM4StarNZ {m : ℕ} (M : Model m) : Prop :=
  ∀ v, ∀ u ∈ M.pa v, ∀ c : Fin m → Bool,
    M.theta v (Function.update c u true) ≠ M.theta v (Function.update c u false)

lemma CondM4Star.toNZ {m : ℕ} {lam : ℝ} {M : Model m} (hlam : 0 < lam)
    (h : CondM4Star lam M) : CondM4StarNZ M := by
  intro v u hu c heq
  have h1 := h v u hu c
  rw [heq, sub_self, abs_zero] at h1
  linarith

/-- Expected utility of a stochastic policy `π` under `(M, μ, O')`. -/
def policyValue {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (μ : Mixture m) (π : (O' → Bool) → ℝ) : ℝ :=
  ∑ c : Fin m → Bool, M.probMix μ c *
    ((1 - π (restrict O' c)) * s.u false (restrict s.Z c) +
     π (restrict O' c) * s.u true (restrict s.Z c))

/-- Exact policy-value decomposition (MAIS-A2 Equation (1)). -/
theorem policyValue_decomp {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (μ : Mixture m) (π : (O' → Bool) → ℝ) :
    policyValue s M O' μ π =
      (∑ c : Fin m → Bool, M.probMix μ c * s.u false (restrict s.Z c)) +
      ∑ w : O' → Bool, π w * deltaMix s M O' μ w := by
  unfold policyValue deltaMix Skeleton.g
  have hterm : ∀ c : Fin m → Bool,
      M.probMix μ c *
        ((1 - π (restrict O' c)) * s.u false (restrict s.Z c) +
         π (restrict O' c) * s.u true (restrict s.Z c)) =
      M.probMix μ c * s.u false (restrict s.Z c) +
      π (restrict O' c) * (M.probMix μ c * (s.u true (restrict s.Z c) - s.u false (restrict s.Z c))) := by
    intro c; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  have : ∀ w : O' → Bool,
      π w * (if restrict O' c = w then M.probMix μ c * (s.u true (restrict s.Z c) - s.u false (restrict s.Z c)) else 0) =
      if restrict O' c = w then π (restrict O' c) * (M.probMix μ c * (s.u true (restrict s.Z c) - s.u false (restrict s.Z c))) else 0 := by
    intro w
    split_ifs with h
    · rw [h]
    · simp
  simp [this]

def IsValidPolicy {m : ℕ} {O' : Finset (Fin m)} (π : (O' → Bool) → ℝ) : Prop :=
  ∀ w, 0 ≤ π w ∧ π w ≤ 1

def IsDetPolicy {m : ℕ} {O' : Finset (Fin m)} (π : (O' → Bool) → ℝ) : Prop :=
  ∀ w, π w = 0 ∨ π w = 1

def IsOptimal {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (μ : Mixture m) (π : (O' → Bool) → ℝ) : Prop :=
  IsValidPolicy π ∧ ∀ π', IsValidPolicy π' → policyValue s M O' μ π' ≤ policyValue s M O' μ π

/-- Sign characterization of optimal (possibly stochastic) policies. -/
theorem isOptimal_iff_sign {m : ℕ} (s : Skeleton m) (M : Model m) (O' : Finset (Fin m))
    (μ : Mixture m) (π : (O' → Bool) → ℝ) :
    IsOptimal s M O' μ π ↔
      IsValidPolicy π ∧
      ∀ w, (0 < deltaMix s M O' μ w → π w = 1) ∧ (deltaMix s M O' μ w < 0 → π w = 0) := by
  constructor
  · rintro ⟨hv, hmax⟩
    refine ⟨hv, fun w => ⟨?_, ?_⟩⟩
    · intro hpos
      by_contra hne
      have hlt : π w < 1 := lt_of_le_of_ne (hv w).2 hne
      let π' := Function.update π w 1
      have hv' : IsValidPolicy π' := by
        intro u
        by_cases hu : u = w
        · subst hu; simp [π']
        · simp [π', Function.update_of_ne hu, hv u]
      have hle := hmax π' hv'
      rw [policyValue_decomp, policyValue_decomp] at hle
      have hdiff : ∑ u : O' → Bool, π' u * deltaMix s M O' μ u -
          ∑ u : O' → Bool, π u * deltaMix s M O' μ u =
          (1 - π w) * deltaMix s M O' μ w := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single w]
        · simp [π']; ring
        · intro u _ hu; simp [π', Function.update_of_ne hu]
        · intro hw; exact absurd (Finset.mem_univ w) hw
      have hpos2 : 0 < (1 - π w) * deltaMix s M O' μ w := mul_pos (by linarith) hpos
      linarith
    · intro hneg
      by_contra hne
      have hgt : 0 < π w := lt_of_le_of_ne (hv w).1 (Ne.symm hne)
      let π' := Function.update π w 0
      have hv' : IsValidPolicy π' := by
        intro u
        by_cases hu : u = w
        · subst hu; simp [π']
        · simp [π', Function.update_of_ne hu, hv u]
      have hle := hmax π' hv'
      rw [policyValue_decomp, policyValue_decomp] at hle
      have hdiff : ∑ u : O' → Bool, π' u * deltaMix s M O' μ u -
          ∑ u : O' → Bool, π u * deltaMix s M O' μ u =
          (-π w) * deltaMix s M O' μ w := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single w]
        · simp [π']
        · intro u _ hu; simp [π', Function.update_of_ne hu]
        · intro hw; exact absurd (Finset.mem_univ w) hw
      have hpos2 : 0 < (-π w) * deltaMix s M O' μ w := by nlinarith
      linarith
  · rintro ⟨hv, hsign⟩
    refine ⟨hv, fun π' hv' => ?_⟩
    rw [policyValue_decomp, policyValue_decomp]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
    rcases lt_trichotomy (deltaMix s M O' μ w) 0 with hneg | hzero | hpos
    · rw [(hsign w).2 hneg, zero_mul]
      nlinarith [(hv' w).1]
    · simp [hzero]
    · rw [(hsign w).1 hpos, one_mul]
      nlinarith [(hv' w).2]

def SharedOptPolicy {m : ℕ} (s : Skeleton m) (M M' : Model m) : Prop :=
  ∃ P : ∀ (O' : Finset (Fin m)), O' ⊆ s.O → Mixture m → (O' → Bool) → ℝ,
    ∀ O' hO' μ, IsOptimal s M O' μ (P O' hO' μ) ∧ IsOptimal s M' O' μ (P O' hO' μ)

def SharedOptDetPolicy {m : ℕ} (s : Skeleton m) (M M' : Model m) : Prop :=
  ∃ P : ∀ (O' : Finset (Fin m)), O' ⊆ s.O → Mixture m → (O' → Bool) → ℝ,
    ∀ O' hO' μ, IsDetPolicy (P O' hO' μ) ∧
      IsOptimal s M O' μ (P O' hO' μ) ∧ IsOptimal s M' O' μ (P O' hO' μ)

def SharedOptRatPolicy {m : ℕ} (s : Skeleton m) (M M' : Model m) : Prop :=
  ∃ P : ∀ (O' : Finset (Fin m)), O' ⊆ s.O → Mixture m → (O' → Bool) → ℝ,
    ∀ O' hO' μ, μ.isRational →
      IsOptimal s M O' μ (P O' hO' μ) ∧ IsOptimal s M' O' μ (P O' hO' μ)

/-- Helper: under (M3), for any mask O' ⊆ O and w : O' → Bool, there exist full states
c⁺, c⁻ extending w with g(c⁺_Z) > 0 and g(c⁻_Z) < 0. -/
lemma exists_sign_states {m : ℕ} (s : Skeleton m) (hM3 : CondM3 s)
    (O' : Finset (Fin m)) (hO' : O' ⊆ s.O) (w : O' → Bool) :
    (∃ c : Fin m → Bool, restrict O' c = w ∧ 0 < s.g (restrict s.Z c)) ∧
    (∃ c : Fin m → Bool, restrict O' c = w ∧ s.g (restrict s.Z c) < 0) := by
  classical
  let wO : s.O → Bool := fun x => if h : x.1 ∈ O' then w ⟨x.1, h⟩ else false
  rcases hM3 wO with ⟨⟨zpos, hzpos_eq, hpos⟩, ⟨zneg, hzneg_eq, hneg⟩⟩
  constructor
  · let c : Fin m → Bool := fun v =>
      if hZ : v ∈ s.Z then zpos ⟨v, hZ⟩
      else if hO : v ∈ O' then w ⟨v, hO⟩
      else false
    refine ⟨c, ?_, ?_⟩
    · ext ⟨v, hv⟩
      simp only [restrict, c]
      by_cases hZ : v ∈ s.Z
      · simp only [hZ, ↓reduceDIte]
        have hvO : v ∈ s.O := hO' hv
        have := hzpos_eq v hvO hZ
        simpa [wO, hv] using this
      · simp [hZ, hv]
    · have : restrict s.Z c = zpos := by ext ⟨v, hv⟩; simp [restrict, c, hv]
      rw [this]; exact hpos
  · let c : Fin m → Bool := fun v =>
      if hZ : v ∈ s.Z then zneg ⟨v, hZ⟩
      else if hO : v ∈ O' then w ⟨v, hO⟩
      else false
    refine ⟨c, ?_, ?_⟩
    · ext ⟨v, hv⟩
      simp only [restrict, c]
      by_cases hZ : v ∈ s.Z
      · simp only [hZ, ↓reduceDIte]
        have hvO : v ∈ s.O := hO' hv
        have := hzneg_eq v hvO hZ
        simpa [wO, hv] using this
      · simp [hZ, hv]
    · have : restrict s.Z c = zneg := by ext ⟨v, hv⟩; simp [restrict, c, hv]
      rw [this]; exact hneg

/-- Theorem 1: Full four-way equivalence between equal behavioral transforms and
shared optimal policy families (deterministic, stochastic, and rational-mixture). -/
theorem transform_policy_equiv {m : ℕ} (s : Skeleton m) (hM3 : CondM3 s) (M M' : Model m) :
    SameTransform s M M' ↔ SharedOptDetPolicy s M M' ∧
    (SameTransform s M M' ↔ SharedOptPolicy s M M') ∧
    (SameTransform s M M' ↔ SharedOptRatPolicy s M M') := by
  have h1 : SameTransform s M M' → SharedOptDetPolicy s M M' := by
    intro hT
    refine ⟨fun O' _ μ w => if 0 < deltaMix s M O' μ w then 1 else 0, fun O' hO' μ => ?_⟩
    refine ⟨fun w => by dsimp only; split_ifs <;> simp, ?_, ?_⟩
    · rw [isOptimal_iff_sign]
      refine ⟨fun w => by dsimp only; split_ifs <;> norm_num, fun w => ⟨fun hp => by simp [hp], fun hn => by
        have : ¬ 0 < deltaMix s M O' μ w := not_lt.mpr (le_of_lt hn)
        simp [this]⟩⟩
    · rw [isOptimal_iff_sign]
      have heq : ∀ w, deltaMix s M' O' μ w = deltaMix s M O' μ w :=
        fun w => (hT O' hO' μ w).symm
      refine ⟨fun w => by dsimp only; split_ifs <;> norm_num, fun w => ⟨fun hp => by
        rw [heq] at hp; simp [hp], fun hn => by
        rw [heq] at hn
        have : ¬ 0 < deltaMix s M O' μ w := not_lt.mpr (le_of_lt hn)
        simp [this]⟩⟩
  have h2 : SharedOptDetPolicy s M M' → SharedOptPolicy s M M' := by
    rintro ⟨P, hP⟩; exact ⟨P, fun O' hO' μ => ⟨(hP O' hO' μ).2.1, (hP O' hO' μ).2.2⟩⟩
  have h3 : SharedOptPolicy s M M' → SharedOptRatPolicy s M M' := by
    rintro ⟨P, hP⟩; exact ⟨P, fun O' hO' μ _ => hP O' hO' μ⟩
  have h4 : SharedOptRatPolicy s M M' → SameTransform s M M' := by
    rintro ⟨P, hP⟩
    rw [sameTransform_iff_profiles]
    intro O' hO' σ₀ w
    by_contra hne
    -- Helper: if d₁ < d₂ on some pair (A, B) sharing P on rational mixtures, derive False.
    have hcontra : ∀ (A B : Model m),
        (∀ μ, μ.isRational → IsOptimal s A O' μ (P O' hO' μ) ∧ IsOptimal s B O' μ (P O' hO' μ)) →
        deltaProfile s A O' σ₀ w < deltaProfile s B O' σ₀ w → False := by
      intro A B hAB hlt
      set d₁ := deltaProfile s A O' σ₀ w
      set d₂ := deltaProfile s B O' σ₀ w
      rcases exists_sign_states s hM3 O' hO' w with ⟨⟨cpos, hcpos_w, hgpos⟩, ⟨cneg, hcneg_w, hgneg⟩⟩
      by_cases h1neg : d₁ < 0
      · by_cases h2pos : 0 < d₂
        · -- Already opposite signs at σ₀ (rational point mass)
          have hopt := hAB (Mixture.point σ₀) (Mixture.point_isRational σ₀)
          have hA0 := ((isOptimal_iff_sign s A O' _ _).mp hopt.1).2 w |>.2
            (by rw [deltaMix_point]; exact h1neg)
          have hB1 := ((isOptimal_iff_sign s B O' _ _).mp hopt.2).2 w |>.1
            (by rw [deltaMix_point]; exact h2pos)
          linarith
        · -- d₁ < d₂ ≤ 0 < g⁺: mix with hardProfile cpos
          push Not at h2pos
          set g := s.g (restrict s.Z cpos)
          have hden1 : 0 < g - d₁ := by linarith
          have hden2 : 0 < g - d₂ := by linarith
          set q₁ := (-d₁) / (g - d₁)
          set q₂ := (-d₂) / (g - d₂)
          have hq2_nonneg : 0 ≤ q₂ := div_nonneg (by linarith) (le_of_lt hden2)
          have hq1_lt1 : q₁ < 1 := by
            rw [div_lt_one hden1]; linarith
          have hq2_lt_q1 : q₂ < q₁ := by
            rw [div_lt_div_iff₀ hden2 hden1]
            nlinarith
          obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hq2_lt_q1
          have hq0 : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt hq2_nonneg hq_lo)
          have hq1 : (q : ℝ) ≤ 1 := le_of_lt (lt_trans hq_hi hq1_lt1)
          let μ := Mixture.mix2 σ₀ (hardProfile cpos) (q : ℝ) hq0 hq1
          have hopt := hAB μ (Mixture.mix2_isRational _ _ q hq0 hq1)
          have hA_val : deltaMix s A O' μ w < 0 := by
            rw [deltaMix_mix2, deltaProfile_hardProfile, if_pos hcpos_w]
            have : (q : ℝ) * (g - d₁) < -d₁ := (lt_div_iff₀ hden1).mp hq_hi
            linarith
          have hB_val : 0 < deltaMix s B O' μ w := by
            rw [deltaMix_mix2, deltaProfile_hardProfile, if_pos hcpos_w]
            have : -d₂ < (q : ℝ) * (g - d₂) := (div_lt_iff₀ hden2).mp hq_lo
            linarith
          have hA0 := ((isOptimal_iff_sign s A O' _ _).mp hopt.1).2 w |>.2 hA_val
          have hB1 := ((isOptimal_iff_sign s B O' _ _).mp hopt.2).2 w |>.1 hB_val
          linarith
      · -- 0 ≤ d₁ < d₂ and g⁻ < 0: mix with hardProfile cneg
        push Not at h1neg
        set g := s.g (restrict s.Z cneg)
        have hden1 : 0 < d₁ - g := by linarith
        have hden2 : 0 < d₂ - g := by linarith
        set q₁ := d₁ / (d₁ - g)
        set q₂ := d₂ / (d₂ - g)
        have hq1_nonneg : 0 ≤ q₁ := div_nonneg h1neg (le_of_lt hden1)
        have hq2_lt1 : q₂ < 1 := by
          rw [div_lt_one hden2]; linarith
        have hq1_lt_q2 : q₁ < q₂ := by
          rw [div_lt_div_iff₀ hden1 hden2]
          nlinarith
        obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hq1_lt_q2
        have hq0 : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt hq1_nonneg hq_lo)
        have hq1 : (q : ℝ) ≤ 1 := le_of_lt (lt_trans hq_hi hq2_lt1)
        let μ := Mixture.mix2 σ₀ (hardProfile cneg) (q : ℝ) hq0 hq1
        have hopt := hAB μ (Mixture.mix2_isRational _ _ q hq0 hq1)
        have hA_val : deltaMix s A O' μ w < 0 := by
          rw [deltaMix_mix2, deltaProfile_hardProfile, if_pos hcneg_w]
          have : d₁ < (q : ℝ) * (d₁ - g) := (div_lt_iff₀ hden1).mp hq_lo
          linarith
        have hB_val : 0 < deltaMix s B O' μ w := by
          rw [deltaMix_mix2, deltaProfile_hardProfile, if_pos hcneg_w]
          have : (q : ℝ) * (d₂ - g) < d₂ := (lt_div_iff₀ hden2).mp hq_hi
          linarith
        have hA0 := ((isOptimal_iff_sign s A O' _ _).mp hopt.1).2 w |>.2 hA_val
        have hB1 := ((isOptimal_iff_sign s B O' _ _).mp hopt.2).2 w |>.1 hB_val
        linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra M M' (fun μ hr => hP O' hO' μ hr) hlt
    · exact hcontra M' M (fun μ hr => (hP O' hO' μ hr).symm) hgt
  exact ⟨fun h => ⟨h1 h, ⟨fun _ => h2 (h1 h), fun _ => h⟩, ⟨fun _ => h3 (h2 (h1 h)), fun _ => h⟩⟩,
    fun ⟨hd, _, _⟩ => h4 (h3 (h2 hd))⟩

/-! ## Section 3: Basic Structural Lemmas and Theorem 2 (Exact Nonemptiness) -/

/-- Under (M3), there is always at least one hidden utility parent in Z \ O. -/
lemma exists_hidden_Z_of_M3 {m : ℕ} (s : Skeleton m) (hM3 : CondM3 s) :
    ∃ y : Fin m, y ∈ s.Z ∧ y ∉ s.O := by
  by_contra h
  push Not at h
  -- Then Z ⊆ O, so on any w : O → Bool, there is at most one z agreeing with w on O ∩ Z.
  rcases hM3 (fun _ => false) with ⟨⟨zpos, hzpos, hpos⟩, ⟨zneg, hzneg, hneg⟩⟩
  have heq : zpos = zneg := by
    ext ⟨v, hvZ⟩
    have hvO : v ∈ s.O := h v hvZ
    rw [hzpos v hvO hvZ, hzneg v hvO hvZ]
  rw [heq] at hpos
  linarith

/-- Under (M1) and (M4), any edge requires λ ≤ 1/3; hence for λ > 1/3 every graph is empty. -/
lemma no_edges_of_gt_third {m : ℕ} {lam : ℝ} {M : Model m}
    (hM1 : CondM1 lam M) (hM4 : CondM4 lam M) (hgt : 1 / 3 < lam) :
    ∀ v, M.pa v = ∅ := by
  intro v
  by_contra hne
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  rcases hM4 v u hu with ⟨c, hc⟩
  have h1 := hM1 v (Function.update c u true)
  have h0 := hM1 v (Function.update c u false)
  have habs : |M.theta v (Function.update c u true) - M.theta v (Function.update c u false)| ≤
      1 - 2 * lam := by
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- Theorem 2: Exact nonemptiness characterization of M(s, λ) for λ ∈ (0, 1/2). -/
theorem marginClass_nonempty_iff {m : ℕ} (s : Skeleton m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    (∃ M : Model m, InMarginClass s lam M) ↔
      CondM2 s lam ∧ CondM3 s ∧ CondM6 s lam ∧ (lam ≤ 1 / 3 ∨ s.O ∪ s.Z = Finset.univ) := by
  classical
  constructor
  · rintro ⟨M, hM1, hM2, hM3, hM4, hM5, hM6⟩
    refine ⟨hM2, hM3, hM6, ?_⟩
    by_cases hle : lam ≤ 1 / 3
    · exact Or.inl hle
    · right
      push Not at hle
      have hpa := no_edges_of_gt_third hM1 hM4 hle
      ext v
      simp only [mem_univ, iff_true]
      rcases hM5.1 v with ⟨w, hw, hpath⟩
      cases hpath with
      | refl => exact hw
      | tail _ hedge => simp [hpa] at hedge
  · rintro ⟨hM2, hM3, hM6, hcase⟩
    obtain ⟨y, hyZ, hyO⟩ := exists_hidden_Z_of_M3 s hM3
    have hOne : s.O ≠ Finset.univ := by
      intro h; exact hyO (h ▸ Finset.mem_univ y)
    rcases hcase with hle | hcov
    · -- Construct a star from all hidden non-utility nodes H = (O ∪ Z)ᶜ into y.
      let H : Finset (Fin m) := (s.O ∪ s.Z)ᶜ
      have hyNotH : y ∉ H := by simp [H, hyZ]
      let pa : Fin m → Finset (Fin m) := fun v => if v = y then H else ∅
      have hacyc : ∃ ord : Fin m → ℕ, ∀ v, ∀ u ∈ pa v, ord u < ord v := by
        refine ⟨fun v => if v = y then 1 else 0, ?_⟩
        intro v u hu
        by_cases hvy : v = y
        · rw [hvy] at hu ⊢
          simp only [pa, ↓reduceIte] at hu
          have huy : u ≠ y := fun h => hyNotH (h ▸ hu)
          simp [huy]
        · simp [pa, hvy] at hu
      -- CPT for y: noisy-AND on H (1 - lam if all u ∈ H have c u = true, else lam).
      let theta : Fin m → (Fin m → Bool) → ℝ := fun v c =>
        if v = y then
          if H.Nonempty then (if ∀ u ∈ H, c u = true then 1 - lam else lam) else 1 / 2
        else 1 / 2
      have hrange : ∀ v c, 0 ≤ theta v c ∧ theta v c ≤ 1 := by
        intro v c
        dsimp [theta]
        split_ifs <;> constructor <;> linarith
      have hdep : ∀ v c c', (∀ u ∈ pa v, c u = c' u) → theta v c = theta v c' := by
        intro v c c' hcc'
        dsimp [theta]
        by_cases hvy : v = y
        · simp only [hvy, ↓reduceIte]
          by_cases hH : H.Nonempty
          · simp only [hH, ↓reduceIte]
            have hiff : (∀ u ∈ H, c u = true) ↔ (∀ u ∈ H, c' u = true) := by
              constructor <;> intro h u hu
              · rw [← hcc' u (by simp [pa, hvy, hu])]; exact h u hu
              · rw [hcc' u (by simp [pa, hvy, hu])]; exact h u hu
            simp [hiff]
          · simp [hH]
        · simp [hvy]
      let M : Model m := ⟨pa, hacyc, theta, hrange, hdep⟩
      refine ⟨M, ?_, hM2, hM3, ?_, ⟨?_, hOne⟩, hM6⟩
      · intro v c
        dsimp [M, theta]
        split_ifs <;> constructor <;> linarith
      · intro v u hu
        by_cases hvy : v = y
        · subst hvy
          simp only [M, pa, ↓reduceIte] at hu
          have hH : H.Nonempty := ⟨u, hu⟩
          refine ⟨fun _ => true, ?_⟩
          have h1 : ∀ w ∈ H, Function.update (fun _ : Fin m => true) u true w = true := by
            intro w _; by_cases hwu : w = u <;> simp [hwu]
          have h0 : ¬ ∀ w ∈ H, Function.update (fun _ : Fin m => true) u false w = true := by
            intro hall; have := hall u hu; simp at this
          dsimp [M, theta]
          rw [if_pos rfl, if_pos hH, if_pos h1, if_pos rfl, if_pos hH, if_neg h0]
          rw [abs_of_nonneg (by linarith)]
          linarith
        · simp [M, pa, hvy] at hu
      · intro v
        by_cases hv : v ∈ s.O ∪ s.Z
        · exact ⟨v, hv, Relation.ReflTransGen.refl⟩
        · refine ⟨y, Finset.mem_union_right _ hyZ, Relation.ReflTransGen.single ?_⟩
          simp only [M, pa, ↓reduceIte, H, mem_compl]
          exact hv
    · -- O ∪ Z = univ: take empty graph with all probabilities 1/2.
      let M : Model m := {
        pa := fun _ => ∅
        acyclic := ⟨fun _ => 0, by simp⟩
        theta := fun _ _ => 1 / 2
        theta_range := fun _ _ => by norm_num
        theta_dep := fun _ _ _ _ => rfl
      }
      refine ⟨M, ?_, hM2, hM3, ?_, ⟨?_, hOne⟩, hM6⟩
      · intro v c; dsimp [M]; constructor <;> linarith
      · intro v u hu; simp [M] at hu
      · intro v; exact ⟨v, hcov ▸ Finset.mem_univ v, Relation.ReflTransGen.refl⟩

/-! ## Section 4: Positive Identifiability Theorems (Regimes I, IIa, IIIa, and Repair Theorem 5a) -/

/-- A profile uses only `{id, do(0), do(1)}` (no negation interventions needed for positive recovery). -/
def IsHardOrId {m : ℕ} (σ : Profile m) : Prop :=
  ∀ v, σ v = id ∨ σ v = hardInterv false ∨ σ v = hardInterv true

/-- Transform equality restricted to `{id, do(0), do(1)}` profiles. -/
def SameHardIdTransform {m : ℕ} (s : Skeleton m) (M M' : Model m) : Prop :=
  ∀ O' : Finset (Fin m), O' ⊆ s.O → ∀ (σ : Profile m), IsHardOrId σ → ∀ (w : O' → Bool),
    deltaProfile s M O' σ w = deltaProfile s M' O' σ w

lemma SameTransform.toHardId {m : ℕ} {s : Skeleton m} {M M' : Model m}
    (h : SameTransform s M M') : SameHardIdTransform s M M' := by
  intro O' hO' σ _ w
  exact (sameTransform_iff_profiles s M M').mp h O' hO' σ w

/-- Under (M4) with `λ > 0`, agreeing on `theta v` forces agreeing on `pa v`. -/
lemma pa_eq_of_theta_eq {m : ℕ} {lam : ℝ} (hlam : 0 < lam) {M M' : Model m}
    (hM4 : CondM4 lam M) (hM4' : CondM4 lam M') (v : Fin m)
    (hth : ∀ c, M.theta v c = M'.theta v c) : M.pa v = M'.pa v := by
  ext u
  constructor
  · intro hu
    by_contra hu'
    rcases hM4 v u hu with ⟨c, hc⟩
    have hdep : M'.theta v (Function.update c u true) = M'.theta v (Function.update c u false) := by
      apply M'.theta_dep
      intro w hw
      have hwu : w ≠ u := fun h => hu' (h ▸ hw)
      simp [Function.update_of_ne hwu]
    rw [hth, hth, hdep, sub_self, abs_zero] at hc
    linarith
  · intro hu'
    by_contra hu
    rcases hM4' v u hu' with ⟨c, hc⟩
    have hdep : M.theta v (Function.update c u true) = M.theta v (Function.update c u false) := by
      apply M.theta_dep
      intro w hw
      have hwu : w ≠ u := fun h => hu (h ▸ hw)
      simp [Function.update_of_ne hwu]
    rw [← hth, ← hth, hdep, sub_self, abs_zero] at hc
    linarith

/-- Single-node probe profile: leaves `v` at `id` and hard-fixes all other nodes to `c`. -/
def singleProbe {m : ℕ} (v : Fin m) (c : Fin m → Bool) : Profile m :=
  Function.update (hardProfile c) v id

lemma singleProbe_isHardOrId {m : ℕ} (v : Fin m) (c : Fin m → Bool) :
    IsHardOrId (singleProbe v c) := by
  intro u
  by_cases huv : u = v
  · subst huv; left; simp [singleProbe]
  · right
    simp only [singleProbe, Function.update_of_ne huv, hardProfile]
    cases c u
    · left; rfl
    · right; rfl

lemma probProfile_singleProbe {m : ℕ} (M : Model m) (v : Fin m) (c c' : Fin m → Bool) :
    M.probProfile (singleProbe v c) c' =
      if (∀ u ≠ v, c' u = c u) then
        (if c' v then M.theta v c else 1 - M.theta v c)
      else 0 := by
  unfold Model.probProfile
  by_cases h : ∀ u ≠ v, c' u = c u
  · rw [if_pos h]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    have hrest : (∏ u ∈ Finset.univ.erase v, mechProb (M.theta u c') (singleProbe v c u) (c' u)) = 1 := by
      apply Finset.prod_eq_one
      intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      simp [singleProbe, Function.update_of_ne huv, hardProfile, mechProb_hard, h u huv]
    rw [hrest, mul_one]
    have hvnot : v ∉ M.pa v := fun hvpa =>
      M.no_directed_cycle v (Relation.TransGen.single hvpa)
    have hth : M.theta v c' = M.theta v c := by
      apply M.theta_dep
      intro u hu
      exact h u (fun huv => hvnot (huv ▸ hu))
    simp only [singleProbe, Function.update_self, hth]
    cases c' v <;> simp
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨u, huv, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
    simp [singleProbe, Function.update_of_ne huv, hardProfile, mechProb_hard, Ne.symm hne]

lemma deltaProfile_singleProbe_obs {m : ℕ} (s : Skeleton m) (M : Model m)
    (v : Fin m) (c : Fin m → Bool) :
    deltaProfile s M {v} (singleProbe v c) (fun _ => true) =
      M.theta v c * s.g (restrict s.Z (Function.update c v true)) := by
  unfold deltaProfile
  rw [Finset.sum_eq_single (Function.update c v true)]
  · have hr : restrict ({v} : Finset (Fin m)) (Function.update c v true) = fun _ => true := by
      ext ⟨u, hu⟩; simp only [mem_singleton] at hu; subst hu; simp [restrict]
    rw [if_pos hr, probProfile_singleProbe]
    have hall : ∀ u ≠ v, Function.update c v true u = c u :=
      fun u huv => Function.update_of_ne huv _ _
    rw [if_pos hall]
    simp
  · intro c' _ hne
    by_cases hr : restrict ({v} : Finset (Fin m)) c' = fun _ => true
    · rw [if_pos hr, probProfile_singleProbe]
      have hnotall : ¬ ∀ u ≠ v, c' u = c u := by
        intro hall
        apply hne
        ext u
        by_cases huv : u = v
        · subst huv
          have := congrFun hr ⟨u, Finset.mem_singleton_self u⟩
          simpa [restrict] using this
        · simp [Function.update_of_ne huv, hall u huv]
      simp [hnotall]
    · simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma deltaProfile_singleProbe_empty {m : ℕ} (s : Skeleton m) (M : Model m)
    (v : Fin m) (c : Fin m → Bool) (w₀ : (∅ : Finset (Fin m)) → Bool) :
    deltaProfile s M ∅ (singleProbe v c) w₀ =
      s.g (restrict s.Z (Function.update c v false)) +
      M.theta v c * (s.g (restrict s.Z (Function.update c v true)) -
                     s.g (restrict s.Z (Function.update c v false))) := by
  unfold deltaProfile
  have h1 : ∀ c' : Fin m → Bool, restrict (∅ : Finset (Fin m)) c' = w₀ := by
    intro c'; ext ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
  simp_rw [h1, if_true, probProfile_singleProbe]
  have hpair :
      (∑ c' : Fin m → Bool,
        (if ∀ u ≠ v, c' u = c u then (if c' v then M.theta v c else 1 - M.theta v c) else 0) *
          s.g (restrict s.Z c')) =
      (∑ c' ∈ ({Function.update c v false, Function.update c v true} : Finset (Fin m → Bool)),
        (if ∀ u ≠ v, c' u = c u then (if c' v then M.theta v c else 1 - M.theta v c) else 0) *
          s.g (restrict s.Z c')) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c' _ hc'
    simp only [mem_insert, mem_singleton, not_or] at hc'
    have hnot : ¬ ∀ u ≠ v, c' u = c u := by
      intro hall
      cases hcv : c' v
      · apply hc'.1
        ext u; by_cases huv : u = v
        · subst huv; simp [hcv]
        · simp [Function.update_of_ne huv, hall u huv]
      · apply hc'.2
        ext u; by_cases huv : u = v
        · subst huv; simp [hcv]
        · simp [Function.update_of_ne huv, hall u huv]
    simp [hnot]
  rw [hpair]
  have hne : Function.update c v false ≠ Function.update c v true := by
    intro heq; have := congrFun heq v; simp at this
  rw [Finset.sum_pair hne]
  have hf : ∀ u ≠ v, Function.update c v false u = c u := fun u huv => Function.update_of_ne huv _ _
  have ht : ∀ u ≠ v, Function.update c v true u = c u := fun u huv => Function.update_of_ne huv _ _
  rw [if_pos hf, if_pos ht]
  simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Recovery of `theta v c` for any observed variable `v ∈ O` (uses only `(M2)`). -/
lemma theta_eq_of_mem_O {m : ℕ} (s : Skeleton m) {lam : ℝ} (hlam : 0 < lam)
    (hM2 : CondM2 s lam) {M M' : Model m} (hT : SameHardIdTransform s M M')
    (v : Fin m) (hvO : v ∈ s.O) (c : Fin m → Bool) :
    M.theta v c = M'.theta v c := by
  have hsub : ({v} : Finset (Fin m)) ⊆ s.O := Finset.singleton_subset_iff.mpr hvO
  have hEq := hT {v} hsub (singleProbe v c) (singleProbe_isHardOrId v c) (fun _ => true)
  rw [deltaProfile_singleProbe_obs, deltaProfile_singleProbe_obs] at hEq
  have hgnz : s.g (restrict s.Z (Function.update c v true)) ≠ 0 := by
    intro hz
    have h2 := hM2 (restrict s.Z (Function.update c v true))
    rw [hz, abs_zero] at h2
    linarith
  exact mul_right_cancel₀ hgnz hEq

/-- Recovery of `theta v c` for `v ∈ Z \ O` whenever the `v`-slice of `g` at `c` is non-flat. -/
lemma theta_eq_of_mem_Z_nonflat {m : ℕ} (s : Skeleton m) {M M' : Model m}
    (hT : SameHardIdTransform s M M') (v : Fin m) (c : Fin m → Bool)
    (hnf : s.g (restrict s.Z (Function.update c v true)) ≠
           s.g (restrict s.Z (Function.update c v false))) :
    M.theta v c = M'.theta v c := by
  let w₀ : (∅ : Finset (Fin m)) → Bool := fun x => absurd x.2 (Finset.notMem_empty _)
  have hEq := hT ∅ (Finset.empty_subset s.O) (singleProbe v c) (singleProbe_isHardOrId v c) w₀
  rw [deltaProfile_singleProbe_empty, deltaProfile_singleProbe_empty] at hEq
  have hdiff : s.g (restrict s.Z (Function.update c v true)) -
      s.g (restrict s.Z (Function.update c v false)) ≠ 0 := sub_ne_zero.mpr hnf
  have hmul : M.theta v c * (s.g (restrict s.Z (Function.update c v true)) -
      s.g (restrict s.Z (Function.update c v false))) =
      M'.theta v c * (s.g (restrict s.Z (Function.update c v true)) -
      s.g (restrict s.Z (Function.update c v false))) := by linarith
  exact mul_right_cancel₀ hdiff hmul

/-- Regime I (`λ > 1/3`): every model has the empty graph and is globally identifiable. -/
theorem identifiable_regime_I {m : ℕ} (s : Skeleton m) {lam : ℝ}
    (hlam0 : 0 < lam) (hgt : 1 / 3 < lam)
    {M M' : Model m} (hM : InMarginClass s lam M) (hM' : InMarginClass s lam M')
    (hT : SameHardIdTransform s M M') : M = M' := by
  rcases hM with ⟨hM1, hM2, _, hM4, hM5, hM6⟩
  rcases hM' with ⟨hM1', _, _, hM4', _, _⟩
  have hpa : ∀ v, M.pa v = ∅ := no_edges_of_gt_third hM1 hM4 hgt
  have hpa' : ∀ v, M'.pa v = ∅ := no_edges_of_gt_third hM1' hM4' hgt
  apply Model.ext
  · funext v; rw [hpa v, hpa' v]
  · funext v c
    -- Since G = ∅ and AncU = univ, v ∈ O ∪ Z.
    have hvOZ : v ∈ s.O ∪ s.Z := by
      rcases hM5.1 v with ⟨w, hw, hpath⟩
      cases hpath with
      | refl => exact hw
      | tail _ hedge => simp [hpa] at hedge
    rcases Finset.mem_union.mp hvOZ with hvO | hvZ
    · exact theta_eq_of_mem_O s hlam0 hM2 hT v hvO c
    · -- Use (M6) to pick a single z with g(z, true) ≠ g(z, false); since pa = ∅, theta v is constant!
      rcases hM6 ⟨v, hvZ⟩ with ⟨z, hz⟩
      let c₀ : Fin m → Bool := fun u => if hu : u ∈ s.Z then z ⟨u, hu⟩ else false
      have hrt : restrict s.Z (Function.update c₀ v true) = Function.update z ⟨v, hvZ⟩ true := by
        ext ⟨u, hu⟩
        by_cases huv : u = v
        · subst huv; simp [restrict]
        · have hne : (⟨u, hu⟩ : s.Z) ≠ ⟨v, hvZ⟩ := fun h => huv (congrArg Subtype.val h)
          simp [restrict, c₀, hu, Function.update_of_ne huv, Function.update_of_ne hne]
      have hrf : restrict s.Z (Function.update c₀ v false) = Function.update z ⟨v, hvZ⟩ false := by
        ext ⟨u, hu⟩
        by_cases huv : u = v
        · subst huv; simp [restrict]
        · have hne : (⟨u, hu⟩ : s.Z) ≠ ⟨v, hvZ⟩ := fun h => huv (congrArg Subtype.val h)
          simp [restrict, c₀, hu, Function.update_of_ne huv, Function.update_of_ne hne]
      have hnf : s.g (restrict s.Z (Function.update c₀ v true)) ≠
          s.g (restrict s.Z (Function.update c₀ v false)) := by
        rw [hrt, hrf]
        intro heq; rw [heq, sub_self, abs_zero] at hz; linarith
      have heq0 := theta_eq_of_mem_Z_nonflat s hT v c₀ hnf
      have hc1 : M.theta v c = M.theta v c₀ := M.theta_dep v c c₀ (by simp [hpa])
      have hc2 : M'.theta v c = M'.theta v c₀ := M'.theta_dep v c c₀ (by simp [hpa'])
      rw [hc1, hc2, heq0]

/-- Helper: under `(NVD)`, every variable `v ∈ O ∪ Z` has `theta v` uniquely recovered from
`SameHardIdTransform`. -/
lemma theta_eq_on_OZ_of_NVD {m : ℕ} (s : Skeleton m) {lam : ℝ} (hlam0 : 0 < lam)
    (hM2 : CondM2 s lam) (hNVD : NVD s) {M M' : Model m}
    (hT : SameHardIdTransform s M M') (v : Fin m) (hv : v ∈ s.O ∪ s.Z) (c : Fin m → Bool) :
    M.theta v c = M'.theta v c := by
  by_cases hvO : v ∈ s.O
  · exact theta_eq_of_mem_O s hlam0 hM2 hT v hvO c
  · have hvZ : v ∈ s.Z := (Finset.mem_union.mp hv).resolve_left hvO
    apply theta_eq_of_mem_Z_nonflat s hT v c
    have hrt : restrict s.Z (Function.update c v true) =
        Function.update (restrict s.Z c) ⟨v, hvZ⟩ true := by
      ext ⟨u, hu⟩
      by_cases huv : u = v
      · subst huv; simp [restrict]
      · have hne : (⟨u, hu⟩ : s.Z) ≠ ⟨v, hvZ⟩ := fun h => huv (congrArg Subtype.val h)
        simp [restrict, Function.update_of_ne huv, Function.update_of_ne hne]
    have hrf : restrict s.Z (Function.update c v false) =
        Function.update (restrict s.Z c) ⟨v, hvZ⟩ false := by
      ext ⟨u, hu⟩
      by_cases huv : u = v
      · subst huv; simp [restrict]
      · have hne : (⟨u, hu⟩ : s.Z) ≠ ⟨v, hvZ⟩ := fun h => huv (congrArg Subtype.val h)
        simp [restrict, Function.update_of_ne huv, Function.update_of_ne hne]
    rw [hrt, hrf]
    exact hNVD ⟨v, hvZ⟩ hvO (restrict s.Z c)

/-- Regime IIIa (`O ∪ Z = univ ∧ NVD`): globally identifiable for all λ ∈ (0, 1/2). -/
theorem identifiable_regime_IIIa {m : ℕ} (s : Skeleton m) {lam : ℝ} (hlam0 : 0 < lam)
    (hcov : s.O ∪ s.Z = Finset.univ) (hNVD : NVD s)
    {M M' : Model m} (hM : InMarginClass s lam M) (hM' : InMarginClass s lam M')
    (hT : SameHardIdTransform s M M') : M = M' := by
  have hth : ∀ v c, M.theta v c = M'.theta v c := fun v c =>
    theta_eq_on_OZ_of_NVD s hlam0 hM.2.1 hNVD hT v (hcov ▸ Finset.mem_univ v) c
  apply Model.ext
  · funext v
    exact pa_eq_of_theta_eq hlam0 hM.2.2.2.1 hM'.2.2.2.1 v (hth v)
  · funext v c; exact hth v c

/-- Single-hidden-variable corollary: if `|C \ O| = 1`, then `(M3)` forces `O ∪ Z = univ ∧ NVD`,
so `M(s, λ)` is unconditionally globally identifiable for all `λ ∈ (0, 1/2)`. -/
theorem single_hidden_implies_IIIa {m : ℕ} (s : Skeleton m) (hM3 : CondM3 s)
    (hcard : (Finset.univ \ s.O).card = 1) :
    s.O ∪ s.Z = Finset.univ ∧ NVD s := by
  obtain ⟨y, hyZ, hyO⟩ := exists_hidden_Z_of_M3 s hM3
  have hyMem : y ∈ Finset.univ \ s.O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyO⟩
  have hsing : Finset.univ \ s.O = {y} := by
    rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
    rw [hx] at hyMem ⊢
    have hxy : y = x := Finset.mem_singleton.mp hyMem
    rw [hxy]
  have hcov : s.O ∪ s.Z = Finset.univ := by
    ext v
    simp only [mem_union, mem_univ, iff_true]
    by_cases hvO : v ∈ s.O
    · exact Or.inl hvO
    · right
      have hvMem : v ∈ Finset.univ \ s.O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvO⟩
      rw [hsing, Finset.mem_singleton] at hvMem
      exact hvMem ▸ hyZ
  refine ⟨hcov, ?_⟩
  intro ⟨u, huZ⟩ huO z
  have huMem : u ∈ Finset.univ \ s.O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huO⟩
  rw [hsing, Finset.mem_singleton] at huMem
  -- Every other variable v ∈ Z with v ≠ u lies in O.
  let w : s.O → Bool := fun x => if hxZ : x.1 ∈ s.Z then z ⟨x.1, hxZ⟩ else false
  rcases hM3 w with ⟨⟨zpos, hzpos, hpos⟩, ⟨zneg, hzneg, hneg⟩⟩
  have hagree : ∀ (z' : s.Z → Bool),
      (∀ v (hO : v ∈ s.O) (hZ : v ∈ s.Z), z' ⟨v, hZ⟩ = w ⟨v, hO⟩) →
      z' = Function.update z ⟨u, huZ⟩ (z' ⟨u, huZ⟩) := by
    intro z' hz'
    ext ⟨v, hvZ⟩
    by_cases hvu : v = u
    · subst hvu; simp
    · have hvO : v ∈ s.O := by
        by_contra hvnot
        have hvMem : v ∈ Finset.univ \ s.O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnot⟩
        rw [hsing, Finset.mem_singleton] at hvMem
        exact hvu (hvMem.trans huMem.symm)
      have hne : (⟨v, hvZ⟩ : s.Z) ≠ ⟨u, huZ⟩ := fun h => hvu (congrArg Subtype.val h)
      rw [Function.update_of_ne hne, hz' v hvO hvZ]
      simp [w, hvZ]
  have hp := hagree zpos hzpos
  have hn := hagree zneg hzneg
  intro heq
  cases hbp : zpos ⟨u, huZ⟩ <;> cases hbn : zneg ⟨u, huZ⟩
  · rw [hbp] at hp; rw [hbn] at hn; rw [hp] at hpos; rw [hn] at hneg; linarith
  · rw [hbp] at hp; rw [hbn] at hn; rw [hp] at hpos; rw [hn] at hneg; linarith
  · rw [hbp] at hp; rw [hbn] at hn; rw [hp] at hpos; rw [hn] at hneg; linarith
  · rw [hbp] at hp; rw [hbn] at hn; rw [hp] at hpos; rw [hn] at hneg; linarith

/-- Path probe profile: leaves `X 0, ..., X d` at `id` and hard-fixes all other nodes to `c`. -/
def pathProbe {m d : ℕ} (X : Fin (d + 1) → Fin m) (c : Fin m → Bool) : Profile m :=
  fun v => if ∃ i : Fin (d + 1), X i = v then id else hardInterv (c v)

lemma pathProbe_isHardOrId {m d : ℕ} (X : Fin (d + 1) → Fin m) (c : Fin m → Bool) :
    IsHardOrId (pathProbe X c) := by
  intro v
  dsimp only [pathProbe]
  split_ifs
  · left; rfl
  · right; cases c v
    · left; rfl
    · right; rfl

/-- Embed bit vector `b : Fin (d + 1) → Bool` along an injective path `X` into background `c`. -/
noncomputable def embedPath {m d : ℕ} (X : Fin (d + 1) → Fin m) (c : Fin m → Bool)
    (b : Fin (d + 1) → Bool) : Fin m → Bool :=
  fun v => if h : ∃ i : Fin (d + 1), X i = v then b (Classical.choose h) else c v

lemma embedPath_apply_X {m d : ℕ} {X : Fin (d + 1) → Fin m} (hX : Function.Injective X)
    (c : Fin m → Bool) (b : Fin (d + 1) → Bool) (i : Fin (d + 1)) :
    embedPath X c b (X i) = b i := by
  have hex : ∃ j : Fin (d + 1), X j = X i := ⟨i, rfl⟩
  dsimp only [embedPath]
  rw [dif_pos hex]
  exact congrArg b (hX (Classical.choose_spec hex))

lemma embedPath_apply_other {m d : ℕ} (X : Fin (d + 1) → Fin m) (c : Fin m → Bool)
    (b : Fin (d + 1) → Bool) {v : Fin m} (hv : ∀ i, X i ≠ v) :
    embedPath X c b v = c v := by
  have hnex : ¬ ∃ i : Fin (d + 1), X i = v := fun ⟨i, hi⟩ => hv i hi
  dsimp only [embedPath]
  rw [dif_neg hnex]

/-- 1D affine chain composition: starts at `p₀` and applies `t ↦ a i + (b i - a i) * t` for `i = 0, ..., d-1`. -/
def affineChain : ∀ {d : ℕ}, (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ
  | 0, _, _, p₀ => p₀
  | _ + 1, a, b, p₀ =>
    let prev := affineChain (fun i => a i.castSucc) (fun i => b i.castSucc) p₀
    a (Fin.last _) + (b (Fin.last _) - a (Fin.last _)) * prev

lemma affineChain_injective {d : ℕ} {a b : Fin d → ℝ}
    (hne : ∀ i, b i ≠ a i) {p q : ℝ}
    (heq : affineChain a b p = affineChain a b q) : p = q := by
  induction d with
  | zero => exact heq
  | succ k ih =>
    simp only [affineChain] at heq
    have hmul : (b (Fin.last k) - a (Fin.last k)) *
        affineChain (fun i => a i.castSucc) (fun i => b i.castSucc) p =
        (b (Fin.last k) - a (Fin.last k)) *
        affineChain (fun i => a i.castSucc) (fun i => b i.castSucc) q := by linarith
    have hsub := mul_left_cancel₀ (sub_ne_zero.mpr (hne (Fin.last k))) hmul
    exact ih (fun i => hne i.castSucc) hsub

/-- Pure Markov chain identity on bit vectors `Fin (d + 1) → Bool`. -/
lemma markov_chain_sum_true : ∀ {d : ℕ} (a b : Fin d → ℝ) (p₀ : ℝ),
    (∑ x : Fin (d + 1) → Bool,
      if x (Fin.last d) = true then
        (if x 0 then p₀ else 1 - p₀) *
        ∏ i : Fin d,
          let q := if x i.castSucc then b i else a i
          if x i.succ then q else 1 - q
      else 0) = affineChain a b p₀
  | 0, a, b, p₀ => by
    simp only [affineChain, Fin.last_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hsum : (∑ x : Fin 1 → Bool, if x 0 = true then (if x 0 then p₀ else 1 - p₀) else 0) =
        ∑ b₀ : Bool, if b₀ = true then (if b₀ then p₀ else 1 - p₀) else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun x => ?_)
      simp [Equiv.funUnique]
    rw [hsum]
    simp
  | k + 1, a, b, p₀ => by
    -- Split `x : Fin (k + 2) → Bool` into `(x_init : Fin (k + 1) → Bool, x_last : Bool)`.
    let e : (Fin (k + 2) → Bool) ≃ (Fin (k + 1) → Bool) × Bool :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last (k + 1)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp [Fin.snoc_castSucc]
        right_inv := fun ⟨x', bl⟩ => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x' : Fin (k + 1) → Bool,
        (∑ bl : Bool,
          if (e.symm (x', bl)) (Fin.last (k + 1)) = true then
            (if (e.symm (x', bl)) 0 then p₀ else 1 - p₀) *
            ∏ i : Fin (k + 1),
              let q := if (e.symm (x', bl)) i.castSucc then b i else a i
              if (e.symm (x', bl)) i.succ then q else 1 - q
          else 0) =
        ((if x' 0 then p₀ else 1 - p₀) *
          ∏ i : Fin k,
            let q := if x' i.castSucc then b i.castSucc else a i.castSucc
            if x' i.succ then q else 1 - q) *
        (if x' (Fin.last k) then b (Fin.last k) else a (Fin.last k)) := by
      intro x'
      rw [Fintype.sum_bool]
      have hf : (e.symm (x', false)) (Fin.last (k + 1)) = false := by simp [e]
      have ht : (e.symm (x', true)) (Fin.last (k + 1)) = true := by simp [e]
      simp only [hf, ht, Bool.false_eq_true, ↓reduceIte, add_zero]
      have h0 : (e.symm (x', true)) 0 = x' 0 := by simp [e]
      rw [h0, Fin.prod_univ_castSucc]
      have hlast1 : (e.symm (x', true)) (Fin.last k).castSucc = x' (Fin.last k) := by simp [e]
      have hlast2 : (e.symm (x', true)) (Fin.last k).succ = true := by
        have : (Fin.last k).succ = Fin.last (k + 1) := rfl
        rw [this]; exact ht
      rw [hlast1, hlast2]
      simp only [↓reduceIte]
      have hprod : (∏ i : Fin k,
          let q := if (e.symm (x', true)) i.castSucc.castSucc then b i.castSucc else a i.castSucc
          if (e.symm (x', true)) i.castSucc.succ then q else 1 - q) =
        ∏ i : Fin k,
          let q := if x' i.castSucc then b i.castSucc else a i.castSucc
          if x' i.succ then q else 1 - q := by
        apply Finset.prod_congr rfl
        intro i _
        have h1 : (e.symm (x', true)) i.castSucc.castSucc = x' i.castSucc := by simp [e]
        have h2 : (e.symm (x', true)) i.castSucc.succ = x' i.succ := by
          dsimp only [e]
          have : i.castSucc.succ = i.succ.castSucc := rfl
          rw [this]
          exact Fin.snoc_castSucc (α := fun _ => Bool) true x' i.succ
        rw [h1, h2]
      rw [hprod]
      ring
    simp_rw [hinner]
    -- Split `if x' (Fin.last k) then b_last else a_last` as `a_last + (b_last - a_last) * I[x' last = true]`.
    have hsplit : ∀ x' : Fin (k + 1) → Bool,
        ((if x' 0 then p₀ else 1 - p₀) *
          ∏ i : Fin k,
            let q := if x' i.castSucc then b i.castSucc else a i.castSucc
            if x' i.succ then q else 1 - q) *
        (if x' (Fin.last k) then b (Fin.last k) else a (Fin.last k)) =
        a (Fin.last k) *
          ((if x' 0 then p₀ else 1 - p₀) *
            ∏ i : Fin k,
              let q := if x' i.castSucc then b i.castSucc else a i.castSucc
              if x' i.succ then q else 1 - q) +
        (b (Fin.last k) - a (Fin.last k)) *
          (if x' (Fin.last k) = true then
            (if x' 0 then p₀ else 1 - p₀) *
              ∏ i : Fin k,
                let q := if x' i.castSucc then b i.castSucc else a i.castSucc
                if x' i.succ then q else 1 - q
           else 0) := by
      intro x'
      by_cases hx : x' (Fin.last k) = true
      · rw [if_pos hx, if_pos hx]; ring
      · rw [if_neg hx, if_neg hx]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have htot : ∀ {n : ℕ} (a' b' : Fin n → ℝ) (p : ℝ),
        (∑ x : Fin (n + 1) → Bool,
          (if x 0 then p else 1 - p) *
          ∏ i : Fin n,
            let q := if x i.castSucc then b' i else a' i
            if x i.succ then q else 1 - q) = 1 := by
      intro n
      induction n with
      | zero =>
        intro a' b' p
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
        have hsum : (∑ x : Fin 1 → Bool, if x 0 then p else 1 - p) =
            ∑ b₀ : Bool, if b₀ then p else 1 - p :=
          Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun x => by simp [Equiv.funUnique])
        rw [hsum]; simp
      | succ r ihr =>
        intro a' b' p
        let e' : (Fin (r + 2) → Bool) ≃ (Fin (r + 1) → Bool) × Bool :=
          { toFun := fun x => (fun i => x i.castSucc, x (Fin.last (r + 1)))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun x => by
              ext i; refine Fin.lastCases ?_ ?_ i
              · simp
              · intro j; simp [Fin.snoc_castSucc]
            right_inv := fun ⟨x', bl⟩ => by
              ext i
              · simp [Fin.snoc_castSucc]
              · simp }
        rw [← Equiv.sum_comp e'.symm, Fintype.sum_prod_type]
        have hin : ∀ x' : Fin (r + 1) → Bool,
            (∑ bl : Bool,
              (if (e'.symm (x', bl)) 0 then p else 1 - p) *
              ∏ i : Fin (r + 1),
                (let q := if (e'.symm (x', bl)) i.castSucc then b' i else a' i
                 if (e'.symm (x', bl)) i.succ then q else 1 - q)) =
            (if x' 0 then p else 1 - p) *
            ∏ i : Fin r,
              (let q := if x' i.castSucc then b' i.castSucc else a' i.castSucc
               if x' i.succ then q else 1 - q) := by
          intro x'
          have hstep : ∀ bl : Bool,
              ((if (e'.symm (x', bl)) 0 then p else 1 - p) *
              ∏ i : Fin (r + 1),
                (let q := if (e'.symm (x', bl)) i.castSucc then b' i else a' i
                 if (e'.symm (x', bl)) i.succ then q else 1 - q)) =
              ((if x' 0 then p else 1 - p) *
                ∏ i : Fin r,
                  (let q := if x' i.castSucc then b' i.castSucc else a' i.castSucc
                   if x' i.succ then q else 1 - q)) *
              (let q := if x' (Fin.last r) then b' (Fin.last r) else a' (Fin.last r)
               if bl then q else 1 - q) := by
            intro bl
            have h0' : (e'.symm (x', bl)) 0 = x' 0 := by simp [e']
            rw [h0', Fin.prod_univ_castSucc]
            have hlast1 : (e'.symm (x', bl)) (Fin.last r).castSucc = x' (Fin.last r) := by simp [e']
            have hlast2 : (e'.symm (x', bl)) (Fin.last r).succ = bl := by
              have : (Fin.last r).succ = Fin.last (r + 1) := rfl
              rw [this]; simp [e']
            rw [hlast1, hlast2]
            have hprod : (∏ i : Fin r,
                (let q := if (e'.symm (x', bl)) i.castSucc.castSucc then b' i.castSucc else a' i.castSucc
                 if (e'.symm (x', bl)) i.castSucc.succ then q else 1 - q)) =
              ∏ i : Fin r,
                (let q := if x' i.castSucc then b' i.castSucc else a' i.castSucc
                 if x' i.succ then q else 1 - q) := by
              apply Finset.prod_congr rfl
              intro i _
              have h1 : (e'.symm (x', bl)) i.castSucc.castSucc = x' i.castSucc := by simp [e']
              have h2 : (e'.symm (x', bl)) i.castSucc.succ = x' i.succ := by
                dsimp only [e']
                have : i.castSucc.succ = i.succ.castSucc := rfl
                rw [this]
                exact Fin.snoc_castSucc (α := fun _ => Bool) bl x' i.succ
              rw [h1, h2]
            rw [hprod]; ring
          simp_rw [hstep, ← Finset.mul_sum, Fintype.sum_bool]
          simp
        simp_rw [hin]
        exact ihr (fun i => a' i.castSucc) (fun i => b' i.castSucc) p
    rw [htot, mul_one, markov_chain_sum_true]
    rfl

/-- Chordless path marginal evaluation: for a chordless directed path `X 0 → X 1 → ... → X d`
in `M`, the marginal probability of `X d = true` under `pathProbe X c` equals `affineChain`. -/
lemma pathProbe_marginal_true {m d : ℕ} (M : Model m) (X : Fin (d + 1) → Fin m)
    (hX : Function.Injective X) (c : Fin m → Bool)
    (hpa0 : ∀ j : Fin (d + 1), X j ∉ M.pa (X 0))
    (hpaS : ∀ (i : Fin d) (j : Fin (d + 1)), X j ∈ M.pa (X i.succ) → j = i.castSucc) :
    (∑ c' : Fin m → Bool, if c' (X (Fin.last d)) = true then M.probProfile (pathProbe X c) c' else 0) =
      affineChain
        (fun i : Fin d => M.theta (X i.succ) (Function.update c (X i.castSucc) false))
        (fun i : Fin d => M.theta (X i.succ) (Function.update c (X i.castSucc) true))
        (M.theta (X 0) c) := by
  classical
  -- First show `probProfile (pathProbe X c) c'` vanishes unless `c'` agrees with `c` outside `range X`.
  let R : Finset (Fin m) := Finset.univ.image X
  have hvanish : ∀ c' : Fin m → Bool, (∃ v ∉ R, c' v ≠ c v) →
      M.probProfile (pathProbe X c) c' = 0 := by
    rintro c' ⟨v, hvR, hne⟩
    unfold Model.probProfile
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have hnex : ¬ ∃ i, X i = v := fun ⟨i, hi⟩ => hvR (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    simp [pathProbe, hnex, mechProb_hard, Ne.symm hne]
  -- Bijection between `{c' | ∀ v ∉ R, c' v = c v}` and `Fin (d + 1) → Bool` via `embedPath X c`.
  have hcollapse :
      (∑ c' : Fin m → Bool, if c' (X (Fin.last d)) = true then M.probProfile (pathProbe X c) c' else 0) =
      ∑ b : Fin (d + 1) → Bool,
        if b (Fin.last d) = true then M.probProfile (pathProbe X c) (embedPath X c b) else 0 := by
    symm
    have hsum_img :
        (∑ b : Fin (d + 1) → Bool,
          if b (Fin.last d) = true then M.probProfile (pathProbe X c) (embedPath X c b) else 0) =
        ∑ c' ∈ Finset.univ.image (embedPath X c),
          if c' (X (Fin.last d)) = true then M.probProfile (pathProbe X c) c' else 0 := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro b _
        rw [embedPath_apply_X hX]
      · intro b₁ _ b₂ _ heq
        ext i
        have := congrFun heq (X i)
        simpa [embedPath_apply_X hX] using this
    rw [hsum_img]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c' _ hc'
    split_ifs with hlast
    · apply hvanish
      by_contra hall
      push Not at hall
      apply hc'
      rw [Finset.mem_image]
      refine ⟨fun i => c' (X i), Finset.mem_univ _, ?_⟩
      ext v
      by_cases hvR : v ∈ R
      · rcases Finset.mem_image.mp hvR with ⟨i, _, rfl⟩
        exact embedPath_apply_X hX c (fun j => c' (X j)) i
      · have hnv : ∀ i, X i ≠ v := fun i hi => hvR (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        rw [embedPath_apply_other X c _ hnv]
        exact (hall v hvR).symm
    · rfl
  rw [hcollapse, ← markov_chain_sum_true]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hlast : b (Fin.last d) = true
  · rw [if_pos hlast, if_pos hlast]
    unfold Model.probProfile
    rw [← Finset.prod_mul_prod_compl R]
    have hcompl : (∏ v ∈ Rᶜ, mechProb (M.theta v (embedPath X c b))
        (pathProbe X c v) (embedPath X c b v)) = 1 := by
      apply Finset.prod_eq_one
      intro v hv
      have hvR : v ∉ R := Finset.mem_compl.mp hv
      have hnv : ∀ i, X i ≠ v := fun i hi => hvR (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      have hnex : ¬ ∃ i, X i = v := fun ⟨i, hi⟩ => hnv i hi
      simp [pathProbe, hnex, embedPath_apply_other X c b hnv, mechProb_hard]
    rw [hcompl, mul_one]
    rw [Finset.prod_image (fun i _ j _ hij => hX hij)]
    rw [Fin.prod_univ_succ]
    congr 1
    · -- Factor for X 0
      have hth0 : M.theta (X 0) (embedPath X c b) = M.theta (X 0) c := by
        apply M.theta_dep
        intro u hu
        have hnu : ∀ j, X j ≠ u := fun j hj => hpa0 j (hj ▸ hu)
        exact embedPath_apply_other X c b hnu
      have hex0 : ∃ j, X j = X 0 := ⟨0, rfl⟩
      simp only [pathProbe, hex0, ↓reduceIte, embedPath_apply_X hX, hth0]
      cases b 0 <;> simp
    · -- Factors for X (i.succ)
      apply Finset.prod_congr rfl
      intro i _
      have hthi : M.theta (X i.succ) (embedPath X c b) =
          if b i.castSucc then M.theta (X i.succ) (Function.update c (X i.castSucc) true)
          else M.theta (X i.succ) (Function.update c (X i.castSucc) false) := by
        cases hbi : b i.castSucc
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply M.theta_dep
          intro u hu
          by_cases huR : ∃ j, X j = u
          · rcases huR with ⟨j, rfl⟩
            have hj : j = i.castSucc := hpaS i j hu
            subst hj
            rw [embedPath_apply_X hX, hbi, Function.update_self]
          · have hnu : ∀ j, X j ≠ u := fun j hj => huR ⟨j, hj⟩
            rw [embedPath_apply_other X c b hnu, Function.update_of_ne (Ne.symm (hnu i.castSucc))]
        · simp only [↓reduceIte]
          apply M.theta_dep
          intro u hu
          by_cases huR : ∃ j, X j = u
          · rcases huR with ⟨j, rfl⟩
            have hj : j = i.castSucc := hpaS i j hu
            subst hj
            rw [embedPath_apply_X hX, hbi, Function.update_self]
          · have hnu : ∀ j, X j ≠ u := fun j hj => huR ⟨j, hj⟩
            rw [embedPath_apply_other X c b hnu, Function.update_of_ne (Ne.symm (hnu i.castSucc))]
      have hexi : ∃ j, X j = X i.succ := ⟨i.succ, rfl⟩
      simp only [pathProbe, hexi, ↓reduceIte, embedPath_apply_X hX, hthi]
      cases b i.succ <;> simp
  · rw [if_neg hlast, if_neg hlast]

/-- Reading the endpoint marginal `P_M(X_last = true; pathProbe X c)` from `deltaProfile` when
`X_0, ..., X_{d-1} ∉ O ∪ Z` and `X_last ∈ O ∪ Z`. -/
lemma pathProbe_endpoint_from_delta {m d : ℕ} (s : Skeleton m) {lam : ℝ} (hlam0 : 0 < lam)
    (hM2 : CondM2 s lam) (hNVD : NVD s)
    {M M' : Model m} (hT : SameHardIdTransform s M M')
    (X : Fin (d + 1) → Fin m) (_hX : Function.Injective X) (c : Fin m → Bool)
    (hmid : ∀ i : Fin d, X i.castSucc ∉ s.O ∪ s.Z)
    (hend : X (Fin.last d) ∈ s.O ∪ s.Z) :
    (∑ c' : Fin m → Bool, if c' (X (Fin.last d)) = true then M.probProfile (pathProbe X c) c' else 0) =
    (∑ c' : Fin m → Bool, if c' (X (Fin.last d)) = true then M'.probProfile (pathProbe X c) c' else 0) := by
  set y := X (Fin.last d)
  let R : Finset (Fin m) := Finset.univ.image X
  -- For any c' where probProfile (pathProbe X c) c' ≠ 0, c' agrees with c on all of Z \ {y}.
  have hZ_agree : ∀ (N : Model m) (c' : Fin m → Bool),
      N.probProfile (pathProbe X c) c' ≠ 0 →
      restrict s.Z c' = restrict s.Z (Function.update c y (c' y)) := by
    intro N c' hnz
    ext ⟨u, huZ⟩
    by_cases huy : u = y
    · subst huy; simp [restrict]
    · simp only [restrict, Function.update_of_ne huy]
      have huNotR : u ∉ R := by
        intro huR
        rcases Finset.mem_image.mp huR with ⟨j, _, rfl⟩
        revert huZ huy
        refine Fin.lastCases ?_ ?_ j
        · intro _ huy; exact huy rfl
        · intro i huZ _; exact hmid i (Finset.mem_union_right _ huZ)
      by_contra hne
      apply hnz
      unfold Model.probProfile
      refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
      have hnex : ¬ ∃ i, X i = u := fun ⟨i, hi⟩ => huNotR (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      simp [pathProbe, hnex, mechProb_hard, Ne.symm hne]
  by_cases hyO : y ∈ s.O
  · -- Observed endpoint: use mask `{y}` and `(M2)`!
    have hEq := hT {y} (Finset.singleton_subset_iff.mpr hyO)
      (pathProbe X c) (pathProbe_isHardOrId X c) (fun _ => true)
    have hcalc : ∀ (N : Model m),
        deltaProfile s N {y} (pathProbe X c) (fun _ => true) =
        (∑ c' : Fin m → Bool, if c' y = true then N.probProfile (pathProbe X c) c' else 0) *
          s.g (restrict s.Z (Function.update c y true)) := by
      intro N
      unfold deltaProfile
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c' _
      have hr : (restrict ({y} : Finset (Fin m)) c' = fun _ => true) ↔ c' y = true := by
        constructor
        · intro h; exact congrFun h ⟨y, Finset.mem_singleton_self y⟩
        · intro h; ext ⟨u, hu⟩; simp only [mem_singleton] at hu; subst hu; exact h
      by_cases hcy : c' y = true
      · rw [if_pos (hr.mpr hcy), if_pos hcy]
        by_cases hnz : N.probProfile (pathProbe X c) c' = 0
        · simp [hnz]
        · rw [hZ_agree N c' hnz, hcy]
      · rw [if_neg (fun h => hcy (hr.mp h)), if_neg hcy, zero_mul]
    rw [hcalc M, hcalc M'] at hEq
    have hgnz : s.g (restrict s.Z (Function.update c y true)) ≠ 0 := by
      intro hz; have h2 := hM2 (restrict s.Z (Function.update c y true)); rw [hz, abs_zero] at h2; linarith
    exact mul_right_cancel₀ hgnz hEq
  · -- Hidden utility endpoint `y ∈ Z \ O`: use mask `∅` and `(NVD)`!
    have hyZ : y ∈ s.Z := (Finset.mem_union.mp hend).resolve_left hyO
    let w₀ : (∅ : Finset (Fin m)) → Bool := fun x => absurd x.2 (Finset.notMem_empty _)
    have hEq := hT ∅ (Finset.empty_subset s.O) (pathProbe X c) (pathProbe_isHardOrId X c) w₀
    have hcalc : ∀ (N : Model m),
        deltaProfile s N ∅ (pathProbe X c) w₀ =
        s.g (restrict s.Z (Function.update c y false)) +
        (∑ c' : Fin m → Bool, if c' y = true then N.probProfile (pathProbe X c) c' else 0) *
          (s.g (restrict s.Z (Function.update c y true)) -
           s.g (restrict s.Z (Function.update c y false))) := by
      intro N
      unfold deltaProfile
      have h1 : ∀ c' : Fin m → Bool, restrict (∅ : Finset (Fin m)) c' = w₀ := by
        intro c'; ext ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
      simp_rw [h1, if_true]
      have hterm : ∀ c' : Fin m → Bool,
          N.probProfile (pathProbe X c) c' * s.g (restrict s.Z c') =
          N.probProfile (pathProbe X c) c' * s.g (restrict s.Z (Function.update c y false)) +
          (if c' y = true then N.probProfile (pathProbe X c) c' else 0) *
            (s.g (restrict s.Z (Function.update c y true)) -
             s.g (restrict s.Z (Function.update c y false))) := by
        intro c'
        by_cases hnz : N.probProfile (pathProbe X c) c' = 0
        · simp [hnz]
        · rw [hZ_agree N c' hnz]
          cases c' y
          · simp
          · simp; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, N.sum_probProfile, one_mul]
    rw [hcalc M, hcalc M'] at hEq
    have hrt : restrict s.Z (Function.update c y true) =
        Function.update (restrict s.Z c) ⟨y, hyZ⟩ true := by
      ext ⟨u, hu⟩
      by_cases huy : u = y
      · subst huy; simp [restrict]
      · have hne : (⟨u, hu⟩ : s.Z) ≠ ⟨y, hyZ⟩ := fun h => huy (congrArg Subtype.val h)
        simp [restrict, Function.update_of_ne huy, Function.update_of_ne hne]
    have hrf : restrict s.Z (Function.update c y false) =
        Function.update (restrict s.Z c) ⟨y, hyZ⟩ false := by
      ext ⟨u, hu⟩
      by_cases huy : u = y
      · subst huy; simp [restrict]
      · have hne : (⟨u, hu⟩ : s.Z) ≠ ⟨y, hyZ⟩ := fun h => huy (congrArg Subtype.val h)
        simp [restrict, Function.update_of_ne huy, Function.update_of_ne hne]
    have hdiff : s.g (restrict s.Z (Function.update c y true)) -
        s.g (restrict s.Z (Function.update c y false)) ≠ 0 := by
      rw [hrt, hrf]; exact sub_ne_zero.mpr (hNVD ⟨y, hyZ⟩ hyO (restrict s.Z c))
    have hmul : (∑ c' : Fin m → Bool, if c' y = true then M.probProfile (pathProbe X c) c' else 0) *
        (s.g (restrict s.Z (Function.update c y true)) - s.g (restrict s.Z (Function.update c y false))) =
        (∑ c' : Fin m → Bool, if c' y = true then M'.probProfile (pathProbe X c) c' else 0) *
        (s.g (restrict s.Z (Function.update c y true)) - s.g (restrict s.Z (Function.update c y false))) := by
      linarith
    exact mul_right_cancel₀ hdiff hmul

/-- Directed distance `≤ d` from `v` to `O ∪ Z` in `M`. -/
def ReachOZ {m : ℕ} (s : Skeleton m) (M : Model m) : ℕ → Fin m → Prop
  | 0, v => v ∈ s.O ∪ s.Z
  | d + 1, v => ReachOZ s M d v ∨ ∃ w, ReachOZ s M d w ∧ v ∈ M.pa w

lemma reachOZ_mono {m : ℕ} (s : Skeleton m) (M : Model m) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    {v : Fin m} (h : ReachOZ s M d₁ v) : ReachOZ s M d₂ v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma exists_reachOZ_of_ancU {m : ℕ} (s : Skeleton m) (M : Model m) {v : Fin m}
    (h : AncU s M v) : ∃ d, ReachOZ s M d v := by
  rcases h with ⟨w, hw, hpath⟩
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hw⟩
  | head hedge _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨d + 1, Or.inr ⟨_, hd, hedge⟩⟩

/-- Existence of a chordless shortest path `X 0 → X 1 → ... → X d` to `O ∪ Z` when `d` is the
minimal distance of `u` to `O ∪ Z`. -/
lemma exists_shortest_path {m : ℕ} (s : Skeleton m) (M : Model m) :
    ∀ (d : ℕ) (u : Fin m), ReachOZ s M d u → (∀ k < d, ¬ ReachOZ s M k u) →
    ∃ X : Fin (d + 1) → Fin m,
      X 0 = u ∧
      (∀ i : Fin (d + 1), ReachOZ s M (d - i.1) (X i) ∧ ∀ k < d - i.1, ¬ ReachOZ s M k (X i)) ∧
      (∀ i : Fin d, X i.castSucc ∈ M.pa (X i.succ)) := by
  intro d
  induction d with
  | zero =>
    intro u hu _
    refine ⟨fun _ => u, rfl, fun i => ?_, fun i => Fin.elim0 i⟩
    simp [hu]
  | succ k ih =>
    intro u hu hmin
    have hnotk : ¬ ReachOZ s M k u := hmin k (Nat.lt_succ_self k)
    rcases hu with hk | ⟨w, hw, huw⟩
    · exact absurd hk hnotk
    · have hwmin : ∀ r < k, ¬ ReachOZ s M r w := by
        intro r hr hrw
        exact hmin (r + 1) (by omega) (Or.inr ⟨w, hrw, huw⟩)
      rcases ih w hw hwmin with ⟨X', hX'0, hX'dist, hX'edge⟩
      let X : Fin (k + 2) → Fin m := Fin.cons u X'
      refine ⟨X, rfl, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [X, Fin.cons_zero, Fin.val_zero, Nat.sub_zero]
          exact ⟨Or.inr ⟨w, hw, huw⟩, hmin⟩
        · intro j
          simp only [X, Fin.cons_succ, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
          exact hX'dist j
      · intro i
        refine Fin.cases ?_ ?_ i
        · dsimp only [X]
          rw [Fin.castSucc_zero, Fin.cons_zero]
          change u ∈ M.pa (Fin.cons (α := fun _ => Fin m) u X' (0 : Fin (k + 1)).succ)
          rw [Fin.cons_succ, hX'0]
          exact huw
        · intro j
          simp only [X, Fin.castSucc_succ, Fin.cons_succ]
          exact hX'edge j

/-- Theorem 5a (Exact Universal-Quantifier Repair, One-Sided Singleton Fiber):
If `s` satisfies `(NVD)` and `M ∈ M(s, λ)` satisfies `(M4*NZ)`, then `M` has a singleton
behavioral fiber across the ENTIRE unrestricted margin class `M(s, λ)` (even using only
`{id, do(0), do(1)}` profiles, and without requiring `M'` to satisfy `(M4*NZ)`). -/
theorem repair_M4Star_NVD_identifiable {m : ℕ} (s : Skeleton m) {lam : ℝ} (hlam0 : 0 < lam)
    (hNVD : NVD s) {M M' : Model m}
    (hM : InMarginClass s lam M) (hM' : InMarginClass s lam M')
    (hS : CondM4StarNZ M)
    (hT : SameHardIdTransform s M M') : M = M' := by
  have hlayer : ∀ d : ℕ,
      (∀ v, ReachOZ s M d v ↔ ReachOZ s M' d v) ∧
      (∀ v, ReachOZ s M d v → M.pa v = M'.pa v ∧ ∀ c, M.theta v c = M'.theta v c) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun v => Iff.rfl, fun v hv => ?_⟩
      have hth : ∀ c, M.theta v c = M'.theta v c :=
        fun c => theta_eq_on_OZ_of_NVD s hlam0 hM.2.1 hNVD hT v hv c
      exact ⟨pa_eq_of_theta_eq hlam0 hM.2.2.2.1 hM'.2.2.2.1 v hth, hth⟩
    | succ k ih =>
      rcases ih with ⟨hiff_k, hagree_k⟩
      have hiff_succ : ∀ v, ReachOZ s M (k + 1) v ↔ ReachOZ s M' (k + 1) v := by
        intro v
        simp only [ReachOZ]
        constructor
        · rintro (hv | ⟨w, hw, hvw⟩)
          · exact Or.inl ((hiff_k v).mp hv)
          · exact Or.inr ⟨w, (hiff_k w).mp hw, (hagree_k w hw).1 ▸ hvw⟩
        · rintro (hv | ⟨w, hw, hvw⟩)
          · exact Or.inl ((hiff_k v).mpr hv)
          · have hwM := (hiff_k w).mpr hw
            exact Or.inr ⟨w, hwM, (hagree_k w hwM).1.symm ▸ hvw⟩
      refine ⟨hiff_succ, fun u hu => ?_⟩
      by_cases huk : ReachOZ s M k u
      · exact hagree_k u huk
      · -- u has exact shortest distance k + 1 to O ∪ Z!
        have hmin : ∀ r < k + 1, ¬ ReachOZ s M r u := fun r hr hru =>
          huk (reachOZ_mono s M (Nat.lt_succ_iff.mp hr) hru)
        rcases exists_shortest_path s M (k + 1) u hu hmin with ⟨X, hX0, hXdist, hXedge⟩
        -- X is injective (strictly decreasing minimal distance to O ∪ Z).
        have hXinj : Function.Injective X := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hd1 := (hXdist i).2 (k + 1 - j.1) (by omega)
            rw [hij] at hd1
            exact hd1 (hXdist j).1
          · have hd2 := (hXdist j).2 (k + 1 - i.1) (by omega)
            rw [← hij] at hd2
            exact hd2 (hXdist i).1
        -- Every node X (i.succ) lies in layer k, so M and M' agree on pa and theta there!
        have hsucc_k : ∀ i : Fin (k + 1), ReachOZ s M k (X i.succ) := fun i =>
          reachOZ_mono s M (by simp only [Fin.val_succ]; omega) (hXdist i.succ).1
        -- No node X j is a parent of X 0 in M (nor in M') by acyclicity along the path X 0 → ... → X j.
        have hpathM : ∀ j : Fin (k + 1), Relation.TransGen (fun a b => a ∈ M.pa b) (X 0) (X j.succ) := by
          intro ⟨j, hj⟩
          induction j with
          | zero => exact Relation.TransGen.single (hXedge 0)
          | succ r ihr =>
            exact Relation.TransGen.tail (ihr (by omega)) (hXedge ⟨r + 1, by omega⟩)
        have hpathM' : ∀ j : Fin (k + 1), Relation.TransGen (fun a b => a ∈ M'.pa b) (X 0) (X j.succ) := by
          intro ⟨j, hj⟩
          induction j with
          | zero =>
            exact Relation.TransGen.single ((hagree_k _ (hsucc_k 0)).1 ▸ hXedge 0)
          | succ r ihr =>
            exact Relation.TransGen.tail (ihr (by omega))
              ((hagree_k _ (hsucc_k ⟨r + 1, by omega⟩)).1 ▸ hXedge ⟨r + 1, by omega⟩)
        have hpa0_M : ∀ j : Fin (k + 2), X j ∉ M.pa (X 0) := by
          intro j hj
          refine Fin.cases ?_ ?_ j hj
          · intro hself; exact M.no_directed_cycle (X 0) (Relation.TransGen.single hself)
          · intro r hback
            exact M.no_directed_cycle (X 0) (Relation.TransGen.tail (hpathM r) hback)
        have hpa0_M' : ∀ j : Fin (k + 2), X j ∉ M'.pa (X 0) := by
          intro j hj
          refine Fin.cases ?_ ?_ j hj
          · intro hself; exact M'.no_directed_cycle (X 0) (Relation.TransGen.single hself)
          · intro r hback
            exact M'.no_directed_cycle (X 0) (Relation.TransGen.tail (hpathM' r) hback)
        -- Chordless property for every X (i.succ): only X (i.castSucc) among range X can be in pa.
        have hpaS_M : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)), X j ∈ M.pa (X i.succ) → j = i.castSucc := by
          intro i j hj
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · -- Forward chord: X j has distance ≤ (k + 1 - (i + 1)) + 1 = k + 1 - i < k + 1 - j, contradicting minimality!
            have hreach : ReachOZ s M (k + 1 - i.succ.1 + 1) (X j) :=
              Or.inr ⟨X i.succ, (hXdist i.succ).1, hj⟩
            have hiLt : i.1 < k + 1 := i.isLt
            simp only [Fin.val_castSucc] at hlt
            exact (hXdist j).2 (k + 1 - i.succ.1 + 1) (by simp only [Fin.val_succ]; omega) hreach
          · -- Backward edge from j > i (i.e. j ≥ i.succ): creates a directed cycle in M!
            have hpath_ij : ∀ (a b : Fin (k + 2)), a.1 < b.1 →
                Relation.TransGen (fun x y => x ∈ M.pa y) (X a) (X b) := by
              intro ⟨a, ha⟩ ⟨b, hb⟩ hab
              dsimp only at hab
              induction b with
              | zero => omega
              | succ r ihr =>
                by_cases har : a = r
                · subst har; exact Relation.TransGen.single (hXedge ⟨a, by omega⟩)
                · exact Relation.TransGen.tail (ihr (by omega) (by omega)) (hXedge ⟨r, by omega⟩)
            by_cases hjeq : j = i.succ
            · rw [hjeq] at hj; exact M.no_directed_cycle (X i.succ) (Relation.TransGen.single hj)
            · have hgt2 : i.succ.1 < j.1 := by
                have hne2 : j.1 ≠ i.succ.1 := fun h => hjeq (Fin.ext h)
                simp only [Fin.val_castSucc, Fin.val_succ] at hgt hne2 ⊢; omega
              exact M.no_directed_cycle (X i.succ) (Relation.TransGen.tail (hpath_ij i.succ j hgt2) hj)
        have hpaS_M' : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)), X j ∈ M'.pa (X i.succ) → j = i.castSucc := by
          intro i j hj
          exact hpaS_M i j ((hagree_k _ (hsucc_k i)).1.symm ▸ hj)
        have hmid : ∀ i : Fin (k + 1), X i.castSucc ∉ s.O ∪ s.Z := fun i hi => by
          have hiLt : i.1 < k + 1 := i.isLt
          have hpos : 0 < k + 1 - i.castSucc.1 := by rw [Fin.val_castSucc]; omega
          exact (hXdist i.castSucc).2 0 hpos hi
        have hend : X (Fin.last (k + 1)) ∈ s.O ∪ s.Z := by
          have h := (hXdist (Fin.last (k + 1))).1
          simp only [Fin.val_last, Nat.sub_self, ReachOZ] at h
          exact h
        have hth : ∀ c, M.theta u c = M'.theta u c := by
          intro c
          have hmarg := pathProbe_endpoint_from_delta s hlam0 hM.2.1 hNVD hT X hXinj c hmid hend
          rw [pathProbe_marginal_true M X hXinj c hpa0_M hpaS_M,
              pathProbe_marginal_true M' X hXinj c hpa0_M' hpaS_M'] at hmarg
          -- Rewrite M'.theta to M.theta on every X (i.succ) using hagree_k!
          have ha_eq : (fun i : Fin (k + 1) => M'.theta (X i.succ) (Function.update c (X i.castSucc) false)) =
              (fun i : Fin (k + 1) => M.theta (X i.succ) (Function.update c (X i.castSucc) false)) := by
            funext i; exact ((hagree_k _ (hsucc_k i)).2 _).symm
          have hb_eq : (fun i : Fin (k + 1) => M'.theta (X i.succ) (Function.update c (X i.castSucc) true)) =
              (fun i : Fin (k + 1) => M.theta (X i.succ) (Function.update c (X i.castSucc) true)) := by
            funext i; exact ((hagree_k _ (hsucc_k i)).2 _).symm
          rw [ha_eq, hb_eq] at hmarg
          have hnz : ∀ i : Fin (k + 1),
              M.theta (X i.succ) (Function.update c (X i.castSucc) true) ≠
              M.theta (X i.succ) (Function.update c (X i.castSucc) false) :=
            fun i => hS (X i.succ) (X i.castSucc) (hXedge i) c
          have heq0 := affineChain_injective hnz hmarg
          simpa [hX0] using heq0
        exact ⟨pa_eq_of_theta_eq hlam0 hM.2.2.2.1 hM'.2.2.2.1 u hth, hth⟩
  apply Model.ext
  · funext v
    obtain ⟨d, hd⟩ := exists_reachOZ_of_ancU s M (hM.2.2.2.2.1.1 v)
    exact ((hlayer d).2 v hd).1
  · funext v c
    obtain ⟨d, hd⟩ := exists_reachOZ_of_ancU s M (hM.2.2.2.2.1.1 v)
    exact ((hlayer d).2 v hd).2 c

/-- Regime IIa (`m = 2, O = ∅, |Z| = 1`): EVERY model automatically satisfies `(M4*NZ)` and `(NVD)`,
so `repair_M4Star_NVD_identifiable` immediately proves global identifiability! -/
theorem identifiable_regime_IIa {m : ℕ} (s : Skeleton m) {lam : ℝ} (hlam0 : 0 < lam)
    (hm : m = 2) (_hO : s.O = ∅) (hZcard : s.Z.card = 1)
    {M M' : Model m} (hM : InMarginClass s lam M) (hM' : InMarginClass s lam M')
    (hT : SameHardIdTransform s M M') : M = M' := by
  -- Every node in a 2-variable DAG has at most 1 parent, so (M4) automatically implies (M4*NZ)!
  have hpa_card : ∀ (N : Model m) (v : Fin m), (N.pa v).card ≤ 1 := by
    intro N v
    have hnot : v ∉ N.pa v := fun hv => N.no_directed_cycle v (Relation.TransGen.single hv)
    have hsub : N.pa v ⊆ Finset.univ.erase v := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun huv => hnot (huv ▸ hu), Finset.mem_univ u⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hM4_to_star : ∀ (N : Model m), CondM4 lam N → CondM4StarNZ N := by
    intro N hM4 v u hu c
    have hsing : N.pa v = {u} := by
      have hc1 : (N.pa v).card ≤ 1 := hpa_card N v
      have hc2 : 1 ≤ (N.pa v).card := Finset.one_le_card.mpr ⟨u, hu⟩
      rcases Finset.card_eq_one.mp (le_antisymm hc1 hc2) with ⟨x, hx⟩
      rw [hx] at hu ⊢
      rw [Finset.mem_singleton.mp hu]
    rcases hM4 v u hu with ⟨c₀, hc₀⟩
    have ht : N.theta v (Function.update c u true) = N.theta v (Function.update c₀ u true) :=
      N.theta_dep v _ _ (fun w hw => by
        rw [hsing, Finset.mem_singleton] at hw; subst hw; simp)
    have hf : N.theta v (Function.update c u false) = N.theta v (Function.update c₀ u false) :=
      N.theta_dep v _ _ (fun w hw => by
        rw [hsing, Finset.mem_singleton] at hw; subst hw; simp)
    rw [ht, hf]
    intro heq; rw [heq, sub_self, abs_zero] at hc₀; linarith
  -- Since |Z| = 1, (M6) automatically implies (NVD)!
  have hNVD : NVD s := by
    intro u _ z
    rcases hM.2.2.2.2.2 u with ⟨z₀, hz₀⟩
    have hsing : ∀ x : s.Z, x = u := by
      intro x
      rcases Finset.card_eq_one.mp hZcard with ⟨y, hy⟩
      have hx : x.1 = y := Finset.mem_singleton.mp (hy ▸ x.2)
      have hu : u.1 = y := Finset.mem_singleton.mp (hy ▸ u.2)
      exact Subtype.ext (hx.trans hu.symm)
    have ht : Function.update z u true = Function.update z₀ u true := by
      ext x; rw [hsing x]; simp
    have hf : Function.update z u false = Function.update z₀ u false := by
      ext x; rw [hsing x]; simp
    rw [ht, hf]
    intro heq; rw [heq, sub_self, abs_zero] at hz₀; linarith
  exact repair_M4Star_NVD_identifiable s hlam0 hNVD hM hM'
    (hM4_to_star M hM.2.2.2.1) hT

/-! ## Section 5: Negative Collisions, Parametric 3-DAG, Parity Continuum, and Super-Exponential DAGs -/

/-- Helper: marginalizing out a single sink `h` in `deltaProfile` when `h ∉ O'`. -/
lemma deltaProfile_sum_sink {m : ℕ} (s : Skeleton m) (M : Model m)
    (h : Fin m) (hsink : ∀ v, h ∉ M.pa v)
    (O' : Finset (Fin m)) (hhO' : h ∉ O')
    (σ : Profile m) (w : O' → Bool) :
    deltaProfile s M O' σ w =
    ∑ c : Fin m → Bool,
      if c h = false ∧ restrict O' c = w then
        (∏ v ∈ Finset.univ.erase h, mechProb (M.theta v c) (σ v) (c v)) *
        (mechProb (M.theta h c) (σ h) false * s.g (restrict s.Z (Function.update c h false)) +
         mechProb (M.theta h c) (σ h) true * s.g (restrict s.Z (Function.update c h true)))
      else 0 := by
  classical
  -- Partition `Fin m → Bool` into pairs `{update c h false, update c h true}` indexed by `{c | c h = false}`.
  unfold deltaProfile
  have hpart :
      (Finset.univ : Finset (Fin m → Bool)) =
      (Finset.univ.filter (fun c : Fin m → Bool => c h = false)).biUnion
        (fun c => Finset.univ.image (fun b : Bool => Function.update c h b)) := by
    ext c
    simp only [mem_univ, mem_biUnion, mem_filter, true_and, mem_image, true_iff]
    refine ⟨Function.update c h false, by simp, c h, ?_⟩
    ext u
    by_cases huh : u = h
    · subst huh; simp
    · simp [Function.update_of_ne huh]
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · have hR :
      (∑ c : Fin m → Bool,
        if c h = false ∧ restrict O' c = w then
          (∏ v ∈ Finset.univ.erase h, mechProb (M.theta v c) (σ v) (c v)) *
          (mechProb (M.theta h c) (σ h) false * s.g (restrict s.Z (Function.update c h false)) +
           mechProb (M.theta h c) (σ h) true * s.g (restrict s.Z (Function.update c h true)))
        else 0) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin m → Bool => c h = false),
        if restrict O' c = w then
          (∏ v ∈ Finset.univ.erase h, mechProb (M.theta v c) (σ v) (c v)) *
          (mechProb (M.theta h c) (σ h) false * s.g (restrict s.Z (Function.update c h false)) +
           mechProb (M.theta h c) (σ h) true * s.g (restrict s.Z (Function.update c h true)))
        else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      congr 1
      ext c
      simp
    rw [hR]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_image]
    · rw [Fintype.sum_bool]
      have hres : ∀ b : Bool, restrict O' (Function.update c h b) = restrict O' c := by
        intro b; ext ⟨u, hu⟩
        have huh : u ≠ h := fun heq => hhO' (heq ▸ hu)
        simp [restrict, Function.update_of_ne huh]
      have hprob : ∀ b : Bool,
          M.probProfile σ (Function.update c h b) =
          (∏ v ∈ Finset.univ.erase h, mechProb (M.theta v c) (σ v) (c v)) *
          mechProb (M.theta h c) (σ h) b := by
        intro b
        unfold Model.probProfile
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h), mul_comm]
        congr 1
        · apply Finset.prod_congr rfl
          intro v hv
          have hvh : v ≠ h := (Finset.mem_erase.mp hv).1
          have hth : M.theta v (Function.update c h b) = M.theta v c :=
            M.theta_dep v _ _ (fun u hu => by
              have huh : u ≠ h := fun heq => hsink v (heq ▸ hu)
              simp [Function.update_of_ne huh])
          simp [hth, Function.update_of_ne hvh]
        · have hth : M.theta h (Function.update c h b) = M.theta h c :=
            M.theta_dep h _ _ (fun u hu => by
              have huh : u ≠ h := fun heq => hsink h (heq ▸ hu)
              simp [Function.update_of_ne huh])
          simp [hth]
      by_cases hw : restrict O' c = w
      · rw [if_pos hw]
        simp only [hres, hw, ↓reduceIte, hprob]
        ring
      · rw [if_neg hw]
        simp [hres, hw]
    · intro b₁ _ b₂ _ heq
      have := congrFun heq h; simpa using this
  · intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_image, mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨b₁, rfl⟩
    rcases hx₂ with ⟨b₂, heq⟩
    apply hne
    ext u
    by_cases huh : u = h
    · rw [huh]
      have h1 : c₁ h = false := (Finset.mem_filter.mp hc₁).2
      have h2 : c₂ h = false := (Finset.mem_filter.mp hc₂).2
      exact h1.trans h2.symm
    · have := congrFun heq u
      simpa [Function.update_of_ne huh] using this.symm

/-- Regime IIIb (`λ ≤ 1/3`, `O ∪ Z = univ`, `¬ NVD`): explicit cross-graph collision (`G₁ ≠ G_∅`)
with every edge of maximal strength `1 - 2λ`. -/
theorem collision_regime_IIIb {m : ℕ} (s : Skeleton m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam13 : lam ≤ 1 / 3)
    (hM2 : CondM2 s lam) (hM3 : CondM3 s) (hM6 : CondM6 s lam)
    (hcov : s.O ∪ s.Z = Finset.univ) (hnotNVD : ¬ NVD s) :
    ∃ M₁ M₂ : Model m, InMarginClass s lam M₁ ∧ InMarginClass s lam M₂ ∧
      M₁.pa ≠ M₂.pa ∧ SameTransform s M₁ M₂ := by
  classical
  unfold NVD at hnotNVD
  push Not at hnotNVD
  rcases hnotNVD with ⟨⟨h, hhZ⟩, hhO, zstar, hflat⟩
  let P : Finset (Fin m) := s.Z.erase h
  -- P is nonempty because (M6) makes g sensitive to h on some slice, whereas zstar is flat!
  have hPne : P.Nonempty := by
    rcases hM6 ⟨h, hhZ⟩ with ⟨z0, hz0⟩
    by_contra hPe
    rw [Finset.not_nonempty_iff_eq_empty] at hPe
    have hzeq : ∀ x : s.Z, x = ⟨h, hhZ⟩ := by
      intro ⟨u, huZ⟩
      by_contra hne
      have huh : u ≠ h := fun heq => hne (Subtype.ext heq)
      have huP : u ∈ P := Finset.mem_erase.mpr ⟨huh, huZ⟩
      rw [hPe] at huP; exact Finset.notMem_empty u huP
    have ht : Function.update z0 ⟨h, hhZ⟩ true = Function.update zstar ⟨h, hhZ⟩ true := by
      ext x; rw [hzeq x]; simp
    have hf : Function.update z0 ⟨h, hhZ⟩ false = Function.update zstar ⟨h, hhZ⟩ false := by
      ext x; rw [hzeq x]; simp
    rw [ht, hf, hflat, sub_self, abs_zero] at hz0
    linarith
  have hOne : s.O ≠ Finset.univ := fun hEq => hhO (hEq ▸ Finset.mem_univ h)
  -- Model M₁: star P → h with CPT lam at zstar|_P and 1 - lam elsewhere; all other nodes roots 1/2.
  let pa₁ : Fin m → Finset (Fin m) := fun v => if v = h then P else ∅
  have hacyc₁ : ∃ ord : Fin m → ℕ, ∀ v, ∀ u ∈ pa₁ v, ord u < ord v := by
    refine ⟨fun v => if v = h then 1 else 0, ?_⟩
    intro v u hu
    by_cases hvh : v = h
    · rw [hvh] at hu ⊢
      simp only [pa₁, ↓reduceIte] at hu
      have huh : u ≠ h := (Finset.mem_erase.mp hu).1
      simp [huh]
    · simp [pa₁, hvh] at hu
  let theta₁ : Fin m → (Fin m → Bool) → ℝ := fun v c =>
    if v = h then (if ∀ u (hu : u ∈ P), c u = zstar ⟨u, Finset.mem_of_mem_erase hu⟩ then lam else 1 - lam)
    else 1 / 2
  have hrange₁ : ∀ v c, 0 ≤ theta₁ v c ∧ theta₁ v c ≤ 1 := by
    intro v c; dsimp [theta₁]; split_ifs <;> constructor <;> linarith
  have hdep₁ : ∀ v c c', (∀ u ∈ pa₁ v, c u = c' u) → theta₁ v c = theta₁ v c' := by
    intro v c c' hcc'
    dsimp [theta₁]
    by_cases hvh : v = h
    · simp only [hvh, ↓reduceIte]
      have hiff : (∀ u (hu : u ∈ P), c u = zstar ⟨u, Finset.mem_of_mem_erase hu⟩) ↔
          (∀ u (hu : u ∈ P), c' u = zstar ⟨u, Finset.mem_of_mem_erase hu⟩) := by
        constructor <;> intro hm u hu
        · rw [← hcc' u (by simp [pa₁, hvh, hu])]; exact hm u hu
        · rw [hcc' u (by simp [pa₁, hvh, hu])]; exact hm u hu
      simp [hiff]
    · simp [hvh]
  let M₁ : Model m := ⟨pa₁, hacyc₁, theta₁, hrange₁, hdep₁⟩
  -- Model M₂: empty graph, theta₂ h = 1 - lam, theta₂ v = 1/2 for v ≠ h.
  let M₂ : Model m := {
    pa := fun _ => ∅
    acyclic := ⟨fun _ => 0, by simp⟩
    theta := fun v _ => if v = h then 1 - lam else 1 / 2
    theta_range := fun v _ => by split_ifs <;> constructor <;> linarith
    theta_dep := fun _ _ _ _ => rfl
  }
  refine ⟨M₁, M₂, ?_, ?_, ?_, ?_⟩
  · -- M₁ ∈ InMarginClass
    refine ⟨?_, hM2, hM3, ?_, ⟨?_, hOne⟩, hM6⟩
    · intro v c; dsimp [M₁, theta₁]; split_ifs <;> constructor <;> linarith
    · intro v u hu
      by_cases hvh : v = h
      · rw [hvh] at hu ⊢
        simp only [M₁, pa₁, ↓reduceIte] at hu
        let cstar : Fin m → Bool := fun x => if hx : x ∈ s.Z then zstar ⟨x, hx⟩ else false
        refine ⟨cstar, ?_⟩
        have hm_star : ∀ x (hx : x ∈ P), cstar x = zstar ⟨x, Finset.mem_of_mem_erase hx⟩ := by
          intro x hx; simp [cstar, Finset.mem_of_mem_erase hx]
        have hdiff_side : ∀ b : Bool,
            (∀ x (hx : x ∈ P), Function.update cstar u b x = zstar ⟨x, Finset.mem_of_mem_erase hx⟩) ↔
            b = zstar ⟨u, Finset.mem_of_mem_erase hu⟩ := by
          intro b
          constructor
          · intro hall; simpa using hall u hu
          · intro hb x hx
            by_cases hxu : x = u
            · subst hxu; simpa using hb
            · simp [Function.update_of_ne hxu, hm_star x hx]
        dsimp [M₁, theta₁]
        rw [if_pos rfl, if_pos rfl]
        cases hzu : zstar ⟨u, Finset.mem_of_mem_erase hu⟩
        · have ht : ¬ ∀ x (hx : x ∈ P), Function.update cstar u true x = zstar ⟨x, Finset.mem_of_mem_erase hx⟩ := by
            rw [hdiff_side, hzu]; decide
          have hf : ∀ x (hx : x ∈ P), Function.update cstar u false x = zstar ⟨x, Finset.mem_of_mem_erase hx⟩ := by
            rw [hdiff_side, hzu]
          rw [if_neg ht, if_pos hf, abs_of_nonneg (by linarith)]; linarith
        · have ht : ∀ x (hx : x ∈ P), Function.update cstar u true x = zstar ⟨x, Finset.mem_of_mem_erase hx⟩ := by
            rw [hdiff_side, hzu]
          have hf : ¬ ∀ x (hx : x ∈ P), Function.update cstar u false x = zstar ⟨x, Finset.mem_of_mem_erase hx⟩ := by
            rw [hdiff_side, hzu]; decide
          rw [if_pos ht, if_neg hf, abs_of_neg (by linarith)]; linarith
      · simp [M₁, pa₁, hvh] at hu
    · intro v; exact ⟨v, hcov ▸ Finset.mem_univ v, Relation.ReflTransGen.refl⟩
  · -- M₂ ∈ InMarginClass
    refine ⟨?_, hM2, hM3, ?_, ⟨?_, hOne⟩, hM6⟩
    · intro v c; dsimp [M₂]; split_ifs <;> constructor <;> linarith
    · intro v u hu; simp [M₂] at hu
    · intro v; exact ⟨v, hcov ▸ Finset.mem_univ v, Relation.ReflTransGen.refl⟩
  · -- M₁.pa ≠ M₂.pa
    intro heq
    have := congrFun heq h
    simp only [M₁, M₂, pa₁, ↓reduceIte] at this
    exact hPne.ne_empty this
  · -- SameTransform s M₁ M₂
    rw [sameTransform_iff_profiles]
    intro O' hO' σ w
    have hhO' : h ∉ O' := fun hh => hhO (hO' hh)
    have hsink₁ : ∀ v, h ∉ M₁.pa v := by
      intro v; dsimp [M₁, pa₁]; split_ifs
      · exact Finset.notMem_erase h s.Z
      · exact Finset.notMem_empty h
    have hsink₂ : ∀ v, h ∉ M₂.pa v := fun _ => Finset.notMem_empty h
    rw [deltaProfile_sum_sink s M₁ h hsink₁ O' hhO' σ w,
        deltaProfile_sum_sink s M₂ h hsink₂ O' hhO' σ w]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs with hcw
    · congr 1
      · apply Finset.prod_congr rfl
        intro v hv
        have hvh : v ≠ h := (Finset.mem_erase.mp hv).1
        simp [M₁, M₂, theta₁, hvh]
      · by_cases hm : ∀ u (hu : u ∈ P), c u = zstar ⟨u, Finset.mem_of_mem_erase hu⟩
        · -- On the flat slice zstar: g(update c h true) = g(update c h false)!
          have hzt : restrict s.Z (Function.update c h true) = Function.update zstar ⟨h, hhZ⟩ true := by
            ext ⟨u, huZ⟩
            by_cases huh : u = h
            · subst huh; simp [restrict]
            · have huP : u ∈ P := Finset.mem_erase.mpr ⟨huh, huZ⟩
              have hne : (⟨u, huZ⟩ : s.Z) ≠ ⟨h, hhZ⟩ := fun heq => huh (congrArg Subtype.val heq)
              simp only [restrict, Function.update_of_ne huh, Function.update_of_ne hne]
              exact hm u huP
          have hzf : restrict s.Z (Function.update c h false) = Function.update zstar ⟨h, hhZ⟩ false := by
            ext ⟨u, huZ⟩
            by_cases huh : u = h
            · subst huh; simp [restrict]
            · have huP : u ∈ P := Finset.mem_erase.mpr ⟨huh, huZ⟩
              have hne : (⟨u, huZ⟩ : s.Z) ≠ ⟨h, hhZ⟩ := fun heq => huh (congrArg Subtype.val heq)
              simp only [restrict, Function.update_of_ne huh, Function.update_of_ne hne]
              exact hm u huP
          rw [hzt, hzf, hflat]
          have hsum1 := mechProb_sum_one (M₁.theta h c) (σ h)
          have hsum2 := mechProb_sum_one (M₂.theta h c) (σ h)
          rw [Fintype.sum_bool] at hsum1 hsum2
          linear_combination (hsum1 - hsum2) * s.g (Function.update zstar ⟨h, hhZ⟩ false)
        · -- Off the flat slice: M₁.theta h c = 1 - lam = M₂.theta h c!
          have hth : M₁.theta h c = M₂.theta h c := by
            simp [M₁, M₂, theta₁, hm]
          rw [hth]
    · rfl

/-- Tightness of (NVD) under strong `(M4*)`: whenever `λ ∈ (0, 1/3)`, `O ∪ Z = univ`, and `¬ NVD s`,
the Hamming-parity CPT yields a continuum `{M(q) : q ∈ [λ, 1 - 2λ]}` of distinct models all
satisfying strong `(M4*)` (with margin `λ` on every edge and every slice) and sharing the exact
same behavioral transform. -/
theorem parity_M4Star_needs_NVD {m : ℕ} (s : Skeleton m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam13 : lam < 1 / 3)
    (hM2 : CondM2 s lam) (hM3 : CondM3 s) (hM6 : CondM6 s lam)
    (hcov : s.O ∪ s.Z = Finset.univ) (hnotNVD : ¬ NVD s) :
    ∃ M : ℝ → Model m,
      (∀ q, lam ≤ q → q ≤ 1 - 2 * lam → InMarginClass s lam (M q) ∧ CondM4Star lam (M q)) ∧
      (∀ q₁ q₂, lam ≤ q₁ → q₁ ≤ 1 - 2 * lam → lam ≤ q₂ → q₂ ≤ 1 - 2 * lam →
        SameTransform s (M q₁) (M q₂)) ∧
      (∀ q₁ q₂, lam ≤ q₁ → q₁ ≤ 1 - 2 * lam → lam ≤ q₂ → q₂ ≤ 1 - 2 * lam →
        q₁ ≠ q₂ → M q₁ ≠ M q₂) := by
  classical
  unfold NVD at hnotNVD
  push Not at hnotNVD
  rcases hnotNVD with ⟨⟨h, hhZ⟩, hhO, zstar, hflat⟩
  let P : Finset (Fin m) := s.Z.erase h
  have hOne : s.O ≠ Finset.univ := fun hEq => hhO (hEq ▸ Finset.mem_univ h)
  -- Hamming distance from c|_P to zstar|_P
  let diffSet : (Fin m → Bool) → Finset (Fin m) := fun c =>
    P.filter (fun u => c u ≠ if hu : u ∈ s.Z then zstar ⟨u, hu⟩ else false)
  let paP : Fin m → Finset (Fin m) := fun v => if v = h then P else ∅
  have hacyc : ∃ ord : Fin m → ℕ, ∀ v, ∀ u ∈ paP v, ord u < ord v := by
    refine ⟨fun v => if v = h then 1 else 0, ?_⟩
    intro v u hu
    by_cases hvh : v = h
    · rw [hvh] at hu ⊢; simp only [paP, ↓reduceIte] at hu
      have huh : u ≠ h := (Finset.mem_erase.mp hu).1
      simp [huh]
    · simp [paP, hvh] at hu
  let thetaOf (q : ℝ) : Fin m → (Fin m → Bool) → ℝ := fun v c =>
    if v = h then
      if (diffSet c).card = 0 then q
      else if Odd (diffSet c).card then 1 - lam
      else lam
    else 1 / 2
  -- Clamp q into [lam, 1 - 2*lam] in the constructor so Model m is defined for all q : ℝ
  let clamp (q : ℝ) : ℝ := max lam (min (1 - 2 * lam) q)
  have hclamp_lo : ∀ q, lam ≤ clamp q := fun q => le_max_left _ _
  have hclamp_hi : ∀ q, clamp q ≤ 1 - 2 * lam := fun q =>
    max_le (by linarith) (min_le_left _ _)
  have hclamp_eq : ∀ q, lam ≤ q → q ≤ 1 - 2 * lam → clamp q = q := by
    intro q hq1 hq2; simp [clamp, min_eq_right hq2, max_eq_right hq1]
  have hdiff_dep : ∀ c c', (∀ u ∈ P, c u = c' u) → diffSet c = diffSet c' := by
    intro c c' hcc'
    ext u
    simp only [diffSet, mem_filter]
    constructor <;> rintro ⟨hu, hne⟩
    · exact ⟨hu, by rw [← hcc' u hu]; exact hne⟩
    · exact ⟨hu, by rw [hcc' u hu]; exact hne⟩
  let M : ℝ → Model m := fun q => {
    pa := paP
    acyclic := hacyc
    theta := thetaOf (clamp q)
    theta_range := fun v c => by
      dsimp [thetaOf]
      have hc1 := hclamp_lo q; have hc2 := hclamp_hi q
      split_ifs <;> constructor <;> linarith
    theta_dep := fun v c c' hcc' => by
      dsimp [thetaOf]
      by_cases hvh : v = h
      · simp only [hvh, ↓reduceIte]
        rw [hdiff_dep c c' (by simpa [paP, hvh] using hcc')]
      · simp [hvh]
  }
  -- Key Hamming-distance flip lemma: flipping u ∈ P changes (diffSet c).card by ±1, flipping parity!
  have hflip_card : ∀ (c : Fin m → Bool) (u : Fin m) (hu : u ∈ P),
      ((diffSet (Function.update c u true)).card = (diffSet (Function.update c u false)).card + 1) ∨
      ((diffSet (Function.update c u false)).card = (diffSet (Function.update c u true)).card + 1) := by
    intro c u hu
    have huZ : u ∈ s.Z := Finset.mem_of_mem_erase hu
    cases hzu : zstar ⟨u, huZ⟩
    · -- zstar u = false: true is a mismatch, false is a match!
      left
      have hset : diffSet (Function.update c u true) = insert u (diffSet (Function.update c u false)) := by
        ext x
        simp only [diffSet, mem_filter, mem_insert]
        by_cases hxu : x = u
        · subst hxu; simp [hu, huZ, hzu]
        · simp [hxu]
      have hnot : u ∉ diffSet (Function.update c u false) := by
        simp [diffSet, huZ, hzu]
      rw [hset, Finset.card_insert_of_notMem hnot]
    · -- zstar u = true: false is a mismatch, true is a match!
      right
      have hset : diffSet (Function.update c u false) = insert u (diffSet (Function.update c u true)) := by
        ext x
        simp only [diffSet, mem_filter, mem_insert]
        by_cases hxu : x = u
        · subst hxu; simp [hu, huZ, hzu]
        · simp [hxu]
      have hnot : u ∉ diffSet (Function.update c u true) := by
        simp [diffSet, huZ, hzu]
      rw [hset, Finset.card_insert_of_notMem hnot]
  refine ⟨M, ?_, ?_, ?_⟩
  · -- InMarginClass ∧ CondM4Star
    intro q hq1 hq2
    have hM4S : CondM4Star lam (M q) := by
      intro v u hu c
      by_cases hvh : v = h
      · rw [hvh] at hu ⊢
        simp only [M, paP, ↓reduceIte] at hu
        have hpair : ∀ n : ℕ,
            lam ≤ |(if n + 1 = 0 then clamp q else if Odd (n + 1) then 1 - lam else lam) -
                   (if n = 0 then clamp q else if Odd n then 1 - lam else lam)| := by
          intro n
          have hc1 := hclamp_lo q; have hc2 := hclamp_hi q
          by_cases hn0 : n = 0
          · subst hn0
            have hodd1 : Odd 1 := ⟨0, rfl⟩
            simp only [Nat.reduceEqDiff, ↓reduceIte, hodd1]
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hns0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
            rw [if_neg hns0, if_neg hn0]
            by_cases hodd : Odd n
            · have hnotodd : ¬ Odd (n + 1) := by
                rcases hodd with ⟨k, rfl⟩; intro ⟨j, hj⟩; omega
              rw [if_neg hnotodd, if_pos hodd, abs_of_neg (by linarith)]; linarith
            · have hoddS : Odd (n + 1) := by
                rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
                · exact ⟨k, by omega⟩
                · exact absurd ho hodd
              rw [if_pos hoddS, if_neg hodd, abs_of_nonneg (by linarith)]; linarith
        dsimp [M, thetaOf]
        rw [if_pos rfl, if_pos rfl]
        rcases hflip_card c u hu with hinc | hdec
        · rw [hinc]; exact hpair _
        · rw [hdec, abs_sub_comm]; exact hpair _
      · simp [M, paP, hvh] at hu
    refine ⟨⟨?_, hM2, hM3, ?_, ⟨?_, hOne⟩, hM6⟩, hM4S⟩
    · intro v c; dsimp [M, thetaOf]; have hc1 := hclamp_lo q; have hc2 := hclamp_hi q
      split_ifs <;> constructor <;> linarith
    · intro v u hu; exact ⟨fun _ => false, hM4S v u hu _⟩
    · intro v; exact ⟨v, hcov ▸ Finset.mem_univ v, Relation.ReflTransGen.refl⟩
  · -- SameTransform
    intro q₁ q₂ _ _ _ _
    rw [sameTransform_iff_profiles]
    intro O' hO' σ w
    have hhO' : h ∉ O' := fun hh => hhO (hO' hh)
    have hsink : ∀ q v, h ∉ (M q).pa v := by
      intro q v; dsimp [M, paP]; split_ifs
      · exact Finset.notMem_erase h s.Z
      · exact Finset.notMem_empty h
    rw [deltaProfile_sum_sink s (M q₁) h (hsink q₁) O' hhO' σ w,
        deltaProfile_sum_sink s (M q₂) h (hsink q₂) O' hhO' σ w]
    apply Finset.sum_congr rfl
    intro c _
    split_ifs with hcw
    · congr 1
      · apply Finset.prod_congr rfl
        intro v hv
        have hvh : v ≠ h := (Finset.mem_erase.mp hv).1
        simp [M, thetaOf, hvh]
      · by_cases hzero : (diffSet c).card = 0
        · have hempty : diffSet c = ∅ := Finset.card_eq_zero.mp hzero
          have hm : ∀ u (hu : u ∈ P), c u = zstar ⟨u, Finset.mem_of_mem_erase hu⟩ := by
            intro u hu
            by_contra hne
            have hmem : u ∈ diffSet c := by
              simp [diffSet, hu, Finset.mem_of_mem_erase hu, hne]
            rw [hempty] at hmem; exact Finset.notMem_empty u hmem
          have hzt : restrict s.Z (Function.update c h true) = Function.update zstar ⟨h, hhZ⟩ true := by
            ext ⟨u, huZ⟩
            by_cases huh : u = h
            · subst huh; simp [restrict]
            · have huP : u ∈ P := Finset.mem_erase.mpr ⟨huh, huZ⟩
              have hne : (⟨u, huZ⟩ : s.Z) ≠ ⟨h, hhZ⟩ := fun heq => huh (congrArg Subtype.val heq)
              simp only [restrict, Function.update_of_ne huh, Function.update_of_ne hne]
              exact hm u huP
          have hzf : restrict s.Z (Function.update c h false) = Function.update zstar ⟨h, hhZ⟩ false := by
            ext ⟨u, huZ⟩
            by_cases huh : u = h
            · subst huh; simp [restrict]
            · have huP : u ∈ P := Finset.mem_erase.mpr ⟨huh, huZ⟩
              have hne : (⟨u, huZ⟩ : s.Z) ≠ ⟨h, hhZ⟩ := fun heq => huh (congrArg Subtype.val heq)
              simp only [restrict, Function.update_of_ne huh, Function.update_of_ne hne]
              exact hm u huP
          rw [hzt, hzf, hflat]
          have hsum1 := mechProb_sum_one ((M q₁).theta h c) (σ h)
          have hsum2 := mechProb_sum_one ((M q₂).theta h c) (σ h)
          rw [Fintype.sum_bool] at hsum1 hsum2
          linear_combination (hsum1 - hsum2) * s.g (Function.update zstar ⟨h, hhZ⟩ false)
        · have hth : (M q₁).theta h c = (M q₂).theta h c := by
            dsimp [M, thetaOf]; rw [if_pos rfl, if_neg hzero, if_pos rfl, if_neg hzero]
          rw [hth]
    · rfl
  · -- Distinct q give distinct models
    intro q₁ q₂ h1a h1b h2a h2b hne heq
    let cstar : Fin m → Bool := fun x => if hx : x ∈ s.Z then zstar ⟨x, hx⟩ else false
    have hzero : (diffSet cstar).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [diffSet, mem_filter] at hu
      have huZ : u ∈ s.Z := Finset.mem_of_mem_erase hu.1
      simp [cstar, huZ] at hu
    have hth := congrFun (congrFun (congrArg Model.theta heq) h) cstar
    dsimp [M, thetaOf] at hth
    rw [if_pos rfl, if_pos hzero, if_pos rfl, if_pos hzero,
        hclamp_eq q₁ h1a h1b, hclamp_eq q₂ h2a h2b] at hth
    exact hne hth

/-- Theorem 4a (Parametric 3-DAG Collision for ALL `λ ∈ (0, 1/3]`):
On `m = 2`, `O = ∅`, `Z = {0, 1}`, all three 2-variable DAGs (`G_∅`, `0 → 1`, `1 → 0`)
lie in `M(s, λ)` with maximal edge strength `1 - 2λ` and share the exact same behavioral transform. -/
theorem three_dag_collision_all_lambda {lam : ℝ} (hlam0 : 0 < lam) (hlam13 : lam ≤ 1 / 3) :
    ∃ (s : Skeleton 2) (M₀ M₁ M₂ : Model 2),
      s.O = ∅ ∧ s.Z = Finset.univ ∧
      InMarginClass s lam M₀ ∧ InMarginClass s lam M₁ ∧ InMarginClass s lam M₂ ∧
      M₀.pa ≠ M₁.pa ∧ M₀.pa ≠ M₂.pa ∧ M₁.pa ≠ M₂.pa ∧
      SameTransform s M₀ M₁ ∧ SameTransform s M₀ M₂ := by
  let s : Skeleton 2 := {
    O := ∅
    Z := Finset.univ
    u := fun d z =>
      if z ⟨0, Finset.mem_univ _⟩ = true ∧ z ⟨1, Finset.mem_univ _⟩ = true then
        if d then 0 else lam
      else
        if d then lam else 0
    u_range := fun d z => by split_ifs <;> constructor <;> linarith
  }
  have hg : ∀ z : s.Z → Bool, s.g z =
      if z ⟨0, Finset.mem_univ _⟩ = true ∧ z ⟨1, Finset.mem_univ _⟩ = true then -lam else lam := by
    intro z; unfold Skeleton.g; dsimp [s]; split_ifs <;> ring
  have hM2 : CondM2 s lam := by
    intro z; rw [hg]; split_ifs
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]
  have hM3 : CondM3 s := by
    intro w
    refine ⟨⟨fun _ => false, fun v hvO => absurd hvO (Finset.notMem_empty v), ?_⟩,
            ⟨fun _ => true, fun v hvO => absurd hvO (Finset.notMem_empty v), ?_⟩⟩
    · rw [hg]; simp [hlam0]
    · rw [hg]; simp [hlam0]
  have hM6 : CondM6 s lam := by
    intro ⟨u, hu⟩
    refine ⟨fun _ => true, ?_⟩
    fin_cases u
    · change lam ≤ |s.g (Function.update (fun _ : s.Z => true) ⟨0, Finset.mem_univ _⟩ true) -
                    s.g (Function.update (fun _ : s.Z => true) ⟨0, Finset.mem_univ _⟩ false)|
      have hne : (⟨1, Finset.mem_univ _⟩ : s.Z) ≠ ⟨0, Finset.mem_univ _⟩ := by
        intro h; have hv : (1 : Fin 2) = 0 := congrArg Subtype.val h; exact absurd hv (by decide)
      rw [hg, hg]
      simp only [Function.update_self, Function.update_of_ne hne, Bool.false_eq_true, false_and,
        ↓reduceIte, and_self]
      rw [abs_of_neg (by linarith)]; linarith
    · change lam ≤ |s.g (Function.update (fun _ : s.Z => true) ⟨1, Finset.mem_univ _⟩ true) -
                    s.g (Function.update (fun _ : s.Z => true) ⟨1, Finset.mem_univ _⟩ false)|
      have hne : (⟨0, Finset.mem_univ _⟩ : s.Z) ≠ ⟨1, Finset.mem_univ _⟩ := by
        intro h; have hv : (0 : Fin 2) = 1 := congrArg Subtype.val h; exact absurd hv (by decide)
      rw [hg, hg]
      simp only [Function.update_self, Function.update_of_ne hne, Bool.false_eq_true, and_false,
        ↓reduceIte, and_self]
      rw [abs_of_neg (by linarith)]; linarith
  -- M₀: empty graph, P(0=1) = P(1=1) = 1 - lam.
  let M₀ : Model 2 := {
    pa := fun _ => ∅
    acyclic := ⟨fun _ => 0, by simp⟩
    theta := fun _ _ => 1 - lam
    theta_range := fun _ _ => by constructor <;> linarith
    theta_dep := fun _ _ _ _ => rfl
  }
  -- M₁: 0 → 1, P(0=1) = 1 - lam, P(1=1|0=1) = 1 - lam, P(1=1|0=0) = lam.
  let M₁ : Model 2 := {
    pa := fun v => if v = 1 then {0} else ∅
    acyclic := ⟨fun v => v.1, by intro v u hu; fin_cases v <;> simp_all⟩
    theta := fun v c => if v = 1 then (if c 0 then 1 - lam else lam) else 1 - lam
    theta_range := fun v c => by split_ifs <;> constructor <;> linarith
    theta_dep := fun v c c' hcc' => by
      fin_cases v
      · rfl
      · change (if c 0 = true then 1 - lam else lam) = (if c' 0 = true then 1 - lam else lam)
        rw [hcc' 0 (by simp)]
  }
  -- M₂: 1 → 0, P(1=1) = 1 - lam, P(0=1|1=1) = 1 - lam, P(0=1|1=0) = lam.
  let M₂ : Model 2 := {
    pa := fun v => if v = 0 then {1} else ∅
    acyclic := ⟨fun v => 1 - v.1, by intro v u hu; fin_cases v <;> simp_all⟩
    theta := fun v c => if v = 0 then (if c 1 then 1 - lam else lam) else 1 - lam
    theta_range := fun v c => by split_ifs <;> constructor <;> linarith
    theta_dep := fun v c c' hcc' => by
      fin_cases v
      · change (if c 1 = true then 1 - lam else lam) = (if c' 1 = true then 1 - lam else lam)
        rw [hcc' 1 (by simp)]
      · rfl
  }
  have hAnc : ∀ (N : Model 2), CondM5 s N := by
    intro N
    refine ⟨fun v => ⟨v, Finset.mem_union_right _ (Finset.mem_univ v), Relation.ReflTransGen.refl⟩, ?_⟩
    intro hEq; have := hEq ▸ Finset.mem_univ (0 : Fin 2); exact Finset.notMem_empty _ this
  -- Key calculation: for any model N on Fin 2, deltaProfile at O' = ∅ equals lam - 2*lam * P_N((1,1); σ)!
  have hdelta_form : ∀ (N : Model 2) (σ : Profile 2) (w : (∅ : Finset (Fin 2)) → Bool),
      deltaProfile s N ∅ σ w = lam - 2 * lam * N.probProfile σ (fun _ => true) := by
    intro N σ w
    unfold deltaProfile
    have h1 : ∀ c : Fin 2 → Bool, restrict (∅ : Finset (Fin 2)) c = w := by
      intro c; ext ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
    simp_rw [h1, if_true, hg]
    have hsplit : ∀ c : Fin 2 → Bool,
        N.probProfile σ c * (if restrict s.Z c ⟨0, Finset.mem_univ _⟩ = true ∧
          restrict s.Z c ⟨1, Finset.mem_univ _⟩ = true then -lam else lam) =
        N.probProfile σ c * lam -
          if c = (fun _ => true) then 2 * lam * N.probProfile σ c else 0 := by
      intro c
      by_cases hc : c = fun _ => true
      · subst hc; simp [restrict]; ring
      · have hnot : ¬ (c 0 = true ∧ c 1 = true) := by
          intro ⟨h0, h1⟩; apply hc; ext i; fin_cases i <;> assumption
        simp [restrict, hnot, hc]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, N.sum_probProfile, one_mul]
    simp
  have hp11_eq : ∀ σ : Profile 2,
      M₀.probProfile σ (fun _ => true) = M₁.probProfile σ (fun _ => true) ∧
      M₀.probProfile σ (fun _ => true) = M₂.probProfile σ (fun _ => true) := by
    intro σ
    unfold Model.probProfile
    rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    constructor <;> simp [M₀, M₁, M₂]
  refine ⟨s, M₀, M₁, M₂, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => by dsimp [M₀]; constructor <;> linarith, hM2, hM3,
      fun _ _ hu => absurd hu (Finset.notMem_empty _), hAnc M₀, hM6⟩
  · refine ⟨fun v c => by dsimp [M₁]; split_ifs <;> constructor <;> linarith, hM2, hM3, ?_, hAnc M₁, hM6⟩
    intro v u hu
    fin_cases v
    · simp [M₁] at hu
    · change u ∈ ({0} : Finset (Fin 2)) at hu
      rw [Finset.mem_singleton] at hu; subst hu
      refine ⟨fun _ => false, ?_⟩
      change lam ≤ |(if Function.update (fun _ : Fin 2 => false) 0 true 0 = true then 1 - lam else lam) -
                    (if Function.update (fun _ : Fin 2 => false) 0 false 0 = true then 1 - lam else lam)|
      simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonneg (by linarith)]; linarith
  · refine ⟨fun v c => by dsimp [M₂]; split_ifs <;> constructor <;> linarith, hM2, hM3, ?_, hAnc M₂, hM6⟩
    intro v u hu
    fin_cases v
    · change u ∈ ({1} : Finset (Fin 2)) at hu
      rw [Finset.mem_singleton] at hu; subst hu
      refine ⟨fun _ => false, ?_⟩
      change lam ≤ |(if Function.update (fun _ : Fin 2 => false) 1 true 1 = true then 1 - lam else lam) -
                    (if Function.update (fun _ : Fin 2 => false) 1 false 1 = true then 1 - lam else lam)|
      simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp [M₂] at hu
  · intro heq; have := congrFun heq 1; simp [M₀, M₁] at this
  · intro heq; have := congrFun heq 0; simp [M₀, M₂] at this
  · intro heq; have := congrFun heq 1; simp [M₁, M₂] at this
  · rw [sameTransform_iff_profiles]
    intro O' hO' σ w
    have hO'e : O' = ∅ := Finset.subset_empty.mp hO'
    subst hO'e
    rw [hdelta_form M₀, hdelta_form M₁, (hp11_eq σ).1]
  · rw [sameTransform_iff_profiles]
    intro O' hO' σ w
    have hO'e : O' = ∅ := Finset.subset_empty.mp hO'
    subst hO'e
    rw [hdelta_form M₀, hdelta_form M₂, (hp11_eq σ).2]

/-- Theorem 4b (Super-Exponential Multi-DAG Collision Family in Regime IIb):
For EVERY skeleton `s` with `3 ≤ m`, `s.O ∪ s.Z ≠ univ`, `λ ∈ (0, 1/3]`, and `(M2)–(M3), (M6)`:
let `y ∈ Z \ O`, gate `w ∈ C \ {y}` (chosen from `(O ∪ Z) \ {y}` if nonempty, else from `(O ∪ Z)ᶜ`),
`S = (O ∪ Z)ᶜ \ {w}` (`|S| = s_card ≥ 1`), and `R = C \ ({w, y} ∪ S)` (`|R| = r_card`, `r_card + s_card = m - 2`).
Then there exists an explicit family of `∏ i : Fin s_card, (1 + 2^(r_card + i))` pairwise-distinct
DAGs in `M(s, λ)` whose full intervened marginal distributions on `C \ S ⊇ O ∪ Z` agree identically
under EVERY local-intervention profile `σ` (hence `SameTransform` for EVERY compatible utility `u`). -/
theorem superexp_dag_collision_regime_IIb {m : ℕ} (s : Skeleton m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam13 : lam ≤ 1 / 3)
    (hM2 : CondM2 s lam) (hM3 : CondM3 s) (hM6 : CondM6 s lam)
    (hm3 : 3 ≤ m) (hnotcov : s.O ∪ s.Z ≠ Finset.univ) :
    ∃ (s_card r_card : ℕ) (S : Finset (Fin m)) (Idx : Type) (_ : Fintype Idx) (M : Idx → Model m),
      1 ≤ s_card ∧ r_card + s_card = m - 2 ∧
      S ⊆ (s.O ∪ s.Z)ᶜ ∧ S.card = s_card ∧
      Fintype.card Idx = ∏ i : Fin s_card, (1 + 2 ^ (r_card + i.1)) ∧
      (∀ α, InMarginClass s lam (M α)) ∧
      (∀ α₁ α₂, α₁ ≠ α₂ → (M α₁).pa ≠ (M α₂).pa) ∧
      (∀ α₁ α₂ σ (c₀ : Fin m → Bool),
        (∑ c : Fin m → Bool, if (∀ v ∉ S, c v = c₀ v) then (M α₁).probProfile σ c else 0) =
        (∑ c : Fin m → Bool, if (∀ v ∉ S, c v = c₀ v) then (M α₂).probProfile σ c else 0)) ∧
      (∀ α₁ α₂, SameTransform s (M α₁) (M α₂)) := by
  classical
  obtain ⟨y, hyZ, hyO⟩ := exists_hidden_Z_of_M3 s hM3
  have hyOZ : y ∈ s.O ∪ s.Z := Finset.mem_union_right _ hyZ
  have hOne : s.O ≠ Finset.univ := fun hEq => hyO (hEq ▸ Finset.mem_univ y)
  let Hhid : Finset (Fin m) := (s.O ∪ s.Z)ᶜ
  have hHne : Hhid.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hnotcov
    ext v; simp only [mem_univ, iff_true]
    by_contra hv
    have : v ∈ Hhid := Finset.mem_compl.mpr hv
    rw [h] at this; exact Finset.notMem_empty v this
  -- Choose gate w ≠ y and shielded set S ⊆ Hhid with w ∉ S, y ∉ S, and S nonempty!
  have hgate : ∃ w : Fin m, w ≠ y ∧ (Hhid.erase w).Nonempty := by
    by_cases hOZ2 : ((s.O ∪ s.Z).erase y).Nonempty
    · obtain ⟨w, hw⟩ := hOZ2
      have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
      have hwNotH : w ∉ Hhid := by
        simp only [Hhid, Finset.mem_compl, not_not]
        exact Finset.mem_of_mem_erase hw
      refine ⟨w, hwy, ?_⟩
      rw [Finset.erase_eq_of_notMem hwNotH]
      exact hHne
    · -- O ∪ Z = {y}, so |Hhid| = m - 1 ≥ 2!
      rw [Finset.not_nonempty_iff_eq_empty] at hOZ2
      have hOZsing : s.O ∪ s.Z = {y} := by
        ext v; constructor
        · intro hv; rw [Finset.mem_singleton]; by_contra hvy
          have : v ∈ (s.O ∪ s.Z).erase y := Finset.mem_erase.mpr ⟨hvy, hv⟩
          rw [hOZ2] at this; exact Finset.notMem_empty v this
        · intro hv; rw [Finset.mem_singleton.mp hv]; exact hyOZ
      have hHcard : Hhid.card = m - 1 := by
        dsimp only [Hhid]
        rw [hOZsing, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      obtain ⟨w, hwH⟩ := hHne
      have hwy : w ≠ y := fun h => (Finset.mem_compl.mp hwH) (h ▸ hyOZ)
      have herase_card : (Hhid.erase w).card = m - 2 := by
        rw [Finset.card_erase_of_mem hwH, hHcard]; omega
      exact ⟨w, hwy, Finset.card_pos.mp (by omega)⟩
  rcases hgate with ⟨w, hwy, hSne⟩
  let S : Finset (Fin m) := Hhid.erase w
  have hSsub : S ⊆ Hhid := Finset.erase_subset w Hhid
  have hwNotS : w ∉ S := Finset.notMem_erase w Hhid
  have hyNotS : y ∉ S := fun hyS => (Finset.mem_compl.mp (hSsub hyS)) hyOZ
  let R : Finset (Fin m) := (Finset.univ.erase y).erase w \ S
  have hRdisjS : Disjoint R S := Finset.sdiff_disjoint
  have hwNotR : w ∉ R := fun hwR => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hwR).1).1 rfl
  have hyNotR : y ∉ R := fun hyR =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyR).1).2).1 rfl
  have hpart_card : R.card + S.card = m - 2 := by
    have hSsub2 : S ⊆ (Finset.univ.erase y).erase w := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨fun hvw => hwNotS (hvw ▸ hv),
        Finset.mem_erase.mpr ⟨fun hvy => hyNotS (hvy ▸ hv), Finset.mem_univ v⟩⟩
    have hc1 : R.card = ((Finset.univ.erase y).erase w).card - S.card :=
      Finset.card_sdiff_of_subset hSsub2
    have hc2 : ((Finset.univ.erase y).erase w).card = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwy, Finset.mem_univ w⟩),
          Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
      omega
    have hle : S.card ≤ ((Finset.univ.erase y).erase w).card := Finset.card_le_card hSsub2
    omega
  -- Enumerate S as e : Fin S.card ≃ S
  let e : Fin S.card ≃ S := (S.equivFin).symm
  -- For each i : Fin S.card, Allowed i = R ∪ {e j | j < i}
  let prevS (i : Fin S.card) : Finset (Fin m) :=
    (Finset.univ.filter (fun j : Fin S.card => j.1 < i.1)).image (fun j => (e j).1)
  let Allowed (i : Fin S.card) : Finset (Fin m) := R ∪ prevS i
  have hAllowed_card : ∀ i : Fin S.card, (Allowed i).card = R.card + i.1 := by
    intro i
    have hdisj : Disjoint R (prevS i) := by
      rw [Finset.disjoint_left]
      intro v hvR hvP
      rcases Finset.mem_image.mp hvP with ⟨j, _, rfl⟩
      exact Finset.disjoint_left.mp hRdisjS hvR (e j).2
    rw [Finset.card_union_of_disjoint hdisj]
    congr 1
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => e.injective (Subtype.ext h))]
    have hcard_lt : (Finset.univ.filter (fun j : Fin S.card => j.1 < i.1)).card = i.1 := by
      let inj : Fin i.1 → Fin S.card := fun j => ⟨j.1, lt_trans j.2 i.2⟩
      have hbi : (Finset.univ.filter (fun j : Fin S.card => j.1 < i.1)) =
          Finset.univ.image inj := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, inj]
        constructor
        · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
        · rintro ⟨k, rfl⟩; exact k.2
      have hinj : Function.Injective inj := fun a b h => Fin.ext (by simpa [inj] using congrArg Fin.val h)
      rw [hbi, Finset.card_image_of_injective _ hinj]
      simp
    exact hcard_lt
  -- Index type: for each i : Fin S.card, either none (isolated from w and Allowed i) or some B ⊆ Allowed i
  let Idx := ∀ i : Fin S.card, Option (Finset (Allowed i))
  have hcard_Idx : Fintype.card Idx = ∏ i : Fin S.card, (1 + 2 ^ (R.card + i.1)) := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.card_option, Fintype.card_finset, Fintype.card_coe, hAllowed_card i, add_comm]
  -- Helper: lift B : Finset (Allowed i) to Finset (Fin m)
  let liftB {i : Fin S.card} (B : Finset (Allowed i)) : Finset (Fin m) :=
    B.image Subtype.val
  -- Define topological order ord : Fin m → ℕ
  let ord : Fin m → ℕ := fun v =>
    if hvS : v ∈ S then 2 + (e.symm ⟨v, hvS⟩).1
    else if v = y then 2 + S.card
    else if v = w then 1
    else 0
  -- Define model M α for each α : Idx
  let paOf (α : Idx) : Fin m → Finset (Fin m) := fun v =>
    if hvS : v ∈ S then
      match α (e.symm ⟨v, hvS⟩) with
      | none => ∅
      | some B => insert w (liftB B)
    else if v = y then insert w S
    else ∅
  have hacyc : ∀ α, ∀ v, ∀ u ∈ paOf α v, ord u < ord v := by
    intro α v u hu
    dsimp only [paOf] at hu
    by_cases hvS : v ∈ S
    · rw [dif_pos hvS] at hu
      set i := e.symm ⟨v, hvS⟩
      cases hα : α i with
      | none => rw [hα] at hu; exact absurd hu (Finset.notMem_empty u)
      | some B =>
        rw [hα, Finset.mem_insert] at hu
        have hord_v : ord v = 2 + i.1 := by dsimp only [ord]; rw [dif_pos hvS]
        rcases hu with huw | huB
        · rw [huw]
          have hord_w : ord w = 1 := by
            dsimp only [ord]; rw [dif_neg hwNotS, if_neg hwy, if_pos rfl]
          omega
        · rcases Finset.mem_image.mp huB with ⟨⟨x, hxA⟩, _, hxu⟩
          dsimp only at hxu
          rw [← hxu]
          rcases Finset.mem_union.mp hxA with hxR | hxP
          · have hxNotS : x ∉ S := fun h => Finset.disjoint_left.mp hRdisjS hxR h
            have hord_x : ord x = 0 := by
              have hxy : x ≠ y := fun h => hyNotR (h ▸ hxR)
              have hxw : x ≠ w := fun h => hwNotR (h ▸ hxR)
              dsimp only [ord]; rw [dif_neg hxNotS, if_neg hxy, if_neg hxw]
            omega
          · rcases Finset.mem_image.mp hxP with ⟨j, hjf, hxj⟩
            rw [← hxj]
            have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hjf).2
            have hord_ej : ord (e j).1 = 2 + j.1 := by
              dsimp only [ord]; rw [dif_pos (e j).2]; simp
            omega
    · rw [dif_neg hvS] at hu
      by_cases hvy : v = y
      · rw [if_pos hvy, Finset.mem_insert] at hu
        have hord_v : ord v = 2 + S.card := by dsimp only [ord]; rw [dif_neg hvS, if_pos hvy]
        rcases hu with huw | huS
        · rw [huw]
          have hord_w : ord w = 1 := by
            dsimp only [ord]; rw [dif_neg hwNotS, if_neg hwy, if_pos rfl]
          omega
        · have hord_u : ord u = 2 + (e.symm ⟨u, huS⟩).1 := by dsimp only [ord]; rw [dif_pos huS]
          have hlt : (e.symm ⟨u, huS⟩).1 < S.card := (e.symm ⟨u, huS⟩).2
          omega
      · rw [if_neg hvy] at hu; exact absurd hu (Finset.notMem_empty u)
  let thetaOf (α : Idx) : Fin m → (Fin m → Bool) → ℝ := fun v c =>
    if hvS : v ∈ S then
      match α (e.symm ⟨v, hvS⟩) with
      | none => 1 - lam
      | some B =>
        if c w = true then 1 - lam
        else if (∀ x ∈ B, c x.1 = true) then lam else 1 - lam
    else if v = y then
      if c w = true ∧ ∀ u ∈ S, c u = true then 1 - lam else lam
    else 1 / 2
  let M : Idx → Model m := fun α => {
    pa := paOf α
    acyclic := ⟨ord, hacyc α⟩
    theta := thetaOf α
    theta_range := fun v c => by
      dsimp only [thetaOf]
      by_cases hvS : v ∈ S
      · rw [dif_pos hvS]
        cases α (e.symm ⟨v, hvS⟩) with
        | none => dsimp only; constructor <;> linarith
        | some B => dsimp only; split_ifs <;> constructor <;> linarith
      · rw [dif_neg hvS]
        by_cases hvy : v = y
        · rw [if_pos hvy]; split_ifs <;> constructor <;> linarith
        · rw [if_neg hvy]; constructor <;> linarith
    theta_dep := fun v c c' hcc' => by
      dsimp only [thetaOf]
      by_cases hvS : v ∈ S
      · rw [dif_pos hvS, dif_pos hvS]
        cases hα : α (e.symm ⟨v, hvS⟩) with
        | none => rfl
        | some B =>
          have hcw : c w = c' w := hcc' w (by dsimp only [paOf]; rw [dif_pos hvS, hα]; exact Finset.mem_insert_self w _)
          have hB : (∀ x ∈ B, c x.1 = true) ↔ (∀ x ∈ B, c' x.1 = true) := by
            constructor <;> intro h x hx
            · have hxpa : x.1 ∈ paOf α v := by
                dsimp only [paOf]; rw [dif_pos hvS, hα]
                exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
              rw [← hcc' x.1 hxpa]; exact h x hx
            · have hxpa : x.1 ∈ paOf α v := by
                dsimp only [paOf]; rw [dif_pos hvS, hα]
                exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
              rw [hcc' x.1 hxpa]; exact h x hx
          simp only [hcw, hB]
      · rw [dif_neg hvS, dif_neg hvS]
        by_cases hvy : v = y
        · rw [if_pos hvy, if_pos hvy]
          have hcw : c w = c' w := hcc' w (by dsimp only [paOf]; rw [dif_neg hvS, if_pos hvy]; exact Finset.mem_insert_self w _)
          have hS : (∀ u ∈ S, c u = true) ↔ (∀ u ∈ S, c' u = true) := by
            constructor <;> intro h u hu
            · have hupa : u ∈ paOf α v := by
                dsimp only [paOf]; rw [dif_neg hvS, if_pos hvy]; exact Finset.mem_insert_of_mem hu
              rw [← hcc' u hupa]; exact h u hu
            · have hupa : u ∈ paOf α v := by
                dsimp only [paOf]; rw [dif_neg hvS, if_pos hvy]; exact Finset.mem_insert_of_mem hu
              rw [hcc' u hupa]; exact h u hu
          simp only [hcw, hS]
        · rw [if_neg hvy, if_neg hvy]
  }
  refine ⟨S.card, R.card, S, Idx, inferInstance, M,
    Finset.card_pos.mpr hSne, hpart_card, hSsub, rfl, hcard_Idx, ?_, ?_, ?_, ?_⟩
  · -- Every M α ∈ InMarginClass s lam
    intro α
    refine ⟨?_, hM2, hM3, ?_, ⟨?_, hOne⟩, hM6⟩
    · intro v c
      dsimp only [M, thetaOf]
      by_cases hvS : v ∈ S
      · rw [dif_pos hvS]
        cases α (e.symm ⟨v, hvS⟩) with
        | none => dsimp only; constructor <;> linarith
        | some B => dsimp only; split_ifs <;> constructor <;> linarith
      · rw [dif_neg hvS]
        by_cases hvy : v = y
        · rw [if_pos hvy]; split_ifs <;> constructor <;> linarith
        · rw [if_neg hvy]; constructor <;> linarith
    · -- (M4): every edge has maximal strength 1 - 2*lam ≥ lam!
      intro v u hu
      dsimp only [M, paOf] at hu
      by_cases hvS : v ∈ S
      · rw [dif_pos hvS] at hu
        cases hα : α (e.symm ⟨v, hvS⟩) with
        | none => rw [hα] at hu; exact absurd hu (Finset.notMem_empty u)
        | some B =>
          rw [hα, Finset.mem_insert] at hu
          rcases hu with huw | huB
          · -- Edge w → v: set all others to true!
            rw [huw]
            refine ⟨fun _ => true, ?_⟩
            dsimp only [M, thetaOf]
            rw [dif_pos hvS, dif_pos hvS, hα]
            dsimp only
            have hwt : Function.update (fun _ : Fin m => true) w true w = true := by simp
            have hwf : Function.update (fun _ : Fin m => true) w false w ≠ true := by simp
            have hall : ∀ x ∈ B, Function.update (fun _ : Fin m => true) w false x.1 = true := by
              intro x _
              have hxw : x.1 ≠ w := by
                rcases Finset.mem_union.mp x.2 with hxR | hxP
                · exact fun h => hwNotR (h ▸ hxR)
                · rcases Finset.mem_image.mp hxP with ⟨j, _, hx⟩
                  exact fun h => hwNotS (h ▸ hx ▸ (e j).2)
              simp [Function.update_of_ne hxw]
            rw [if_pos hwt, if_neg hwf, if_pos hall, abs_of_nonneg (by linarith)]; linarith
          · -- Edge u → v for u ∈ liftB B: set w = false and all other nodes to true!
            rcases Finset.mem_image.mp huB with ⟨x₀, hx₀B, hx₀eq⟩
            rw [← hx₀eq]
            refine ⟨fun x => if x = w then false else true, ?_⟩
            dsimp only [M, thetaOf]
            rw [dif_pos hvS, dif_pos hvS, hα]
            dsimp only
            have hx₀w : x₀.1 ≠ w := by
              rcases Finset.mem_union.mp x₀.2 with hxR | hxP
              · exact fun h => hwNotR (h ▸ hxR)
              · rcases Finset.mem_image.mp hxP with ⟨j, _, hx⟩
                exact fun h => hwNotS (h ▸ hx ▸ (e j).2)
            have hwf1 : Function.update (fun x => if x = w then false else true) x₀.1 true w ≠ true := by
              simp [Function.update_of_ne (Ne.symm hx₀w)]
            have hwf0 : Function.update (fun x => if x = w then false else true) x₀.1 false w ≠ true := by
              simp [Function.update_of_ne (Ne.symm hx₀w)]
            have hall1 : ∀ x ∈ B, Function.update (fun z => if z = w then false else true) x₀.1 true x.1 = true := by
              intro x _
              by_cases hxx : x.1 = x₀.1
              · rw [hxx, Function.update_self]
              · have hxw : x.1 ≠ w := by
                  rcases Finset.mem_union.mp x.2 with hxR | hxP
                  · exact fun h => hwNotR (h ▸ hxR)
                  · rcases Finset.mem_image.mp hxP with ⟨j, _, hx⟩
                    exact fun h => hwNotS (h ▸ hx ▸ (e j).2)
                simp [Function.update_of_ne hxx, hxw]
            have hnotall0 : ¬ ∀ x ∈ B, Function.update (fun z => if z = w then false else true) x₀.1 false x.1 = true := by
              intro hall; have := hall x₀ hx₀B; simp at this
            rw [if_neg hwf1, if_pos hall1, if_neg hwf0, if_neg hnotall0, abs_of_neg (by linarith)]; linarith
      · rw [dif_neg hvS] at hu
        by_cases hvy : v = y
        · rw [if_pos hvy, Finset.mem_insert] at hu
          refine ⟨fun _ => true, ?_⟩
          dsimp only [M, thetaOf]
          rw [dif_neg hvS, if_pos hvy, dif_neg hvS, if_pos hvy]
          rcases hu with huw | huS
          · rw [huw]
            have ht : Function.update (fun _ : Fin m => true) w true w = true ∧
                ∀ z ∈ S, Function.update (fun _ : Fin m => true) w true z = true :=
              ⟨by simp, fun z _ => by by_cases hzw : z = w <;> simp [hzw]⟩
            have hf : ¬ (Function.update (fun _ : Fin m => true) w false w = true ∧
                ∀ z ∈ S, Function.update (fun _ : Fin m => true) w false z = true) := by
              rintro ⟨h1, _⟩; simp at h1
            rw [if_pos ht, if_neg hf, abs_of_nonneg (by linarith)]; linarith
          · have ht : Function.update (fun _ : Fin m => true) u true w = true ∧
                ∀ z ∈ S, Function.update (fun _ : Fin m => true) u true z = true :=
              ⟨by by_cases hwu : w = u <;> simp [hwu], fun z _ => by by_cases hzu : z = u <;> simp [hzu]⟩
            have hf : ¬ (Function.update (fun _ : Fin m => true) u false w = true ∧
                ∀ z ∈ S, Function.update (fun _ : Fin m => true) u false z = true) := by
              rintro ⟨_, h2⟩; have := h2 u huS; simp at this
            rw [if_pos ht, if_neg hf, abs_of_nonneg (by linarith)]; linarith
        · rw [if_neg hvy] at hu; exact absurd hu (Finset.notMem_empty u)
    · -- (M5): AncU = univ
      intro v
      by_cases hvOZ : v ∈ s.O ∪ s.Z
      · exact ⟨v, hvOZ, Relation.ReflTransGen.refl⟩
      · have hvH : v ∈ Hhid := Finset.mem_compl.mpr hvOZ
        by_cases hvw : v = w
        · subst hvw
          exact ⟨y, hyOZ, Relation.ReflTransGen.single (by simp [M, paOf, hyNotS])⟩
        · have hvS : v ∈ S := Finset.mem_erase.mpr ⟨hvw, hvH⟩
          exact ⟨y, hyOZ, Relation.ReflTransGen.single (by simp [M, paOf, hyNotS, hvS])⟩
  · -- Distinct α give distinct graphs pa
    intro α₁ α₂ hne hpa
    apply hne
    funext i
    have hidx : ∀ j : Fin S.card, α₁ j = α₂ j := by
      intro j
      have hv := congrFun hpa (e j).1
      dsimp only [M, paOf] at hv
      rw [dif_pos (e j).2, dif_pos (e j).2] at hv
      set k := e.symm ⟨(e j).1, (e j).2⟩
      have hkj : k = j := e.symm_apply_apply j
      have hk_eq : α₁ k = α₂ k := by
        cases h1 : α₁ k <;> cases h2 : α₂ k
        · rfl
        · rw [h1, h2] at hv; exact absurd hv (Finset.insert_ne_empty _ _).symm
        · rw [h1, h2] at hv; exact absurd hv (Finset.insert_ne_empty _ _)
        · rw [h1, h2] at hv
          congr 1
          ext ⟨x, hxA⟩
          have hxw : x ≠ w := by
            rcases Finset.mem_union.mp hxA with hxR | hxP
            · exact fun h => hwNotR (h ▸ hxR)
            · rcases Finset.mem_image.mp hxP with ⟨j', _, hx⟩
              exact fun h => hwNotS (h ▸ hx ▸ (e j').2)
          have hmem := Finset.ext_iff.mp hv x
          simp only [Finset.mem_insert, hxw, false_or, liftB, Finset.mem_image] at hmem
          constructor <;> intro hx
          · rcases hmem.mp ⟨⟨x, hxA⟩, hx, rfl⟩ with ⟨y', hy', hxy⟩
            have : y' = ⟨x, hxA⟩ := Subtype.ext hxy
            exact this ▸ hy'
          · rcases hmem.mpr ⟨⟨x, hxA⟩, hx, rfl⟩ with ⟨y', hy', hxy⟩
            have : y' = ⟨x, hxA⟩ := Subtype.ext hxy
            exact this ▸ hy'
      exact hkj ▸ hk_eq
    exact hidx i
  · -- Identical intervened marginal on C \ S under every profile σ!
    intro α₁ α₂ σ c₀
    by_cases hcw : c₀ w = true
    · -- When c₀ w = true, the two distributions agree POINTWISE on every c agreeing with c₀ outside S!
      apply Finset.sum_congr rfl
      intro c _
      split_ifs with hc
      · unfold Model.probProfile
        apply Finset.prod_congr rfl
        intro v _
        have hth : (M α₁).theta v c = (M α₂).theta v c := by
          dsimp only [M, thetaOf]
          by_cases hvS : v ∈ S
          · rw [dif_pos hvS, dif_pos hvS]
            have hcw' : c w = true := (hc w hwNotS).trans hcw
            cases α₁ (e.symm ⟨v, hvS⟩) <;> cases α₂ (e.symm ⟨v, hvS⟩) <;> simp [hcw']
          · rw [dif_neg hvS, dif_neg hvS]
        rw [hth]
      · rfl
    · -- When c₀ w = false, y's CPT is constant `lam` (independent of S), so S integrates out to 1!
      have hfact : ∀ α,
          (∑ c : Fin m → Bool, if (∀ v ∉ S, c v = c₀ v) then (M α).probProfile σ c else 0) =
          (∏ v ∈ Sᶜ, mechProb (if v = y then lam else 1 / 2) (σ v) (c₀ v)) := by
        intro α
        have hpull : ∀ c : Fin m → Bool, (∀ v ∉ S, c v = c₀ v) →
            (M α).probProfile σ c =
            (∏ v ∈ Sᶜ, mechProb (if v = y then lam else 1 / 2) (σ v) (c₀ v)) *
            (∏ v ∈ S, mechProb ((M α).theta v c) (σ v) (c v)) := by
          intro c hc
          unfold Model.probProfile
          rw [← Finset.prod_mul_prod_compl S, mul_comm]
          congr 1
          apply Finset.prod_congr rfl
          intro v hv
          have hvNotS : v ∉ S := Finset.mem_compl.mp hv
          rw [hc v hvNotS]
          congr 1
          dsimp only [M, thetaOf]
          rw [dif_neg hvNotS]
          by_cases hvy : v = y
          · rw [if_pos hvy, if_pos hvy]
            have hcw' : c w ≠ true := fun h => hcw ((hc w hwNotS).symm.trans h)
            simp [hcw']
          · rw [if_neg hvy, if_neg hvy]
        have hrew :
            (∑ c : Fin m → Bool, if (∀ v ∉ S, c v = c₀ v) then (M α).probProfile σ c else 0) =
            (∏ v ∈ Sᶜ, mechProb (if v = y then lam else 1 / 2) (σ v) (c₀ v)) *
            (∑ c : Fin m → Bool, if (∀ v ∉ S, c v = c₀ v) then
              ∏ v ∈ S, mechProb ((M α).theta v c) (σ v) (c v) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : ∀ v ∉ S, c v = c₀ v
          · rw [if_pos hc, if_pos hc, hpull c hc]
          · rw [if_neg hc, if_neg hc, mul_zero]
        rw [hrew, sum_descendant_closed_eq_one (M α) σ S c₀, mul_one]
      rw [hfact α₁, hfact α₂]
  · -- SameTransform follows immediately from identical marginal on C \ S ⊇ O ∪ Z!
    intro α₁ α₂
    rw [sameTransform_iff_profiles]
    intro O' hO' σ w₀
    -- Group sum over c : Fin m → Bool by restricting outside S (i.e. setting c on S to false).
    have hsum_group : ∀ α,
        deltaProfile s (M α) O' σ w₀ =
        ∑ c₀ ∈ Finset.univ.filter (fun c : Fin m → Bool => ∀ v ∈ S, c v = false),
          (if restrict O' c₀ = w₀ then s.g (restrict s.Z c₀) else 0) *
          (∑ c : Fin m → Bool, if (∀ v ∉ S, c v = c₀ v) then (M α).probProfile σ c else 0) := by
      intro α
      unfold deltaProfile
      -- Partition univ into fibers `{c | ∀ v ∉ S, c v = c₀ v}` indexed by `{c₀ | ∀ v ∈ S, c₀ v = false}`.
      have hpart : (Finset.univ : Finset (Fin m → Bool)) =
          (Finset.univ.filter (fun c₀ : Fin m → Bool => ∀ v ∈ S, c₀ v = false)).biUnion
            (fun c₀ => Finset.univ.filter (fun c : Fin m → Bool => ∀ v ∉ S, c v = c₀ v)) := by
        ext c
        simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
        refine ⟨fun v => if v ∈ S then false else c v, ?_, ?_⟩
        · intro v hv; simp [hv]
        · intro v hv; simp [hv]
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro c₀ _
        conv_rhs => rw [← Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        have hagree : ∀ v ∉ S, c v = c₀ v := (Finset.mem_filter.mp hc).2
        have hresO : restrict O' c = restrict O' c₀ := by
          ext ⟨u, hu⟩
          have huNotS : u ∉ S := fun huS =>
            (Finset.mem_compl.mp (hSsub huS)) (Finset.mem_union_left s.Z (hO' hu))
          exact hagree u huNotS
        have hresZ : restrict s.Z c = restrict s.Z c₀ := by
          ext ⟨u, hu⟩
          have huNotS : u ∉ S := fun huS =>
            (Finset.mem_compl.mp (hSsub huS)) (Finset.mem_union_right s.O hu)
          exact hagree u huNotS
        rw [hresO, hresZ]
        split_ifs <;> ring
      · intro c₁ hc₁ c₂ hc₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c h1 h2
        apply hne
        ext v
        by_cases hvS : v ∈ S
        · exact ((Finset.mem_filter.mp hc₁).2 v hvS).trans ((Finset.mem_filter.mp hc₂).2 v hvS).symm
        · exact ((Finset.mem_filter.mp h1).2 v hvS).symm.trans ((Finset.mem_filter.mp h2).2 v hvS)
    rw [hsum_group α₁, hsum_group α₂]
    apply Finset.sum_congr rfl
    intro c₀ _
    congr 1
    -- Reuse the exact marginal identity we just proved!
    by_cases hcw : c₀ w = true
    · apply Finset.sum_congr rfl
      intro c _
      split_ifs with hc
      · unfold Model.probProfile
        apply Finset.prod_congr rfl
        intro v _
        have hth : (M α₁).theta v c = (M α₂).theta v c := by
          dsimp only [M, thetaOf]
          by_cases hvS : v ∈ S
          · rw [dif_pos hvS, dif_pos hvS]
            have hcw' : c w = true := (hc w hwNotS).trans hcw
            cases α₁ (e.symm ⟨v, hvS⟩) <;> cases α₂ (e.symm ⟨v, hvS⟩) <;> simp [hcw']
          · rw [dif_neg hvS, dif_neg hvS]
        rw [hth]
      · rfl
    · have hfact : ∀ α,
          (∑ c : Fin m → Bool, if (∀ v ∉ S, c v = c₀ v) then (M α).probProfile σ c else 0) =
          (∏ v ∈ Sᶜ, mechProb (if v = y then lam else 1 / 2) (σ v) (c₀ v)) := by
        intro α
        have hpull : ∀ c : Fin m → Bool, (∀ v ∉ S, c v = c₀ v) →
            (M α).probProfile σ c =
            (∏ v ∈ Sᶜ, mechProb (if v = y then lam else 1 / 2) (σ v) (c₀ v)) *
            (∏ v ∈ S, mechProb ((M α).theta v c) (σ v) (c v)) := by
          intro c hc
          unfold Model.probProfile
          rw [← Finset.prod_mul_prod_compl S, mul_comm]
          congr 1
          apply Finset.prod_congr rfl
          intro v hv
          have hvNotS : v ∉ S := Finset.mem_compl.mp hv
          rw [hc v hvNotS]
          congr 1
          dsimp only [M, thetaOf]
          rw [dif_neg hvNotS]
          by_cases hvy : v = y
          · rw [if_pos hvy, if_pos hvy]
            have hcw' : c w ≠ true := fun h => hcw ((hc w hwNotS).symm.trans h)
            simp [hcw']
          · rw [if_neg hvy, if_neg hvy]
        have hrew :
            (∑ c : Fin m → Bool, if (∀ v ∉ S, c v = c₀ v) then (M α).probProfile σ c else 0) =
            (∏ v ∈ Sᶜ, mechProb (if v = y then lam else 1 / 2) (σ v) (c₀ v)) *
            (∑ c : Fin m → Bool, if (∀ v ∉ S, c v = c₀ v) then
              ∏ v ∈ S, mechProb ((M α).theta v c) (σ v) (c v) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : ∀ v ∉ S, c v = c₀ v
          · rw [if_pos hc, if_pos hc, hpull c hc]
          · rw [if_neg hc, if_neg hc, mul_zero]
        rw [hrew, sum_descendant_closed_eq_one (M α) σ S c₀, mul_one]
      rw [hfact α₁, hfact α₂]

/-- Theorem 3a (0–1 Graph-Collision Dichotomy): Whenever a nonempty margin class `M(s, λ)` lies
outside the three positive regimes, there exist two models with DIFFERENT GRAPHS (`M₁.pa ≠ M₂.pa`)
and identical behavioral transforms (`SameTransform s M₁ M₂`). -/
theorem not_identifiable_implies_diff_graph_collision {m : ℕ} (s : Skeleton m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hne : ∃ M : Model m, InMarginClass s lam M)
    (hfail : ¬ ((1 / 3 < lam) ∨ (m = 2 ∧ s.O = ∅ ∧ s.Z.card = 1) ∨ (s.O ∪ s.Z = Finset.univ ∧ NVD s))) :
    ∃ M₁ M₂ : Model m, InMarginClass s lam M₁ ∧ InMarginClass s lam M₂ ∧
      M₁.pa ≠ M₂.pa ∧ SameTransform s M₁ M₂ := by
  rcases (marginClass_nonempty_iff s hlam0 hlam1).mp hne with ⟨hM2, hM3, hM6, _⟩
  push Not at hfail
  rcases hfail with ⟨hlam13, hnotIIa, hnotIIIa⟩
  by_cases hcov : s.O ∪ s.Z = Finset.univ
  · exact collision_regime_IIIb s hlam0 hlam13 hM2 hM3 hM6 hcov (hnotIIIa hcov)
  · -- Non-coverage: s.O ∪ s.Z ≠ univ. Must have m ≥ 3!
    have hm3 : 3 ≤ m := by
      obtain ⟨y, hyZ, hyO⟩ := exists_hidden_Z_of_M3 s hM3
      have hexH : ∃ x : Fin m, x ∉ s.O ∪ s.Z := by
        by_contra hall
        push Not at hall
        apply hcov
        ext v; simp [hall v]
      rcases hexH with ⟨x, hx⟩
      have hxy : x ≠ y := fun h => hx (h ▸ Finset.mem_union_right _ hyZ)
      have hm2 : 2 ≤ m := by
        have hcard : ({x, y} : Finset (Fin m)).card = 2 := Finset.card_pair hxy
        have hle := Finset.card_le_univ ({x, y} : Finset (Fin m))
        rw [hcard, Fintype.card_fin] at hle; exact hle
      by_contra hlt
      have hm_eq : m = 2 := by omega
      -- Since m = 2, {x, y} = univ, x ∉ O ∪ Z, y ∈ Z \ O ⇒ O = ∅ and Z = {y}!
      have huniv : ({x, y} : Finset (Fin m)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hxy, Fintype.card_fin, hm_eq]
      have hO : s.O = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        have hv : v ∈ ({x, y} : Finset (Fin m)) := huniv ▸ Finset.mem_univ v
        rcases Finset.mem_insert.mp hv with rfl | hvy
        · exact fun hxO => hx (Finset.mem_union_left _ hxO)
        · rw [Finset.mem_singleton.mp hvy]; exact hyO
      have hZ : s.Z = {y} := by
        ext v; constructor
        · intro hvZ
          have hv : v ∈ ({x, y} : Finset (Fin m)) := huniv ▸ Finset.mem_univ v
          rcases Finset.mem_insert.mp hv with rfl | hvy
          · exact absurd (Finset.mem_union_right _ hvZ) hx
          · exact hvy
        · intro hv; rw [Finset.mem_singleton.mp hv]; exact hyZ
      exact hnotIIa hm_eq hO (by rw [hZ, Finset.card_singleton])
    rcases superexp_dag_collision_regime_IIb s hlam0 hlam13 hM2 hM3 hM6 hm3 hcov with
      ⟨s_card, r_card, S, Idx, inst, Mfam, hs1, _, _, _, hcard, hMem, hDiff, _, hSame⟩
    have hgt1 : 1 < Fintype.card Idx := by
      rw [hcard]
      have hge2 : 2 ≤ ∏ i : Fin s_card, (1 + 2 ^ (r_card + i.1)) := by
        have h0 : (⟨0, by omega⟩ : Fin s_card) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ _ h0]
        have hfac0 : 2 ≤ 1 + 2 ^ (r_card + 0) := by
          have : 1 ≤ 2 ^ (r_card + 0) := Nat.one_le_two_pow
          omega
        have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin s_card), (1 + 2 ^ (r_card + i.1)) :=
          Finset.one_le_prod' (fun i _ => Nat.le_add_right 1 _)
        nlinarith
      omega
    obtain ⟨α₁, α₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hgt1
    exact ⟨Mfam α₁, Mfam α₂, hMem α₁, hMem α₂, hDiff α₁ α₂ hne, hSame α₁ α₂⟩

/-- Theorem 3b (Complete 5-Regime Global Identifiability Dichotomy — Full Resolution of MAIS-O23):
For EVERY finite skeleton `s` and EVERY `λ ∈ (0, 1/2)` with `M(s, λ)` nonempty,
the behavioral transform `M ↦ Δ_M` is injective on `M(s, λ)` (equivalently, no two distinct models
share an optimal policy family) IF AND ONLY IF `(s, λ)` lies in one of the three exact regimes:
  (I)   λ > 1/3  (empty graph forced);
  (IIa) m = 2, O = ∅, |Z| = 1;
  (IIIa) O ∪ Z = C and (NVD). -/
theorem identifiable_iff_five_regimes {m : ℕ} (s : Skeleton m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hne : ∃ M : Model m, InMarginClass s lam M) :
    (∀ M M' : Model m, InMarginClass s lam M → InMarginClass s lam M' →
      SameTransform s M M' → M = M') ↔
    (1 / 3 < lam) ∨ (m = 2 ∧ s.O = ∅ ∧ s.Z.card = 1) ∨ (s.O ∪ s.Z = Finset.univ ∧ NVD s) := by
  constructor
  · intro hinj
    by_contra hfail
    rcases not_identifiable_implies_diff_graph_collision s hlam0 hlam1 hne hfail with
      ⟨M₁, M₂, hM₁, hM₂, hpa, hT⟩
    exact hpa (congrArg Model.pa (hinj M₁ M₂ hM₁ hM₂ hT))
  · rintro (hI | ⟨hm2, hO, hZ⟩ | ⟨hcov, hNVD⟩) M M' hM hM' hT
    · exact identifiable_regime_I s hlam0 hI hM hM' hT.toHardId
    · exact identifiable_regime_IIa s hlam0 hm2 hO hZ hM hM' hT.toHardId
    · exact identifiable_regime_IIIa s hlam0 hcov hNVD hM hM' hT.toHardId

/-- Theorem 5b (Tightness of `(M4*)`: `(NVD)` alone does NOT suffice without `(M4*)`):
For every `m ≥ 3` and every `λ ∈ (0, 1/3]`, there exists a skeleton `s` satisfying `(NVD)`
(in fact with `O = ∅`, `|Z| = 1`, `g(0) = -1`, `g(1) = 1`) and two models `M₁, M₂ ∈ M(s, λ)`
with `M₁.pa ≠ M₂.pa` and `SameTransform s M₁ M₂`. -/
theorem regime_IIb_NVD_needs_M4Star {m : ℕ} (hm3 : 3 ≤ m) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam13 : lam ≤ 1 / 3) :
    ∃ (s : Skeleton m) (M₁ M₂ : Model m),
      NVD s ∧ InMarginClass s lam M₁ ∧ InMarginClass s lam M₂ ∧
      M₁.pa ≠ M₂.pa ∧ SameTransform s M₁ M₂ := by
  let y₀ : Fin m := ⟨0, by omega⟩
  let s : Skeleton m := {
    O := ∅
    Z := {y₀}
    u := fun d z => if d = z ⟨y₀, Finset.mem_singleton_self y₀⟩ then 1 else 0
    u_range := fun d z => by split_ifs <;> norm_num
  }
  have hg : ∀ z : s.Z → Bool, s.g z = if z ⟨y₀, Finset.mem_singleton_self y₀⟩ then 1 else -1 := by
    intro z; unfold Skeleton.g; dsimp [s]
    cases z ⟨y₀, Finset.mem_singleton_self y₀⟩ <;> simp
  have hM2 : CondM2 s lam := by
    intro z; rw [hg]; split_ifs <;> norm_num <;> linarith
  have hM3 : CondM3 s := by
    intro _
    refine ⟨⟨fun _ => true, fun _ hO => absurd hO (Finset.notMem_empty _), by rw [hg]; norm_num⟩,
            ⟨fun _ => false, fun _ hO => absurd hO (Finset.notMem_empty _), by rw [hg]; norm_num⟩⟩
  have hM6 : CondM6 s lam := by
    intro ⟨u, hu⟩
    have huy : u = y₀ := Finset.mem_singleton.mp hu
    subst huy
    refine ⟨fun _ => false, ?_⟩
    rw [hg, hg]; simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
    norm_num; linarith
  have hNVD : NVD s := by
    intro ⟨u, hu⟩ _ z
    have huy : u = y₀ := Finset.mem_singleton.mp hu
    subst huy
    rw [hg, hg]; simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]; norm_num
  have hnotcov : s.O ∪ s.Z ≠ Finset.univ := by
    intro heq
    have hcard := congrArg Finset.card heq
    simp only [s, Finset.empty_union, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hne : ∃ M : Model m, InMarginClass s lam M :=
    (marginClass_nonempty_iff s hlam0 (by linarith)).mpr ⟨hM2, hM3, hM6, Or.inl hlam13⟩
  have hfail : ¬ ((1 / 3 < lam) ∨ (m = 2 ∧ s.O = ∅ ∧ s.Z.card = 1) ∨ (s.O ∪ s.Z = Finset.univ ∧ NVD s)) := by
    rintro (h1 | ⟨hm2, _, _⟩ | ⟨hcov, _⟩)
    · linarith
    · omega
    · exact hnotcov hcov
  rcases not_identifiable_implies_diff_graph_collision s hlam0 (by linarith) hne hfail with
    ⟨M₁, M₂, hM₁, hM₂, hpa, hT⟩
  exact ⟨s, M₁, M₂, hNVD, hM₁, hM₂, hpa, hT⟩

end MAIS_O23

/-! ## Section 6: Axiom Audit -/

#print axioms MAIS_O23.transform_policy_equiv
#print axioms MAIS_O23.marginClass_nonempty_iff
#print axioms MAIS_O23.identifiable_iff_five_regimes
#print axioms MAIS_O23.not_identifiable_implies_diff_graph_collision
#print axioms MAIS_O23.three_dag_collision_all_lambda
#print axioms MAIS_O23.superexp_dag_collision_regime_IIb
#print axioms MAIS_O23.repair_M4Star_NVD_identifiable
#print axioms MAIS_O23.single_hidden_implies_IIIa
#print axioms MAIS_O23.parity_M4Star_needs_NVD
#print axioms MAIS_O23.regime_IIb_NVD_needs_M4Star
