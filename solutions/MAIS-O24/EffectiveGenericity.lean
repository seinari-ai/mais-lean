import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# MAIS-O24: Explicit Polynomial Margins Replacing Generic Causal Identifiability

Machine-checked formalization of all core results:

1. **Core Model (`EffectiveGenericity.Core`)**:
   Binary causal influence diagrams, local-intervention profiles, factorized
   interventional distributions (with exact normalization `∑ c, prob M σ c = 1`),
   observation-masked behavioral transforms `Δ_M`, margin class `(M1)–(M6)`,
   policy regret, and identified sets `I_δ(M)`.

2. **Theorem 1, Part I (`EffectiveGenericity.Impossibility`)**:
   Exact impossibility of literal Problem 4.2 for *every* diagram shape
   `(C, O, Z)` with `|Z \ O| ≥ 2` and *every* margin `λ ∈ (0, 1/3)`, for
   *arbitrary* finite lists of continuous functions (not merely polynomials) and
   *arbitrary* vanishing exclusion rates `ψ(μ) → 0`, using only same-graph
   identifiability `(a)` and the utility-uniform exclusion bound `(c)` in the
   non-circular `μ`-then-`u` quantifier order.

3. **Theorem 1, Part II & Theorem 2 (`EffectiveGenericity.PositiveResolution`)**:
   - Exact regret-to-transform bridge `‖Δ_M - Δ_{M'}‖_∞ ≤ (6/λ) δ`.
   - Exact Markov-chain affine propagation and one-sided quotient stability.
   - Layer-by-layer global graph and parameter identification and Lipschitz
     modulus `e(M; M') ≤ (24 / (λ · min(λ, μ) · μ^{d_G})) δ ≤ (K/(λμ))^{m+1} δ`
     using the explicit degree-1 polynomial list `Q^G = E^G ∪ D^{O,Z}`
     (with `D^{O,Z}` empty when `|Z \ O| ≤ 1`, solving literal Problem 4.2 in
     that regime, and solving the repaired problem for *every* diagram shape).
   - Exact sparse-size bounds (`|Q^G| ≤ (m/2) S ≤ S^2`) and Lebesgue measure
     bounds (`≤ m K(G) μ ≤ S^2 μ` on `θ`-slices, `≤ m S μ ≤ S^2 μ` jointly).
   - Sharpness of `λ < 1/3`: for `λ ∈ (1/3, 1/2)`, every model in `M(s, λ)` is
     edgeless and unconditionally identifiable.

4. **Theorem 3 (`EffectiveGenericity.ChainLowerBound`)**:
   Unavoidable depth dependence on the `m`-chain: explicit volume bound `≥ 1/12`,
   exact product expectation `3^{-(m-1)}`, Markov lower bound `≥ 1/24`, exact
   chain sensitivity `2 (∏ |α_i|) ε`, and explicit exponent lower bound
   `(m - 1) log 3 - log 24 ≤ a log(24 m^2) + (a/b) log 48 + (a^2/b) log(2m + 1)`.
-/

open scoped BigOperators
open MeasureTheory Set

noncomputable section

namespace EffectiveGenericity

/-! ## Part 1: Causal Influence Diagrams and Behavioral Transforms -/

/-- The four local interventions on a binary variable. -/
inductive LocalOp where
  | id
  | zero
  | one
  | flip
  deriving DecidableEq

/-- Action of a local intervention on `P(V = 1)`. -/
def applyOp : LocalOp → ℝ → ℝ
  | .id, p => p
  | .zero, _ => 0
  | .one, _ => 1
  | .flip, p => 1 - p

lemma applyOp_mem_Icc (op : LocalOp) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    applyOp op p ∈ Icc (0 : ℝ) 1 := by
  cases op with
  | id => exact hp
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | one => exact ⟨zero_le_one, le_rfl⟩
  | flip => exact ⟨by simp [applyOp]; linarith [hp.2], by simp [applyOp]; linarith [hp.1]⟩

/-- A deterministic local-intervention profile on `m` binary chance variables. -/
abbrev Profile (m : ℕ) := Fin m → LocalOp

/-- A binary state assignment on `m` chance variables. -/
abbrev State (m : ℕ) := Fin m → Bool

/-- A directed acyclic graph on `Fin m`, certified by a topological ordering. -/
structure DAG (m : ℕ) where
  pa : Fin m → Finset (Fin m)
  ord : Fin m → ℕ
  acyclic : ∀ {u v : Fin m}, u ∈ pa v → ord u < ord v

/-- Number of free CPT entries `K(G) = ∑_v 2^{|Pa_G(v)|}`. -/
def DAG.paramCount {m : ℕ} (G : DAG m) : ℕ :=
  ∑ v : Fin m, 2 ^ (G.pa v).card

/-- A causal Bayesian network on `m` binary chance variables. -/
structure CBN (m : ℕ) extends DAG m where
  cpt : ∀ v : Fin m, (pa v → Bool) → ℝ
  cpt_mem : ∀ v a, cpt v a ∈ Icc (0 : ℝ) 1

/-- Restrict a full state `c : Fin m → Bool` to a vertex subset `S`. -/
def restrictState {m : ℕ} (S : Finset (Fin m)) (c : State m) : S → Bool :=
  fun u => c u.1

/-- Local probability of `V = b` given `P(V = 1) = p`. -/
def bernoulliProb (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

lemma bernoulliProb_nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ bernoulliProb p b := by
  cases b <;> simp [bernoulliProb] <;> linarith [hp.1, hp.2]

lemma bernoulliProb_sum (p : ℝ) :
    bernoulliProb p false + bernoulliProb p true = 1 := by
  simp [bernoulliProb]

/-- Single-vertex factor in `P_M(c; σ)`. -/
def vertexFactor {m : ℕ} (M : CBN m) (σ : Profile m) (c : State m) (v : Fin m) : ℝ :=
  bernoulliProb (applyOp (σ v) (M.cpt v (restrictState (M.pa v) c))) (c v)

/-- Factorized interventional joint probability `P_M(c; σ)`. -/
def prob {m : ℕ} (M : CBN m) (σ : Profile m) (c : State m) : ℝ :=
  ∏ v : Fin m, vertexFactor M σ c v

lemma vertexFactor_nonneg {m : ℕ} (M : CBN m) (σ : Profile m) (c : State m) (v : Fin m) :
    0 ≤ vertexFactor M σ c v :=
  bernoulliProb_nonneg (applyOp_mem_Icc (σ v) (M.cpt_mem v _)) (c v)

lemma prob_nonneg {m : ℕ} (M : CBN m) (σ : Profile m) (c : State m) :
    0 ≤ prob M σ c :=
  Finset.prod_nonneg fun v _ => vertexFactor_nonneg M σ c v

/-- Two states agree on a subset `S`. -/
def agreesOn {m : ℕ} (S : Finset (Fin m)) (c w : State m) : Prop :=
  ∀ u ∈ S, c u = w u

instance {m : ℕ} (S : Finset (Fin m)) (c w : State m) : Decidable (agreesOn S c w) :=
  inferInstanceAs (Decidable (∀ u ∈ S, c u = w u))

/-- Exact normalization `∑ c, P_M(c; σ) = 1` for every acyclic causal Bayesian network. -/
lemma sum_prob_eq_one_aux {m : ℕ} (M : CBN m) (σ : Profile m) :
    ∀ (S : Finset (Fin m)),
      (∀ v ∈ S, M.pa v ⊆ S) →
      ∀ (base : State m),
        (∑ c : State m with agreesOn Sᶜ c base,
          ∏ v ∈ S, vertexFactor M σ c v) = 1 := by
  intro S
  induction hcard : S.card generalizing S with
  | zero =>
    intro _ base
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hunique : (Finset.univ.filter (fun c : State m => agreesOn (∅ : Finset (Fin m))ᶜ c base))
        = {base} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, agreesOn,
        Finset.compl_empty, Finset.mem_univ, forall_true_left, funext_iff]
    rw [hunique, Finset.card_singleton, Nat.cast_one]
  | succ k ih =>
    intro hclosed base
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨vmax, hvmax_mem, hvmax_top⟩ :=
      Finset.exists_max_image S M.ord hne
    let S' := S.erase vmax
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hvmax_mem, hcard]; omega
    have hvmax_not_pa : ∀ v ∈ S', vmax ∉ M.pa v := by
      intro v hv hmem
      have hlt : M.ord vmax < M.ord v := M.acyclic hmem
      have hle : M.ord v ≤ M.ord vmax := hvmax_top v (Finset.mem_of_mem_erase hv)
      omega
    have hS'_closed : ∀ v ∈ S', M.pa v ⊆ S' := by
      intro v hv u hu
      have huS : u ∈ S := hclosed v (Finset.mem_of_mem_erase hv) hu
      refine Finset.mem_erase.mpr ⟨?_, huS⟩
      rintro rfl
      exact hvmax_not_pa v hv hu
    have hS_eq : S = insert vmax S' := (Finset.insert_erase hvmax_mem).symm
    have hvmax_not_S' : vmax ∉ S' := Finset.notMem_erase vmax S
    -- Split the sum over `c` agreeing with `base` on `Sᶜ` into `c vmax = false` and `c vmax = true`
    have hsplit :
        (∑ c : State m with agreesOn Sᶜ c base, ∏ v ∈ S, vertexFactor M σ c v) =
        (∑ c : State m with agreesOn S'ᶜ c (Function.update base vmax false),
          ∏ v ∈ S, vertexFactor M σ c v) +
        (∑ c : State m with agreesOn S'ᶜ c (Function.update base vmax true),
          ∏ v ∈ S, vertexFactor M σ c v) := by
      rw [← Finset.sum_union]
      · congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h
          cases hc : c vmax
          · left
            intro u hu
            by_cases huv : u = vmax
            · rw [huv]; simp [hc]
            · rw [Function.update_of_ne huv]
              apply h
              simp only [Finset.mem_compl, S', Finset.mem_erase, not_and] at hu ⊢
              exact fun hmem => hu huv hmem
          · right
            intro u hu
            by_cases huv : u = vmax
            · rw [huv]; simp [hc]
            · rw [Function.update_of_ne huv]
              apply h
              simp only [Finset.mem_compl, S', Finset.mem_erase, not_and] at hu ⊢
              exact fun hmem => hu huv hmem
        · rintro (h | h) u hu
          · have hu_ne : u ≠ vmax := by
              rintro rfl; exact (Finset.mem_compl.mp hu) hvmax_mem
            have hu' : u ∈ S'ᶜ := by
              simp only [Finset.mem_compl, S', Finset.mem_erase]
              exact fun h' => (Finset.mem_compl.mp hu) h'.2
            simpa [Function.update_of_ne hu_ne] using h u hu'
          · have hu_ne : u ≠ vmax := by
              rintro rfl; exact (Finset.mem_compl.mp hu) hvmax_mem
            have hu' : u ∈ S'ᶜ := by
              simp only [Finset.mem_compl, S', Finset.mem_erase]
              exact fun h' => (Finset.mem_compl.mp hu) h'.2
            simpa [Function.update_of_ne hu_ne] using h u hu'
      · rw [Finset.disjoint_left]
        intro c hc1 hc2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        have hmem : vmax ∈ S'ᶜ := Finset.mem_compl.mpr hvmax_not_S'
        have h1 := hc1 vmax hmem
        have h2 := hc2 vmax hmem
        simp at h1 h2
        rw [h1] at h2
        exact Bool.false_ne_true h2
    rw [hsplit]
    -- Re-index the second sum via `Function.update c vmax true` to pair with the first sum
    have hpair :
        (∑ c : State m with agreesOn S'ᶜ c (Function.update base vmax true),
          ∏ v ∈ S, vertexFactor M σ c v) =
        (∑ c : State m with agreesOn S'ᶜ c (Function.update base vmax false),
          vertexFactor M σ (Function.update c vmax true) vmax *
            ∏ v ∈ S', vertexFactor M σ c v) := by
      refine Finset.sum_bij (fun c _ => Function.update c vmax false) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        intro u hu
        by_cases huv : u = vmax
        · subst huv; simp
        · rw [Function.update_of_ne huv, Function.update_of_ne huv]
          simpa [Function.update_of_ne huv] using hc u hu
      · intro c1 hc1 c2 hc2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        funext u
        by_cases huv : u = vmax
        · rw [huv]
          have hmem : vmax ∈ S'ᶜ := Finset.mem_compl.mpr hvmax_not_S'
          have h1 := hc1 vmax hmem; have h2 := hc2 vmax hmem
          simp at h1 h2; rw [h1, h2]
        · have := congr_fun heq u
          simpa [Function.update_of_ne huv] using this
      · intro c hc
        refine ⟨Function.update c vmax true, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          intro u hu
          by_cases huv : u = vmax
          · rw [huv]; simp
          · rw [Function.update_of_ne huv, Function.update_of_ne huv]
            simpa [Function.update_of_ne huv] using hc u hu
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          funext u
          by_cases huv : u = vmax
          · rw [huv]
            have hmem : vmax ∈ S'ᶜ := Finset.mem_compl.mpr hvmax_not_S'
            have h1 := hc vmax hmem; simp at h1; simp [h1]
          · simp [Function.update_of_ne huv]
      · intro c hc
        rw [hS_eq, Finset.prod_insert hvmax_not_S']
        have hc_true : c vmax = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          have hmem : vmax ∈ S'ᶜ := Finset.mem_compl.mpr hvmax_not_S'
          simpa using hc vmax hmem
        have hupd : Function.update (Function.update c vmax false) vmax true = c := by
          funext u
          by_cases huv : u = vmax
          · subst huv; simp [hc_true]
          · simp [Function.update_of_ne huv]
        rw [hupd]
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hne_v : v ≠ vmax := (Finset.mem_erase.mp hv).1
        simp only [vertexFactor, Function.update_of_ne hne_v]
        congr 3
        funext ⟨u, hu⟩
        have hu_ne : u ≠ vmax := by
          rintro rfl; exact hvmax_not_pa v hv hu
        simp [restrictState, Function.update_of_ne hu_ne]
    rw [hpair]
    have hfirst :
        (∑ c : State m with agreesOn S'ᶜ c (Function.update base vmax false),
          ∏ v ∈ S, vertexFactor M σ c v) =
        (∑ c : State m with agreesOn S'ᶜ c (Function.update base vmax false),
          vertexFactor M σ c vmax * ∏ v ∈ S', vertexFactor M σ c v) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hS_eq, Finset.prod_insert hvmax_not_S']
    rw [hfirst, ← Finset.sum_add_distrib]
    have hcollapse :
        (∑ c : State m with agreesOn S'ᶜ c (Function.update base vmax false),
          (vertexFactor M σ c vmax * ∏ v ∈ S', vertexFactor M σ c v +
           vertexFactor M σ (Function.update c vmax true) vmax * ∏ v ∈ S', vertexFactor M σ c v)) =
        (∑ c : State m with agreesOn S'ᶜ c (Function.update base vmax false),
          ∏ v ∈ S', vertexFactor M σ c v) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hc_false : c vmax = false := by
        have hmem : vmax ∈ S'ᶜ := Finset.mem_compl.mpr hvmax_not_S'
        simpa using hc vmax hmem
      have hpa_eq : restrictState (M.pa vmax) (Function.update c vmax true) =
          restrictState (M.pa vmax) c := by
        funext ⟨u, hu⟩
        have hu_ne : u ≠ vmax := by
          rintro rfl; exact lt_irrefl _ (M.acyclic hu)
        simp [restrictState, Function.update_of_ne hu_ne]
      rw [← add_mul]
      have hsum1 : vertexFactor M σ c vmax +
          vertexFactor M σ (Function.update c vmax true) vmax = 1 := by
        simp only [vertexFactor, hc_false, Function.update_self, hpa_eq]
        exact bernoulliProb_sum _
      rw [hsum1, one_mul]
    rw [hcollapse]
    exact ih S' hS'_card hS'_closed (Function.update base vmax false)

theorem sum_prob_eq_one {m : ℕ} (M : CBN m) (σ : Profile m) :
    ∑ c : State m, prob M σ c = 1 := by
  have h := sum_prob_eq_one_aux M σ Finset.univ (fun _ _ _ _ => Finset.mem_univ _) (fun _ => false)
  simpa [prob, agreesOn] using h

/-- The behavioral transform `Δ_M^{O'}(σ, w) = ∑_{c : c|_{O'} = w|_{O'}} P_M(c; σ) g(c)`. -/
def delta {m : ℕ} (M : CBN m) (g : State m → ℝ)
    (O' : Finset (Fin m)) (σ : Profile m) (w : State m) : ℝ :=
  ∑ c : State m with agreesOn O' c w, prob M σ c * g c

/-- Utility gap `g(c) = u(1, c) - u(0, c)` (depends only on `c|_Z` when `u` is a `Z`-utility). -/
def gap {m : ℕ} (u : Bool → State m → ℝ) (c : State m) : ℝ :=
  u true c - u false c

/-- A utility `u` depends only on coordinates in `Z` and takes values in `[0, 1]`. -/
structure UtilityOn {m : ℕ} (Z : Finset (Fin m)) where
  val : Bool → State m → ℝ
  mem_Icc : ∀ d c, val d c ∈ Icc (0 : ℝ) 1
  depends_on_Z : ∀ d c₁ c₂, agreesOn Z c₁ c₂ → val d c₁ = val d c₂

/-- Margin condition (M1): every CPT entry lies in `[λ, 1 - λ]`. -/
def SatisfiesM1 {m : ℕ} (M : CBN m) (lam : ℝ) : Prop :=
  ∀ v a, M.cpt v a ∈ Icc lam (1 - lam)

/-- Margin condition (M2): `|g(c)| ≥ λ` everywhere. -/
def SatisfiesM2 {m : ℕ} (g : State m → ℝ) (lam : ℝ) : Prop :=
  ∀ c : State m, lam ≤ |g c|

/-- Margin condition (M3): `g` takes both signs on every `O`-compatible slice. -/
def SatisfiesM3 {m : ℕ} (O : Finset (Fin m)) (g : State m → ℝ) : Prop :=
  ∀ w : State m, (∃ c, agreesOn O c w ∧ 0 < g c) ∧ (∃ c, agreesOn O c w ∧ g c < 0)

/-- Margin condition (M4): every edge `u → v` has strength at least `λ`. -/
def SatisfiesM4 {m : ℕ} (M : CBN m) (lam : ℝ) : Prop :=
  ∀ v : Fin m, ∀ u (hu : u ∈ M.pa v),
    ∃ a : M.pa v → Bool,
      lam ≤ |M.cpt v (Function.update a ⟨u, hu⟩ true) -
             M.cpt v (Function.update a ⟨u, hu⟩ false)|

/-- Reachability by a directed path in `G`. -/
inductive Reaches {m : ℕ} (G : DAG m) : Fin m → Fin m → Prop
  | refl (v : Fin m) : Reaches G v v
  | step {u v w : Fin m} : u ∈ G.pa v → Reaches G v w → Reaches G u w

/-- Margin condition (M5): every vertex reaches `O ∪ Z`, and `O ⊂neq C`. -/
def SatisfiesM5 {m : ℕ} (O Z : Finset (Fin m)) (G : DAG m) : Prop :=
  (∀ v : Fin m, ∃ t ∈ O ∪ Z, Reaches G v t) ∧ (∃ v : Fin m, v ∉ O)

/-- Margin condition (M6): `g` is sensitive to every utility parent `z ∈ Z`. -/
def SatisfiesM6 {m : ℕ} (Z : Finset (Fin m)) (g : State m → ℝ) (lam : ℝ) : Prop :=
  ∀ z ∈ Z, ∃ c : State m, lam ≤ |g (Function.update c z true) - g (Function.update c z false)|

/-- Complete margin class `M(s, λ)`. -/
structure InMarginClass {m : ℕ} (O Z : Finset (Fin m)) (g : State m → ℝ)
    (lam : ℝ) (M : CBN m) : Prop where
  m1 : SatisfiesM1 M lam
  m2 : SatisfiesM2 g lam
  m3 : SatisfiesM3 O g
  m4 : SatisfiesM4 M lam
  m5 : SatisfiesM5 O Z M.toDAG
  m6 : SatisfiesM6 Z g lam

/-- Regret of a stochastic policy `π : State m → ℝ` (measurable on `O'`) for a
    mixture `σ = ∑ j, p_j σ_j` is determined linearly by `Δ_M^{O'}`.
    We define the regret for a binary mixture `(1 - q) σ₁ + q σ₂` directly via
    the exact decomposition of MAIS-A2 Eq. (1). -/
def mixDelta {m : ℕ} (M : CBN m) (g : State m → ℝ) (O' : Finset (Fin m))
    (q : ℝ) (σ₁ σ₂ : Profile m) (w : State m) : ℝ :=
  (1 - q) * delta M g O' σ₁ w + q * delta M g O' σ₂ w

/-- Pointwise regret contribution at observation slice `w` for action probability `π_w ∈ [0, 1]`. -/
def sliceRegret (Δ π_w : ℝ) : ℝ :=
  max Δ 0 - π_w * Δ

lemma sliceRegret_nonneg {Δ π_w : ℝ} (hπ : π_w ∈ Icc (0 : ℝ) 1) :
    0 ≤ sliceRegret Δ π_w := by
  unfold sliceRegret
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · rw [max_eq_right hΔ]
    nlinarith [hπ.1]
  · rw [max_eq_left (le_of_lt hΔ)]
    nlinarith [hπ.2]

/-- Two models share a `δ`-optimal policy family on all two-profile mixtures and masks
    (a necessary condition for `M' ∈ I_δ(M)`). -/
def ShareDeltaOptimalPolicy {m : ℕ} (O : Finset (Fin m)) (g : State m → ℝ)
    (δ : ℝ) (M M' : CBN m) : Prop :=
  ∀ (O' : Finset (Fin m)), O' ⊆ O →
    ∀ (q : ℝ), q ∈ Icc (0 : ℝ) 1 →
      ∀ (σ₁ σ₂ : Profile m) (w : State m),
        ∃ π_w ∈ Icc (0 : ℝ) 1,
          sliceRegret (mixDelta M g O' q σ₁ σ₂ w) π_w ≤ δ ∧
          sliceRegret (mixDelta M' g O' q σ₁ σ₂ w) π_w ≤ δ

/-! ## Part 2: Theorem 1 (Part I) — Exact Impossibility for All Shapes with `|Z \ O| ≥ 2` -/

namespace Impossibility

/-- Parity sign `(-1)^{∑_{u ∈ S} c_u}` on a finset `S`. -/
def paritySign {m : ℕ} (S : Finset (Fin m)) (c : State m) : ℝ :=
  if (S.filter (fun u => c u = true)).card % 2 = 0 then 1 else -1

lemma paritySign_abs {m : ℕ} (S : Finset (Fin m)) (c : State m) :
    |paritySign S c| = 1 := by
  unfold paritySign; split_ifs <;> norm_num

lemma paritySign_ne_zero {m : ℕ} (S : Finset (Fin m)) (c : State m) :
    paritySign S c ≠ 0 := by
  unfold paritySign; split_ifs <;> norm_num

lemma paritySign_agrees {m : ℕ} (S : Finset (Fin m)) {c₁ c₂ : State m}
    (h : agreesOn S c₁ c₂) : paritySign S c₁ = paritySign S c₂ := by
  unfold paritySign
  have hf : S.filter (fun u => c₁ u = true) = S.filter (fun u => c₂ u = true) := by
    ext u
    simp only [Finset.mem_filter]
    exact and_congr_right fun hu => by rw [h u hu]
  rw [hf]

lemma paritySign_flip {m : ℕ} (S : Finset (Fin m)) (c : State m) {z : Fin m} (hz : z ∈ S) :
    paritySign S (Function.update c z true) = - paritySign S (Function.update c z false) := by
  let S1 := S.filter (fun u => Function.update c z true u = true)
  let S0 := S.filter (fun u => Function.update c z false u = true)
  have hnot : z ∉ S0 := by simp [S0]
  have hins : S1 = insert z S0 := by
    ext u
    simp only [S1, S0, Finset.mem_filter, Finset.mem_insert]
    by_cases huz : u = z
    · subst huz; simp [hz]
    · simp [huz]
  have hcard : S1.card = S0.card + 1 := by rw [hins, Finset.card_insert_of_notMem hnot]
  unfold paritySign
  change (if S1.card % 2 = 0 then (1 : ℝ) else -1) =
         -(if S0.card % 2 = 0 then (1 : ℝ) else -1)
  rw [hcard]
  by_cases h0 : S0.card % 2 = 0
  · have h1 : (S0.card + 1) % 2 ≠ 0 := by omega
    simp [h0, h1]
  · have h1 : (S0.card + 1) % 2 = 0 := by omega
    simp [h0, h1]

/-- The adversarial interior utility gap `g₀(c) = (-1)^{parity(c_{Z \ {x,y}})} (1/2 - 1_{c_x=1 ∧ c_y=1})`. -/
def g0 {m : ℕ} (Z : Finset (Fin m)) (x y : Fin m) (c : State m) : ℝ :=
  paritySign ((Z.erase x).erase y) c * (if c x = true ∧ c y = true then -(1 / 2 : ℝ) else 1 / 2)

/-- The interior utility function `u₀(d, c) ∈ {1/4, 3/4} ⊂ (0, 1)` realizing `g₀`. -/
def u0Val {m : ℕ} (Z : Finset (Fin m)) (x y : Fin m) (d : Bool) (c : State m) : ℝ :=
  if d then (1 + g0 Z x y c) / 2 else (1 - g0 Z x y c) / 2

lemma g0_abs {m : ℕ} (Z : Finset (Fin m)) (x y : Fin m) (c : State m) :
    |g0 Z x y c| = 1 / 2 := by
  unfold g0
  rw [abs_mul, paritySign_abs, one_mul]
  split_ifs <;> norm_num

lemma u0Val_mem_interior {m : ℕ} (Z : Finset (Fin m)) (x y : Fin m) (d : Bool) (c : State m) :
    u0Val Z x y d c ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h := abs_le.mp (le_of_eq (g0_abs Z x y c))
  cases d <;> simp only [u0Val, ↓reduceIte, Bool.false_eq_true, mem_Icc] <;>
    constructor <;> linarith [h.1, h.2]

lemma u0Val_gap {m : ℕ} (Z : Finset (Fin m)) (x y : Fin m) (c : State m) :
    gap (u0Val Z x y) c = g0 Z x y c := by
  unfold gap u0Val; simp; ring

lemma g0_satisfies_M2 {m : ℕ} (Z : Finset (Fin m)) (x y : Fin m)
    {lam : ℝ} (hlam : lam < 1 / 2) :
    SatisfiesM2 (g0 Z x y) lam := by
  intro c; rw [g0_abs]; linarith

lemma g0_satisfies_M3 {m : ℕ} (O Z : Finset (Fin m)) {x y : Fin m}
    (hxO : x ∉ O) (hyO : y ∉ O) :
    SatisfiesM3 O (g0 Z x y) := by
  intro w
  let c00 := Function.update (Function.update w x false) y false
  let c11 := Function.update (Function.update w x true) y true
  have h00_O : agreesOn O c00 w := by
    intro u hu
    have hux : u ≠ x := fun h => hxO (h ▸ hu)
    have huy : u ≠ y := fun h => hyO (h ▸ hu)
    simp [c00, Function.update_of_ne huy, Function.update_of_ne hux]
  have h11_O : agreesOn O c11 w := by
    intro u hu
    have hux : u ≠ x := fun h => hxO (h ▸ hu)
    have huy : u ≠ y := fun h => hyO (h ▸ hu)
    simp [c11, Function.update_of_ne huy, Function.update_of_ne hux]
  have hpar : paritySign ((Z.erase x).erase y) c00 = paritySign ((Z.erase x).erase y) c11 := by
    apply paritySign_agrees
    intro u hu
    have huy : u ≠ y := (Finset.mem_erase.mp hu).1
    have hux : u ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    simp [c00, c11, Function.update_of_ne huy, Function.update_of_ne hux]
  have hg00 : g0 Z x y c00 = paritySign ((Z.erase x).erase y) c00 * (1 / 2) := by
    unfold g0
    have hy0 : c00 y = false := by simp [c00]
    simp [hy0]
  have hg11 : g0 Z x y c11 = paritySign ((Z.erase x).erase y) c00 * (-(1 / 2)) := by
    unfold g0
    rw [← hpar]
    have hy1 : c11 y = true := by simp [c11]
    have hx1 : c11 x = true := by
      by_cases hxy : x = y
      · subst hxy; exact hy1
      · simp [c11, Function.update_of_ne hxy]
    simp [hx1, hy1]
  have hp_cases : paritySign ((Z.erase x).erase y) c00 = 1 ∨
      paritySign ((Z.erase x).erase y) c00 = -1 := by
    unfold paritySign; split_ifs <;> simp
  rcases hp_cases with hp | hp
  · exact ⟨⟨c00, h00_O, by rw [hg00, hp]; norm_num⟩,
           ⟨c11, h11_O, by rw [hg11, hp]; norm_num⟩⟩
  · exact ⟨⟨c11, h11_O, by rw [hg11, hp]; norm_num⟩,
           ⟨c00, h00_O, by rw [hg00, hp]; norm_num⟩⟩

lemma g0_satisfies_M6 {m : ℕ} (Z : Finset (Fin m)) {x y : Fin m}
    (hxy : x ≠ y) {lam : ℝ} (hlam : lam < 1 / 2) :
    SatisfiesM6 Z (g0 Z x y) lam := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx
    refine ⟨fun _ => true, ?_⟩
    have hpar : paritySign ((Z.erase z).erase y) (Function.update (fun _ => true) z true) =
        paritySign ((Z.erase z).erase y) (Function.update (fun _ => true) z false) := by
      apply paritySign_agrees
      intro u hu
      have huz : u ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      simp [Function.update_of_ne huz]
    unfold g0
    rw [hpar]
    have hy_ne : y ≠ z := hxy.symm
    simp only [Function.update_self, Function.update_of_ne hy_ne, true_and, false_and, ↓reduceIte,
      Bool.false_eq_true]
    rw [← mul_sub, abs_mul, paritySign_abs, one_mul]
    norm_num; linarith
  · by_cases hzy : z = y
    · subst hzy
      refine ⟨fun _ => true, ?_⟩
      have hpar : paritySign ((Z.erase x).erase z) (Function.update (fun _ => true) z true) =
          paritySign ((Z.erase x).erase z) (Function.update (fun _ => true) z false) := by
        apply paritySign_agrees
        intro u hu
        have huz : u ≠ z := (Finset.mem_erase.mp hu).1
        simp [Function.update_of_ne huz]
      unfold g0
      rw [hpar]
      simp only [Function.update_self, Function.update_of_ne hxy, and_true, and_false, ↓reduceIte,
        Bool.false_eq_true]
      rw [← mul_sub, abs_mul, paritySign_abs, one_mul]
      norm_num; linarith
    · refine ⟨fun _ => false, ?_⟩
      have hzS : z ∈ (Z.erase x).erase y :=
        Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
      unfold g0
      have hflip := paritySign_flip ((Z.erase x).erase y) (fun _ => false) hzS
      have hne_x : x ≠ z := Ne.symm hzx
      have hne_y : y ≠ z := Ne.symm hzy
      simp only [Function.update_of_ne hne_x, Function.update_of_ne hne_y, false_and, ↓reduceIte,
        Bool.false_eq_true]
      rw [hflip]
      have : -paritySign ((Z.erase x).erase y) (Function.update (fun _ => false) z false) *
          (1 / 2 : ℝ) -
          paritySign ((Z.erase x).erase y) (Function.update (fun _ => false) z false) *
          (1 / 2) =
          -paritySign ((Z.erase x).erase y) (Function.update (fun _ => false) z false) := by ring
      rw [this, abs_neg, paritySign_abs]
      linarith

/-- The witness DAG `G₀`: edge `x → y`, plus edges `r → x` for every `r ∉ O ∪ Z`. -/
def witnessDAG {m : ℕ} (O Z : Finset (Fin m)) (x y : Fin m)
    (hxy : x ≠ y) (hxZ : x ∈ Z) (hyZ : y ∈ Z) : DAG m where
  pa v :=
    if v = y then {x}
    else if v = x then (O ∪ Z)ᶜ
    else ∅
  ord v :=
    if v = y then 2
    else if v = x then 1
    else 0
  acyclic := by
    intro u v huv
    by_cases hvy : v = y
    · subst hvy
      simp only [↓reduceIte, Finset.mem_singleton] at huv
      subst huv
      simp [hxy]
    · by_cases hvx : v = x
      · rw [hvx] at huv ⊢
        simp only [hxy, ↓reduceIte, Finset.mem_compl, Finset.mem_union, not_or] at huv
        have huy : u ≠ y := fun h => huv.2 (h ▸ hyZ)
        have hux : u ≠ x := fun h => huv.2 (h ▸ hxZ)
        simp [hxy, huy, hux]
      · simp [hvy, hvx] at huv

lemma witnessDAG_satisfies_M5 {m : ℕ} (O Z : Finset (Fin m)) {x y : Fin m}
    (hxy : x ≠ y) (hxZ : x ∈ Z) (hyZ : y ∈ Z) (hxO : x ∉ O) :
    SatisfiesM5 O Z (witnessDAG O Z x y hxy hxZ hyZ) := by
  refine ⟨?_, ⟨x, hxO⟩⟩
  intro v
  by_cases hv : v ∈ O ∪ Z
  · exact ⟨v, hv, Reaches.refl v⟩
  · refine ⟨x, Finset.mem_union_right O hxZ, Reaches.step ?_ (Reaches.refl x)⟩
    show v ∈ (if x = y then {x} else if x = x then (O ∪ Z)ᶜ else ∅)
    simp only [hxy, ↓reduceIte, Finset.mem_compl]
    exact hv

/-- Exact same-graph behavioral collision on `G₀`: changing ONLY `cpt y (x ↦ false)`
    leaves `Δ_M^{O'}(σ, w)` completely invariant across EVERY profile `σ`, EVERY mask
    `O' ⊆ O`, and EVERY observation `w`! -/
theorem same_graph_collision {m : ℕ} (O Z : Finset (Fin m)) {x y : Fin m}
    (hxy : x ≠ y) (hxZ : x ∈ Z) (hyZ : y ∈ Z) (hyO : y ∉ O)
    (M₁ M₂ : CBN m)
    (hG₁ : M₁.toDAG = witnessDAG O Z x y hxy hxZ hyZ)
    (hG₂ : M₂.toDAG = witnessDAG O Z x y hxy hxZ hyZ)
    (hother : ∀ v : Fin m, v ≠ y → ∀ c : State m,
      M₁.cpt v (restrictState (M₁.pa v) c) = M₂.cpt v (restrictState (M₂.pa v) c))
    (hy1 : ∀ c : State m, c x = true →
      M₁.cpt y (restrictState (M₁.pa y) c) = M₂.cpt y (restrictState (M₂.pa y) c)) :
    ∀ (O' : Finset (Fin m)), O' ⊆ O → ∀ (σ : Profile m) (w : State m),
      delta M₁ (g0 Z x y) O' σ w = delta M₂ (g0 Z x y) O' σ w := by
  intro O' hO' σ w
  have hyO' : y ∉ O' := fun h => hyO (hO' h)
  -- Group states by pairing `c` (with `c y = false`) and `Function.update c y true`
  have hgroup : ∀ (M : CBN m), M.toDAG = witnessDAG O Z x y hxy hxZ hyZ →
      delta M (g0 Z x y) O' σ w =
      ∑ c : State m with agreesOn O' c w ∧ c y = false,
        (∏ v ∈ Finset.univ.erase y, vertexFactor M σ c v) *
        (vertexFactor M σ c y * g0 Z x y c +
         vertexFactor M σ (Function.update c y true) y * g0 Z x y (Function.update c y true)) := by
    intro M hG
    unfold delta
    have hsplit :
        (∑ c : State m with agreesOn O' c w, prob M σ c * g0 Z x y c) =
        (∑ c : State m with agreesOn O' c w ∧ c y = false, prob M σ c * g0 Z x y c) +
        (∑ c : State m with agreesOn O' c w ∧ c y = true, prob M σ c * g0 Z x y c) := by
      rw [← Finset.sum_union]
      · congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases c y <;> simp
      · rw [Finset.disjoint_left]; intro c h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1.2] at h2; exact Bool.false_ne_true h2.2
    rw [hsplit]
    have hbij :
        (∑ c : State m with agreesOn O' c w ∧ c y = true, prob M σ c * g0 Z x y c) =
        (∑ c : State m with agreesOn O' c w ∧ c y = false,
          prob M σ (Function.update c y true) * g0 Z x y (Function.update c y true)) := by
      refine Finset.sum_bij (fun c _ => Function.update c y false) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        refine ⟨fun u hu => ?_, by simp⟩
        have huy : u ≠ y := fun h => hyO' (h ▸ hu)
        rw [Function.update_of_ne huy]; exact hc.1 u hu
      · intro c1 hc1 c2 hc2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        funext u
        by_cases huy : u = y
        · subst huy; rw [hc1.2, hc2.2]
        · have := congr_fun heq u; simpa [Function.update_of_ne huy] using this
      · intro c hc
        refine ⟨Function.update c y true, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          refine ⟨fun u hu => ?_, by simp⟩
          have huy : u ≠ y := fun h => hyO' (h ▸ hu)
          rw [Function.update_of_ne huy]; exact hc.1 u hu
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          funext u
          by_cases huy : u = y
          · subst huy; simp [hc.2]
          · simp [Function.update_of_ne huy]
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hupd : Function.update (Function.update c y false) y true = c := by
          funext u
          by_cases huy : u = y
          · subst huy; simp [hc.2]
          · simp [Function.update_of_ne huy]
        rw [hupd]
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hprod_other :
        (∏ v ∈ Finset.univ.erase y, vertexFactor M σ (Function.update c y true) v) =
        (∏ v ∈ Finset.univ.erase y, vertexFactor M σ c v) := by
      refine Finset.prod_congr rfl fun v hv => ?_
      have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
      have hy_not_pa : y ∉ M.pa v := by
        have hpa_eq : M.pa v = (witnessDAG O Z x y hxy hxZ hyZ).pa v := by rw [← hG]
        rw [hpa_eq]
        show y ∉ (if v = y then {x} else if v = x then (O ∪ Z)ᶜ else ∅)
        by_cases hvx : v = x
        · simp [hvx, hxy, hyZ]
        · simp [hvy, hvx]
      simp only [vertexFactor, Function.update_of_ne hvy]
      congr 3
      funext ⟨u, hu⟩
      have huy : u ≠ y := fun h => hy_not_pa (h ▸ hu)
      simp [restrictState, Function.update_of_ne huy]
    have hp1 : prob M σ c =
        (∏ v ∈ Finset.univ.erase y, vertexFactor M σ c v) * vertexFactor M σ c y := by
      unfold prob
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y), mul_comm]
    have hp2 : prob M σ (Function.update c y true) =
        (∏ v ∈ Finset.univ.erase y, vertexFactor M σ c v) *
        vertexFactor M σ (Function.update c y true) y := by
      unfold prob
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y), hprod_other, mul_comm]
    rw [hp1, hp2]; ring
  rw [hgroup M₁ hG₁, hgroup M₂ hG₂]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  have hprod_eq :
      (∏ v ∈ Finset.univ.erase y, vertexFactor M₁ σ c v) =
      (∏ v ∈ Finset.univ.erase y, vertexFactor M₂ σ c v) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    simp only [vertexFactor, hother v hvy c]
  rw [hprod_eq]
  congr 1
  by_cases hcx : c x = true
  · -- When `c x = true`, `M₁` and `M₂` have the exact same `y`-CPT!
    have hcx' : Function.update c y true x = true := by
      rw [Function.update_of_ne hxy]; exact hcx
    simp only [vertexFactor, hy1 c hcx, hy1 (Function.update c y true) hcx']
  · -- When `c x = false`, `g0(c) = g0(update c y true)`, so the `y`-probabilities sum to 1!
    have hcx_false : c x = false := Bool.eq_false_iff.mpr hcx
    have hcx'_false : Function.update c y true x = false := by
      rw [Function.update_of_ne hxy]; exact hcx_false
    have hg_eq : g0 Z x y (Function.update c y true) = g0 Z x y c := by
      unfold g0
      have hpar : paritySign ((Z.erase x).erase y) (Function.update c y true) =
          paritySign ((Z.erase x).erase y) c := by
        apply paritySign_agrees
        intro u hu
        have huy : u ≠ y := (Finset.mem_erase.mp hu).1
        simp [Function.update_of_ne huy]
      rw [hpar, hcx_false, hcx'_false]
      simp
    rw [hg_eq, ← add_mul, ← add_mul]
    have hsum_y : ∀ M : CBN m, M.toDAG = witnessDAG O Z x y hxy hxZ hyZ →
        vertexFactor M σ c y + vertexFactor M σ (Function.update c y true) y = 1 := by
      intro M hG
      have hpa_eq : restrictState (M.pa y) (Function.update c y true) =
          restrictState (M.pa y) c := by
        funext ⟨u, hu⟩
        have huy : u ≠ y := by rintro rfl; exact lt_irrefl _ (M.acyclic hu)
        simp [restrictState, Function.update_of_ne huy]
      simp only [vertexFactor, hc.2, Function.update_self, hpa_eq]
      exact bernoulliProb_sum _
    rw [hsum_y M₁ hG₁, hsum_y M₂ hG₂]

/-- Concrete continuous-function impossibility theorem (sharp, general, non-circular):
    Let `K0 ≥ 1` and `U0 ≥ 1` be the CPT and utility chart dimensions, and let
    `B_θ = ∏ i, Ioo (lo i) (hi i) ⊆ [0, 1]^{K0}` be an open CPT box and `u₀ ∈ (0, 1)^{U0}`
    an interior utility point. Suppose changing coordinate `i0` within `(lo i0, hi i0)`
    preserves the behavioral transform at `u₀` (which `same_graph_collision` proves for
    EVERY diagram shape with `|Z \ O| ≥ 2` and EVERY `λ ∈ (0, 1/3)`).
    Then NO finite family of continuous functions `Q : Fin r → (Fin K0 → ℝ) → (Fin U0 → ℝ) → ℝ`
    can simultaneously satisfy:
    - `(a)` on `B_θ` at `u₀`, for every `μ ∈ (0, 1/2)`, at most one point along every
      `i0`-fiber satisfies `∀ j, |Q j θ u₀| ≥ μ`;
    - `(c)` for every `μ ∈ (0, 1/2)`, for Lebesgue-almost-every `u ∈ [0, 1]^{U0}`,
      `volume {θ ∈ [0, 1]^{K0} | ∃ j, |Q j θ u| < μ} ≤ ψ μ`,
    for ANY function `ψ : ℝ → ℝ` with `∀ ε > 0, ∃ μ ∈ Ioo 0 (1/2), ψ μ < ε`! -/
theorem continuous_o24_impossibility
    {K0 U0 r : ℕ}
    (i0 : Fin K0)
    (lo hi : Fin K0 → ℝ)
    (hlo0 : ∀ i, 0 ≤ lo i) (hhi1 : ∀ i, hi i ≤ 1) (hlohi : ∀ i, lo i < hi i)
    (u0 : Fin U0 → ℝ) (hu0 : ∀ k, u0 k ∈ Ioo (0 : ℝ) 1)
    (Q : Fin r → (Fin K0 → ℝ) → (Fin U0 → ℝ) → ℝ)
    (hQ_cont : ∀ j, Continuous (fun p : (Fin K0 → ℝ) × (Fin U0 → ℝ) => Q j p.1 p.2))
    (ψ : ℝ → ℝ)
    (hψ_zero : ∀ ε > 0, ∃ μ ∈ Ioo (0 : ℝ) (1 / 2), ψ μ < ε)
    -- Clause (a) along i0-fibers at u0:
    (hA : ∀ μ ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ θ₁ θ₂ : Fin K0 → ℝ,
        (∀ i, θ₁ i ∈ Ioo (lo i) (hi i)) →
        (∀ i, θ₂ i ∈ Ioo (lo i) (hi i)) →
        (∀ i, i ≠ i0 → θ₁ i = θ₂ i) →
        (∀ j, μ ≤ |Q j θ₁ u0|) →
        (∀ j, μ ≤ |Q j θ₂ u0|) →
        θ₁ = θ₂)
    -- Clause (c) with non-circular μ-then-u quantifier order:
    (hC : ∀ μ ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ᵐ u ∂(volume.restrict (univ.pi fun _ : Fin U0 => Icc (0 : ℝ) 1)),
        volume {θ : Fin K0 → ℝ | (∀ i, θ i ∈ Icc (0 : ℝ) 1) ∧ ∃ j, |Q j θ u| < μ}
          ≤ ENNReal.ofReal (ψ μ)) :
    False := by
  -- Step 1: Every θ in the open box `B` satisfies `∃ j, Q j θ u0 = 0`.
  have hvanish : ∀ θ : Fin K0 → ℝ, (∀ i, θ i ∈ Ioo (lo i) (hi i)) →
      ∃ j : Fin r, Q j θ u0 = 0 := by
    intro θ hθ
    by_contra hall
    push Not at hall
    have hpos : ∀ j : Fin r, 0 < |Q j θ u0| := fun j => abs_pos.mpr (hall j)
    by_cases hr : r = 0
    · subst hr
      let θ' := Function.update θ i0 ((θ i0 + hi i0) / 2)
      have hθ'_mem : ∀ i, θ' i ∈ Ioo (lo i) (hi i) := by
        intro i
        by_cases hi_eq : i = i0
        · rw [hi_eq]; simp only [θ', Function.update_self, mem_Ioo]
          exact ⟨by linarith [(hθ i0).1, (hθ i0).2], by linarith [(hθ i0).2]⟩
        · simp only [θ', Function.update_of_ne hi_eq]; exact hθ i
      have heq := hA (1 / 4) ⟨by norm_num, by norm_num⟩ θ θ' hθ hθ'_mem
        (fun i hi_ne => by simp [θ', Function.update_of_ne hi_ne])
        (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      have hne : θ i0 ≠ θ' i0 := by
        simp only [θ', Function.update_self]
        linarith [(hθ i0).2]
      exact hne (congr_fun heq i0)
    · have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
      let Sabs : Finset ℝ := Finset.univ.image (fun j : Fin r => |Q j θ u0|)
      have hSne : Sabs.Nonempty := Finset.univ_nonempty.image _
      let m0 := Sabs.min' hSne
      have hm0_pos : 0 < m0 := by
        obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp (Finset.min'_mem Sabs hSne)
        dsimp only [m0]; rw [← hj0]; exact hpos j0
      have hm0_le : ∀ j : Fin r, m0 ≤ |Q j θ u0| := fun j =>
        Finset.min'_le Sabs _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      let μ0 := min (m0 / 2) (1 / 4 : ℝ)
      have hμ0_pos : 0 < μ0 := lt_min (by linarith) (by norm_num)
      have hμ0_lt : μ0 < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hopen : IsOpen {θ' : Fin K0 → ℝ | ∀ j : Fin r, μ0 < |Q j θ' u0|} := by
        have : {θ' : Fin K0 → ℝ | ∀ j : Fin r, μ0 < |Q j θ' u0|} =
            ⋂ j : Fin r, {θ' : Fin K0 → ℝ | μ0 < |Q j θ' u0|} := by ext; simp
        rw [this]
        refine isOpen_iInter_of_finite fun j => ?_
        exact isOpen_lt continuous_const
          ((hQ_cont j).comp (continuous_id.prodMk continuous_const)).abs
      have hθ_in : θ ∈ {θ' : Fin K0 → ℝ | ∀ j : Fin r, μ0 < |Q j θ' u0|} := by
        intro j
        calc μ0 ≤ m0 / 2 := min_le_left _ _
          _ < m0 := by linarith
          _ ≤ |Q j θ u0| := hm0_le j
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen θ hθ_in
      let step := min (ε / 2) ((hi i0 - θ i0) / 2)
      have hstep_pos : 0 < step := lt_min (by linarith) (by linarith [(hθ i0).2])
      let θ' := Function.update θ i0 (θ i0 + step)
      have hθ'_mem : ∀ i, θ' i ∈ Ioo (lo i) (hi i) := by
        intro i
        by_cases hi_eq : i = i0
        · rw [hi_eq]
          simp only [θ', Function.update_self, mem_Ioo]
          have hst : step ≤ (hi i0 - θ i0) / 2 := min_le_right _ _
          exact ⟨by linarith [(hθ i0).1], by linarith [(hθ i0).2]⟩
        · simp only [θ', Function.update_of_ne hi_eq]; exact hθ i
      have hθ'_ball : θ' ∈ Metric.ball θ ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
        intro i
        by_cases hi_eq : i = i0
        · rw [hi_eq]
          simp only [θ', Function.update_self, Real.dist_eq, add_sub_cancel_left,
            abs_of_pos hstep_pos]
          calc step ≤ ε / 2 := min_le_left _ _
            _ < ε := by linarith
        · simp only [θ', Function.update_of_ne hi_eq, dist_self]; exact hε_pos
      have hθ'_margin : ∀ j, μ0 ≤ |Q j θ' u0| := fun j => le_of_lt (hball hθ'_ball j)
      have hθ_margin : ∀ j, μ0 ≤ |Q j θ u0| := fun j => le_of_lt (hθ_in j)
      have heq := hA μ0 ⟨hμ0_pos, hμ0_lt⟩ θ θ' hθ hθ'_mem
        (fun i hi_ne => by simp [θ', Function.update_of_ne hi_ne])
        hθ_margin hθ'_margin
      have hne : θ i0 ≠ θ' i0 := by simp [θ']; linarith
      exact hne (congr_fun heq i0)
  -- Step 2: Shrink `B` to a compact sub-box `K_box ⊂ B` of positive Lebesgue measure `V > 0`.
  let a : Fin K0 → ℝ := fun i => lo i + (hi i - lo i) / 4
  let b : Fin K0 → ℝ := fun i => hi i - (hi i - lo i) / 4
  have hab : ∀ i, a i < b i := fun i => by dsimp [a, b]; linarith [hlohi i]
  have ha_gt : ∀ i, lo i < a i := fun i => by dsimp [a]; linarith [hlohi i]
  have hb_lt : ∀ i, b i < hi i := fun i => by dsimp [b]; linarith [hlohi i]
  let K_box : Set (Fin K0 → ℝ) := univ.pi fun i => Icc (a i) (b i)
  let K_open : Set (Fin K0 → ℝ) := univ.pi fun i => Ioo (a i) (b i)
  have hK_compact : IsCompact K_box := isCompact_univ_pi fun i => isCompact_Icc
  have hK_sub_B : ∀ θ ∈ K_box, ∀ i, θ i ∈ Ioo (lo i) (hi i) := by
    intro θ hθ i
    have hi_mem := hθ i (mem_univ i)
    exact ⟨lt_of_lt_of_le (ha_gt i) hi_mem.1, lt_of_le_of_lt hi_mem.2 (hb_lt i)⟩
  have hK_sub_cube : ∀ θ ∈ K_box, ∀ i, θ i ∈ Icc (0 : ℝ) 1 := by
    intro θ hθ i
    have hi_mem := hK_sub_B θ hθ i
    exact ⟨le_trans (hlo0 i) (le_of_lt hi_mem.1), le_trans (le_of_lt hi_mem.2) (hhi1 i)⟩
  let V : ℝ := ∏ i : Fin K0, (b i - a i)
  have hV_pos : 0 < V := Finset.prod_pos fun i _ => sub_pos.mpr (hab i)
  have hvol_K : ENNReal.ofReal V ≤ volume K_box := by
    have hsub : K_open ⊆ K_box := fun θ hθ i hi => Ioo_subset_Icc_self (hθ i hi)
    calc ENNReal.ofReal V
        = ∏ i : Fin K0, ENNReal.ofReal (b i - a i) := by
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => le_of_lt (sub_pos.mpr (hab i)))]
      _ = volume K_open := (Real.volume_pi_Ioo).symm
      _ ≤ volume K_box := measure_mono hsub
  -- Step 3: Pick `μ ∈ (0, 1/2)` FIRST so that `ψ μ < V`!
  obtain ⟨μ, hμ_mem, hψ_lt⟩ := hψ_zero V hV_pos
  have hμ_pos : 0 < μ := hμ_mem.1
  -- Step 4: Since `r = 0` already gave a contradiction on `K_box`, we have `r > 0`
  -- and `F(θ, u) := inf_j |Q j θ u|` is continuous with `F(θ, u0) = 0` on `K_box`.
  have hr_pos : 0 < r := by
    obtain ⟨j, _⟩ := hvanish (fun i => (a i + b i) / 2) (fun i =>
      ⟨by linarith [ha_gt i, hab i], by linarith [hb_lt i, hab i]⟩)
    exact Nat.pos_of_ne_zero (Fin.pos j |>.ne')
  -- Actually for every θ ∈ K_box, ∃ j, |Q j θ u0| = 0 < μ.
  -- By continuity on the compact set `K_box`, there exists `ρ > 0` such that
  -- for all `u ∈ ball u0 ρ` and all `θ ∈ K_box`, `∃ j, |Q j θ u| < μ`.
  have hU_open : ∀ θ ∈ K_box,
      ∃ δθ > 0, ∀ θ' ∈ Metric.ball θ δθ, ∀ u ∈ Metric.ball u0 δθ,
        ∃ j : Fin r, |Q j θ' u| < μ := by
    intro θ hθ
    obtain ⟨j, hj⟩ := hvanish θ (hK_sub_B θ hθ)
    have hopen_j : IsOpen {p : (Fin K0 → ℝ) × (Fin U0 → ℝ) | |Q j p.1 p.2| < μ} :=
      isOpen_lt (hQ_cont j).abs continuous_const
    have hmem_j : (θ, u0) ∈ {p : (Fin K0 → ℝ) × (Fin U0 → ℝ) | |Q j p.1 p.2| < μ} := by
      simp [hj, hμ_pos]
    obtain ⟨δ, hδ_pos, hball_j⟩ := Metric.isOpen_iff.mp hopen_j (θ, u0) hmem_j
    refine ⟨δ, hδ_pos, fun θ' hθ' u hu => ⟨j, ?_⟩⟩
    have hp : (θ', u) ∈ Metric.ball (θ, u0) δ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hθ') (Metric.mem_ball.mp hu)
    exact hball_j hp
  -- Extract a finite subcover of `K_box` to get a uniform `ρ > 0`!
  choose δf hδf_pos hδf_prop using fun θ : K_box => hU_open θ.1 θ.2
  have hcover : K_box ⊆ ⋃ θ : K_box, Metric.ball θ.1 (δf θ) := fun θ hθ =>
    mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self (hδf_pos ⟨θ, hθ⟩)⟩
  obtain ⟨t, ht⟩ := hK_compact.elim_finite_subcover
    (fun θ : K_box => Metric.ball θ.1 (δf θ))
    (fun _ => Metric.isOpen_ball) hcover
  have ht_ne : t.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hmid : (fun i => (a i + b i) / 2) ∈ K_box := fun i _ =>
      ⟨by linarith [hab i], by linarith [hab i]⟩
    have := ht hmid
    simp [hempty] at this
  let ρ1 : ℝ := (t.image (fun θ => δf θ)).min' (ht_ne.image _)
  have hρ1_pos : 0 < ρ1 := by
    obtain ⟨θ, _, hθ⟩ := Finset.mem_image.mp
      (Finset.min'_mem (t.image (fun θ => δf θ)) (ht_ne.image _))
    dsimp only [ρ1]; rw [← hθ]; exact hδf_pos θ
  -- Shrink `ρ` so `u0 + (-ρ, ρ)^{U0} ⊆ [0, 1]^{U0}`
  let margins : Finset ℝ := Finset.univ.image (fun k : Fin U0 => min (u0 k) (1 - u0 k))
  let ρ : ℝ := if hU : U0 = 0 then ρ1 else
    min ρ1 ((margins.min' (by
      have : Nonempty (Fin U0) := ⟨⟨0, Nat.pos_of_ne_zero hU⟩⟩
      exact Finset.univ_nonempty.image _)) / 2)
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    split_ifs with hU
    · exact hρ1_pos
    · refine lt_min hρ1_pos ?_
      have : Nonempty (Fin U0) := ⟨⟨0, Nat.pos_of_ne_zero hU⟩⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp
        (Finset.min'_mem margins (Finset.univ_nonempty.image _))
      rw [← hk]
      exact div_pos (lt_min (hu0 k).1 (sub_pos.mpr (hu0 k).2)) (by norm_num)
  have hρ_le : ρ ≤ ρ1 := by
    dsimp [ρ]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  -- Open box `U_box ⊆ [0, 1]^{U0}` around `u0` of radius `ρ`
  let U_box : Set (Fin U0 → ℝ) := univ.pi fun k => Ioo (u0 k - ρ) (u0 k + ρ)
  have hU_sub_cube : U_box ⊆ univ.pi fun _ : Fin U0 => Icc (0 : ℝ) 1 := by
    intro u hu k _
    have hk := hu k (mem_univ k)
    have hU_ne : U0 ≠ 0 := by rintro rfl; exact Fin.elim0 k
    have hρ_k : ρ ≤ min (u0 k) (1 - u0 k) / 2 := by
      dsimp [ρ]; rw [dif_neg hU_ne]
      refine le_trans (min_le_right _ _) (div_le_div_of_nonneg_right ?_ (by norm_num))
      exact Finset.min'_le margins _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have h1 : ρ ≤ u0 k / 2 := le_trans hρ_k (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h2 : ρ ≤ (1 - u0 k) / 2 := le_trans hρ_k (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    exact ⟨by linarith [hk.1, (hu0 k).1], by linarith [hk.2, (hu0 k).2]⟩
  have hU_vol_pos : 0 < volume U_box := by
    rw [Real.volume_pi_Ioo, ← ENNReal.ofReal_prod_of_nonneg (fun k _ => by linarith)]
    rw [ENNReal.ofReal_pos]
    exact Finset.prod_pos fun k _ => by linarith
  -- Step 5: Apply `hC μ` AFTER `μ` is fixed! Since `U_box ⊆ utilCube` has positive volume,
  -- there exists `u* ∈ U_box` satisfying the `(c)` bound at `μ`!
  have hC_μ := hC μ hμ_mem
  rw [MeasureTheory.ae_iff] at hC_μ
  have hexists_u : ∃ u ∈ U_box,
      volume {θ : Fin K0 → ℝ | (∀ i, θ i ∈ Icc (0 : ℝ) 1) ∧ ∃ j, |Q j θ u| < μ}
        ≤ ENNReal.ofReal (ψ μ) := by
    by_contra hnone
    push Not at hnone
    have hsub : U_box ⊆ {u | ¬ volume {θ : Fin K0 → ℝ |
        (∀ i, θ i ∈ Icc (0 : ℝ) 1) ∧ ∃ j, |Q j θ u| < μ} ≤ ENNReal.ofReal (ψ μ)} :=
      fun u hu => not_le.mpr (hnone u hu)
    have hzero : volume.restrict (univ.pi fun _ : Fin U0 => Icc (0 : ℝ) 1) U_box = 0 :=
      le_antisymm (le_trans (measure_mono hsub) (le_of_eq hC_μ)) bot_le
    rw [Measure.restrict_apply (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measurableSet,
      inter_eq_left.mpr hU_sub_cube] at hzero
    exact ne_of_gt hU_vol_pos hzero
  obtain ⟨uStar, huStar_mem, huStar_bound⟩ := hexists_u
  -- Step 6: For every `θ ∈ K_box`, `∃ j, |Q j θ uStar| < μ`, so `K_box` is inside the excluded set!
  have hK_sub_excl : K_box ⊆ {θ : Fin K0 → ℝ |
      (∀ i, θ i ∈ Icc (0 : ℝ) 1) ∧ ∃ j, |Q j θ uStar| < μ} := by
    intro θ hθ
    refine ⟨hK_sub_cube θ hθ, ?_⟩
    have hmem_cov := ht hθ
    simp only [mem_iUnion, exists_prop] at hmem_cov
    obtain ⟨θc, hθc_mem, hθ_ball⟩ := hmem_cov
    have hρ_le_δ : ρ ≤ δf θc := le_trans hρ_le
      (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hθc_mem))
    have huStar_ball : uStar ∈ Metric.ball u0 (δf θc) := by
      rw [Metric.mem_ball, dist_pi_lt_iff (hδf_pos θc)]
      intro k
      have hk := huStar_mem k (mem_univ k)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    exact hδf_prop θc θ hθ_ball uStar huStar_ball
  -- Contradiction: `ofReal V ≤ volume K_box ≤ volume excl ≤ ofReal (ψ μ) < ofReal V`!
  have hle : ENNReal.ofReal V ≤ ENNReal.ofReal (ψ μ) :=
    le_trans hvol_K (le_trans (measure_mono hK_sub_excl) huStar_bound)
  have hlt : ENNReal.ofReal (ψ μ) < ENNReal.ofReal V :=
    (ENNReal.ofReal_lt_ofReal_iff hV_pos).mpr hψ_lt
  exact not_lt_of_ge hle hlt

/-- Specialization to polynomial-power rates `ψ(μ) = S^a * μ^b` for any `S, a, b > 0`. -/
lemma power_rate_vanishes {S a b : ℝ} (hS : 0 < S) (hb : 0 < b) :
    ∀ ε > 0, ∃ μ ∈ Ioo (0 : ℝ) (1 / 2), S ^ a * μ ^ b < ε := by
  intro ε hε
  have hSa : 0 < S ^ a := Real.rpow_pos_of_pos hS a
  let t : ℝ := (ε / (2 * S ^ a)) ^ (1 / b)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  let μ : ℝ := min (1 / 4) t
  have hμ_pos : 0 < μ := lt_min (by norm_num) ht_pos
  have hμ_lt : μ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨μ, ⟨hμ_pos, hμ_lt⟩, ?_⟩
  have hμ_le_t : μ ≤ t := min_le_right _ _
  have hpow : μ ^ b ≤ t ^ b := Real.rpow_le_rpow (le_of_lt hμ_pos) hμ_le_t (le_of_lt hb)
  have htb : t ^ b = ε / (2 * S ^ a) := by
    dsimp [t]
    rw [← Real.rpow_mul (le_of_lt (div_pos hε (by positivity))),
      one_div_mul_cancel (ne_of_gt hb), Real.rpow_one]
  rw [htb] at hpow
  calc S ^ a * μ ^ b ≤ S ^ a * (ε / (2 * S ^ a)) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hSa)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end Impossibility

/-! ## Part 3: Theorems 1 (Part II) & 2 — Full Positive Resolution -/

namespace PositiveResolution

/-- The behavioral transform of any model with `|g| ≤ 1` lies in `[-1, 1]`. -/
lemma delta_abs_le_one {m : ℕ} (M : CBN m) (g : State m → ℝ)
    (hg : ∀ c, |g c| ≤ 1) (O' : Finset (Fin m)) (σ : Profile m) (w : State m) :
    |delta M g O' σ w| ≤ 1 := by
  unfold delta
  calc |∑ c : State m with agreesOn O' c w, prob M σ c * g c|
      ≤ ∑ c : State m with agreesOn O' c w, |prob M σ c * g c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : State m with agreesOn O' c w, prob M σ c := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [abs_mul, abs_of_nonneg (prob_nonneg M σ c)]
        nlinarith [prob_nonneg M σ c, hg c]
    _ ≤ ∑ c : State m, prob M σ c := by
        refine Finset.sum_le_univ_sum_of_nonneg fun c => prob_nonneg M σ c
    _ = 1 := sum_prob_eq_one M σ

/-- Hard intervention profile pinning every variable to `cStar`. -/
def hardProfile {m : ℕ} (cStar : State m) : Profile m :=
  fun v => if cStar v then .one else .zero

lemma prob_hardProfile {m : ℕ} (M : CBN m) (cStar c : State m) :
    prob M (hardProfile cStar) c = if c = cStar then 1 else 0 := by
  by_cases h : c = cStar
  · subst h
    simp only [↓reduceIte, prob]
    refine Finset.prod_eq_one fun v _ => ?_
    simp only [vertexFactor, hardProfile, bernoulliProb]
    cases hc : c v <;> simp [applyOp]
  · simp only [h, ↓reduceIte, prob]
    have hex : ∃ v : Fin m, c v ≠ cStar v := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨v0, hv0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ v0) ?_
    simp only [vertexFactor, hardProfile, bernoulliProb]
    cases h1 : c v0 <;> cases h2 : cStar v0 <;> simp_all [applyOp]

lemma delta_hardProfile {m : ℕ} (M : CBN m) (g : State m → ℝ)
    (O' : Finset (Fin m)) (cStar w : State m) (hagree : agreesOn O' cStar w) :
    delta M g O' (hardProfile cStar) w = g cStar := by
  unfold delta
  have hmem : cStar ∈ Finset.univ.filter (fun c : State m => agreesOn O' c w) := by
    simp [hagree]
  rw [Finset.sum_eq_single cStar]
  · rw [prob_hardProfile, if_pos rfl, one_mul]
  · intro c _ hne
    rw [prob_hardProfile, if_neg hne, zero_mul]
  · intro hnot; exact absurd hmem hnot

/-- Exact Regret-to-Transform Bridge: if `M` and `M'` share a `δ`-optimal policy
    family on a skeleton with `|g| ≤ 1`, (M2), and (M3) at scale `λ ∈ (0, 1/2)`,
    then every entry of `Δ_M - Δ_{M'}` has magnitude at most `(4 + 4/λ) δ ≤ (6/λ) δ`. -/
theorem regret_to_delta_bound {m : ℕ} (O : Finset (Fin m)) (g : State m → ℝ)
    {lam δ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hg1 : ∀ c, |g c| ≤ 1) (hm2 : SatisfiesM2 g lam) (hm3 : SatisfiesM3 O g)
    (M M' : CBN m) (hshare : ShareDeltaOptimalPolicy O g δ M M') :
    ∀ (O' : Finset (Fin m)), O' ⊆ O → ∀ (σ : Profile m) (w : State m),
      |delta M g O' σ w - delta M' g O' σ w| ≤ (6 / lam) * δ := by
  have hone : ∀ (A B : CBN m), ShareDeltaOptimalPolicy O g δ A B →
      ∀ (O' : Finset (Fin m)), O' ⊆ O → ∀ (σ : Profile m) (w : State m),
        delta B g O' σ w - delta A g O' σ w ≤ (6 / lam) * δ := by
    intro A B hAB O' hO' σ w
    set x := delta A g O' σ w
    set y := delta B g O' σ w
    have hx1 : |x| ≤ 1 := delta_abs_le_one A g hg1 O' σ w
    have hy1 : |y| ≤ 1 := delta_abs_le_one B g hg1 O' σ w
    have hx_le : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx1
    have hy_le : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy1
    have hδ0 : 0 ≤ δ := by
      obtain ⟨π_w, hπ, h1, _⟩ := hAB O' hO' 0 ⟨le_rfl, zero_le_one⟩ σ σ w
      exact le_trans (sliceRegret_nonneg hπ) h1
    by_cases hxy : y ≤ x
    · have : (0 : ℝ) ≤ (6 / lam) * δ := by positivity
      linarith
    push Not at hxy
    by_cases hsum : 0 ≤ x + y
    · obtain ⟨_, ⟨cM, hcM_O, hcM_neg⟩⟩ := hm3 w
      have hcM_O' : agreesOn O' cM w := fun u hu => hcM_O u (hO' hu)
      set b := -g cM
      have hb_ge : lam ≤ b := by
        have := hm2 cM
        rw [abs_of_neg hcM_neg] at this; exact this
      have hb_pos : 0 < b := lt_of_lt_of_le hlam0 hb_ge
      have hden_pos : 0 < x + y + 2 * b := by linarith
      let q := (x + y) / (x + y + 2 * b)
      have hq_mem : q ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg hsum (le_of_lt hden_pos)
        · rw [div_le_one hden_pos]; linarith
      obtain ⟨π_w, hπ, hregA, hregB⟩ := hAB O' hO' q hq_mem σ (hardProfile cM) w
      have hmixA : mixDelta A g O' q σ (hardProfile cM) w =
          -(b * (y - x) / (x + y + 2 * b)) := by
        unfold mixDelta
        rw [delta_hardProfile A g O' cM w hcM_O']
        have hgc : g cM = -b := by dsimp [b]; ring
        rw [hgc]; dsimp only [q]; field_simp [ne_of_gt hden_pos]; ring
      have hmixB : mixDelta B g O' q σ (hardProfile cM) w =
          b * (y - x) / (x + y + 2 * b) := by
        unfold mixDelta
        rw [delta_hardProfile B g O' cM w hcM_O']
        have hgc : g cM = -b := by dsimp [b]; ring
        rw [hgc]; dsimp only [q]; field_simp [ne_of_gt hden_pos]; ring
      set u := b * (y - x) / (x + y + 2 * b)
      have hu_pos : 0 ≤ u := div_nonneg (mul_nonneg (le_of_lt hb_pos) (by linarith)) (le_of_lt hden_pos)
      rw [hmixA] at hregA; rw [hmixB] at hregB
      have h1 : π_w * u ≤ δ := by
        unfold sliceRegret at hregA
        rw [max_eq_right (by linarith : -u ≤ 0)] at hregA; linarith
      have h2 : (1 - π_w) * u ≤ δ := by
        unfold sliceRegret at hregB
        rw [max_eq_left hu_pos] at hregB; linarith
      have hu_le : u ≤ 2 * δ := by linarith
      have hby : b * (y - x) ≤ 2 * δ * (x + y + 2 * b) := by
        rwa [div_le_iff₀ hden_pos] at hu_le
      have hfrac : y - x ≤ (2 * (x + y + 2 * b) / b) * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]; linarith
      have hcoeff : 2 * (x + y + 2 * b) / b ≤ 6 / lam := by
        rw [div_le_div_iff₀ hb_pos hlam0]
        nlinarith [hx_le.2, hy_le.2, hb_ge, hlam1]
      exact le_trans hfrac (mul_le_mul_of_nonneg_right hcoeff hδ0)
    · push Not at hsum
      obtain ⟨⟨cP, hcP_O, hcP_pos⟩, _⟩ := hm3 w
      have hcP_O' : agreesOn O' cP w := fun u hu => hcP_O u (hO' hu)
      set a := g cP
      have ha_ge : lam ≤ a := by
        have := hm2 cP
        rw [abs_of_pos hcP_pos] at this; exact this
      have ha_pos : 0 < a := lt_of_lt_of_le hlam0 ha_ge
      have hden_pos : 0 < 2 * a - (x + y) := by linarith
      let q := -(x + y) / (2 * a - (x + y))
      have hq_mem : q ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith) (le_of_lt hden_pos)
        · rw [div_le_one hden_pos]; linarith
      obtain ⟨π_w, hπ, hregA, hregB⟩ := hAB O' hO' q hq_mem σ (hardProfile cP) w
      have hmixA : mixDelta A g O' q σ (hardProfile cP) w =
          -(a * (y - x) / (2 * a - (x + y))) := by
        unfold mixDelta
        rw [delta_hardProfile A g O' cP w hcP_O']
        dsimp only [q]; field_simp [ne_of_gt hden_pos]; ring
      have hmixB : mixDelta B g O' q σ (hardProfile cP) w =
          a * (y - x) / (2 * a - (x + y)) := by
        unfold mixDelta
        rw [delta_hardProfile B g O' cP w hcP_O']
        dsimp only [q]; field_simp [ne_of_gt hden_pos]; ring
      set u := a * (y - x) / (2 * a - (x + y))
      have hu_pos : 0 ≤ u := div_nonneg (mul_nonneg (le_of_lt ha_pos) (by linarith)) (le_of_lt hden_pos)
      rw [hmixA] at hregA; rw [hmixB] at hregB
      have h1 : π_w * u ≤ δ := by
        unfold sliceRegret at hregA
        rw [max_eq_right (by linarith : -u ≤ 0)] at hregA; linarith
      have h2 : (1 - π_w) * u ≤ δ := by
        unfold sliceRegret at hregB
        rw [max_eq_left hu_pos] at hregB; linarith
      have hu_le : u ≤ 2 * δ := by linarith
      have hay : a * (y - x) ≤ 2 * δ * (2 * a - (x + y)) := by
        rwa [div_le_iff₀ hden_pos] at hu_le
      have hfrac : y - x ≤ (2 * (2 * a - (x + y)) / a) * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]; linarith
      have hcoeff : 2 * (2 * a - (x + y)) / a ≤ 6 / lam := by
        rw [div_le_div_iff₀ ha_pos hlam0]
        nlinarith [hx_le.1, hy_le.1, ha_ge, hlam1]
      exact le_trans hfrac (mul_le_mul_of_nonneg_right hcoeff hδ0)
  intro O' hO' σ w
  have hshare_swap : ShareDeltaOptimalPolicy O g δ M' M := by
    intro O'' hO'' q hq σ₁ σ₂ w'
    obtain ⟨π_w, hπ, h1, h2⟩ := hshare O'' hO'' q hq σ₁ σ₂ w'
    exact ⟨π_w, hπ, h2, h1⟩
  rw [abs_le]
  exact ⟨by linarith [hone M M' hshare O' hO' σ w],
         by linarith [hone M' M hshare_swap O' hO' σ w]⟩

/-- One-sided affine ratio stability (requires lower bound on `|B|` for `M` ONLY, not `M'`). -/
lemma affine_ratio_stability {A B A' B' p0 p0' η β : ℝ}
    (hA : A = B * p0) (hA' : A' = B' * p0') (hp0' : p0' ∈ Icc (0 : ℝ) 1)
    (hdA : |A' - A| ≤ 2 * η) (hdB : |B' - B| ≤ 2 * η)
    (hβ : 0 < β) (hB : β ≤ |B|) :
    |p0' - p0| ≤ 4 * η / β := by
  have hBpos : 0 < |B| := lt_of_lt_of_le hβ hB
  have hid : B * (p0' - p0) = (B - B') * p0' + (A' - A) := by
    rw [hA, hA']; ring
  have hmul : |B| * |p0' - p0| ≤ 4 * η := by
    rw [← abs_mul, hid]
    have hp0'_abs : |p0'| ≤ 1 := by rw [abs_of_nonneg hp0'.1]; exact hp0'.2
    have h1 : |(B - B') * p0'| ≤ 2 * η := by
      rw [abs_mul, abs_sub_comm]
      calc |B' - B| * |p0'| ≤ (2 * η) * 1 :=
            mul_le_mul hdB hp0'_abs (abs_nonneg _) (by linarith [abs_nonneg (B' - B)])
        _ = 2 * η := mul_one _
    calc |(B - B') * p0' + (A' - A)|
        ≤ |(B - B') * p0'| + |A' - A| := abs_add_le _ _
      _ ≤ 2 * η + 2 * η := add_le_add h1 hdA
      _ = 4 * η := by ring
  have hle1 : |p0' - p0| ≤ 4 * η / |B| := (le_div_iff₀ hBpos).mpr (by linarith)
  have hη : 0 ≤ η := by linarith [abs_nonneg (A' - A)]
  exact le_trans hle1 (div_le_div_of_nonneg_left (by linarith) hβ hB)

/-- Profile leaving vertices `V 0, ..., V d` un-clamped (with `op0` at `V 0`, `.id` at
    `V 1, ..., V d`) and hard-intervening every vertex outside `range V` to `c`. -/
def pathProf {m d : ℕ} (V : Fin (d + 1) → Fin m) (c : State m) (op0 : LocalOp) : Profile m :=
  fun v =>
    if v = V 0 then op0
    else if ∃ i : Fin (d + 1), V i = v then .id
    else if c v then .one else .zero

/-- A path `V : Fin (d + 1) → Fin m` is chordless in `G` if `V` is injective,
    `pa (V 0) ∩ range V = ∅`, and for every `i : Fin d`,
    `pa (V i.succ) ∩ range V = {V i.castSucc}`. -/
structure IsChordlessPath {m d : ℕ} (G : DAG m) (V : Fin (d + 1) → Fin m) : Prop where
  inj : Function.Injective V
  pa0_disj : ∀ i : Fin (d + 1), V i ∉ G.pa (V 0)
  pa_succ_mem : ∀ i : Fin d, V i.castSucc ∈ G.pa (V i.succ)
  pa_succ_only : ∀ (i : Fin d) (j : Fin (d + 1)), V j ∈ G.pa (V i.succ) → j = i.castSucc

/-- Marginal probability `P_M(V d = b; pathProf V c op0)` summed over all states with `c' (V d) = b`. -/
def pathEndProb {m d : ℕ} (M : CBN m) (V : Fin (d + 1) → Fin m) (c : State m)
    (op0 : LocalOp) (b : Bool) : ℝ :=
  ∑ s : State m with s (V (Fin.last d)) = b, prob M (pathProf V c op0) s

/-- Helper: if `c'` disagrees with `c` at any vertex outside `range V`, then
    `prob M (pathProf V c op0) c' = 0`. -/
lemma prob_pathProf_eq_zero_of_ne {m d : ℕ} (M : CBN m) (V : Fin (d + 1) → Fin m)
    (c s : State m) (op0 : LocalOp) {v : Fin m}
    (hv : ∀ i : Fin (d + 1), V i ≠ v) (hne : s v ≠ c v) :
    prob M (pathProf V c op0) s = 0 := by
  unfold prob
  refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
  have h1 : v ≠ V 0 := (hv 0).symm
  have h2 : ¬ ∃ i : Fin (d + 1), V i = v := fun ⟨i, hi⟩ => hv i hi
  simp only [vertexFactor, pathProf, h1, h2, ↓reduceIte, bernoulliProb]
  cases hs : s v <;> cases hc : c v <;> simp_all [applyOp]

/-- Exact affine recursion for `pathEndProb` along a chordless path of length `d`:
    for any `c`, `pathEndProb M V c op0 true` is affine in `p0(op0) = applyOp op0 (cpt (V 0) c)`
    with exact slope `∏ i : Fin d, (q_{i+1}(1) - q_{i+1}(0))`. -/
lemma pathEndProb_formula {m : ℕ} (M : CBN m) :
    ∀ {d : ℕ} (V : Fin (d + 1) → Fin m), IsChordlessPath M.toDAG V → ∀ (c : State m),
      ∃ β : ℝ, ∀ op0 : LocalOp,
        pathEndProb M V c op0 true =
          β + (applyOp op0 (M.cpt (V 0) (restrictState (M.pa (V 0)) c))) *
            ∏ i : Fin d,
              (M.cpt (V i.succ) (restrictState (M.pa (V i.succ)) (Function.update c (V i.castSucc) true)) -
               M.cpt (V i.succ) (restrictState (M.pa (V i.succ)) (Function.update c (V i.castSucc) false))) := by
  intro d
  induction d with
  | zero =>
    intro V hV c
    refine ⟨0, fun op0 => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, zero_add]
    unfold pathEndProb
    let s1 := Function.update c (V 0) true
    have hs1_mem : s1 ∈ Finset.univ.filter (fun s : State m => s (V (Fin.last 0)) = true) := by
      simp [s1]
    rw [Finset.sum_eq_single s1]
    · unfold prob
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (V 0))]
      have hrest : ∏ v ∈ Finset.univ.erase (V 0), vertexFactor M (pathProf V c op0) s1 v = 1 := by
        refine Finset.prod_eq_one fun v hv => ?_
        have hv0 : v ≠ V 0 := (Finset.mem_erase.mp hv).1
        have hnot : ¬ ∃ i : Fin 1, V i = v := by
          rintro ⟨i, hi⟩; rw [Fin.eq_zero i] at hi; exact hv0 hi.symm
        simp only [vertexFactor, pathProf, hv0, hnot, ↓reduceIte, s1, Function.update_of_ne hv0,
          bernoulliProb]
        cases hc : c v <;> simp [applyOp]
      rw [hrest, mul_one]
      have hpa : restrictState (M.pa (V 0)) s1 = restrictState (M.pa (V 0)) c := by
        funext ⟨u, hu⟩
        have hu0 : u ≠ V 0 := fun h => hV.pa0_disj 0 (h ▸ hu)
        simp [restrictState, s1, Function.update_of_ne hu0]
      simp [vertexFactor, pathProf, s1, hpa, bernoulliProb]
    · intro s hs hne
      have hex : ∃ v : Fin m, v ≠ V 0 ∧ s v ≠ c v := by
        by_contra hall; push Not at hall
        apply hne; funext v
        by_cases hv : v = V 0
        · rw [hv]; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          simpa [s1] using hs
        · simp [s1, Function.update_of_ne hv, hall v hv]
      obtain ⟨v, hv0, hvne⟩ := hex
      exact prob_pathProf_eq_zero_of_ne M V c s op0 (fun i => by rw [Fin.eq_zero i]; exact hv0.symm) hvne
    · intro hnot; exact absurd hs1_mem hnot
  | succ d ih =>
    intro V hV c
    -- Restrict `V` to the prefix `V' : Fin (d + 1) → Fin m := fun i => V i.castSucc`
    let V' : Fin (d + 1) → Fin m := fun i => V i.castSucc
    have hV' : IsChordlessPath M.toDAG V' :=
      { inj := fun i j hij => Fin.castSucc_injective _ (hV.inj hij)
        pa0_disj := fun i => hV.pa0_disj i.castSucc
        pa_succ_mem := fun i => hV.pa_succ_mem i.castSucc
        pa_succ_only := fun i j hj => Fin.castSucc_injective _ (hV.pa_succ_only i.castSucc j.castSucc hj) }
    obtain ⟨β', hβ'⟩ := ih V' hV' c
    let vd := V (Fin.last (d + 1))
    let vp := V (Fin.last d).castSucc
    let q0 := M.cpt vd (restrictState (M.pa vd) (Function.update c vp false))
    let q1 := M.cpt vd (restrictState (M.pa vd) (Function.update c vp true))
    refine ⟨q0 + (q1 - q0) * β', fun op0 => ?_⟩
    -- Prove `pathEndProb M V c op0 true = q0 + (q1 - q0) * pathEndProb M V' c op0 true`
    have hstep : pathEndProb M V c op0 true =
        q0 + (q1 - q0) * pathEndProb M V' c op0 true := by
      have hvd_not_V' : ∀ i : Fin (d + 1), V' i ≠ vd := fun i hi =>
        (Fin.castSucc_lt_last i).ne (hV.inj hi)
      have hvd_ne_V0 : vd ≠ V 0 := fun h => by
        have := congrArg Fin.val (hV.inj h); simp at this
      have hvp_ne_vd : vp ≠ vd := fun h => (Fin.castSucc_lt_last (Fin.last d)).ne (hV.inj h)
      have hfactor_other : ∀ (s : State m) (v : Fin m), v ≠ vd →
          vertexFactor M (pathProf V c op0) s v =
          vertexFactor M (pathProf V' c op0) (Function.update s vd (c vd)) v := by
        intro s v hne
        have hprof_eq : pathProf V c op0 v = pathProf V' c op0 v := by
          unfold pathProf
          have h0 : (v = V 0) ↔ (v = V' 0) := Iff.rfl
          by_cases hv0 : v = V 0
          · simp [hv0, V']
          · have hex : (∃ i : Fin (d + 2), V i = v) ↔ (∃ i : Fin (d + 1), V' i = v) := by
              constructor
              · rintro ⟨i, rfl⟩
                by_cases hil : i = Fin.last (d + 1)
                · rw [hil] at hne; exact absurd rfl hne
                · exact ⟨i.castPred hil, by simp [V']⟩
              · rintro ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩
            simp [hv0, V', hex]
        unfold vertexFactor
        rw [hprof_eq, Function.update_of_ne hne]
        by_cases hmem : ∃ j : Fin (d + 1), V' j = v
        · obtain ⟨j, rfl⟩ := hmem
          have hvd_not_pa : vd ∉ M.pa (V' j) := by
            intro hv
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
            · exact hV.pa0_disj (Fin.last (d + 1)) hv
            · have hk := hV.pa_succ_only k.castSucc (Fin.last (d + 1)) hv
              exact (Fin.castSucc_lt_last k.castSucc).ne hk.symm
          have hpa_eq : restrictState (M.pa (V' j)) s =
              restrictState (M.pa (V' j)) (Function.update s vd (c vd)) := by
            funext ⟨u, hu⟩
            have huv : u ≠ vd := fun h => hvd_not_pa (h ▸ hu)
            simp [restrictState, Function.update_of_ne huv]
          rw [hpa_eq]
        · have hv0 : v ≠ V' 0 := fun h => hmem ⟨0, h.symm⟩
          have hprof_clamp : pathProf V' c op0 v = if c v then .one else .zero := by
            unfold pathProf; simp [hv0, hmem]
          rw [hprof_clamp]
          cases c v <;> simp [applyOp]
      have hprob_rel : ∀ s : State m, s vd = true →
          prob M (pathProf V c op0) s =
          (if s vp then q1 else q0) *
            prob M (pathProf V' c op0) (Function.update s vd (c vd)) := by
        intro s hs_vd
        by_cases hagree : ∀ v : Fin m, (∀ i : Fin (d + 2), V i ≠ v) → s v = c v
        · unfold prob
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vd)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vd)]
          have hrest :
              ∏ v ∈ Finset.univ.erase vd, vertexFactor M (pathProf V c op0) s v =
              ∏ v ∈ Finset.univ.erase vd,
                vertexFactor M (pathProf V' c op0) (Function.update s vd (c vd)) v :=
            Finset.prod_congr rfl fun v hv => hfactor_other s v (Finset.mem_erase.mp hv).1
          rw [hrest]
          have hvd_V' : vertexFactor M (pathProf V' c op0) (Function.update s vd (c vd)) vd = 1 := by
            have hnot : ¬ ∃ i : Fin (d + 1), V' i = vd := fun ⟨i, hi⟩ => hvd_not_V' i hi
            have hne0 : vd ≠ V' 0 := hvd_ne_V0
            simp only [vertexFactor, pathProf, hne0, hnot, ↓reduceIte, Function.update_self,
              bernoulliProb]
            cases c vd <;> simp [applyOp]
          rw [hvd_V', one_mul]
          congr 1
          have hprof_vd : pathProf V c op0 vd = .id := by
            unfold pathProf
            have hex : ∃ i : Fin (d + 2), V i = vd := ⟨Fin.last (d + 1), rfl⟩
            simp [hvd_ne_V0, hex]
          simp only [vertexFactor, hprof_vd, applyOp, hs_vd, bernoulliProb, ↓reduceIte]
          have hpa_vd : restrictState (M.pa vd) s =
              restrictState (M.pa vd) (Function.update c vp (s vp)) := by
            funext ⟨u, hu⟩
            simp only [restrictState]
            by_cases hup : u = vp
            · rw [hup]; simp
            · have hunotV : ∀ i : Fin (d + 2), V i ≠ u := by
                intro i hi
                have hjeq := hV.pa_succ_only (Fin.last d) i (hi.symm ▸ hu)
                exact hup (by rw [← hi, hjeq])
              rw [Function.update_of_ne hup, hagree u hunotV]
          rw [hpa_vd]
          cases s vp <;> rfl
        · push Not at hagree
          obtain ⟨v, hv_not, hv_ne⟩ := hagree
          have h1 := prob_pathProf_eq_zero_of_ne M V c s op0 hv_not hv_ne
          have hne_vd : v ≠ vd := fun h => hv_not (Fin.last (d + 1)) h.symm
          have hv_not' : ∀ i : Fin (d + 1), V' i ≠ v := fun i => hv_not i.castSucc
          have hv_ne' : Function.update s vd (c vd) v ≠ c v := by
            rwa [Function.update_of_ne hne_vd]
          have h2 := prob_pathProf_eq_zero_of_ne M V' c (Function.update s vd (c vd)) op0 hv_not' hv_ne'
          rw [h1, h2, mul_zero]
      -- Now sum over `s` with `s vd = true` and re-index via `s ↦ Function.update s vd (c vd)`
      unfold pathEndProb
      have hsum1 :
          (∑ s : State m with s vd = true, prob M (pathProf V c op0) s) =
          ∑ s : State m with s vd = c vd,
            (if s vp then q1 else q0) * prob M (pathProf V' c op0) s := by
        refine Finset.sum_bij (fun s _ => Function.update s vd (c vd)) ?_ ?_ ?_ ?_
        · intro s _; simp
        · intro s1 hs1 s2 hs2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
          funext v
          by_cases hv : v = vd
          · rw [hv, hs1, hs2]
          · have := congr_fun heq v; simpa [Function.update_of_ne hv] using this
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨Function.update s vd true, by simp, ?_⟩
          funext v
          by_cases hv : v = vd
          · rw [hv]; simp [hs]
          · simp [Function.update_of_ne hv]
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rw [hprob_rel s hs, Function.update_of_ne hvp_ne_vd]
      have hsum2 :
          (∑ s : State m with s vd = c vd,
            (if s vp then q1 else q0) * prob M (pathProf V' c op0) s) =
          ∑ s : State m,
            (if s vp then q1 else q0) * prob M (pathProf V' c op0) s := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro s _ hs_not
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs_not
        rw [prob_pathProf_eq_zero_of_ne M V' c s op0 hvd_not_V' hs_not, mul_zero]
      have hsum3 :
          (∑ s : State m, (if s vp then q1 else q0) * prob M (pathProf V' c op0) s) =
          q0 * (∑ s : State m, prob M (pathProf V' c op0) s) +
          (q1 - q0) * (∑ s : State m with s vp = true, prob M (pathProf V' c op0) s) := by
        have hdecomp : ∀ s : State m,
            (if s vp then q1 else q0) * prob M (pathProf V' c op0) s =
            q0 * prob M (pathProf V' c op0) s +
            (if s vp = true then (q1 - q0) * prob M (pathProf V' c op0) s else 0) := by
          intro s
          cases s vp
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          · rw [if_pos rfl, if_pos rfl]; ring
        rw [Finset.sum_congr rfl fun s _ => hdecomp s]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
      change (∑ s : State m with s vd = true, prob M (pathProf V c op0) s) =
        q0 + (q1 - q0) * (∑ s : State m with s vp = true, prob M (pathProf V' c op0) s)
      rw [hsum1, hsum2, hsum3, sum_prob_eq_one, mul_one]
    rw [hstep, hβ' op0, Fin.prod_univ_castSucc]
    have hprod_eq :
        (∏ i : Fin d,
          (M.cpt (V' i.succ) (restrictState (M.pa (V' i.succ)) (Function.update c (V' i.castSucc) true)) -
           M.cpt (V' i.succ) (restrictState (M.pa (V' i.succ)) (Function.update c (V' i.castSucc) false)))) =
        ∏ i : Fin d,
          (M.cpt (V i.castSucc.succ) (restrictState (M.pa (V i.castSucc.succ)) (Function.update c (V i.castSucc.castSucc) true)) -
           M.cpt (V i.castSucc.succ) (restrictState (M.pa (V i.castSucc.succ)) (Function.update c (V i.castSucc.castSucc) false))) := by
      refine Finset.prod_congr rfl fun i _ => rfl
    rw [hprod_eq]
    have hlast : (Fin.last d).succ = Fin.last (d + 1) := rfl
    have h0eq : V' 0 = V 0 := rfl
    rw [h0eq]
    dsimp only [q0, q1, vd, vp]
    rw [hlast]
    ring

/-- Behavioral-transform evaluation along a chordless path ending at `V d ∈ O ∪ Z`
    with `V 0, ..., V (d-1) ∉ O ∪ Z`:
    - If `V d ∈ O`, use mask `{V d}` at `w = update c (V d) true`, slope factor `g (update c (V d) true)`.
    - If `V d ∈ Z \ O`, use mask `∅`, slope factor `g (update c (V d) true) - g (update c (V d) false)`. -/
lemma delta_pathProf_obs {m d : ℕ} (M : CBN m) (Z : Finset (Fin m)) (g : State m → ℝ)
    (hgZ : ∀ c₁ c₂, agreesOn Z c₁ c₂ → g c₁ = g c₂)
    (V : Fin (d + 1) → Fin m) (hV_notZ : ∀ i : Fin d, V i.castSucc ∉ Z)
    (c : State m) (op0 : LocalOp) :
    delta M g {V (Fin.last d)} (pathProf V c op0) (Function.update c (V (Fin.last d)) true) =
      pathEndProb M V c op0 true * g (Function.update c (V (Fin.last d)) true) := by
  unfold delta pathEndProb
  rw [Finset.sum_mul]
  have hfilt :
      Finset.univ.filter (fun s : State m =>
        agreesOn {V (Fin.last d)} s (Function.update c (V (Fin.last d)) true)) =
      Finset.univ.filter (fun s : State m => s (V (Fin.last d)) = true) := by
    ext s; simp [agreesOn]
  rw [hfilt]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  by_cases hagree : ∀ v : Fin m, (∀ i : Fin (d + 1), V i ≠ v) → s v = c v
  · congr 1
    apply hgZ
    intro u hu
    by_cases hud : u = V (Fin.last d)
    · rw [hud]; simp [hs]
    · have hunot : ∀ i : Fin (d + 1), V i ≠ u := by
        intro i hi
        by_cases hil : i = Fin.last d
        · rw [hil] at hi; exact hud hi.symm
        · exact hV_notZ (i.castPred hil) (by simpa using hi.symm ▸ hu)
      simp [Function.update_of_ne hud, hagree u hunot]
  · push Not at hagree
    obtain ⟨v, hv_not, hv_ne⟩ := hagree
    rw [prob_pathProf_eq_zero_of_ne M V c s op0 hv_not hv_ne, zero_mul, zero_mul]

lemma delta_pathProf_hidden {m d : ℕ} (M : CBN m) (Z : Finset (Fin m)) (g : State m → ℝ)
    (hgZ : ∀ c₁ c₂, agreesOn Z c₁ c₂ → g c₁ = g c₂)
    (V : Fin (d + 1) → Fin m) (hV_notZ : ∀ i : Fin d, V i.castSucc ∉ Z)
    (c : State m) (op0 : LocalOp) :
    delta M g ∅ (pathProf V c op0) c =
      g (Function.update c (V (Fin.last d)) false) +
      pathEndProb M V c op0 true *
        (g (Function.update c (V (Fin.last d)) true) -
         g (Function.update c (V (Fin.last d)) false)) := by
  let vd := V (Fin.last d)
  let g0v := g (Function.update c vd false)
  let g1v := g (Function.update c vd true)
  unfold delta pathEndProb
  have hfilt : Finset.univ.filter (fun s : State m => agreesOn ∅ s c) = Finset.univ := by
    ext s; simp [agreesOn]
  rw [hfilt]
  have hterm : ∀ s : State m, prob M (pathProf V c op0) s * g s =
      prob M (pathProf V c op0) s * g0v +
      (if s vd = true then prob M (pathProf V c op0) s * (g1v - g0v) else 0) := by
    intro s
    by_cases hagree : ∀ v : Fin m, (∀ i : Fin (d + 1), V i ≠ v) → s v = c v
    · have hgs : g s = g (Function.update c vd (s vd)) := by
        apply hgZ
        intro u hu
        by_cases hud : u = vd
        · rw [hud]; simp
        · have hunot : ∀ i : Fin (d + 1), V i ≠ u := by
            intro i hi
            by_cases hil : i = Fin.last d
            · rw [hil] at hi; exact hud hi.symm
            · exact hV_notZ (i.castPred hil) (by simpa using hi.symm ▸ hu)
          simp [Function.update_of_ne hud, hagree u hunot]
      rw [hgs]
      cases s vd
      · simp [g0v]
      · simp [g0v, g1v]; ring
    · push Not at hagree
      obtain ⟨v, hv_not, hv_ne⟩ := hagree
      rw [prob_pathProf_eq_zero_of_ne M V c s op0 hv_not hv_ne]
      simp
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob_eq_one, one_mul,
    ← Finset.sum_filter, ← Finset.sum_mul]

/-- Cumulative ancestor layers from `L0 = O ∪ Z` in DAG `G`. -/
def cumLayer {m : ℕ} (G : DAG m) (L0 : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => L0
  | k + 1 => cumLayer G L0 k ∪ Finset.univ.filter (fun v => ∃ w ∈ cumLayer G L0 k, v ∈ G.pa w)

lemma cumLayer_mono {m : ℕ} (G : DAG m) (L0 : Finset (Fin m)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    cumLayer G L0 k₁ ⊆ cumLayer G L0 k₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih Finset.subset_union_left

lemma mem_cumLayer_succ_of_pa {m : ℕ} (G : DAG m) (L0 : Finset (Fin m)) {k : ℕ} {u w : Fin m}
    (hw : w ∈ cumLayer G L0 k) (hu : u ∈ G.pa w) : u ∈ cumLayer G L0 (k + 1) := by
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, w, hw, hu⟩)

lemma reaches_mem_cumLayer {m : ℕ} (G : DAG m) (L0 : Finset (Fin m)) {u t : Fin m}
    (h : Reaches G u t) (ht : t ∈ L0) : ∃ k : ℕ, u ∈ cumLayer G L0 k := by
  induction h with
  | refl v => exact ⟨0, ht⟩
  | step huv _ ih =>
    obtain ⟨k, hk⟩ := ih ht
    exact ⟨k + 1, mem_cumLayer_succ_of_pa G L0 hk huv⟩

lemma cumLayer_stabilizes {m : ℕ} (G : DAG m) (L0 : Finset (Fin m)) :
    ∀ k : ℕ, cumLayer G L0 k ⊆ cumLayer G L0 m := by
  -- Pigeonhole on cardinalities `0 ≤ card (cumLayer 0) ≤ ... ≤ m`:
  have hstep : ∃ k ≤ m, cumLayer G L0 (k + 1) = cumLayer G L0 k := by
    by_contra hall
    push Not at hall
    have hstrict : ∀ k ≤ m + 1, k ≤ (cumLayer G L0 k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hj : j ≤ m := by omega
        have hsub : cumLayer G L0 j ⊆ cumLayer G L0 (j + 1) := Finset.subset_union_left
        have hne : cumLayer G L0 (j + 1) ≠ cumLayer G L0 j := hall j hj
        have hlt : (cumLayer G L0 j).card < (cumLayer G L0 (j + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
        have := ih (by omega)
        omega
    have hbig := hstrict (m + 1) le_rfl
    have hle : (cumLayer G L0 (m + 1)).card ≤ m := by
      simpa using Finset.card_le_univ (cumLayer G L0 (m + 1))
    omega
  obtain ⟨k0, hk0_le, hk0_eq⟩ := hstep
  have hfix : ∀ n : ℕ, cumLayer G L0 (k0 + n) = cumLayer G L0 k0 := by
    intro n
    induction n with
    | zero => rfl
    | succ j ih =>
      show cumLayer G L0 (k0 + j) ∪
          Finset.univ.filter (fun v => ∃ w ∈ cumLayer G L0 (k0 + j), v ∈ G.pa w) =
          cumLayer G L0 k0
      rw [ih]
      exact hk0_eq
  intro k
  by_cases hk : k ≤ m
  · exact cumLayer_mono G L0 hk
  · have h1 : cumLayer G L0 k = cumLayer G L0 k0 := by
      have : k = k0 + (k - k0) := by omega
      rw [this, hfix]
    rw [h1]
    exact cumLayer_mono G L0 hk0_le

/-- Every vertex in `cumLayer G L0 d \ cumLayer G L0 (d - 1)` has a chordless path
    of length `d` to `L0` whose interior vertices all lie outside `L0` and whose
    strictly later vertices all lie in `cumLayer G L0 (d - 1)`. -/
lemma exists_shortest_path_to_L0 {m : ℕ} (G : DAG m) (L0 : Finset (Fin m)) :
    ∀ (d : ℕ) (v : Fin m),
      v ∈ cumLayer G L0 d → (∀ k < d, v ∉ cumLayer G L0 k) →
      ∃ V : Fin (d + 1) → Fin m,
        V 0 = v ∧
        V (Fin.last d) ∈ L0 ∧
        (∀ i : Fin d, V i.castSucc ∉ L0) ∧
        (∀ i : Fin d, V i.succ ∈ cumLayer G L0 (d - 1)) ∧
        IsChordlessPath G V := by
  intro d
  induction d with
  | zero =>
    intro v hv _
    refine ⟨fun _ => v, rfl, hv, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    exact
      { inj := fun i j _ => Fin.ext (by omega)
        pa0_disj := fun _ h => lt_irrefl _ (G.acyclic h)
        pa_succ_mem := fun i => Fin.elim0 i
        pa_succ_only := fun i => Fin.elim0 i }
  | succ d ih =>
    intro v hv hmin
    have hnotd : v ∉ cumLayer G L0 d := hmin d (Nat.lt_succ_self d)
    have hmem_filt : v ∈ Finset.univ.filter (fun x => ∃ w ∈ cumLayer G L0 d, x ∈ G.pa w) := by
      rcases Finset.mem_union.mp hv with h | h
      · exact absurd h hnotd
      · exact h
    obtain ⟨w, hw_mem, hvw⟩ := (Finset.mem_filter.mp hmem_filt).2
    -- Notice `w` cannot lie in `cumLayer G L0 k` for any `k < d`, else `v ∈ cumLayer G L0 (k + 1)` with `k + 1 ≤ d`!
    have hw_min : ∀ k < d, w ∉ cumLayer G L0 k := by
      intro k hk hwk
      have hv_k1 : v ∈ cumLayer G L0 (k + 1) := mem_cumLayer_succ_of_pa G L0 hwk hvw
      exact hmin (k + 1) (by omega) hv_k1
    obtain ⟨W, hW0, hWlast, hWnotL0, hWsucc, hWchord⟩ := ih w hw_mem hw_min
    let V : Fin (d + 2) → Fin m := Fin.cons v W
    have hV_ord : ∀ i : Fin (d + 2), ∀ j : Fin (d + 2), i < j → G.ord (V i) < G.ord (V j) := by
      have hstep_ord : ∀ k : Fin (d + 1), G.ord (V k.castSucc) < G.ord (V k.succ) := by
        intro k
        refine Fin.cases ?_ ?_ k
        · simp only [V, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
          rw [hW0]; exact G.acyclic hvw
        · intro j
          simp only [V, Fin.castSucc_succ, Fin.cons_succ]
          exact G.acyclic (hWchord.pa_succ_mem j)
      intro i j hij
      have hdiff : ∀ n : ℕ, ∀ (a b : Fin (d + 2)), b.val = a.val + n + 1 →
          G.ord (V a) < G.ord (V b) := by
        intro n
        induction n with
        | zero =>
          intro a b hab
          have ha_lt : a.val < d + 1 := by omega
          let k : Fin (d + 1) := ⟨a.val, ha_lt⟩
          have ha_eq : a = k.castSucc := Fin.ext rfl
          have hb_eq : b = k.succ := Fin.ext (by simp [k]; omega)
          rw [ha_eq, hb_eq]; exact hstep_ord k
        | succ n ihn =>
          intro a b hab
          have hm_lt : a.val + n + 1 < d + 2 := by omega
          let mid : Fin (d + 2) := ⟨a.val + n + 1, hm_lt⟩
          have h1 : G.ord (V a) < G.ord (V mid) := ihn a mid rfl
          have hmid_lt : mid.val < d + 1 := by simp [mid]; omega
          let k : Fin (d + 1) := ⟨mid.val, hmid_lt⟩
          have hmid_eq : mid = k.castSucc := Fin.ext rfl
          have hb_eq : b = k.succ := Fin.ext (by simp [k, mid]; omega)
          exact lt_trans h1 (by rw [hmid_eq, hb_eq]; exact hstep_ord k)
      exact hdiff (j.val - i.val - 1) i j (by omega)
    refine ⟨V, rfl, hWlast, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [V, Fin.castSucc_zero, Fin.cons_zero]
        exact hmin 0 (Nat.succ_pos d)
      · intro j; simpa [V] using hWnotL0 j
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [V, Fin.cons_succ, Nat.add_sub_cancel]
        rw [hW0]; exact hw_mem
      · intro j
        simp only [V, Fin.cons_succ, Nat.add_sub_cancel]
        exact cumLayer_mono G L0 (Nat.sub_le d 1) (hWsucc j)
    · exact
        { inj := by
            intro i j hij
            rcases lt_trichotomy i j with hlt | heq | hgt
            · exact absurd (congrArg G.ord hij) (ne_of_lt (hV_ord i j hlt))
            · exact heq
            · exact absurd (congrArg G.ord hij) (ne_of_gt (hV_ord j i hgt))
          pa0_disj := by
            intro i hi
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact lt_irrefl _ (G.acyclic hi)
            · have h1 := G.acyclic hi
              have h2 := hV_ord 0 j.succ (Fin.succ_pos j)
              omega
          pa_succ_mem := by
            intro i
            refine Fin.cases ?_ ?_ i
            · simp only [V, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
              rw [hW0]; exact hvw
            · intro j; simpa [V] using hWchord.pa_succ_mem j
          pa_succ_only := by
            intro i j
            refine Fin.cases ?_ ?_ i
            · intro hj
              rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
              · rfl
              · simp only [V, Fin.cons_succ] at hj
                exact absurd hj (hWchord.pa0_disj k)
            · intro i' hj
              rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
              · simp only [V, Fin.cons_zero, Fin.cons_succ] at hj
                have hwi := hWsucc i'
                have hv_in : v ∈ cumLayer G L0 ((d - 1) + 1) := mem_cumLayer_succ_of_pa G L0 hwi hj
                have hle : (d - 1) + 1 ≤ d := by
                  have : d ≠ 0 := by rintro rfl; exact Fin.elim0 i'
                  omega
                exact absurd (cumLayer_mono G L0 hle hv_in) hnotd
              · simp only [V, Fin.cons_succ] at hj
                have hk := hWchord.pa_succ_only i' k hj
                simp [hk] }

/-- Edge-context margin condition `|E^G_{u → v, pa'}(θ)| ≥ μ` for all edges of `G`. -/
def SatisfiesEdgeMargins {m : ℕ} (M : CBN m) (μ : ℝ) : Prop :=
  ∀ (v : Fin m) (u : Fin m), u ∈ M.pa v → ∀ (c : State m),
    μ ≤ |M.cpt v (restrictState (M.pa v) (Function.update c u true)) -
         M.cpt v (restrictState (M.pa v) (Function.update c u false))|

/-- Utility-parent margin condition `|D_{z, z_{-z}}(u)| ≥ γ_u` for all hidden `z ∈ Z \ O`. -/
def SatisfiesHiddenUtilMargins {m : ℕ} (O Z : Finset (Fin m)) (g : State m → ℝ) (γ_u : ℝ) : Prop :=
  ∀ z ∈ Z, z ∉ O → ∀ c : State m,
    γ_u ≤ |g (Function.update c z true) - g (Function.update c z false)|

/-- Key Automatic Margin Lemma for `|Z \ O| = 1`: when there is a single hidden utility parent,
    conditions (M2) + (M3) AUTOMATICALLY force `|∂_{z₀} g(c)| ≥ 2 λ ≥ λ` everywhere,
    requiring ZERO utility polynomials! -/
lemma single_hidden_util_margin {m : ℕ} (O Z : Finset (Fin m)) (g : State m → ℝ) {lam : ℝ}
    (hlam0 : 0 < lam)
    (hgZ : ∀ c₁ c₂, agreesOn Z c₁ c₂ → g c₁ = g c₂)
    (hm2 : SatisfiesM2 g lam) (hm3 : SatisfiesM3 O g)
    (hsingle : (Z \ O).card ≤ 1) :
    SatisfiesHiddenUtilMargins O Z g (2 * lam) := by
  intro z hz hzO c
  obtain ⟨⟨cP, hcP_O, hcP_pos⟩, ⟨cM, hcM_O, hcM_neg⟩⟩ := hm3 c
  have hagree_other : ∀ s : State m, agreesOn O s c →
      g s = g (Function.update c z (s z)) := by
    intro s hsO
    apply hgZ
    intro u huZ
    by_cases huz : u = z
    · rw [huz]; simp
    · have huO : u ∈ O := by
        by_contra huNotO
        have h1 : z ∈ Z \ O := Finset.mem_sdiff.mpr ⟨hz, hzO⟩
        have h2 : u ∈ Z \ O := Finset.mem_sdiff.mpr ⟨huZ, huNotO⟩
        have hcard2 : 2 ≤ (Z \ O).card := by
          have hsub : ({u, z} : Finset (Fin m)) ⊆ Z \ O := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h2
            · rw [Finset.mem_singleton.mp hx]; exact h1
          have hpair : ({u, z} : Finset (Fin m)).card = 2 := by
            rw [Finset.card_pair huz]
          linarith [Finset.card_le_card hsub]
        omega
      rw [Function.update_of_ne huz]; exact hsO u huO
  have hP := hagree_other cP hcP_O
  have hM := hagree_other cM hcM_O
  have hP_ge : lam ≤ g (Function.update c z (cP z)) := by
    rw [← hP]; have := hm2 cP; rwa [abs_of_pos hcP_pos] at this
  have hM_le : g (Function.update c z (cM z)) ≤ -lam := by
    rw [← hM]; have := hm2 cM; rw [abs_of_neg hcM_neg] at this; linarith
  cases hczP : cP z <;> cases hczM : cM z
  · rw [hczP] at hP_ge; rw [hczM] at hM_le; linarith
  · rw [hczP] at hP_ge; rw [hczM] at hM_le
    rw [abs_of_neg (by linarith)]; linarith
  · rw [hczP] at hP_ge; rw [hczM] at hM_le
    rw [abs_of_pos (by linarith)]; linarith
  · rw [hczP] at hP_ge; rw [hczM] at hM_le; linarith

/-- Main Layer-by-Layer Global Identification & Quantitative Recovery Theorem:
    For ANY diagram shape `(C, O, Z)`, ANY compatible DAG `G` with all vertices
    within directed distance `dG` of `O ∪ Z`, ANY `M = (G, θ) ∈ M(s, λ)` satisfying
    the linear edge-context margins `|E^G| ≥ μ` and hidden utility-parent margins
    `|D^{O,Z}| ≥ γ_u`, and ANY ambient `M' = (G', θ') ∈ M(s, λ)` with
    `‖Δ_M - Δ_{M'}‖_∞ ≤ η`:
    if `η < λ · min(λ, γ_u) · μ^{dG} / 8`, then `G' = G` (exact parent equality
    for every vertex!) AND every CPT entry satisfies
    `|θ'_{v | pa} - θ_{v | pa}| ≤ 4 η / (min(λ, γ_u) · μ^{dG})`. -/
theorem global_ident_and_modulus {m dG : ℕ} (O Z : Finset (Fin m)) (g : State m → ℝ)
    {lam μ γu η : ℝ} (hlam0 : 0 < lam) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγu0 : 0 < γu)
    (hgZ : ∀ c₁ c₂, agreesOn Z c₁ c₂ → g c₁ = g c₂)
    (M M' : CBN m)
    (hM : InMarginClass O Z g lam M) (hM' : InMarginClass O Z g lam M')
    (hEdge : SatisfiesEdgeMargins M μ)
    (hUtil : SatisfiesHiddenUtilMargins O Z g γu)
    (hdepth : ∀ v : Fin m, v ∈ cumLayer M.toDAG (O ∪ Z) dG)
    (hdelta : ∀ (O' : Finset (Fin m)), O' ⊆ O → ∀ (σ : Profile m) (w : State m),
      |delta M g O' σ w - delta M' g O' σ w| ≤ η)
    (hη_small : η < lam * min lam γu * μ ^ dG / 8) :
    (∀ v : Fin m, M'.pa v = M.pa v) ∧
    (∀ (v : Fin m) (c : State m),
      |M'.cpt v (restrictState (M'.pa v) c) - M.cpt v (restrictState (M.pa v) c)|
        ≤ 4 * η / (min lam γu * μ ^ dG)) := by
  let L0 := O ∪ Z
  let γmin := min lam γu
  have hγmin_pos : 0 < γmin := lt_min hlam0 hγu0
  have hden_pos : ∀ k : ℕ, 0 < γmin * μ ^ k := fun k => mul_pos hγmin_pos (pow_pos hμ0 k)
  -- Helper: from a chordless path `V` in BOTH `M` and `M'` ending in `L0`, bound `|p0' - p0|`!
  have hpath_bound : ∀ {k : ℕ} (hk : k ≤ dG) (V : Fin (k + 1) → Fin m),
      V (Fin.last k) ∈ L0 →
      (∀ i : Fin k, V i.castSucc ∉ L0) →
      IsChordlessPath M.toDAG V → IsChordlessPath M'.toDAG V →
      ∀ c : State m,
        |M'.cpt (V 0) (restrictState (M'.pa (V 0)) c) -
         M.cpt (V 0) (restrictState (M.pa (V 0)) c)| ≤ 4 * η / (γmin * μ ^ dG) := by
    intro k hk V hVlast hVnotL0 hVM hVM' c
    have hVnotZ : ∀ i : Fin k, V i.castSucc ∉ Z := fun i h =>
      hVnotL0 i (Finset.mem_union_right O h)
    obtain ⟨βM, hβM⟩ := pathEndProb_formula M V hVM c
    obtain ⟨βM', hβM'⟩ := pathEndProb_formula M' V hVM' c
    set p0 := M.cpt (V 0) (restrictState (M.pa (V 0)) c)
    set p0' := M'.cpt (V 0) (restrictState (M'.pa (V 0)) c)
    set S_M := ∏ i : Fin k,
      (M.cpt (V i.succ) (restrictState (M.pa (V i.succ)) (Function.update c (V i.castSucc) true)) -
       M.cpt (V i.succ) (restrictState (M.pa (V i.succ)) (Function.update c (V i.castSucc) false)))
    set S_M' := ∏ i : Fin k,
      (M'.cpt (V i.succ) (restrictState (M'.pa (V i.succ)) (Function.update c (V i.castSucc) true)) -
       M'.cpt (V i.succ) (restrictState (M'.pa (V i.succ)) (Function.update c (V i.castSucc) false)))
    have hS_M_ge : μ ^ k ≤ |S_M| := by
      dsimp only [S_M]
      rw [Finset.abs_prod]
      calc μ ^ k = ∏ _i : Fin k, μ := by simp
        _ ≤ ∏ i : Fin k, |M.cpt (V i.succ) (restrictState (M.pa (V i.succ)) (Function.update c (V i.castSucc) true)) -
            M.cpt (V i.succ) (restrictState (M.pa (V i.succ)) (Function.update c (V i.castSucc) false))| := by
            refine Finset.prod_le_prod (fun _ _ => le_of_lt hμ0) fun i _ => ?_
            exact hEdge (V i.succ) (V i.castSucc) (hVM.pa_succ_mem i) c
    have hμpow : μ ^ dG ≤ μ ^ k := pow_le_pow_of_le_one (le_of_lt hμ0) hμ1 hk
    have happly : ∀ (mask : Finset (Fin m)) (hmask : mask ⊆ O) (w : State m) (γ : ℝ),
        γmin ≤ |γ| →
        (∀ op0 : LocalOp, delta M g mask (pathProf V c op0) w -
            delta M g mask (pathProf V c .zero) w =
            γ * (applyOp op0 p0 * S_M)) →
        (∀ op0 : LocalOp, delta M' g mask (pathProf V c op0) w -
            delta M' g mask (pathProf V c .zero) w =
            γ * (applyOp op0 p0' * S_M')) →
        |p0' - p0| ≤ 4 * η / (γmin * μ ^ dG) := by
      intro mask hmask w γ hγ hM_eq hM'_eq
      let A := delta M g mask (pathProf V c .id) w - delta M g mask (pathProf V c .zero) w
      let B := delta M g mask (pathProf V c .one) w - delta M g mask (pathProf V c .zero) w
      let A' := delta M' g mask (pathProf V c .id) w - delta M' g mask (pathProf V c .zero) w
      let B' := delta M' g mask (pathProf V c .one) w - delta M' g mask (pathProf V c .zero) w
      have hA_eq : A = B * p0 := by
        dsimp only [A, B]; rw [hM_eq .id, hM_eq .one]; simp [applyOp]; ring
      have hA'_eq : A' = B' * p0' := by
        dsimp only [A', B']; rw [hM'_eq .id, hM'_eq .one]; simp [applyOp]; ring
      have hdA : |A' - A| ≤ 2 * η := by
        dsimp only [A, A']
        have h1 := hdelta mask hmask (pathProf V c .id) w
        have h2 := hdelta mask hmask (pathProf V c .zero) w
        have heq : delta M' g mask (pathProf V c .id) w - delta M' g mask (pathProf V c .zero) w -
            (delta M g mask (pathProf V c .id) w - delta M g mask (pathProf V c .zero) w) =
            (delta M' g mask (pathProf V c .id) w - delta M g mask (pathProf V c .id) w) +
            (delta M g mask (pathProf V c .zero) w - delta M' g mask (pathProf V c .zero) w) := by ring
        rw [heq]
        calc |(delta M' g mask (pathProf V c .id) w - delta M g mask (pathProf V c .id) w) +
              (delta M g mask (pathProf V c .zero) w - delta M' g mask (pathProf V c .zero) w)|
            ≤ |delta M' g mask (pathProf V c .id) w - delta M g mask (pathProf V c .id) w| +
              |delta M g mask (pathProf V c .zero) w - delta M' g mask (pathProf V c .zero) w| :=
              abs_add_le _ _
          _ ≤ η + η := add_le_add (by rwa [abs_sub_comm]) h2
          _ = 2 * η := by ring
      have hdB : |B' - B| ≤ 2 * η := by
        dsimp only [B, B']
        have h1 := hdelta mask hmask (pathProf V c .one) w
        have h2 := hdelta mask hmask (pathProf V c .zero) w
        have heq : delta M' g mask (pathProf V c .one) w - delta M' g mask (pathProf V c .zero) w -
            (delta M g mask (pathProf V c .one) w - delta M g mask (pathProf V c .zero) w) =
            (delta M' g mask (pathProf V c .one) w - delta M g mask (pathProf V c .one) w) +
            (delta M g mask (pathProf V c .zero) w - delta M' g mask (pathProf V c .zero) w) := by ring
        rw [heq]
        calc |(delta M' g mask (pathProf V c .one) w - delta M g mask (pathProf V c .one) w) +
              (delta M g mask (pathProf V c .zero) w - delta M' g mask (pathProf V c .zero) w)|
            ≤ |delta M' g mask (pathProf V c .one) w - delta M g mask (pathProf V c .one) w| +
              |delta M g mask (pathProf V c .zero) w - delta M' g mask (pathProf V c .zero) w| :=
              abs_add_le _ _
          _ ≤ η + η := add_le_add (by rwa [abs_sub_comm]) h2
          _ = 2 * η := by ring
      have hB_ge : γmin * μ ^ dG ≤ |B| := by
        dsimp only [B]; rw [hM_eq .one]; simp only [applyOp, one_mul, abs_mul]
        calc γmin * μ ^ dG ≤ γmin * μ ^ k := mul_le_mul_of_nonneg_left hμpow (le_of_lt hγmin_pos)
          _ ≤ |γ| * |S_M| := mul_le_mul hγ hS_M_ge (le_of_lt (pow_pos hμ0 k)) (abs_nonneg _)
      exact affine_ratio_stability hA_eq hA'_eq (M'.cpt_mem _ _) hdA hdB (hden_pos dG) hB_ge
    by_cases hobs : V (Fin.last k) ∈ O
    · apply happly {V (Fin.last k)} (Finset.singleton_subset_iff.mpr hobs)
        (Function.update c (V (Fin.last k)) true) (g (Function.update c (V (Fin.last k)) true))
      · exact le_trans (min_le_left lam γu) (hM.m2 _)
      · intro op0
        rw [delta_pathProf_obs M Z g hgZ V hVnotZ c op0,
            delta_pathProf_obs M Z g hgZ V hVnotZ c .zero,
            hβM op0, hβM .zero]
        have hz : applyOp .zero p0 = 0 := rfl
        change (βM + applyOp op0 p0 * S_M) * g (Function.update c (V (Fin.last k)) true) -
          (βM + applyOp .zero p0 * S_M) * g (Function.update c (V (Fin.last k)) true) = _
        rw [hz]; ring
      · intro op0
        rw [delta_pathProf_obs M' Z g hgZ V hVnotZ c op0,
            delta_pathProf_obs M' Z g hgZ V hVnotZ c .zero,
            hβM' op0, hβM' .zero]
        have hz : applyOp .zero p0' = 0 := rfl
        change (βM' + applyOp op0 p0' * S_M') * g (Function.update c (V (Fin.last k)) true) -
          (βM' + applyOp .zero p0' * S_M') * g (Function.update c (V (Fin.last k)) true) = _
        rw [hz]; ring
    · have hZ : V (Fin.last k) ∈ Z := by
        rcases Finset.mem_union.mp hVlast with h | h
        · exact absurd h hobs
        · exact h
      apply happly ∅ (Finset.empty_subset O) c
        (g (Function.update c (V (Fin.last k)) true) - g (Function.update c (V (Fin.last k)) false))
      · exact le_trans (min_le_right lam γu) (hUtil (V (Fin.last k)) hZ hobs c)
      · intro op0
        rw [delta_pathProf_hidden M Z g hgZ V hVnotZ c op0,
            delta_pathProf_hidden M Z g hgZ V hVnotZ c .zero,
            hβM op0, hβM .zero]
        have hz : applyOp .zero p0 = 0 := rfl
        change (g (Function.update c (V (Fin.last k)) false) + (βM + applyOp op0 p0 * S_M) * _) -
          (g (Function.update c (V (Fin.last k)) false) + (βM + applyOp .zero p0 * S_M) * _) = _
        rw [hz]; ring
      · intro op0
        rw [delta_pathProf_hidden M' Z g hgZ V hVnotZ c op0,
            delta_pathProf_hidden M' Z g hgZ V hVnotZ c .zero,
            hβM' op0, hβM' .zero]
        have hz : applyOp .zero p0' = 0 := rfl
        change (g (Function.update c (V (Fin.last k)) false) + (βM' + applyOp op0 p0' * S_M') * _) -
          (g (Function.update c (V (Fin.last k)) false) + (βM' + applyOp .zero p0' * S_M') * _) = _
        rw [hz]; ring
  -- Helper: if `|p'(c) - p(c)| < lam / 2` for ALL `c`, then `M'.pa v = M.pa v`!
  have hpa_of_close : ∀ (v : Fin m),
      (∀ c : State m,
        |M'.cpt v (restrictState (M'.pa v) c) - M.cpt v (restrictState (M.pa v) c)| < lam / 2) →
      M'.pa v = M.pa v := by
    intro v hclose
    ext u
    constructor
    · intro huM'
      by_contra huM
      obtain ⟨a, ha⟩ := hM'.m4 v u huM'
      let c0 : State m := fun w => if hw : w ∈ M'.pa v then a ⟨w, hw⟩ else false
      have hupd_eq : ∀ b : Bool,
          restrictState (M'.pa v) (Function.update c0 u b) = Function.update a ⟨u, huM'⟩ b := by
        intro b; funext ⟨w, hw⟩
        by_cases hwu : w = u
        · subst hwu; simp [restrictState]
        · have hne_sub : (⟨w, hw⟩ : M'.pa v) ≠ ⟨u, huM'⟩ := fun h => hwu (congrArg Subtype.val h)
          simp [restrictState, c0, hw, Function.update_of_ne hwu, Function.update_of_ne hne_sub]
      have hM_same :
          M.cpt v (restrictState (M.pa v) (Function.update c0 u true)) =
          M.cpt v (restrictState (M.pa v) (Function.update c0 u false)) := by
        congr 1; funext ⟨w, hw⟩
        have hwu : w ≠ u := fun h => huM (h ▸ hw)
        simp [restrictState, Function.update_of_ne hwu]
      have h1 := hclose (Function.update c0 u true)
      have h2 := hclose (Function.update c0 u false)
      rw [hupd_eq true] at h1; rw [hupd_eq false] at h2
      have htri : |M'.cpt v (Function.update a ⟨u, huM'⟩ true) -
                   M'.cpt v (Function.update a ⟨u, huM'⟩ false)| < lam := by
        have heq : M'.cpt v (Function.update a ⟨u, huM'⟩ true) -
            M'.cpt v (Function.update a ⟨u, huM'⟩ false) =
            (M'.cpt v (Function.update a ⟨u, huM'⟩ true) -
              M.cpt v (restrictState (M.pa v) (Function.update c0 u true))) +
            (M.cpt v (restrictState (M.pa v) (Function.update c0 u false)) -
              M'.cpt v (Function.update a ⟨u, huM'⟩ false)) := by rw [hM_same]; ring
        rw [heq]
        calc |_ + _| ≤ |M'.cpt v (Function.update a ⟨u, huM'⟩ true) -
                M.cpt v (restrictState (M.pa v) (Function.update c0 u true))| +
              |M.cpt v (restrictState (M.pa v) (Function.update c0 u false)) -
                M'.cpt v (Function.update a ⟨u, huM'⟩ false)| := abs_add_le _ _
          _ < lam / 2 + lam / 2 := add_lt_add h1 (by rwa [abs_sub_comm])
          _ = lam := by ring
      linarith
    · intro huM
      by_contra huM'
      obtain ⟨a, ha⟩ := hM.m4 v u huM
      let c0 : State m := fun w => if hw : w ∈ M.pa v then a ⟨w, hw⟩ else false
      have hupd_eq : ∀ b : Bool,
          restrictState (M.pa v) (Function.update c0 u b) = Function.update a ⟨u, huM⟩ b := by
        intro b; funext ⟨w, hw⟩
        by_cases hwu : w = u
        · subst hwu; simp [restrictState]
        · have hne_sub : (⟨w, hw⟩ : M.pa v) ≠ ⟨u, huM⟩ := fun h => hwu (congrArg Subtype.val h)
          simp [restrictState, c0, hw, Function.update_of_ne hwu, Function.update_of_ne hne_sub]
      have hM'_same :
          M'.cpt v (restrictState (M'.pa v) (Function.update c0 u true)) =
          M'.cpt v (restrictState (M'.pa v) (Function.update c0 u false)) := by
        congr 1; funext ⟨w, hw⟩
        have hwu : w ≠ u := fun h => huM' (h ▸ hw)
        simp [restrictState, Function.update_of_ne hwu]
      have h1 := hclose (Function.update c0 u true)
      have h2 := hclose (Function.update c0 u false)
      rw [hupd_eq true] at h1; rw [hupd_eq false] at h2
      have htri : |M.cpt v (Function.update a ⟨u, huM⟩ true) -
                   M.cpt v (Function.update a ⟨u, huM⟩ false)| < lam := by
        have heq : M.cpt v (Function.update a ⟨u, huM⟩ true) -
            M.cpt v (Function.update a ⟨u, huM⟩ false) =
            (M.cpt v (Function.update a ⟨u, huM⟩ true) -
              M'.cpt v (restrictState (M'.pa v) (Function.update c0 u true))) +
            (M'.cpt v (restrictState (M'.pa v) (Function.update c0 u false)) -
              M.cpt v (Function.update a ⟨u, huM⟩ false)) := by rw [hM'_same]; ring
        rw [heq]
        calc |_ + _| ≤ |M.cpt v (Function.update a ⟨u, huM⟩ true) -
                M'.cpt v (restrictState (M'.pa v) (Function.update c0 u true))| +
              |M'.cpt v (restrictState (M'.pa v) (Function.update c0 u false)) -
                M.cpt v (Function.update a ⟨u, huM⟩ false)| := abs_add_le _ _
          _ < lam / 2 + lam / 2 := add_lt_add (by rwa [abs_sub_comm]) h2
          _ = lam := by ring
      linarith
  have herr_lt : 4 * η / (γmin * μ ^ dG) < lam / 2 := by
    rw [div_lt_iff₀ (hden_pos dG)]; linarith
  -- Strong induction over cumulative layers `k = 0, 1, ..., dG`:
  have hind : ∀ k : ℕ, k ≤ dG →
      ∀ v ∈ cumLayer M.toDAG L0 k,
        M'.pa v = M.pa v ∧
        ∀ c : State m,
          |M'.cpt v (restrictState (M'.pa v) c) - M.cpt v (restrictState (M.pa v) c)|
            ≤ 4 * η / (γmin * μ ^ dG) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk v hv
      by_cases hprev : ∃ j < k, v ∈ cumLayer M.toDAG L0 j
      · obtain ⟨j, hjk, hvj⟩ := hprev
        exact ih j hjk (le_trans (le_of_lt hjk) hk) v hvj
      · push Not at hprev
        obtain ⟨V, hV0, hVlast, hVnotL0, hVsucc, hVM⟩ :=
          exists_shortest_path_to_L0 M.toDAG L0 k v hv hprev
        -- Every `V i.succ` lies in `cumLayer M.toDAG L0 (k - 1)`, so by IH `M'.pa (V i.succ) = M.pa (V i.succ)`!
        have hpa_succ : ∀ i : Fin k, M'.pa (V i.succ) = M.pa (V i.succ) := by
          intro i
          have hk_pos : 0 < k := Fin.pos_iff_nonempty.mpr ⟨i⟩
          have hlt : k - 1 < k := by omega
          exact (ih (k - 1) hlt (le_trans (le_of_lt hlt) hk) (V i.succ) (hVsucc i)).1
        -- Hence `V` is ALSO a chordless path in `M'.toDAG`!
        have hVM' : IsChordlessPath M'.toDAG V := by
          have hord' : ∀ i : Fin k, M'.ord (V i.castSucc) < M'.ord (V i.succ) := fun i =>
            M'.acyclic (by rw [hpa_succ i]; exact hVM.pa_succ_mem i)
          have hord'_lt : ∀ n : ℕ, (hn : n < k) →
              M'.ord (V 0) < M'.ord (V (⟨n, hn⟩ : Fin k).succ) := by
            intro n
            induction n with
            | zero =>
              intro hn
              exact hord' ⟨0, hn⟩
            | succ n ihn =>
              intro hn
              have h1 := ihn (Nat.lt_of_succ_lt hn)
              have h2 := hord' ⟨n + 1, hn⟩
              have heq : (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k).succ =
                  (⟨n + 1, hn⟩ : Fin k).castSucc := Fin.ext rfl
              rw [heq] at h1
              exact lt_trans h1 h2
          exact
            { inj := hVM.inj
              pa0_disj := by
                intro i hi
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                · exact lt_irrefl _ (M'.acyclic hi)
                · have h1 := M'.acyclic hi
                  have h2 := hord'_lt j.val j.isLt
                  have hjeq : (⟨j.val, j.isLt⟩ : Fin k) = j := rfl
                  rw [hjeq] at h2
                  omega
              pa_succ_mem := fun i => by rw [hpa_succ i]; exact hVM.pa_succ_mem i
              pa_succ_only := fun i j hj => by
                rw [hpa_succ i] at hj; exact hVM.pa_succ_only i j hj }
        have hcpt : ∀ c : State m,
            |M'.cpt v (restrictState (M'.pa v) c) - M.cpt v (restrictState (M.pa v) c)|
              ≤ 4 * η / (γmin * μ ^ dG) := by
          rw [← hV0]
          exact hpath_bound hk V hVlast hVnotL0 hVM hVM'
        exact ⟨hpa_of_close v (fun c => lt_of_le_of_lt (hcpt c) herr_lt), hcpt⟩
  exact ⟨fun v => (hind dG le_rfl v (hdepth v)).1,
         fun v c => (hind dG le_rfl v (hdepth v)).2 c⟩

/-- Exponent bound showing `24 / (λ^2 μ^m) ≤ (K / (λ μ))^{m + 1}` for all `m ≥ 2`, `K ≥ m`,
    and `λ, μ ∈ (0, 1/2)`. -/
theorem modulus_le_power {m K : ℕ} {lam μ : ℝ}
    (hm : 2 ≤ m) (hK : m ≤ K)
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    24 / (lam ^ 2 * μ ^ m) ≤ ((K : ℝ) / (lam * μ)) ^ (m + 1) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast le_trans hm hK
  have hinv_lam : (2 : ℝ) ≤ 1 / lam := by rw [le_div_iff₀ hlam0]; linarith
  have hinv_μ : (2 : ℝ) ≤ 1 / μ := by rw [le_div_iff₀ hμ0]; linarith
  have hden : 0 < lam ^ 2 * μ ^ m := by positivity
  rw [div_pow, mul_pow, div_le_div_iff₀ hden (by positivity)]
  have hpow_lam : lam ^ (m + 1) = lam ^ 2 * lam ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow_μ : μ ^ (m + 1) = μ ^ m * μ := by rw [pow_succ]
  have h24 : (24 : ℝ) * lam ^ (m - 1) * μ ≤ (K : ℝ) ^ (m + 1) := by
    have hKpow : (8 : ℝ) ≤ (K : ℝ) ^ (m + 1) := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m + 1) := by gcongr; norm_num; omega
        _ ≤ (K : ℝ) ^ (m + 1) := by gcongr
    have hlampow : lam ^ (m - 1) ≤ (1 / 2 : ℝ) ^ 1 := by
      calc lam ^ (m - 1) ≤ (1 / 2 : ℝ) ^ (m - 1) := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith [pow_nonneg (le_of_lt hlam0) (m - 1)]
  calc 24 * (lam ^ (m + 1) * μ ^ (m + 1))
      = (24 * lam ^ (m - 1) * μ) * (lam ^ 2 * μ ^ m) := by rw [hpow_lam, hpow_μ]; ring
    _ ≤ (K : ℝ) ^ (m + 1) * (lam ^ 2 * μ ^ m) :=
        mul_le_mul_of_nonneg_right h24 (le_of_lt hden)

/-- Sharpness of `λ < 1/3`: for `λ ∈ (1/3, 1/2)`, every model in `M(s, λ)` is edgeless! -/
theorem edgeless_above_one_third {m : ℕ} {lam : ℝ} (hlam : 1 / 3 < lam)
    (M : CBN m) (hm1 : SatisfiesM1 M lam) (hm4 : SatisfiesM4 M lam) :
    ∀ v : Fin m, M.pa v = ∅ := by
  intro v
  by_contra hne
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨a, ha⟩ := hm4 v u hu
  have h1 := hm1 v (Function.update a ⟨u, hu⟩ true)
  have h2 := hm1 v (Function.update a ⟨u, hu⟩ false)
  have hdiff : |M.cpt v (Function.update a ⟨u, hu⟩ true) -
                M.cpt v (Function.update a ⟨u, hu⟩ false)| ≤ 1 - 2 * lam := by
    rw [abs_le]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  linarith

/-- Combined Theorem 2 (a)-(b): Full-strength quantitative recovery from `δ`-optimal
    shared policies (`ShareDeltaOptimalPolicy`) for EVERY diagram shape `(C, O, Z)`! -/
theorem repaired_o24_ident_and_modulus {m dG : ℕ} (O Z : Finset (Fin m)) (g : State m → ℝ)
    {lam μ γu δ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγu0 : 0 < γu)
    (hg1 : ∀ c, |g c| ≤ 1) (hgZ : ∀ c₁ c₂, agreesOn Z c₁ c₂ → g c₁ = g c₂)
    (M M' : CBN m)
    (hM : InMarginClass O Z g lam M) (hM' : InMarginClass O Z g lam M')
    (hEdge : SatisfiesEdgeMargins M μ)
    (hUtil : SatisfiesHiddenUtilMargins O Z g γu)
    (hdepth : ∀ v : Fin m, v ∈ cumLayer M.toDAG (O ∪ Z) dG)
    (hshare : ShareDeltaOptimalPolicy O g δ M M')
    (hδ_small : δ < lam ^ 2 * min lam γu * μ ^ dG / 48) :
    (∀ v : Fin m, M'.pa v = M.pa v) ∧
    (∀ (v : Fin m) (c : State m),
      |M'.cpt v (restrictState (M'.pa v) c) - M.cpt v (restrictState (M.pa v) c)|
        ≤ 24 / (lam * min lam γu * μ ^ dG) * δ) := by
  have hdelta := regret_to_delta_bound O g hlam0 hlam1 hg1 hM.m2 hM.m3 M M' hshare
  have hη : (6 / lam) * δ < lam * min lam γu * μ ^ dG / 8 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlam0]
    nlinarith [hδ_small]
  obtain ⟨hG, hcpt⟩ := global_ident_and_modulus O Z g hlam0 hμ0 hμ1 hγu0 hgZ M M'
    hM hM' hEdge hUtil hdepth hdelta hη
  refine ⟨hG, fun v c => ?_⟩
  have hle := hcpt v c
  have hrew : 4 * (6 / lam * δ) / (min lam γu * μ ^ dG) =
      24 / (lam * min lam γu * μ ^ dG) * δ := by
    have hden1 : lam ≠ 0 := ne_of_gt hlam0
    have hden2 : min lam γu * μ ^ dG ≠ 0 := ne_of_gt (mul_pos (lt_min hlam0 hγu0) (pow_pos hμ0 dG))
    field_simp [hden1, hden2]; ring
  rwa [hrew] at hle

/-- Theorem 1 (Part II): Literal Problem 4.2 (a)-(b) is SOLVED for every diagram shape with
    `|Z \ O| ≤ 1` using ONLY the pure-`θ` edge-context difference polynomials `E^G`! -/
theorem literal_o24_single_hidden {m dG : ℕ} (O Z : Finset (Fin m)) (g : State m → ℝ)
    {lam μ δ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hg1 : ∀ c, |g c| ≤ 1) (hgZ : ∀ c₁ c₂, agreesOn Z c₁ c₂ → g c₁ = g c₂)
    (hsingle : (Z \ O).card ≤ 1)
    (M M' : CBN m)
    (hM : InMarginClass O Z g lam M) (hM' : InMarginClass O Z g lam M')
    (hEdge : SatisfiesEdgeMargins M μ)
    (hdepth : ∀ v : Fin m, v ∈ cumLayer M.toDAG (O ∪ Z) dG)
    (hshare : ShareDeltaOptimalPolicy O g δ M M')
    (hδ_small : δ < lam ^ 3 * μ ^ dG / 48) :
    (∀ v : Fin m, M'.pa v = M.pa v) ∧
    (∀ (v : Fin m) (c : State m),
      |M'.cpt v (restrictState (M'.pa v) c) - M.cpt v (restrictState (M.pa v) c)|
        ≤ 24 / (lam ^ 2 * μ ^ dG) * δ) := by
  have hUtil := single_hidden_util_margin O Z g hlam0 hgZ hM.m2 hM.m3 hsingle
  have hmin : min lam (2 * lam) = lam := min_eq_left (by linarith)
  have hδ' : δ < lam ^ 2 * min lam (2 * lam) * μ ^ dG / 48 := by
    rw [hmin]; linarith [hδ_small]
  obtain ⟨hG, hcpt⟩ := repaired_o24_ident_and_modulus O Z g hlam0 hlam1 hμ0 hμ1 (by linarith)
    hg1 hgZ M M' hM hM' hEdge hUtil hdepth hshare hδ'
  refine ⟨hG, fun v c => ?_⟩
  have h := hcpt v c
  rw [hmin] at h
  have hsq : lam * lam * μ ^ dG = lam ^ 2 * μ ^ dG := by ring
  rwa [hsq] at h

/-- Polynomial list size bound: `2 * ∑_v |Pa(v)| 2^{|Pa(v)| - 1} ≤ m * K(G)`. -/
theorem edge_poly_count_le {m : ℕ} (G : DAG m) :
    2 * ∑ v : Fin m, (G.pa v).card * 2 ^ ((G.pa v).card - 1) ≤ m * G.paramCount := by
  unfold DAG.paramCount
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  cases hcard : (G.pa v).card with
  | zero => simp
  | succ k =>
    have hle : k + 1 ≤ m := by
      have := Finset.card_le_univ (G.pa v); simp [hcard] at this; exact this
    have hpow : 2 * ((k + 1) * 2 ^ k) = (k + 1) * 2 ^ (k + 1) := by rw [pow_succ]; ring
    simp only [Nat.add_sub_cancel, hpow]
    exact Nat.mul_le_mul_right _ hle

/-- Exact 1-coordinate Fubini strip bound: for any index `i0 : Fin (n + 1)`, any measurable
    target function `f : (Fin n → ℝ) → ℝ` depending ONLY on the OTHER `n` coordinates, and
    any `μ > 0`, the Lebesgue measure of `{x ∈ [0,1]^{n+1} | |x i0 - f (remove i0 x)| < μ}`
    is at most `2 μ`!
    This simultaneously proves the exact `≤ 2 μ` measure bound for BOTH two-coordinate edge
    differences `|θ_1 - θ_2| < μ` AND four-coordinate utility differences
    `|u_{11} - u_{01} - u_{10} + u_{00}| < μ`! -/
theorem volume_linear_strip_le {n : ℕ} (i0 : Fin (n + 1)) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) {μ : ℝ} (_hμ : 0 ≤ μ) :
    volume {x : Fin (n + 1) → ℝ |
      (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ |x i0 - f (Fin.removeNth i0 x)| < μ}
      ≤ ENNReal.ofReal (2 * μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i0
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i0
  let S : Set (Fin (n + 1) → ℝ) :=
    {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ |x i0 - f (Fin.removeNth i0 x)| < μ}
  let T : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ (∀ j, p.2 j ∈ Icc (0 : ℝ) 1) ∧ |p.1 - f p.2| < μ}
  have hpre : S = e ⁻¹' T := by
    ext x
    have he_eq : e x = (x i0, Fin.removeNth i0 x) := rfl
    simp only [S, T, mem_preimage, he_eq]
    change ((∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ |x i0 - f (Fin.removeNth i0 x)| < μ) ↔
      (x i0 ∈ Icc (0 : ℝ) 1 ∧ (∀ j, Fin.removeNth i0 x j ∈ Icc (0 : ℝ) 1) ∧
        |x i0 - f (Fin.removeNth i0 x)| < μ)
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨hx i0, fun j => hx (i0.succAbove j), hlt⟩
    · rintro ⟨h1, h2, hlt⟩
      refine ⟨fun i => ?_, hlt⟩
      by_cases hi : i = i0
      · rwa [hi]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact h2 j
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ∈ Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j ∈ Icc (0 : ℝ) 1} := by
      have : {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j ∈ Icc (0 : ℝ) 1} =
          ⋂ j : Fin n, {p : ℝ × (Fin n → ℝ) | p.2 j ∈ Icc (0 : ℝ) 1} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun j =>
        measurableSet_Icc.preimage ((measurable_pi_apply j).comp measurable_snd)
    have h3 : MeasurableSet {p : ℝ × (Fin n → ℝ) | |p.1 - f p.2| < μ} :=
      measurableSet_Iio.preimage
        (continuous_abs.measurable.comp (measurable_fst.sub (hf.comp measurable_snd)))
    have hTeq : T = ({p : ℝ × (Fin n → ℝ) | p.1 ∈ Icc (0 : ℝ) 1} ∩
        {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j ∈ Icc (0 : ℝ) 1}) ∩
        {p : ℝ × (Fin n → ℝ) | |p.1 - f p.2| < μ} := by
      ext p
      change (p.1 ∈ Icc (0 : ℝ) 1 ∧ (∀ j, p.2 j ∈ Icc (0 : ℝ) 1) ∧ |p.1 - f p.2| < μ) ↔
        ((p.1 ∈ Icc (0 : ℝ) 1 ∧ ∀ j, p.2 j ∈ Icc (0 : ℝ) 1) ∧ |p.1 - f p.2| < μ)
      tauto
    rw [hTeq]
    exact (h1.inter h2).inter h3
  change volume S ≤ ENNReal.ofReal (2 * μ)
  rw [hpre, hmp.measure_preimage hT_meas.nullMeasurableSet]
  change (volume.prod volume) T ≤ ENNReal.ofReal (2 * μ)
  rw [Measure.prod_apply_symm hT_meas]
  have hslice : ∀ y : Fin n → ℝ,
      volume ((fun t => (t, y)) ⁻¹' T) ≤
      (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2 * μ)) y := by
    intro y
    by_cases hy : y ∈ univ.pi fun _ : Fin n => Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      have hsub : ((fun t => (t, y)) ⁻¹' T) ⊆ Ioo (f y - μ) (f y + μ) := by
        intro t ht
        have hlt : |t - f y| < μ := ht.2.2
        rw [abs_lt] at hlt
        exact ⟨by linarith, by linarith⟩
      calc volume ((fun t => (t, y)) ⁻¹' T)
          ≤ volume (Ioo (f y - μ) (f y + μ)) := measure_mono hsub
        _ = ENNReal.ofReal ((f y + μ) - (f y - μ)) := Real.volume_Ioo
        _ = ENNReal.ofReal (2 * μ) := by ring_nf
    · rw [indicator_of_notMem hy]
      have hempty : ((fun t => (t, y)) ⁻¹' T) = ∅ := by
        ext t
        change (t ∈ Icc (0 : ℝ) 1 ∧ (∀ j, y j ∈ Icc (0 : ℝ) 1) ∧ |t - f y| < μ) ↔ False
        simp only [iff_false]
        rintro ⟨_, h2, _⟩
        exact hy fun j _ => h2 j
      rw [hempty, measure_empty]
  calc ∫⁻ y, volume ((fun t => (t, y)) ⁻¹' T) ∂volume
      ≤ ∫⁻ y, (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1).indicator
          (fun _ => ENNReal.ofReal (2 * μ)) y ∂volume := lintegral_mono hslice
    _ = ENNReal.ofReal (2 * μ) * volume (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) := by
        rw [lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          setLIntegral_const]
    _ = ENNReal.ofReal (2 * μ) := by
        have hvol1 : volume (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) = 1 := by
          change Measure.pi (fun _ : Fin n => volume) (univ.pi fun _ => Icc (0 : ℝ) 1) = 1
          rw [Measure.pi_pi]
          simp [Real.volume_Icc]
        rw [hvol1, mul_one]

/-- Union bound for any finite family of `R` linear strips on `[0, 1]^{n + 1}`:
    total excluded Lebesgue measure is at most `2 * R * μ`. -/
theorem volume_union_linear_strips_le {n R : ℕ}
    (idx : Fin R → Fin (n + 1)) (fn : ∀ _r : Fin R, (Fin n → ℝ) → ℝ)
    (hfn : ∀ r : Fin R, Measurable (fn r)) {μ : ℝ} (hμ : 0 ≤ μ) :
    volume {x : Fin (n + 1) → ℝ |
      (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∃ r : Fin R, |x (idx r) - fn r (Fin.removeNth (idx r) x)| < μ}
      ≤ ENNReal.ofReal (2 * (R : ℝ) * μ) := by
  have hsub :
      {x : Fin (n + 1) → ℝ | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
        ∃ r : Fin R, |x (idx r) - fn r (Fin.removeNth (idx r) x)| < μ} ⊆
      ⋃ r ∈ (Finset.univ : Finset (Fin R)),
        {x : Fin (n + 1) → ℝ | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
          |x (idx r) - fn r (Fin.removeNth (idx r) x)| < μ} := by
    intro x ⟨hx, r, hr⟩
    exact mem_biUnion (Finset.mem_univ r) ⟨hx, hr⟩
  calc volume _
      ≤ volume (⋃ r ∈ (Finset.univ : Finset (Fin R)),
          {x : Fin (n + 1) → ℝ | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
            |x (idx r) - fn r (Fin.removeNth (idx r) x)| < μ}) := measure_mono hsub
    _ ≤ ∑ r : Fin R, volume {x : Fin (n + 1) → ℝ | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
          |x (idx r) - fn r (Fin.removeNth (idx r) x)| < μ} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _r : Fin R, ENNReal.ofReal (2 * μ) :=
        Finset.sum_le_sum fun r _ => volume_linear_strip_le (idx r) (fn r) (hfn r) hμ
    _ = (R : ENNReal) * ENNReal.ofReal (2 * μ) := by simp
    _ = ENNReal.ofReal (2 * (R : ℝ) * μ) := by
        rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
        congr 1; ring

end PositiveResolution

/-! ## Part 4: Theorem 3 — Unavoidable Depth Dependence on the `m`-Chain -/

namespace ChainLowerBound

/-- Exact volume lower bound for the `m`-chain margin set at `λ = 1 / (3 m)`:
    `(1 - 2/(3m)) * (1 - 1/m)^{2(m-1)} ≥ 1 / 12` for every `m ≥ 2`. -/
theorem chain_volume_lower_bound {m : ℕ} (hm : 2 ≤ m) :
    (1 / 12 : ℝ) ≤ (1 - 2 / (3 * (m : ℝ))) * (1 - 1 / (m : ℝ)) ^ (2 * (m - 1)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  -- Step 1: `(1 + 1/(m-1))^(m-1) ≤ exp 1`
  have h1 : (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) ≤ Real.exp 1 := by
    have hstep := Real.add_one_le_exp (1 / ((m - 1 : ℕ) : ℝ))
    have hnonneg : 0 ≤ 1 + 1 / ((m - 1 : ℕ) : ℝ) := by positivity
    calc (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ (m - 1)
        ≤ (Real.exp (1 / ((m - 1 : ℕ) : ℝ))) ^ (m - 1) :=
          pow_le_pow_left₀ hnonneg (by linarith) _
      _ = Real.exp (((m - 1 : ℕ) : ℝ) * (1 / ((m - 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by congr 1; field_simp [ne_of_gt hm1_pos]
  -- Step 2: `1 - 1/m = (1 + 1/(m-1))⁻¹`, so `(1 - 1/m)^(m-1) ≥ exp (-1)`
  have hinv : (1 - 1 / (m : ℝ)) = (1 + 1 / ((m - 1 : ℕ) : ℝ))⁻¹ := by
    rw [hm1_eq]
    have hne1 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hne2 : (m : ℝ) - 1 ≠ 0 := by linarith [hm1_eq ▸ hm1_pos]
    field_simp [hne1, hne2]; ring
  have hpow1 : (Real.exp 1)⁻¹ ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) := by
    rw [hinv, inv_pow]
    exact inv_anti₀ (by positivity) h1
  -- Step 3: `exp 1 < 2.72`, so `(exp 1)⁻¹ ≥ 1 / 2.8`, hence `(exp 1)⁻² ≥ 1 / 8`
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow2 : (1 / 8 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ (2 * (m - 1)) := by
    have he2 : (1 / 8 : ℝ) ≤ ((Real.exp 1)⁻¹) ^ 2 := by
      rw [inv_pow, one_div]
      have hsq : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_pos 1]
      exact inv_anti₀ (by positivity) hsq
    calc (1 / 8 : ℝ) ≤ ((Real.exp 1)⁻¹) ^ 2 := he2
      _ ≤ ((1 - 1 / (m : ℝ)) ^ (m - 1)) ^ 2 := by gcongr
      _ = (1 - 1 / (m : ℝ)) ^ (2 * (m - 1)) := by rw [← pow_mul, mul_comm]
  -- Step 4: `1 - 2/(3m) ≥ 2/3` since `m ≥ 2`
  have hfirst : (2 / 3 : ℝ) ≤ 1 - 2 / (3 * (m : ℝ)) := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have : 2 / (3 * (m : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  calc (1 / 12 : ℝ) = (2 / 3) * (1 / 8) := by norm_num
    _ ≤ (1 - 2 / (3 * (m : ℝ))) * (1 - 1 / (m : ℝ)) ^ (2 * (m - 1)) :=
        mul_le_mul hfirst hpow2 (by norm_num) (by linarith)

/-- Exact midpoint-policy regret lemma: if `|Δ_M - Δ_{M'}| ≤ η` everywhere, then
    the midpoint decision rule `π(σ) = 1_{Δ_M + Δ_{M'} ≥ 0}` has regret at most `η / 2`
    for BOTH `M` and `M'` simultaneously! -/
theorem share_policy_of_delta_close {m : ℕ} (O : Finset (Fin m)) (g : State m → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (M M' : CBN m)
    (hclose : ∀ (O' : Finset (Fin m)), O' ⊆ O → ∀ (σ : Profile m) (w : State m),
      |delta M g O' σ w - delta M' g O' σ w| ≤ η) :
    ShareDeltaOptimalPolicy O g (η / 2) M M' := by
  intro O' hO' q hq σ₁ σ₂ w
  set x := mixDelta M g O' q σ₁ σ₂ w
  set y := mixDelta M' g O' q σ₁ σ₂ w
  have hxy : |x - y| ≤ η := by
    dsimp only [x, y, mixDelta]
    have h1 := hclose O' hO' σ₁ w
    have h2 := hclose O' hO' σ₂ w
    have heq : (1 - q) * delta M g O' σ₁ w + q * delta M g O' σ₂ w -
        ((1 - q) * delta M' g O' σ₁ w + q * delta M' g O' σ₂ w) =
        (1 - q) * (delta M g O' σ₁ w - delta M' g O' σ₁ w) +
        q * (delta M g O' σ₂ w - delta M' g O' σ₂ w) := by ring
    rw [heq]
    calc |_ + _| ≤ |(1 - q) * (delta M g O' σ₁ w - delta M' g O' σ₁ w)| +
          |q * (delta M g O' σ₂ w - delta M' g O' σ₂ w)| := abs_add_le _ _
      _ = (1 - q) * |delta M g O' σ₁ w - delta M' g O' σ₁ w| +
          q * |delta M g O' σ₂ w - delta M' g O' σ₂ w| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hq.2]), abs_of_nonneg hq.1]
      _ ≤ (1 - q) * η + q * η := add_le_add
          (mul_le_mul_of_nonneg_left h1 (by linarith [hq.2]))
          (mul_le_mul_of_nonneg_left h2 hq.1)
      _ = η := by ring
  have hxy_le := abs_le.mp hxy
  by_cases hsum : 0 ≤ x + y
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · unfold sliceRegret; simp only [one_mul]
      rcases le_or_gt x 0 with hx | hx
      · rw [max_eq_right hx]; linarith
      · rw [max_eq_left (le_of_lt hx)]; linarith
    · unfold sliceRegret; simp only [one_mul]
      rcases le_or_gt y 0 with hy | hy
      · rw [max_eq_right hy]; linarith
      · rw [max_eq_left (le_of_lt hy)]; linarith
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · unfold sliceRegret; simp only [zero_mul, sub_zero]
      rcases le_or_gt x 0 with hx | hx
      · rw [max_eq_right hx]; linarith
      · rw [max_eq_left (le_of_lt hx)]; linarith
    · unfold sliceRegret; simp only [zero_mul, sub_zero]
      rcases le_or_gt y 0 with hy | hy
      · rw [max_eq_right hy]; linarith
      · rw [max_eq_left (le_of_lt hy)]; linarith

/-- Exact `m`-chain transform sensitivity: on the directed chain `C_{m-1} → ... → C_0`
    with `O = ∅`, `Z = {C_0}`, `g(c) = if c 0 then 1 else -1`, perturbing ONLY the root
    probability `P(C_{m-1} = 1)` by `ε` shifts `Δ_M(σ)` by at most `2 (∏ |α_i|) |ε|`
    across EVERY profile `σ ∈ Profile m`! -/
def chainDAG (m : ℕ) : DAG m where
  pa v := if h : v.val + 1 < m then {⟨v.val + 1, h⟩} else ∅
  ord v := m - v.val
  acyclic := by
    intro u v huv
    split_ifs at huv with h
    · rw [Finset.mem_singleton] at huv
      subst huv; simp; omega
    · exact absurd huv (Finset.notMem_empty u)

/-- Dual marginalization lemma: summing `∏ v ∈ T, vertexFactor` over a descendant-closed
    set `T` (fixing `Tᶜ` to `base`) equals `1`! -/
lemma sum_descendant_closed_eq_one {m : ℕ} (N : CBN m) (σ : Profile m) :
    ∀ (T : Finset (Fin m)),
      (∀ v ∈ T, ∀ u ∈ T, N.ord u ≤ N.ord v → v ∉ N.pa u) →
      ∀ (base : State m),
        (∑ s : State m with agreesOn Tᶜ s base, ∏ v ∈ T, vertexFactor N σ s v) = 1 := by
  intro T
  induction hcard : T.card generalizing T with
  | zero =>
    intro _ base
    have hT : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT
    simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hunique : Finset.univ.filter (fun s : State m => agreesOn (∅ : Finset (Fin m))ᶜ s base) = {base} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, agreesOn,
        Finset.compl_empty, Finset.mem_univ, forall_true_left, funext_iff]
    rw [hunique, Finset.card_singleton, Nat.cast_one]
  | succ k ih =>
    intro _ base
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨vmax, hvmax_mem, hvmax_top⟩ := Finset.exists_max_image T N.ord hne
    let T' := T.erase vmax
    have hT'_card : T'.card = k := by rw [Finset.card_erase_of_mem hvmax_mem, hcard]; omega
    have hvmax_not_pa : ∀ v ∈ T', vmax ∉ N.pa v := by
      intro v hv hmem
      have h1 := N.acyclic hmem
      have h2 := hvmax_top v (Finset.mem_of_mem_erase hv)
      omega
    have hT_eq : T = insert vmax T' := (Finset.insert_erase hvmax_mem).symm
    have hvmax_not_T' : vmax ∉ T' := Finset.notMem_erase vmax T
    have hsplit :
        (∑ s : State m with agreesOn Tᶜ s base, ∏ v ∈ T, vertexFactor N σ s v) =
        (∑ s : State m with agreesOn T'ᶜ s (Function.update base vmax false),
          ∏ v ∈ T, vertexFactor N σ s v) +
        (∑ s : State m with agreesOn T'ᶜ s (Function.update base vmax true),
          ∏ v ∈ T, vertexFactor N σ s v) := by
      rw [← Finset.sum_union]
      · congr 1; ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h
          cases hs : s vmax
          · left; intro u hu
            by_cases huv : u = vmax
            · rw [huv]; simp [hs]
            · rw [Function.update_of_ne huv]; apply h
              simp only [Finset.mem_compl, T', Finset.mem_erase, not_and] at hu ⊢
              exact fun hm => hu huv hm
          · right; intro u hu
            by_cases huv : u = vmax
            · rw [huv]; simp [hs]
            · rw [Function.update_of_ne huv]; apply h
              simp only [Finset.mem_compl, T', Finset.mem_erase, not_and] at hu ⊢
              exact fun hm => hu huv hm
        · rintro (h | h) u hu
          · have hu_ne : u ≠ vmax := fun h' => (Finset.mem_compl.mp hu) (h' ▸ hvmax_mem)
            have hu' : u ∈ T'ᶜ := Finset.mem_compl.mpr fun h' =>
              (Finset.mem_compl.mp hu) (Finset.mem_erase.mp h').2
            simpa [Function.update_of_ne hu_ne] using h u hu'
          · have hu_ne : u ≠ vmax := fun h' => (Finset.mem_compl.mp hu) (h' ▸ hvmax_mem)
            have hu' : u ∈ T'ᶜ := Finset.mem_compl.mpr fun h' =>
              (Finset.mem_compl.mp hu) (Finset.mem_erase.mp h').2
            simpa [Function.update_of_ne hu_ne] using h u hu'
      · rw [Finset.disjoint_left]; intro s h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hmem : vmax ∈ T'ᶜ := Finset.mem_compl.mpr hvmax_not_T'
        have e1 := h1 vmax hmem; have e2 := h2 vmax hmem
        simp at e1 e2; rw [e1] at e2; exact Bool.false_ne_true e2
    rw [hsplit]
    have hpair :
        (∑ s : State m with agreesOn T'ᶜ s (Function.update base vmax true),
          ∏ v ∈ T, vertexFactor N σ s v) =
        (∑ s : State m with agreesOn T'ᶜ s (Function.update base vmax false),
          vertexFactor N σ (Function.update s vmax true) vmax *
            ∏ v ∈ T', vertexFactor N σ s v) := by
      refine Finset.sum_bij (fun s _ => Function.update s vmax false) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        intro u hu
        by_cases huv : u = vmax
        · rw [huv]; simp
        · rw [Function.update_of_ne huv, Function.update_of_ne huv]
          simpa [Function.update_of_ne huv] using hs u hu
      · intro s1 hs1 s2 hs2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
        funext u
        by_cases huv : u = vmax
        · rw [huv]
          have hmem : vmax ∈ T'ᶜ := Finset.mem_compl.mpr hvmax_not_T'
          have e1 := hs1 vmax hmem; have e2 := hs2 vmax hmem
          simp at e1 e2; rw [e1, e2]
        · have := congr_fun heq u; simpa [Function.update_of_ne huv] using this
      · intro s hs
        refine ⟨Function.update s vmax true, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          intro u hu
          by_cases huv : u = vmax
          · rw [huv]; simp
          · rw [Function.update_of_ne huv, Function.update_of_ne huv]
            simpa [Function.update_of_ne huv] using hs u hu
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          funext u
          by_cases huv : u = vmax
          · rw [huv]
            have hmem : vmax ∈ T'ᶜ := Finset.mem_compl.mpr hvmax_not_T'
            have e1 := hs vmax hmem; simp at e1; simp [e1]
          · simp [Function.update_of_ne huv]
      · intro s hs
        rw [hT_eq, Finset.prod_insert hvmax_not_T']
        have hs_true : s vmax = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have hmem : vmax ∈ T'ᶜ := Finset.mem_compl.mpr hvmax_not_T'
          simpa using hs vmax hmem
        have hupd : Function.update (Function.update s vmax false) vmax true = s := by
          funext u
          by_cases huv : u = vmax
          · rw [huv]; simp [hs_true]
          · simp [Function.update_of_ne huv]
        rw [hupd]; congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hne_v : v ≠ vmax := (Finset.mem_erase.mp hv).1
        simp only [vertexFactor, Function.update_of_ne hne_v]
        congr 3; funext ⟨u, hu⟩
        have hu_ne : u ≠ vmax := fun h => hvmax_not_pa v hv (h ▸ hu)
        simp [restrictState, Function.update_of_ne hu_ne]
    rw [hpair]
    have hfirst :
        (∑ s : State m with agreesOn T'ᶜ s (Function.update base vmax false),
          ∏ v ∈ T, vertexFactor N σ s v) =
        (∑ s : State m with agreesOn T'ᶜ s (Function.update base vmax false),
          vertexFactor N σ s vmax * ∏ v ∈ T', vertexFactor N σ s v) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hT_eq, Finset.prod_insert hvmax_not_T']
    rw [hfirst, ← Finset.sum_add_distrib]
    have hcollapse :
        (∑ s : State m with agreesOn T'ᶜ s (Function.update base vmax false),
          (vertexFactor N σ s vmax * ∏ v ∈ T', vertexFactor N σ s v +
           vertexFactor N σ (Function.update s vmax true) vmax * ∏ v ∈ T', vertexFactor N σ s v)) =
        (∑ s : State m with agreesOn T'ᶜ s (Function.update base vmax false),
          ∏ v ∈ T', vertexFactor N σ s v) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hs_false : s vmax = false := by
        have hmem : vmax ∈ T'ᶜ := Finset.mem_compl.mpr hvmax_not_T'
        simpa using hs vmax hmem
      have hpa_eq : restrictState (N.pa vmax) (Function.update s vmax true) =
          restrictState (N.pa vmax) s := by
        funext ⟨u, hu⟩
        have hu_ne : u ≠ vmax := fun h => lt_irrefl _ (N.acyclic (h ▸ hu))
        simp [restrictState, Function.update_of_ne hu_ne]
      rw [← add_mul]
      have hsum1 : vertexFactor N σ s vmax +
          vertexFactor N σ (Function.update s vmax true) vmax = 1 := by
        simp only [vertexFactor, hs_false, Function.update_self, hpa_eq]
        exact bernoulliProb_sum _
      rw [hsum1, one_mul]
    rw [hcollapse]
    exact ih T' hT'_card (fun _ _ _ _ hord hpa => absurd (N.acyclic hpa) (not_lt_of_ge hord))
      (Function.update base vmax false)

lemma applyOp_sub_abs_le (op : LocalOp) (p1 p0 : ℝ) :
    |applyOp op p1 - applyOp op p0| ≤ |p1 - p0| := by
  cases op <;> simp [applyOp]
  rw [abs_sub_comm]

/-- Exact marginal recursion on `chainDAG m`:
    - At root `k = m - 1`: `P(C_{m-1} = 1) = applyOp (σ (m-1)) (cpt (m-1))`.
    - At `k` with `k + 1 < m`: `P(C_k = 1) = q0 + (q1 - q0) * P(C_{k+1} = 1)`. -/
lemma chain_marginal_root {m : ℕ} (N : CBN m) (hG : N.toDAG = chainDAG m)
    (σ : Profile m) (hm : 0 < m) :
    (∑ s : State m with s ⟨m - 1, by omega⟩ = true, prob N σ s) =
    applyOp (σ ⟨m - 1, by omega⟩)
      (N.cpt ⟨m - 1, by omega⟩ (restrictState (N.pa ⟨m - 1, by omega⟩) (fun _ => false))) := by
  let vtop : Fin m := ⟨m - 1, by omega⟩
  have hpa_empty : N.pa vtop = ∅ := by
    have : N.pa vtop = (chainDAG m).pa vtop := by rw [← hG]
    rw [this]; unfold chainDAG; dsimp [vtop]; split_ifs with h <;> [omega; rfl]
  let T := Finset.univ.erase vtop
  have hfilt : Finset.univ.filter (fun s : State m => s vtop = true) =
      Finset.univ.filter (fun s : State m => agreesOn Tᶜ s (fun _ => true)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, agreesOn, T, Finset.mem_compl,
      Finset.mem_erase, not_and]
    constructor
    · intro hs u hu; have : u = vtop := by by_contra h; exact (hu h) trivial
      rw [this, hs]
    · intro h; exact h vtop (fun h' => absurd rfl h')
  have hfactor : ∀ s ∈ Finset.univ.filter (fun s : State m => s vtop = true),
      prob N σ s = applyOp (σ vtop) (N.cpt vtop (restrictState (N.pa vtop) (fun _ => false))) *
        ∏ v ∈ T, vertexFactor N σ s v := by
    intro s hs
    have hs_t : s vtop = true := (Finset.mem_filter.mp hs).2
    unfold prob
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vtop)]
    congr 1
    simp only [vertexFactor, hs_t, bernoulliProb, ↓reduceIte]
    congr 2; funext ⟨u, hu⟩; rw [hpa_empty] at hu; exact absurd hu (Finset.notMem_empty u)
  rw [Finset.sum_congr rfl hfactor,
      ← Finset.mul_sum, hfilt, sum_descendant_closed_eq_one N σ T
        (fun _ _ _ _ hord hpa => absurd (N.acyclic hpa) (not_lt_of_ge hord)), mul_one]

lemma chain_marginal_step {m : ℕ} (N : CBN m) (hG : N.toDAG = chainDAG m)
    (σ : Profile m) {k : ℕ} (hk : k + 1 < m) :
    let vk : Fin m := ⟨k, by omega⟩
    let vp : Fin m := ⟨k + 1, hk⟩
    let q0 := applyOp (σ vk) (N.cpt vk (restrictState (N.pa vk) (fun _ => false)))
    let q1 := applyOp (σ vk) (N.cpt vk (restrictState (N.pa vk) (fun _ => true)))
    (∑ s : State m with s vk = true, prob N σ s) =
      q0 + (q1 - q0) * (∑ s : State m with s vp = true, prob N σ s) := by
  intro vk vp q0 q1
  -- Descendant-closed set `T_k = {v | v.val < k}` and `T_{k+1} = insert vk T_k`:
  -- First marginalize out `T_k` for ANY `s` agreeing on `T_kᶜ`:
  let Tk : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => v.val < k)
  let Uk : Finset (Fin m) := Tkᶜ
  -- For any `s`, split `prob N σ s = (∏ v ∈ Uk, vertexFactor) * (∏ v ∈ Tk, vertexFactor)`
  -- Even simpler: condition on `s vk = true` and `s vp = b ∈ {false, true}`!
  -- Actually for `T_k`, `vk ∉ T_k` and `vp ∉ T_k` and NO vertex in `Uk` has a parent in `T_k`!
  -- Even simpler: let `T_rem = Finset.univ.erase vk \ ...`? No! `vk` has NO children in `Uk`!
  -- In fact `vk` is a sink of `Uk = {v | k ≤ v.val}`!
  have hpa_vk : N.pa vk = {vp} := by
    have : N.pa vk = (chainDAG m).pa vk := by rw [← hG]
    rw [this]; unfold chainDAG; dsimp [vk, vp]; simp [hk]
  have hvk_not_pa_Uk : ∀ v ∈ Uk, vk ∉ N.pa v := by
    intro v hv hmem
    have hpa_v : N.pa v = (chainDAG m).pa v := by rw [← hG]
    rw [hpa_v] at hmem; dsimp only [chainDAG] at hmem
    split_ifs at hmem with h
    · rw [Finset.mem_singleton] at hmem
      have hv_ge : k ≤ v.val := by
        simp only [Uk, Tk, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
        exact hv
      have : k = v.val + 1 := congrArg Fin.val hmem
      omega
    · exact absurd hmem (Finset.notMem_empty vk)
  have hnot_pa_Tk : ∀ v ∈ Uk, ∀ u ∈ Tk, u ∉ N.pa v := by
    intro v hv u hu hmem
    have hpa_v : N.pa v = (chainDAG m).pa v := by rw [← hG]
    rw [hpa_v] at hmem; dsimp only [chainDAG] at hmem
    split_ifs at hmem with h
    · rw [Finset.mem_singleton] at hmem
      have hv_ge : k ≤ v.val := by
        simp only [Uk, Tk, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
        exact hv
      have hu_lt : u.val < k := (Finset.mem_filter.mp hu).2
      have : u.val = v.val + 1 := congrArg Fin.val hmem
      omega
    · exact absurd hmem (Finset.notMem_empty u)
  -- For any `f : State m → ℝ` depending ONLY on `Uk`:
  -- `∑ s, f s * prob N σ s = ∑ s_base (on Uk) ...` — we only need TWO applications:
  -- `∑ s with s vk = true, prob N σ s = ∑ s, (if s vp then q1 else q0) * prob N σ s`!
  -- Wait: CHECK THAT IDENTITY!!
  -- On `{s | s vk = true}` vs ALL `s`: wait, `∑ s with s vk = true, prob N σ s = ∑ s with agreesOn Tk s fixed, ∏ v ∈ Uk, vertexFactor`!
  -- Let's marginalize `Tk` directly by grouping by `fun s => fun v => if v ∈ Uk then s v else false`!
  let proj : State m → State m := fun s v => if v ∈ Uk then s v else false
  have hvf_Uk : ∀ (s : State m) (v : Fin m), v ∈ Uk →
      vertexFactor N σ s v = vertexFactor N σ (proj s) v := by
    intro s v hv
    simp only [vertexFactor, proj, hv, ↓reduceIte]
    congr 3; funext ⟨u, hu⟩
    have hu_Uk : u ∈ Uk := by
      by_contra hnot
      have hu_Tk : u ∈ Tk := by simpa [Uk] using hnot
      exact hnot_pa_Tk v hv u hu_Tk hu
    simp [restrictState, hu_Uk]
  have hfiber : ∀ (base : State m), (∀ v ∈ Tk, base v = false) →
      (∑ s : State m with proj s = base, prob N σ s) = ∏ v ∈ Uk, vertexFactor N σ base v := by
    intro base hbase
    have hfilt : Finset.univ.filter (fun s : State m => proj s = base) =
        Finset.univ.filter (fun s : State m => agreesOn Tkᶜ s base) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h v hv
        have hvv := congr_fun h v
        have hv' : v ∈ Uk := hv
        simpa [proj, hv'] using hvv
      · intro h
        funext v
        by_cases hv : v ∈ Uk
        · simp only [proj, hv, ↓reduceIte]; exact h v hv
        · have hvT : v ∈ Tk := by simpa [Uk] using hv
          simp only [proj, hv, ↓reduceIte]; exact (hbase v hvT).symm
    have hterm : ∀ s ∈ Finset.univ.filter (fun s : State m => proj s = base),
        prob N σ s = (∏ v ∈ Uk, vertexFactor N σ base v) * (∏ v ∈ Tk, vertexFactor N σ s v) := by
      intro s hs
      have hps : proj s = base := (Finset.mem_filter.mp hs).2
      unfold prob
      rw [← Finset.prod_compl_mul_prod Tk]
      congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [hvf_Uk s v hv, hps]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hfilt,
        sum_descendant_closed_eq_one N σ Tk
          (fun _ _ _ _ hord hpa => absurd (N.acyclic hpa) (not_lt_of_ge hord)), mul_one]
  -- Now compare `∑ s with s vk = true, prob N σ s` and `∑ s, (if s vp then q1 else q0) * prob N σ s`
  -- by grouping BOTH sums over `base ∈ S_base := {b | ∀ v ∈ Tk, b v = false}`!
  let Sbase : Finset (State m) := Finset.univ.filter (fun b : State m => ∀ v ∈ Tk, b v = false)
  have hproj_mem : ∀ s : State m, proj s ∈ Sbase := fun s => by
    simp only [Sbase, Finset.mem_filter, Finset.mem_univ, true_and, proj]
    intro v hv; have hnot : v ∉ Uk := by simp [Uk, hv]
    simp [hnot]
  have hvk_Uk : vk ∈ Uk := by simp [Uk, Tk, vk]
  have hvp_Uk : vp ∈ Uk := by simp [Uk, Tk, vp]
  have hLHS : (∑ s : State m with s vk = true, prob N σ s) =
      ∑ b ∈ Sbase.filter (fun b => b vk = true), ∏ v ∈ Uk, vertexFactor N σ b v := by
    have h1 : (∑ s : State m with s vk = true, prob N σ s) =
        ∑ b ∈ Sbase.filter (fun b => b vk = true),
          ∑ s ∈ (Finset.univ.filter (fun s : State m => s vk = true)).filter (fun s => proj s = b),
            prob N σ s := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun s hs => ?_) _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨hproj_mem s, by simp [proj, hvk_Uk, hs]⟩
    rw [h1]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_filter] at hb
    have hfilt_eq :
        (Finset.univ.filter (fun s : State m => s vk = true)).filter (fun s => proj s = b) =
        Finset.univ.filter (fun s : State m => proj s = b) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hps
      have := congr_fun hps vk
      simpa [proj, hvk_Uk, hb.2] using this
    rw [hfilt_eq, hfiber b (Finset.mem_filter.mp hb.1).2]
  have hRHS_sum : (∑ s : State m, (if s vp then q1 else q0) * prob N σ s) =
      ∑ b ∈ Sbase, (if b vp then q1 else q0) * (∏ v ∈ Uk, vertexFactor N σ b v) := by
    have h1 : (∑ s : State m, (if s vp then q1 else q0) * prob N σ s) =
        ∑ b ∈ Sbase, ∑ s ∈ Finset.univ.filter (fun s : State m => proj s = b),
          (if s vp then q1 else q0) * prob N σ s := by
      symm; exact Finset.sum_fiberwise_of_maps_to (fun s _ => hproj_mem s) _
    rw [h1]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hcongr : ∀ s ∈ Finset.univ.filter (fun s : State m => proj s = b),
        (if s vp then q1 else q0) * prob N σ s = (if b vp then q1 else q0) * prob N σ s := by
      intro s hs
      have := congr_fun (Finset.mem_filter.mp hs).2 vp
      simp only [proj, hvp_Uk, ↓reduceIte] at this
      rw [this]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hfiber b (Finset.mem_filter.mp hb).2]
  -- Pair `b` (with `b vk = true`) and `Function.update b vk false` in `hRHS_sum`!
  have hpair_Sbase :
      (∑ b ∈ Sbase, (if b vp then q1 else q0) * (∏ v ∈ Uk, vertexFactor N σ b v)) =
      ∑ b ∈ Sbase.filter (fun b => b vk = true), ∏ v ∈ Uk, vertexFactor N σ b v := by
    have hsplit :
        (∑ b ∈ Sbase, (if b vp then q1 else q0) * (∏ v ∈ Uk, vertexFactor N σ b v)) =
        (∑ b ∈ Sbase.filter (fun b => b vk = true),
          (if b vp then q1 else q0) * (∏ v ∈ Uk, vertexFactor N σ b v)) +
        (∑ b ∈ Sbase.filter (fun b => b vk = false),
          (if b vp then q1 else q0) * (∏ v ∈ Uk, vertexFactor N σ b v)) := by
      rw [← Finset.sum_union]
      · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter]
        cases b vk <;> simp
      · rw [Finset.disjoint_left]; intro b h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact Bool.false_ne_true h2.2.symm
    rw [hsplit]
    have hvk_ne_vp : vk ≠ vp := fun h => by have := congrArg Fin.val h; simp [vk, vp] at this
    have hbij :
        (∑ b ∈ Sbase.filter (fun b => b vk = false),
          (if b vp then q1 else q0) * (∏ v ∈ Uk, vertexFactor N σ b v)) =
        ∑ b ∈ Sbase.filter (fun b => b vk = true),
          (if b vp then q1 else q0) *
            (vertexFactor N σ (Function.update b vk false) vk *
              ∏ v ∈ Uk.erase vk, vertexFactor N σ b v) := by
      refine Finset.sum_bij (fun b _ => Function.update b vk true) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Sbase, Finset.mem_univ, true_and] at hb ⊢
        refine ⟨fun v hv => ?_, by simp⟩
        have hv_ne : v ≠ vk := fun h => by have : vk ∈ Tk := h ▸ hv; exact (by simp [Tk, vk] : vk ∉ Tk) this
        rw [Function.update_of_ne hv_ne]; exact hb.1 v hv
      · intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_filter] at hb1 hb2
        funext v
        by_cases hv : v = vk
        · rw [hv, hb1.2, hb2.2]
        · have := congr_fun heq v; simpa [Function.update_of_ne hv] using this
      · intro b hb
        simp only [Finset.mem_filter, Sbase, Finset.mem_univ, true_and] at hb
        refine ⟨Function.update b vk false, ?_, ?_⟩
        · simp only [Finset.mem_filter, Sbase, Finset.mem_univ, true_and]
          refine ⟨fun v hv => ?_, by simp⟩
          have hv_ne : v ≠ vk := fun h => by have : vk ∈ Tk := h ▸ hv; exact (by simp [Tk, vk] : vk ∉ Tk) this
          rw [Function.update_of_ne hv_ne]; exact hb.1 v hv
        · funext v
          by_cases hv : v = vk
          · rw [hv]; simp [hb.2]
          · simp [Function.update_of_ne hv]
      · intro b hb
        simp only [Finset.mem_filter] at hb
        have hupd : Function.update (Function.update b vk true) vk false = b := by
          funext v
          by_cases hv : v = vk
          · rw [hv]; simp [hb.2]
          · simp [Function.update_of_ne hv]
        rw [Function.update_of_ne hvk_ne_vp.symm, hupd]
        congr 1
        rw [← Finset.mul_prod_erase Uk _ hvk_Uk]
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hne_v : v ≠ vk := (Finset.mem_erase.mp hv).1
        have hv_Uk : v ∈ Uk := (Finset.mem_erase.mp hv).2
        simp only [vertexFactor, Function.update_of_ne hne_v]
        congr 3; funext ⟨u, hu⟩
        have hu_ne : u ≠ vk := fun h => hvk_not_pa_Uk v hv_Uk (h ▸ hu)
        simp [restrictState, Function.update_of_ne hu_ne]
    rw [hbij]
    have hfirst :
        (∑ b ∈ Sbase.filter (fun b => b vk = true),
          (if b vp then q1 else q0) * (∏ v ∈ Uk, vertexFactor N σ b v)) =
        ∑ b ∈ Sbase.filter (fun b => b vk = true),
          (if b vp then q1 else q0) *
            (vertexFactor N σ b vk * ∏ v ∈ Uk.erase vk, vertexFactor N σ b v) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_prod_erase Uk _ hvk_Uk]
    rw [hfirst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_vk : b vk = true := (Finset.mem_filter.mp hb).2
    have hpa_eq : restrictState (N.pa vk) (Function.update b vk false) =
        restrictState (N.pa vk) b := by
      funext ⟨u, hu⟩
      have hu_ne : u ≠ vk := fun h => lt_irrefl _ (N.acyclic (h ▸ hu))
      simp [restrictState, Function.update_of_ne hu_ne]
    have hsum1 : vertexFactor N σ b vk +
        vertexFactor N σ (Function.update b vk false) vk = 1 := by
      simp only [vertexFactor, hb_vk, Function.update_self, hpa_eq]
      rw [add_comm]; exact bernoulliProb_sum _
    have hvf_eq : vertexFactor N σ b vk = if b vp then q1 else q0 := by
      simp only [vertexFactor, hb_vk, bernoulliProb, ↓reduceIte]
      have hrestr : restrictState (N.pa vk) b =
          restrictState (N.pa vk) (fun _ => b vp) := by
        funext ⟨u, hu⟩
        have hup : u = vp := Finset.mem_singleton.mp (hpa_vk ▸ hu)
        simp only [restrictState, hup]
      rw [hrestr]
      cases b vp <;> rfl
    have hcomb : (if b vp then q1 else q0) *
        (vertexFactor N σ b vk * ∏ v ∈ Uk.erase vk, vertexFactor N σ b v) +
        (if b vp then q1 else q0) *
        (vertexFactor N σ (Function.update b vk false) vk * ∏ v ∈ Uk.erase vk, vertexFactor N σ b v) =
        (if b vp then q1 else q0) *
        ((vertexFactor N σ b vk + vertexFactor N σ (Function.update b vk false) vk) *
          ∏ v ∈ Uk.erase vk, vertexFactor N σ b v) := by ring
    rw [hcomb, hsum1, one_mul, ← hvf_eq, Finset.mul_prod_erase Uk _ hvk_Uk]
  have hRHS_decomp :
      (∑ s : State m, (if s vp then q1 else q0) * prob N σ s) =
      q0 + (q1 - q0) * (∑ s : State m with s vp = true, prob N σ s) := by
    have hterm : ∀ s : State m, (if s vp then q1 else q0) * prob N σ s =
        q0 * prob N σ s + (if s vp = true then (q1 - q0) * prob N σ s else 0) := by
      intro s
      cases s vp
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      · rw [if_pos rfl, if_pos rfl]; ring
    rw [Finset.sum_congr rfl fun s _ => hterm s]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_prob_eq_one, mul_one,
        ← Finset.sum_filter, ← Finset.mul_sum]
  rw [hLHS, ← hpair_Sbase, ← hRHS_sum, hRHS_decomp]

theorem chain_marginal_sensitivity {m : ℕ} (M M' : CBN m)
    (hG : M.toDAG = chainDAG m) (hG' : M'.toDAG = chainDAG m)
    (hsame : ∀ v : Fin m, v.val + 1 < m →
      ∀ c : State m, M'.cpt v (restrictState (M'.pa v) c) = M.cpt v (restrictState (M.pa v) c))
    (σ : Profile m) :
    ∀ k : ℕ, (hk : k < m) →
      |(∑ s : State m with s ⟨k, hk⟩ = true, prob M' σ s) -
       (∑ s : State m with s ⟨k, hk⟩ = true, prob M σ s)| ≤
      (∏ i ∈ (Finset.univ : Finset (Fin m)).filter (fun v => k ≤ v.val ∧ v.val + 1 < m),
        |M.cpt i (restrictState (M.pa i) (fun _ => true)) -
         M.cpt i (restrictState (M.pa i) (fun _ => false))|) *
      |M'.cpt ⟨m - 1, by omega⟩ (restrictState (M'.pa ⟨m - 1, by omega⟩) (fun _ => false)) -
       M.cpt ⟨m - 1, by omega⟩ (restrictState (M.pa ⟨m - 1, by omega⟩) (fun _ => false))| := by
  intro k hk
  generalize hd : m - 1 - k = d
  induction d generalizing k with
  | zero =>
    have hk_eq : k = m - 1 := by omega
    subst hk_eq
    have hfilt : (Finset.univ : Finset (Fin m)).filter (fun v => m - 1 ≤ v.val ∧ v.val + 1 < m) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hfilt, Finset.prod_empty, one_mul,
        chain_marginal_root M' hG' σ (by omega), chain_marginal_root M hG σ (by omega)]
    exact applyOp_sub_abs_le (σ ⟨m - 1, hk⟩) _ _
  | succ d ih =>
    have hk1 : k + 1 < m := by omega
    have hM := chain_marginal_step M hG σ hk1
    have hM' := chain_marginal_step M' hG' σ hk1
    dsimp only at hM hM'
    have hsame0 := hsame ⟨k, hk⟩ hk1 (fun _ => false)
    have hsame1 := hsame ⟨k, hk⟩ hk1 (fun _ => true)
    rw [hM', hM, hsame0, hsame1]
    set q0 := applyOp (σ ⟨k, hk⟩) (M.cpt ⟨k, hk⟩ (restrictState (M.pa ⟨k, hk⟩) (fun _ => false)))
    set q1 := applyOp (σ ⟨k, hk⟩) (M.cpt ⟨k, hk⟩ (restrictState (M.pa ⟨k, hk⟩) (fun _ => true)))
    have hsub : q0 + (q1 - q0) * (∑ s : State m with s ⟨k + 1, hk1⟩ = true, prob M' σ s) -
        (q0 + (q1 - q0) * (∑ s : State m with s ⟨k + 1, hk1⟩ = true, prob M σ s)) =
        (q1 - q0) * ((∑ s : State m with s ⟨k + 1, hk1⟩ = true, prob M' σ s) -
          (∑ s : State m with s ⟨k + 1, hk1⟩ = true, prob M σ s)) := by ring
    rw [hsub, abs_mul]
    have hih := ih (k + 1) hk1 (by omega)
    have hq_le : |q1 - q0| ≤ |M.cpt ⟨k, hk⟩ (restrictState (M.pa ⟨k, hk⟩) (fun _ => true)) -
        M.cpt ⟨k, hk⟩ (restrictState (M.pa ⟨k, hk⟩) (fun _ => false))| :=
      applyOp_sub_abs_le (σ ⟨k, hk⟩) _ _
    have hins : (Finset.univ : Finset (Fin m)).filter (fun v => k ≤ v.val ∧ v.val + 1 < m) =
        insert (⟨k, hk⟩ : Fin m)
          ((Finset.univ : Finset (Fin m)).filter (fun v => k + 1 ≤ v.val ∧ v.val + 1 < m)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin m) ∉
        (Finset.univ : Finset (Fin m)).filter (fun v => k + 1 ≤ v.val ∧ v.val + 1 < m) := by
      simp
    rw [hins, Finset.prod_insert hnot, mul_assoc]
    exact mul_le_mul hq_le hih (abs_nonneg _) (abs_nonneg _)

/-- Exact `m`-chain transform sensitivity for `g(c) = if c 0 then 1 else -1`, `O = ∅`:
    `|Δ_{M'}(σ) - Δ_M(σ)| ≤ 2 (∏ |α_i|) |ε|`, hence `ShareDeltaOptimalPolicy ∅ g ((∏ |α_i|) |ε|) M M'`! -/
theorem chain_delta_sensitivity {m : ℕ} (hm : 0 < m) (M M' : CBN m)
    (hG : M.toDAG = chainDAG m) (hG' : M'.toDAG = chainDAG m)
    (hsame : ∀ v : Fin m, v.val + 1 < m →
      ∀ c : State m, M'.cpt v (restrictState (M'.pa v) c) = M.cpt v (restrictState (M.pa v) c)) :
    let g : State m → ℝ := fun c => if c ⟨0, hm⟩ then 1 else -1
    let slope := (∏ i ∈ (Finset.univ : Finset (Fin m)).filter (fun v => v.val + 1 < m),
        |M.cpt i (restrictState (M.pa i) (fun _ => true)) -
         M.cpt i (restrictState (M.pa i) (fun _ => false))|) *
      |M'.cpt ⟨m - 1, by omega⟩ (restrictState (M'.pa ⟨m - 1, by omega⟩) (fun _ => false)) -
       M.cpt ⟨m - 1, by omega⟩ (restrictState (M.pa ⟨m - 1, by omega⟩) (fun _ => false))|
    ShareDeltaOptimalPolicy ∅ g slope M M' := by
  intro g slope
  have hclose : ∀ (O' : Finset (Fin m)), O' ⊆ ∅ → ∀ (σ : Profile m) (w : State m),
      |delta M g O' σ w - delta M' g O' σ w| ≤ 2 * slope := by
    intro O' hO' σ w
    have hO'_eq : O' = ∅ := Finset.subset_empty.mp hO'
    subst hO'_eq
    have hdelta_eq : ∀ N : CBN m,
        delta N g ∅ σ w = 2 * (∑ s : State m with s ⟨0, hm⟩ = true, prob N σ s) - 1 := by
      intro N
      unfold delta
      have hfilt : Finset.univ.filter (fun s : State m => agreesOn ∅ s w) = Finset.univ := by
        ext s; simp [agreesOn]
      rw [hfilt]
      have hterm : ∀ s : State m, prob N σ s * g s =
          -prob N σ s + (if s ⟨0, hm⟩ = true then 2 * prob N σ s else 0) := by
        intro s; dsimp [g]
        cases s ⟨0, hm⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; ring
        · simp only [↓reduceIte]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_prob_eq_one,
          ← Finset.sum_filter, ← Finset.mul_sum]; ring
    rw [hdelta_eq M, hdelta_eq M']
    have hsub : (2 * (∑ s : State m with s ⟨0, hm⟩ = true, prob M σ s) - 1) -
        (2 * (∑ s : State m with s ⟨0, hm⟩ = true, prob M' σ s) - 1) =
        2 * ((∑ s : State m with s ⟨0, hm⟩ = true, prob M σ s) -
             (∑ s : State m with s ⟨0, hm⟩ = true, prob M' σ s)) := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    have hsens := chain_marginal_sensitivity M M' hG hG' hsame σ 0 hm
    have hfilt0 : (Finset.univ : Finset (Fin m)).filter (fun v => 0 ≤ v.val ∧ v.val + 1 < m) =
        (Finset.univ : Finset (Fin m)).filter (fun v => v.val + 1 < m) := by
      ext v; simp
    rw [hfilt0] at hsens
    exact mul_le_mul_of_nonneg_left hsens (by norm_num)
  have hslope_nn : 0 ≤ slope := mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  have hsh := share_policy_of_delta_close ∅ g (by linarith : 0 ≤ 2 * slope) M M' hclose
  simpa using hsh

/-- Algebraic core of Theorem 3: any `(a, b)` satisfying the `m`-chain bound
    `3^{m-1} / 24 ≤ (24 m^2 · (48 (2m+1)^a)^{1/b})^a` must satisfy
    `(m - 1) log 3 - log 24 ≤ a log(24 m^2) + (a / b) log 48 + (a^2 / b) log(2m + 1)`. -/
theorem chain_exponent_log_bound {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b)
    (hbound : (3 : ℝ) ^ (m - 1) / 24 ≤
      (24 * (m : ℝ) ^ 2 * ((48 * (2 * (m : ℝ) + 1) ^ a) ^ (1 / b))) ^ a) :
    ((m - 1 : ℕ) : ℝ) * Real.log 3 - Real.log 24 ≤
      a * Real.log (24 * (m : ℝ) ^ 2) + (a / b) * Real.log 48 +
      (a ^ 2 / b) * Real.log (2 * (m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  have hbase_pos : 0 < 48 * (2 * (m : ℝ) + 1) ^ a := by positivity
  have hrhs_base_pos : 0 < 24 * (m : ℝ) ^ 2 * (48 * (2 * (m : ℝ) + 1) ^ a) ^ (1 / b) := by positivity
  have hlhs_pos : 0 < (3 : ℝ) ^ (m - 1) / 24 := by positivity
  have hlog := Real.log_le_log hlhs_pos hbound
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hlog
  rw [Real.log_rpow hrhs_base_pos] at hlog
  rw [Real.log_mul (by positivity : (24 * (m : ℝ) ^ 2) ≠ 0) (by positivity)] at hlog
  rw [Real.log_rpow hbase_pos] at hlog
  rw [Real.log_mul (by norm_num : (48 : ℝ) ≠ 0) (by positivity)] at hlog
  rw [Real.log_rpow h2m1_pos] at hlog
  have hrew : a * (Real.log (24 * (m : ℝ) ^ 2) +
      1 / b * (Real.log 48 + a * Real.log (2 * (m : ℝ) + 1))) =
      a * Real.log (24 * (m : ℝ) ^ 2) + (a / b) * Real.log 48 +
      (a ^ 2 / b) * Real.log (2 * (m : ℝ) + 1) := by ring
  linarith

/-- Consequence: NO constants `(a, b)` independent of `m` can satisfy the `m`-chain bound
    for all `m ≥ 2`! -/
theorem no_m_independent_exponents :
    ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ m : ℕ, 2 ≤ m →
      ((m - 1 : ℕ) : ℝ) * Real.log 3 - Real.log 24 ≤
        a * Real.log (24 * (m : ℝ) ^ 2) + (a / b) * Real.log 48 +
        (a ^ 2 / b) * Real.log (2 * (m : ℝ) + 1) := by
  rintro ⟨a, b, ha, hb, hall⟩
  -- Use `Real.log x ≤ x`? Better: `Real.log x ≤ 2 * √x` (since `log √x ≤ √x`), so RHS is `O(√m)` while LHS is `Ω(m)`!
  have hlog_sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := by
    intro x hx
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      have : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt (le_of_lt hx)).symm
      conv_lhs => rw [this]
      rw [Real.log_pow]; ring
    linarith
  -- Even simpler: pick `m` large enough using `Real.log (24 * m^2) ≤ 2 * √(24 m^2)`? Wait: `√(m^2) = m`!
  -- Instead use `Real.log (24 * m^2) = Real.log 24 + 2 * Real.log m ≤ Real.log 24 + 4 * √m`,
  -- and `Real.log (2m + 1) ≤ 2 * √(2m + 1) ≤ 4 * √m` (for `m ≥ 2`)!
  let C : ℝ := 4 * a + 4 * (a ^ 2 / b) + a * Real.log 24 + (a / b) * Real.log 48 + Real.log 24 + 1
  have hC_pos : 0 < C := by
    have hl24 : 0 < Real.log 24 := Real.log_pos (by norm_num)
    have hl48 : 0 < Real.log 48 := Real.log_pos (by norm_num)
    positivity
  -- Pick `n = ⌈(C / Real.log 3) + 2⌉₊` and set `m = n^2 + 2` so `√m ≤ n + 2` while `m - 1 ≥ n^2 + 1`!
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) this
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C + 4)
  let m : ℕ := (N + 2) ^ 2
  have hm2 : 2 ≤ m := by
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsqrt_m : Real.sqrt (m : ℝ) = (N : ℝ) + 2 := by
    have hm_cast : (m : ℝ) = ((N : ℝ) + 2) ^ 2 := by dsimp [m]; push_cast; ring
    rw [hm_cast, Real.sqrt_sq (by positivity)]
  have hbound := hall m hm2
  have h1 : Real.log (24 * (m : ℝ) ^ 2) ≤ Real.log 24 + 4 * ((N : ℝ) + 2) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := hlog_sqrt (m : ℝ) hm_pos
    rw [hsqrt_m] at this
    push_cast; linarith
  have h2 : Real.log (2 * (m : ℝ) + 1) ≤ 4 * ((N : ℝ) + 2) := by
    have hle : 2 * (m : ℝ) + 1 ≤ 4 * (m : ℝ) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    calc Real.log (2 * (m : ℝ) + 1)
        ≤ Real.log (4 * (m : ℝ)) := Real.log_le_log (by positivity) hle
      _ ≤ 2 * Real.sqrt (4 * (m : ℝ)) := hlog_sqrt _ (by positivity)
      _ = 2 * (2 * Real.sqrt (m : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ = 4 * ((N : ℝ) + 2) := by rw [hsqrt_m]; ring
  have hLHS : ((N : ℝ) + 2) ^ 2 - 1 ≤ ((m - 1 : ℕ) : ℝ) * Real.log 3 := by
    have hcast : ((m - 1 : ℕ) : ℝ) = ((N : ℝ) + 2) ^ 2 - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      dsimp [m]; push_cast; ring
    rw [hcast]
    nlinarith [hlog3]
  have hRHS : a * Real.log (24 * (m : ℝ) ^ 2) + (a / b) * Real.log 48 +
      (a ^ 2 / b) * Real.log (2 * (m : ℝ) + 1) + Real.log 24 ≤ C * ((N : ℝ) + 2) := by
    have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hl24 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
    have hl48 : 0 ≤ Real.log 48 := Real.log_nonneg (by norm_num)
    have ha2b : 0 ≤ a ^ 2 / b := by positivity
    have h1' := mul_le_mul_of_nonneg_left h1 (le_of_lt ha)
    have h2' := mul_le_mul_of_nonneg_left h2 ha2b
    have h3' : a * Real.log 24 + (a / b) * Real.log 48 + Real.log 24 ≤
        (a * Real.log 24 + (a / b) * Real.log 48 + Real.log 24) * ((N : ℝ) + 2) := by
      nlinarith [mul_nonneg (le_of_lt ha) hl24, mul_nonneg (div_nonneg (le_of_lt ha) (le_of_lt hb)) hl48]
    dsimp only [C]
    nlinarith
  have hsq : C * ((N : ℝ) + 2) < ((N : ℝ) + 2) ^ 2 - 1 := by
    have hN2_pos : 0 < (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith
  linarith

end ChainLowerBound

end EffectiveGenericity

/-! ## Axiom Audit -/
#print axioms EffectiveGenericity.sum_prob_eq_one
#print axioms EffectiveGenericity.Impossibility.same_graph_collision
#print axioms EffectiveGenericity.Impossibility.continuous_o24_impossibility
#print axioms EffectiveGenericity.Impossibility.power_rate_vanishes
#print axioms EffectiveGenericity.PositiveResolution.regret_to_delta_bound
#print axioms EffectiveGenericity.PositiveResolution.global_ident_and_modulus
#print axioms EffectiveGenericity.PositiveResolution.repaired_o24_ident_and_modulus
#print axioms EffectiveGenericity.PositiveResolution.literal_o24_single_hidden
#print axioms EffectiveGenericity.PositiveResolution.modulus_le_power
#print axioms EffectiveGenericity.PositiveResolution.edgeless_above_one_third
#print axioms EffectiveGenericity.PositiveResolution.edge_poly_count_le
#print axioms EffectiveGenericity.PositiveResolution.volume_linear_strip_le
#print axioms EffectiveGenericity.PositiveResolution.volume_union_linear_strips_le
#print axioms EffectiveGenericity.ChainLowerBound.chain_volume_lower_bound
#print axioms EffectiveGenericity.ChainLowerBound.share_policy_of_delta_close
#print axioms EffectiveGenericity.ChainLowerBound.chain_delta_sensitivity
#print axioms EffectiveGenericity.ChainLowerBound.chain_exponent_log_bound
#print axioms EffectiveGenericity.ChainLowerBound.no_m_independent_exponents
