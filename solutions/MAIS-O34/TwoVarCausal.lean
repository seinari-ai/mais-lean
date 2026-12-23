import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# MAIS-O34: Exact Identified Set for Two-Variable Causal Models

Machine-checked pillars in Lean 4.33.0 covering both Part (a) and Part (b)
of Problem 5.2 (MAIS-O34) for the two-variable family `M_2(lam)`:

1. Direct definition of the 16-profile behavioral transform from local-intervention
   semantics and exact 5-coordinate reduction.
2. Part (a): Complete quantifier-free semialgebraic singleton criterion, exact
   companion-set characterization, margin-insufficiency counterexample for all
   `0 < lam <= 1/3`, and absence of same-direction collisions at `lam = 1/3`.
3. Part (b): Exact policy-family elimination, elementary 1D primal-dual and
   two-profile segment theorem, global bi-Lipschitz equivalence to the sup norm,
   first-order diagonal expansion, and exact limiting-radius formula.
4. Global graph threshold: independent edge saturation, 4-cell profile-permutation
   involutions, exact 12-profile Fourier-Motzkin quadratic lower bounds, universal
   closed-form linear lower and upper bounds, and exact positivity dichotomy.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/

namespace TwoVarCausal

noncomputable section

/-! ## Section 1: Two-variable causal models and 16-profile transform -/

/-- Local intervention on a single binary variable. -/
inductive LocalInt where
  | do0
  | do1
  | id
  | flip
  deriving DecidableEq, Repr

instance : Fintype LocalInt where
  elems := {.do0, .do1, .id, .flip}
  complete := by intro x; cases x <;> simp

instance : Nonempty LocalInt := ⟨.do0⟩

/-- A profile assigns a local intervention to each of `X` and `Y`. -/
abbrev Profile := LocalInt × LocalInt

/-- Intervened probability `P(V = 1 | pa; f)` given base probability `p`. -/
def applyInt (f : LocalInt) (p : ℝ) : ℝ :=
  match f with
  | .do0  => 0
  | .do1  => 1
  | .id   => p
  | .flip => 1 - p

/-- Utility-gap table `g(x, y) = u(1, x, y) - u(0, x, y)`. -/
structure GapTable where
  g00 : ℝ
  g01 : ℝ
  g10 : ℝ
  g11 : ℝ

namespace GapTable

/-- Row differences (effect of `Y` at `X = 0, 1`). -/
def d0 (g : GapTable) : ℝ := g.g01 - g.g00
def d1 (g : GapTable) : ℝ := g.g11 - g.g10

/-- Column differences (effect of `X` at `Y = 0, 1`). -/
def e0 (g : GapTable) : ℝ := g.g10 - g.g00
def e1 (g : GapTable) : ℝ := g.g11 - g.g01

/-- Interaction term `g11 - g10 - g01 + g00`. -/
def h (g : GapTable) : ℝ := g.g11 - g.g10 - g.g01 + g.g00

lemma h_eq_d (g : GapTable) : g.h = g.d1 - g.d0 := by
  unfold h d0 d1; ring

lemma h_eq_e (g : GapTable) : g.h = g.e1 - g.e0 := by
  unfold h e0 e1; ring

/-- Evaluate `g` on `(x, y) : Bool × Bool`. -/
def eval (g : GapTable) (x y : Bool) : ℝ :=
  match x, y with
  | false, false => g.g00
  | false, true  => g.g01
  | true,  false => g.g10
  | true,  true  => g.g11

/-- Maximum and minimum entries of `g`. -/
def gmax (g : GapTable) : ℝ := max (max g.g00 g.g01) (max g.g10 g.g11)
def gmin (g : GapTable) : ℝ := min (min g.g00 g.g01) (min g.g10 g.g11)

/-- Margin conditions (M2), (M3), (M6) for utility-gap table `g` at margin `lam`. -/
def MarginValid (g : GapTable) (lam : ℝ) : Prop :=
  -- Values lie in [-1, 1] and satisfy (M2): |g(x,y)| >= lam
  (|g.g00| ≤ 1 ∧ |g.g01| ≤ 1 ∧ |g.g10| ≤ 1 ∧ |g.g11| ≤ 1) ∧
  (lam ≤ |g.g00| ∧ lam ≤ |g.g01| ∧ lam ≤ |g.g10| ∧ lam ≤ |g.g11|) ∧
  -- (M3): g takes both signs
  (g.gmin < 0 ∧ 0 < g.gmax) ∧
  -- (M6): sensitive to Y and to X
  (lam ≤ max |g.d0| |g.d1|) ∧
  (lam ≤ max |g.e0| |g.e1|)

lemma d_not_both_zero {g : GapTable} {lam : ℝ} (hlam : 0 < lam) (hg : g.MarginValid lam) :
    g.d0 ≠ 0 ∨ g.d1 ≠ 0 := by
  have h1 : lam ≤ max |g.d0| |g.d1| := hg.2.2.2.1
  by_contra hall
  push Not at hall
  have h0 : max |g.d0| |g.d1| = 0 := by simp [hall.1, hall.2]
  linarith

lemma e_not_both_zero {g : GapTable} {lam : ℝ} (hlam : 0 < lam) (hg : g.MarginValid lam) :
    g.e0 ≠ 0 ∨ g.e1 ≠ 0 := by
  have h1 : lam ≤ max |g.e0| |g.e1| := hg.2.2.2.2
  by_contra hall
  push Not at hall
  have h0 : max |g.e0| |g.e1| = 0 := by simp [hall.1, hall.2]
  linarith

/-- Transposed gap table exchanging `X <-> Y` (`g01 <-> g10`). -/
def transpose (g : GapTable) : GapTable := ⟨g.g00, g.g10, g.g01, g.g11⟩

lemma transpose_d0 (g : GapTable) : g.transpose.d0 = g.e0 := rfl
lemma transpose_d1 (g : GapTable) : g.transpose.d1 = g.e1 := rfl
lemma transpose_e0 (g : GapTable) : g.transpose.e0 = g.d0 := rfl
lemma transpose_e1 (g : GapTable) : g.transpose.e1 = g.d1 := rfl
lemma transpose_gmax (g : GapTable) : g.transpose.gmax = g.gmax := by
  unfold transpose gmax; simp only [max_assoc]; ac_rfl
lemma transpose_gmin (g : GapTable) : g.transpose.gmin = g.gmin := by
  unfold transpose gmin; simp only [min_assoc]; ac_rfl

lemma transpose_marginValid {g : GapTable} {lam : ℝ} (hg : g.MarginValid lam) :
    g.transpose.MarginValid lam := by
  rcases hg with ⟨⟨h1, h2, h3, h4⟩, ⟨m1, m2, m3, m4⟩, ⟨hmin, hmax⟩, hd, he⟩
  refine ⟨⟨h1, h3, h2, h4⟩, ⟨m1, m3, m2, m4⟩, ?_, he, hd⟩
  rw [transpose_gmin, transpose_gmax]; exact ⟨hmin, hmax⟩

end GapTable

/-- Parameter triple `(a, b0, b1)` for `G_to` (`X -> Y`). -/
structure ParamsTo where
  a  : ℝ
  b0 : ℝ
  b1 : ℝ

/-- Parameter triple `(b, a0, a1)` for `G_from` (`Y -> X`). -/
structure ParamsFrom where
  b  : ℝ
  a0 : ℝ
  a1 : ℝ

/-- Parameter admissibility in `M_2(lam)` for `G_to`. -/
def ValidTo (lam : ℝ) (θ : ParamsTo) : Prop :=
  (lam ≤ θ.a  ∧ θ.a  ≤ 1 - lam) ∧
  (lam ≤ θ.b0 ∧ θ.b0 ≤ 1 - lam) ∧
  (lam ≤ θ.b1 ∧ θ.b1 ≤ 1 - lam) ∧
  lam ≤ |θ.b1 - θ.b0|

/-- Parameter admissibility in `M_2(lam)` for `G_from`. -/
def ValidFrom (lam : ℝ) (θ : ParamsFrom) : Prop :=
  (lam ≤ θ.b  ∧ θ.b  ≤ 1 - lam) ∧
  (lam ≤ θ.a0 ∧ θ.a0 ≤ 1 - lam) ∧
  (lam ≤ θ.a1 ∧ θ.a1 ≤ 1 - lam) ∧
  lam ≤ |θ.a1 - θ.a0|

/-- Behavioral transform `Delta_M(fX, fY)` for `G_to` (`X -> Y`) directly from
the intervened joint distribution `P(X=x; fX) * P(Y=y | X=x; fY)`. -/
def deltaTo (g : GapTable) (θ : ParamsTo) (σ : Profile) : ℝ :=
  let px := applyInt σ.1 θ.a
  let py0 := applyInt σ.2 θ.b0
  let py1 := applyInt σ.2 θ.b1
  (1 - px) * ((1 - py0) * g.g00 + py0 * g.g01) +
  px * ((1 - py1) * g.g10 + py1 * g.g11)

/-- Behavioral transform `Delta_M(fX, fY)` for `G_from` (`Y -> X`) directly from
the intervened joint distribution `P(Y=y; fY) * P(X=x | Y=y; fX)`. -/
def deltaFrom (g : GapTable) (θ : ParamsFrom) (σ : Profile) : ℝ :=
  let py := applyInt σ.2 θ.b
  let px0 := applyInt σ.1 θ.a0
  let px1 := applyInt σ.1 θ.a1
  (1 - py) * ((1 - px0) * g.g00 + px0 * g.g10) +
  py * ((1 - px1) * g.g01 + px1 * g.g11)

/-- `ValidTo lam` is nonempty iff `lam <= 1/3` (for `lam > 0`). -/
theorem nonempty_ValidTo_iff {lam : ℝ} (hlam : 0 < lam) :
    (∃ θ : ParamsTo, ValidTo lam θ) ↔ lam ≤ 1 / 3 := by
  constructor
  · rintro ⟨θ, _, hb0, hb1, hsep⟩
    rcases le_or_gt 0 (θ.b1 - θ.b0) with h | h
    · rw [abs_of_nonneg h] at hsep; linarith
    · rw [abs_of_neg h] at hsep; linarith
  · intro hle
    refine ⟨⟨lam, lam, 1 - lam⟩, ?_, ?_, ?_, ?_⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - lam - lam)]; linarith

/-- Explicit evaluation lemmas for the 5 generating profiles. -/
lemma deltaTo_do0_id (g : GapTable) (θ : ParamsTo) :
    deltaTo g θ (.do0, .id) = g.g00 + θ.b0 * g.d0 := by
  unfold deltaTo applyInt GapTable.d0; ring

lemma deltaTo_do1_id (g : GapTable) (θ : ParamsTo) :
    deltaTo g θ (.do1, .id) = g.g10 + θ.b1 * g.d1 := by
  unfold deltaTo applyInt GapTable.d1; ring

lemma deltaTo_id_do0 (g : GapTable) (θ : ParamsTo) :
    deltaTo g θ (.id, .do0) = g.g00 + θ.a * g.e0 := by
  unfold deltaTo applyInt GapTable.e0; ring

lemma deltaTo_id_do1 (g : GapTable) (θ : ParamsTo) :
    deltaTo g θ (.id, .do1) = g.g01 + θ.a * g.e1 := by
  unfold deltaTo applyInt GapTable.e1; ring

lemma deltaTo_id_id (g : GapTable) (θ : ParamsTo) :
    deltaTo g θ (.id, .id) =
      g.g00 + θ.a * g.e0 + θ.b0 * g.d0 + θ.a * (θ.b1 * g.d1 - θ.b0 * g.d0) := by
  unfold deltaTo applyInt GapTable.d0 GapTable.d1 GapTable.e0; ring

lemma deltaFrom_do0_id (g : GapTable) (θ : ParamsFrom) :
    deltaFrom g θ (.do0, .id) = g.g00 + θ.b * g.d0 := by
  unfold deltaFrom applyInt GapTable.d0; ring

lemma deltaFrom_do1_id (g : GapTable) (θ : ParamsFrom) :
    deltaFrom g θ (.do1, .id) = g.g10 + θ.b * g.d1 := by
  unfold deltaFrom applyInt GapTable.d1; ring

lemma deltaFrom_id_do0 (g : GapTable) (θ : ParamsFrom) :
    deltaFrom g θ (.id, .do0) = g.g00 + θ.a0 * g.e0 := by
  unfold deltaFrom applyInt GapTable.e0; ring

lemma deltaFrom_id_do1 (g : GapTable) (θ : ParamsFrom) :
    deltaFrom g θ (.id, .do1) = g.g01 + θ.a1 * g.e1 := by
  unfold deltaFrom applyInt GapTable.e1; ring

lemma deltaFrom_id_id (g : GapTable) (θ : ParamsFrom) :
    deltaFrom g θ (.id, .id) =
      g.g00 + θ.b * g.d0 + θ.a0 * g.e0 + θ.b * (θ.a1 * g.e1 - θ.a0 * g.e0) := by
  unfold deltaFrom applyInt GapTable.d0 GapTable.e0 GapTable.e1; ring

/-! ## Section 2: Part (a) — 5-coordinate reduction and global singleton criterion -/

/-- Exact 5-equation characterization of same-direction equality for `G_to`. -/
theorem deltaTo_eq_iff (g : GapTable) (θ θ' : ParamsTo) :
    deltaTo g θ' = deltaTo g θ ↔
      θ'.b0 * g.d0 = θ.b0 * g.d0 ∧
      θ'.b1 * g.d1 = θ.b1 * g.d1 ∧
      θ'.a * g.e0 = θ.a * g.e0 ∧
      θ'.a * g.e1 = θ.a * g.e1 ∧
      θ'.a * (θ'.b1 * g.d1 - θ'.b0 * g.d0) = θ.a * (θ.b1 * g.d1 - θ.b0 * g.d0) := by
  constructor
  · intro heq
    have h1 := congrFun heq (.do0, .id)
    have h2 := congrFun heq (.do1, .id)
    have h3 := congrFun heq (.id, .do0)
    have h4 := congrFun heq (.id, .do1)
    have h5 := congrFun heq (.id, .id)
    rw [deltaTo_do0_id, deltaTo_do0_id] at h1
    rw [deltaTo_do1_id, deltaTo_do1_id] at h2
    rw [deltaTo_id_do0, deltaTo_id_do0] at h3
    rw [deltaTo_id_do1, deltaTo_id_do1] at h4
    rw [deltaTo_id_id, deltaTo_id_id] at h5
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    funext ⟨fx, fy⟩
    cases fx <;> cases fy <;> unfold deltaTo applyInt <;>
      simp only [GapTable.d0, GapTable.d1, GapTable.e0, GapTable.e1] at h1 h2 h3 h4 h5 <;>
      linarith

/-- Exact 5-equation characterization of opposite-direction equality `G_to` vs `G_from`. -/
theorem deltaCross_eq_iff (g : GapTable) (θ : ParamsTo) (φ : ParamsFrom) :
    deltaFrom g φ = deltaTo g θ ↔
      φ.b * g.d0 = θ.b0 * g.d0 ∧
      φ.b * g.d1 = θ.b1 * g.d1 ∧
      φ.a0 * g.e0 = θ.a * g.e0 ∧
      φ.a1 * g.e1 = θ.a * g.e1 ∧
      φ.b * (φ.a1 * g.e1 - φ.a0 * g.e0) = θ.a * (θ.b1 * g.d1 - θ.b0 * g.d0) := by
  constructor
  · intro heq
    have h1 := congrFun heq (.do0, .id)
    have h2 := congrFun heq (.do1, .id)
    have h3 := congrFun heq (.id, .do0)
    have h4 := congrFun heq (.id, .do1)
    have h5 := congrFun heq (.id, .id)
    rw [deltaFrom_do0_id, deltaTo_do0_id] at h1
    rw [deltaFrom_do1_id, deltaTo_do1_id] at h2
    rw [deltaFrom_id_do0, deltaTo_id_do0] at h3
    rw [deltaFrom_id_do1, deltaTo_id_do1] at h4
    rw [deltaFrom_id_id, deltaTo_id_id] at h5
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    funext ⟨fx, fy⟩
    cases fx <;> cases fy <;> unfold deltaFrom deltaTo applyInt <;>
      simp only [GapTable.d0, GapTable.d1, GapTable.e0, GapTable.e1] at h1 h2 h3 h4 h5 <;>
      linarith

/-- Feasible companion set `K_lam(t) = { s in [lam, 1-lam] : |s - t| >= lam }`. -/
def Kset (lam t : ℝ) : Set ℝ :=
  { s | lam ≤ s ∧ s ≤ 1 - lam ∧ lam ≤ |s - t| }

/-- Exact nonempty criterion for `K_lam(t)`. -/
theorem Kset_nonempty_iff {lam t : ℝ} (hlam : 0 < lam) (hle : lam ≤ 1 / 3)
    (ht : lam ≤ t ∧ t ≤ 1 - lam) :
    (Kset lam t).Nonempty ↔ (2 * lam ≤ t ∨ t ≤ 1 - 2 * lam) := by
  constructor
  · rintro ⟨s, hs1, hs2, hsep⟩
    rcases le_or_gt 0 (s - t) with h | h
    · rw [abs_of_nonneg h] at hsep; right; linarith
    · rw [abs_of_neg h] at hsep; left; linarith
  · rintro (h | h)
    · refine ⟨lam, le_rfl, by linarith, ?_⟩
      rw [abs_of_nonpos (by linarith : lam - t ≤ 0)]; linarith
    · refine ⟨1 - lam, by linarith, le_rfl, ?_⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - lam - t)]; linarith

/-- Exact singleton criterion for `K_lam(t)` given a member `s in K_lam(t)`. -/
theorem Kset_singleton_iff {lam t s : ℝ} (hlam : 0 < lam) (hle : lam ≤ 1 / 3)
    (ht : lam ≤ t ∧ t ≤ 1 - lam) (hs : s ∈ Kset lam t) :
    (∀ s' ∈ Kset lam t, s' = s) ↔ (1 / 4 < lam ∧ (t = 2 * lam ∨ t = 1 - 2 * lam)) := by
  rcases hs with ⟨hs1, hs2, hsep⟩
  constructor
  · intro huniq
    have hcases : (2 * lam ≤ t ∨ t ≤ 1 - 2 * lam) :=
      (Kset_nonempty_iff hlam hle ht).mp ⟨s, hs1, hs2, hsep⟩
    have hlam_mem : 2 * lam ≤ t → lam ∈ Kset lam t := fun h =>
      ⟨le_rfl, by linarith, by rw [abs_of_nonpos (by linarith : lam - t ≤ 0)]; linarith⟩
    have h1lam_mem : t ≤ 1 - 2 * lam → (1 - lam) ∈ Kset lam t := fun h =>
      ⟨by linarith, le_rfl, by rw [abs_of_nonneg (by linarith : 0 ≤ 1 - lam - t)]; linarith⟩
    have hleft_mem : 2 * lam ≤ t → (t - lam) ∈ Kset lam t := fun h =>
      ⟨by linarith, by linarith, by rw [abs_of_nonpos (by linarith : t - lam - t ≤ 0)]; linarith⟩
    have hright_mem : t ≤ 1 - 2 * lam → (t + lam) ∈ Kset lam t := fun h =>
      ⟨by linarith, by linarith, by rw [abs_of_nonneg (by linarith : 0 ≤ t + lam - t)]; linarith⟩
    by_cases h1 : 2 * lam ≤ t
    · have e1 : lam = s := huniq lam (hlam_mem h1)
      have e2 : t - lam = s := huniq (t - lam) (hleft_mem h1)
      have ht_eq : t = 2 * lam := by linarith
      have hnot2 : ¬ (t ≤ 1 - 2 * lam) := by
        intro h2
        have e3 : 1 - lam = s := huniq (1 - lam) (h1lam_mem h2)
        linarith
      exact ⟨by linarith, Or.inl ht_eq⟩
    · have h2 : t ≤ 1 - 2 * lam := hcases.resolve_left h1
      have e1 : 1 - lam = s := huniq (1 - lam) (h1lam_mem h2)
      have e2 : t + lam = s := huniq (t + lam) (hright_mem h2)
      have ht_eq : t = 1 - 2 * lam := by linarith
      exact ⟨by linarith, Or.inr ht_eq⟩
  · rintro ⟨hgt, ht_eq | ht_eq⟩ s' ⟨hs'1, hs'2, hsep'⟩
    · have hs_eq : s = lam := by
        rcases le_or_gt 0 (s - t) with h | h
        · rw [abs_of_nonneg h] at hsep; linarith
        · rw [abs_of_neg h] at hsep; linarith
      rcases le_or_gt 0 (s' - t) with h | h
      · rw [abs_of_nonneg h] at hsep'; linarith
      · rw [abs_of_neg h] at hsep'; linarith
    · have hs_eq : s = 1 - lam := by
        rcases le_or_gt 0 (s - t) with h | h
        · rw [abs_of_nonneg h] at hsep; linarith
        · rw [abs_of_neg h] at hsep; linarith
      rcases le_or_gt 0 (s' - t) with h | h
      · rw [abs_of_nonneg h] at hsep'; linarith
      · rw [abs_of_neg h] at hsep'; linarith

/-- Same-direction fiber of `M_to = (G_to, θ)` is a singleton iff either `d0 * d1 != 0`,
or one row is flat and `K_lam(b_{1-z})` is a singleton (i.e. `lam > 1/4` and
`b_{1-z} in {2*lam, 1 - 2*lam}`). -/
theorem same_dir_singleton_to_iff {g : GapTable} {lam : ℝ} {θ : ParamsTo}
    (hlam : 0 < lam) (hle : lam ≤ 1 / 3) (hg : g.MarginValid lam) (hθ : ValidTo lam θ) :
    (∀ θ' : ParamsTo, ValidTo lam θ' → deltaTo g θ' = deltaTo g θ → θ' = θ) ↔
      (g.d0 ≠ 0 ∧ g.d1 ≠ 0) ∨
      (g.d0 = 0 ∧ 1 / 4 < lam ∧ (θ.b1 = 2 * lam ∨ θ.b1 = 1 - 2 * lam)) ∨
      (g.d1 = 0 ∧ 1 / 4 < lam ∧ (θ.b0 = 2 * lam ∨ θ.b0 = 1 - 2 * lam)) := by
  have he_nz := g.e_not_both_zero hlam hg
  have hd_nz := g.d_not_both_zero hlam hg
  constructor
  · intro huniq
    by_cases hd0 : g.d0 = 0
    · right; left
      have hb0_mem : θ.b0 ∈ Kset lam θ.b1 := by
        refine ⟨hθ.2.1.1, hθ.2.1.2, ?_⟩
        rw [abs_sub_comm]; exact hθ.2.2.2
      have hKuniq : ∀ s' ∈ Kset lam θ.b1, s' = θ.b0 := by
        intro s' hs'
        let θ' : ParamsTo := ⟨θ.a, s', θ.b1⟩
        have hval : ValidTo lam θ' := by
          refine ⟨hθ.1, ⟨hs'.1, hs'.2.1⟩, hθ.2.2.1, ?_⟩
          rw [abs_sub_comm]; exact hs'.2.2
        have heq : deltaTo g θ' = deltaTo g θ := by
          rw [deltaTo_eq_iff]
          exact ⟨by simp [θ', hd0], by simp [θ'], by simp [θ'], by simp [θ'], by simp [θ', hd0]⟩
        have := huniq θ' hval heq
        exact congrArg ParamsTo.b0 this
      exact ⟨hd0, (Kset_singleton_iff hlam hle hθ.2.2.1 hb0_mem).mp hKuniq⟩
    · by_cases hd1 : g.d1 = 0
      · right; right
        have hb1_mem : θ.b1 ∈ Kset lam θ.b0 := ⟨hθ.2.2.1.1, hθ.2.2.1.2, hθ.2.2.2⟩
        have hKuniq : ∀ s' ∈ Kset lam θ.b0, s' = θ.b1 := by
          intro s' hs'
          let θ' : ParamsTo := ⟨θ.a, θ.b0, s'⟩
          have hval : ValidTo lam θ' := ⟨hθ.1, hθ.2.1, ⟨hs'.1, hs'.2.1⟩, hs'.2.2⟩
          have heq : deltaTo g θ' = deltaTo g θ := by
            rw [deltaTo_eq_iff]
            exact ⟨by simp [θ'], by simp [θ', hd1], by simp [θ'], by simp [θ'], by simp [θ', hd1]⟩
          have := huniq θ' hval heq
          exact congrArg ParamsTo.b1 this
        exact ⟨hd1, (Kset_singleton_iff hlam hle hθ.2.1 hb1_mem).mp hKuniq⟩
      · left; exact ⟨hd0, hd1⟩
  · intro hcond θ' hθ' heq
    rw [deltaTo_eq_iff] at heq
    rcases heq with ⟨hb0, hb1, ha0, ha1, _⟩
    have ha : θ'.a = θ.a := by
      rcases he_nz with he0 | he1
      · exact mul_right_cancel₀ he0 ha0
      · exact mul_right_cancel₀ he1 ha1
    rcases hcond with ⟨hd0, hd1⟩ | ⟨hd0, hgt, hval⟩ | ⟨hd1, hgt, hval⟩
    · have eb0 : θ'.b0 = θ.b0 := mul_right_cancel₀ hd0 hb0
      have eb1 : θ'.b1 = θ.b1 := mul_right_cancel₀ hd1 hb1
      cases θ; cases θ'; simp_all
    · have hd1 : g.d1 ≠ 0 := hd_nz.resolve_left (not_not.mpr hd0)
      have eb1 : θ'.b1 = θ.b1 := mul_right_cancel₀ hd1 hb1
      have hb0_mem : θ.b0 ∈ Kset lam θ.b1 :=
        ⟨hθ.2.1.1, hθ.2.1.2, by rw [abs_sub_comm]; exact hθ.2.2.2⟩
      have hb0'_mem : θ'.b0 ∈ Kset lam θ.b1 :=
        ⟨hθ'.2.1.1, hθ'.2.1.2, by rw [← eb1, abs_sub_comm]; exact hθ'.2.2.2⟩
      have eb0 : θ'.b0 = θ.b0 :=
        (Kset_singleton_iff hlam hle hθ.2.2.1 hb0_mem).mpr ⟨hgt, hval⟩ θ'.b0 hb0'_mem
      cases θ; cases θ'; simp_all
    · have hd0 : g.d0 ≠ 0 := hd_nz.resolve_right (not_not.mpr hd1)
      have eb0 : θ'.b0 = θ.b0 := mul_right_cancel₀ hd0 hb0
      have hb1_mem : θ.b1 ∈ Kset lam θ.b0 := ⟨hθ.2.2.1.1, hθ.2.2.1.2, hθ.2.2.2⟩
      have hb1'_mem : θ'.b1 ∈ Kset lam θ.b0 :=
        ⟨hθ'.2.2.1.1, hθ'.2.2.1.2, by rw [← eb0]; exact hθ'.2.2.2⟩
      have eb1 : θ'.b1 = θ.b1 :=
        (Kset_singleton_iff hlam hle hθ.2.1 hb1_mem).mpr ⟨hgt, hval⟩ θ'.b1 hb1'_mem
      cases θ; cases θ'; simp_all

/-- Exact opposite-direction collision criterion for `M_to = (G_to, θ)`:
an opposite-direction model `φ` has `deltaFrom g φ = deltaTo g θ` iff
one row is flat, one column is flat, and `K_lam(a)` is nonempty
(equivalently `2*lam <= a ∨ a <= 1 - 2*lam`). -/
theorem cross_dir_collision_to_iff {g : GapTable} {lam : ℝ} {θ : ParamsTo}
    (hlam : 0 < lam) (hle : lam ≤ 1 / 3) (hg : g.MarginValid lam) (hθ : ValidTo lam θ) :
    (∃ φ : ParamsFrom, ValidFrom lam φ ∧ deltaFrom g φ = deltaTo g θ) ↔
      (g.d0 = 0 ∨ g.d1 = 0) ∧ (g.e0 = 0 ∨ g.e1 = 0) ∧ (2 * lam ≤ θ.a ∨ θ.a ≤ 1 - 2 * lam) := by
  have hd_nz := g.d_not_both_zero hlam hg
  have he_nz := g.e_not_both_zero hlam hg
  constructor
  · rintro ⟨φ, hφ, heq⟩
    rw [deltaCross_eq_iff] at heq
    rcases heq with ⟨hd0_eq, hd1_eq, he0_eq, he1_eq, _⟩
    have hrow : g.d0 = 0 ∨ g.d1 = 0 := by
      by_contra h
      push Not at h
      have eb0 : φ.b = θ.b0 := mul_right_cancel₀ h.1 hd0_eq
      have eb1 : φ.b = θ.b1 := mul_right_cancel₀ h.2 hd1_eq
      have hsep := hθ.2.2.2
      rw [← eb0, ← eb1, sub_self, abs_zero] at hsep
      linarith
    have hcol : g.e0 = 0 ∨ g.e1 = 0 := by
      by_contra h
      push Not at h
      have ea0 : φ.a0 = θ.a := mul_right_cancel₀ h.1 he0_eq
      have ea1 : φ.a1 = θ.a := mul_right_cancel₀ h.2 he1_eq
      have hsep := hφ.2.2.2
      rw [ea0, ea1, sub_self, abs_zero] at hsep
      linarith
    have ha_K : (Kset lam θ.a).Nonempty := by
      rcases hcol with he0 | he1
      · have he1 : g.e1 ≠ 0 := he_nz.resolve_left (not_not.mpr he0)
        have ea1 : φ.a1 = θ.a := mul_right_cancel₀ he1 he1_eq
        exact ⟨φ.a0, hφ.2.1.1, hφ.2.1.2, by rw [← ea1, abs_sub_comm]; exact hφ.2.2.2⟩
      · have he0 : g.e0 ≠ 0 := he_nz.resolve_right (not_not.mpr he1)
        have ea0 : φ.a0 = θ.a := mul_right_cancel₀ he0 he0_eq
        exact ⟨φ.a1, hφ.2.2.1.1, hφ.2.2.1.2, by rw [← ea0]; exact hφ.2.2.2⟩
    exact ⟨hrow, hcol, (Kset_nonempty_iff hlam hle hθ.1).mp ha_K⟩
  · rintro ⟨hrow, hcol, ha_cond⟩
    obtain ⟨a_free, ha1, ha2, hasep⟩ := (Kset_nonempty_iff hlam hle hθ.1).mpr ha_cond
    have hd_e_id : g.d1 - g.d0 = g.e1 - g.e0 := by
      rw [← g.h_eq_d, ← g.h_eq_e]
    rcases hrow with hd0 | hd1 <;> rcases hcol with he0 | he1
    · refine ⟨⟨θ.b1, a_free, θ.a⟩,
        ⟨hθ.2.2.1, ⟨ha1, ha2⟩, hθ.1, by rw [abs_sub_comm]; exact hasep⟩, ?_⟩
      rw [deltaCross_eq_iff]
      refine ⟨by simp [hd0], by simp, by simp [he0], by simp, ?_⟩
      have : g.d1 = g.e1 := by linarith
      simp [hd0, he0, this]; ring
    · refine ⟨⟨θ.b1, θ.a, a_free⟩,
        ⟨hθ.2.2.1, hθ.1, ⟨ha1, ha2⟩, hasep⟩, ?_⟩
      rw [deltaCross_eq_iff]
      refine ⟨by simp [hd0], by simp, by simp, by simp [he1], ?_⟩
      have : g.d1 = -g.e0 := by linarith
      simp [hd0, he1, this]; ring
    · refine ⟨⟨θ.b0, a_free, θ.a⟩,
        ⟨hθ.2.1, ⟨ha1, ha2⟩, hθ.1, by rw [abs_sub_comm]; exact hasep⟩, ?_⟩
      rw [deltaCross_eq_iff]
      refine ⟨by simp, by simp [hd1], by simp [he0], by simp, ?_⟩
      have he1_eq : g.e1 = -g.d0 := by linarith
      simp [hd1, he0, he1_eq]; ring
    · refine ⟨⟨θ.b0, θ.a, a_free⟩,
        ⟨hθ.2.1, hθ.1, ⟨ha1, ha2⟩, hasep⟩, ?_⟩
      rw [deltaCross_eq_iff]
      refine ⟨by simp, by simp [hd1], by simp, by simp [he1], ?_⟩
      have : g.d0 = g.e0 := by linarith
      simp [hd1, he1, this]; ring

/-- Complete quantifier-free semialgebraic global-singleton criterion for `G_to` in `M_2(lam)`. -/
theorem global_singleton_to_iff {g : GapTable} {lam : ℝ} {θ : ParamsTo}
    (hlam : 0 < lam) (hle : lam ≤ 1 / 3) (hg : g.MarginValid lam) (hθ : ValidTo lam θ) :
    ((∀ θ' : ParamsTo, ValidTo lam θ' → deltaTo g θ' = deltaTo g θ → θ' = θ) ∧
     (∀ φ : ParamsFrom, ValidFrom lam φ → deltaFrom g φ ≠ deltaTo g θ)) ↔
      (g.d0 ≠ 0 ∧ g.d1 ≠ 0) ∨
      (1 / 4 < lam ∧
        ((g.d0 = 0 ∧ (θ.b1 = 2 * lam ∨ θ.b1 = 1 - 2 * lam)) ∨
         (g.d1 = 0 ∧ (θ.b0 = 2 * lam ∨ θ.b0 = 1 - 2 * lam))) ∧
        ((g.e0 ≠ 0 ∧ g.e1 ≠ 0) ∨ (1 - 2 * lam < θ.a ∧ θ.a < 2 * lam))) := by
  rw [same_dir_singleton_to_iff hlam hle hg hθ]
  have hcross := cross_dir_collision_to_iff hlam hle hg hθ
  have hno : (∀ φ : ParamsFrom, ValidFrom lam φ → deltaFrom g φ ≠ deltaTo g θ) ↔
      ¬ ((g.d0 = 0 ∨ g.d1 = 0) ∧ (g.e0 = 0 ∨ g.e1 = 0) ∧ (2 * lam ≤ θ.a ∨ θ.a ≤ 1 - 2 * lam)) := by
    rw [← hcross]; push Not; rfl
  rw [hno]
  constructor
  · rintro ⟨hsame, hnc⟩
    rcases hsame with ⟨hd0, hd1⟩ | ⟨hd0, hgt, hb⟩ | ⟨hd1, hgt, hb⟩
    · left; exact ⟨hd0, hd1⟩
    · right
      refine ⟨hgt, Or.inl ⟨hd0, hb⟩, ?_⟩
      by_cases he : g.e0 ≠ 0 ∧ g.e1 ≠ 0
      · left; exact he
      · right
        have he_or : g.e0 = 0 ∨ g.e1 = 0 := by tauto
        have ha_neg : ¬ (2 * lam ≤ θ.a ∨ θ.a ≤ 1 - 2 * lam) := fun h =>
          hnc ⟨Or.inl hd0, he_or, h⟩
        push Not at ha_neg
        exact ⟨ha_neg.2, ha_neg.1⟩
    · right
      refine ⟨hgt, Or.inr ⟨hd1, hb⟩, ?_⟩
      by_cases he : g.e0 ≠ 0 ∧ g.e1 ≠ 0
      · left; exact he
      · right
        have he_or : g.e0 = 0 ∨ g.e1 = 0 := by tauto
        have ha_neg : ¬ (2 * lam ≤ θ.a ∨ θ.a ≤ 1 - 2 * lam) := fun h =>
          hnc ⟨Or.inr hd1, he_or, h⟩
        push Not at ha_neg
        exact ⟨ha_neg.2, ha_neg.1⟩
  · rintro (⟨hd0, hd1⟩ | ⟨hgt, hrow, hcol⟩)
    · refine ⟨Or.inl ⟨hd0, hd1⟩, ?_⟩
      rintro ⟨hd0' | hd1', _, _⟩
      · exact hd0 hd0'
      · exact hd1 hd1'
    · refine ⟨?_, ?_⟩
      · rcases hrow with ⟨hd0, hb⟩ | ⟨hd1, hb⟩
        · exact Or.inr (Or.inl ⟨hd0, hgt, hb⟩)
        · exact Or.inr (Or.inr ⟨hd1, hgt, hb⟩)
      · rintro ⟨_, he_or, ha_or⟩
        rcases hcol with ⟨he0, he1⟩ | ⟨ha1, ha2⟩
        · rcases he_or with h | h
          · exact he0 h
          · exact he1 h
        · rcases ha_or with h | h <;> linarith

/-- Margin `lam > 0` alone never suffices: for every `0 < lam <= 1/3`, there is
a valid gap table and explicit opposite-graph models with identical 16-profile transforms. -/
theorem margin_alone_insufficient {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ 1 / 3) :
    ∃ (g : GapTable) (θ : ParamsTo) (φ : ParamsFrom),
      g.MarginValid lam ∧ ValidTo lam θ ∧ ValidFrom lam φ ∧ deltaFrom g φ = deltaTo g θ := by
  let g : GapTable := ⟨-lam, -lam, -lam, lam⟩
  let θ : ParamsTo := ⟨lam, lam, 1 - lam⟩
  let φ : ParamsFrom := ⟨1 - lam, 1 - lam, lam⟩
  refine ⟨g, θ, φ, ?_, ?_, ?_, ?_⟩
  · unfold GapTable.MarginValid GapTable.gmin GapTable.gmax GapTable.d0 GapTable.d1
      GapTable.e0 GapTable.e1
    simp only [g, abs_neg, abs_of_pos hlam]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [min_eq_left (by linarith : -lam ≤ lam)]; linarith
    · simp [max_eq_right (by linarith : -lam ≤ lam)]; linarith
    · have : max |(-lam - -lam)| |(lam - -lam)| = 2 * lam := by
        rw [sub_self, abs_zero, show lam - -lam = 2 * lam by ring, abs_of_pos (by linarith)]
        exact max_eq_right (by linarith)
      linarith
    · have : max |(-lam - -lam)| |(lam - -lam)| = 2 * lam := by
        rw [sub_self, abs_zero, show lam - -lam = 2 * lam by ring, abs_of_pos (by linarith)]
        exact max_eq_right (by linarith)
      linarith
  · refine ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - lam - lam)]; linarith
  · refine ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [abs_of_neg (by linarith : lam - (1 - lam) < 0)]; linarith
  · rw [deltaCross_eq_iff]
    dsimp only [g, θ, φ, GapTable.d0, GapTable.d1, GapTable.e0, GapTable.e1]
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- At the boundary margin `lam = 1/3`, same-direction collisions never exist. -/
theorem lambda_one_third_no_same_dir_collision {g : GapTable} {θ θ' : ParamsTo}
    (hg : g.MarginValid (1 / 3)) (hθ : ValidTo (1 / 3) θ) (hθ' : ValidTo (1 / 3) θ')
    (heq : deltaTo g θ' = deltaTo g θ) : θ' = θ := by
  have hcond : (g.d0 ≠ 0 ∧ g.d1 ≠ 0) ∨
      (g.d0 = 0 ∧ (1 : ℝ) / 4 < 1 / 3 ∧ (θ.b1 = 2 * (1 / 3) ∨ θ.b1 = 1 - 2 * (1 / 3))) ∨
      (g.d1 = 0 ∧ (1 : ℝ) / 4 < 1 / 3 ∧ (θ.b0 = 2 * (1 / 3) ∨ θ.b0 = 1 - 2 * (1 / 3))) := by
    have hb_ext : (θ.b0 = 1 / 3 ∧ θ.b1 = 2 / 3) ∨ (θ.b0 = 2 / 3 ∧ θ.b1 = 1 / 3) := by
      rcases hθ with ⟨_, ⟨hb0l, hb0u⟩, ⟨hb1l, hb1u⟩, hsep⟩
      rcases le_or_gt 0 (θ.b1 - θ.b0) with h | h
      · rw [abs_of_nonneg h] at hsep; left; constructor <;> linarith
      · rw [abs_of_neg h] at hsep; right; constructor <;> linarith
    by_cases hd0 : g.d0 = 0
    · right; left
      refine ⟨hd0, by norm_num, ?_⟩
      rcases hb_ext with ⟨_, h⟩ | ⟨_, h⟩
      · left; linarith
      · right; linarith
    · by_cases hd1 : g.d1 = 0
      · right; right
        refine ⟨hd1, by norm_num, ?_⟩
        rcases hb_ext with ⟨h, _⟩ | ⟨h, _⟩
        · right; linarith
        · left; linarith
      · left; exact ⟨hd0, hd1⟩
  exact (same_dir_singleton_to_iff (by norm_num) le_rfl hg hθ).mpr hcond θ' hθ' heq

/-! ## Section 3: Part (b) — Policy elimination, 1D primal-dual & two-profile theorem -/

/-- Regret of playing action `1` with probability `p in [0, 1]` when expected
advantage is `x = Delta_M(sigma)`. -/
def regret (p x : ℝ) : ℝ := max 0 x - p * x

/-- One-sided overlap cost `psi_+(x, y)`: positive only when `x > 0 > y`. -/
def psiPos (x y : ℝ) : ℝ :=
  if 0 < x ∧ y < 0 then x * (-y) / (x - y) else 0

/-- Full two-sided overlap cost `psi(x, y)`. -/
def psi (x y : ℝ) : ℝ := max (psiPos x y) (psiPos y x)

lemma psiPos_nonneg (x y : ℝ) : 0 ≤ psiPos x y := by
  unfold psiPos
  split_ifs with h
  · have hden : 0 < x - y := by linarith
    have hnum : 0 ≤ x * (-y) := mul_nonneg h.1.le (by linarith)
    exact div_nonneg hnum hden.le
  · exact le_rfl

lemma psi_nonneg (x y : ℝ) : 0 ≤ psi x y :=
  le_trans (psiPos_nonneg x y) (le_max_left _ _)

/-- Exact elimination of the policy choice `p in [0, 1]` at a single mixture. -/
theorem common_policy_iff_psi {x y δ : ℝ} (hδ : 0 ≤ δ) :
    (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ regret p x ≤ δ ∧ regret p y ≤ δ) ↔ psi x y ≤ δ := by
  unfold regret psi psiPos
  constructor
  · rintro ⟨p, hp0, hp1, hrx, hry⟩
    apply max_le
    · split_ifs with h
      · have hden : 0 < x - y := by linarith
        have hx : (1 - p) * x ≤ δ := by
          rw [max_eq_right h.1.le] at hrx; linarith
        have hy : p * (-y) ≤ δ := by
          rw [max_eq_left h.2.le] at hry; linarith
        rw [div_le_iff₀ hden]
        nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ -y),
          mul_le_mul_of_nonneg_left hy h.1.le]
      · exact hδ
    · split_ifs with h
      · have hden : 0 < y - x := by linarith
        have hy : (1 - p) * y ≤ δ := by
          rw [max_eq_right h.1.le] at hry; linarith
        have hx : p * (-x) ≤ δ := by
          rw [max_eq_left h.2.le] at hrx; linarith
        rw [div_le_iff₀ hden]
        nlinarith [mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ -x),
          mul_le_mul_of_nonneg_left hx h.1.le]
      · exact hδ
  · intro hle
    by_cases hxy : 0 < x ∧ y < 0
    · have hden : 0 < x - y := by linarith
      have h1 : x * (-y) / (x - y) ≤ δ := by
        have := le_trans (le_max_left _ _) hle
        simpa [hxy] using this
      refine ⟨x / (x - y), div_nonneg hxy.1.le hden.le,
        (div_le_one hden).mpr (by linarith), ?_, ?_⟩
      · rw [max_eq_right hxy.1.le]
        have heq : x - x / (x - y) * x = x * (-y) / (x - y) := by
          field_simp; ring
        linarith
      · rw [max_eq_left hxy.2.le]
        have heq : 0 - x / (x - y) * y = x * (-y) / (x - y) := by
          field_simp; ring
        linarith
    · by_cases hyx : 0 < y ∧ x < 0
      · have hden : 0 < y - x := by linarith
        have h2 : y * (-x) / (y - x) ≤ δ := by
          have := le_trans (le_max_right _ _) hle
          simpa [hyx] using this
        refine ⟨y / (y - x), div_nonneg hyx.1.le hden.le,
          (div_le_one hden).mpr (by linarith), ?_, ?_⟩
        · rw [max_eq_left hyx.2.le]
          have heq : 0 - y / (y - x) * x = y * (-x) / (y - x) := by
            field_simp; ring
          linarith
        · rw [max_eq_right hyx.1.le]
          have heq : y - y / (y - x) * y = y * (-x) / (y - x) := by
            field_simp; ring
          linarith
      · -- Same sign (or a zero): either `p = 1` or `p = 0` achieves zero regret on both
        rcases le_or_gt 0 x with hx | hx
        · rcases le_or_gt 0 y with hy | hy
          · refine ⟨1, by norm_num, le_rfl, ?_, ?_⟩
            · rw [max_eq_right hx]; linarith
            · rw [max_eq_right hy]; linarith
          · have hx0 : x = 0 := by
              rcases eq_or_lt_of_le hx with h | h
              · exact h.symm
              · exact False.elim (hxy ⟨h, hy⟩)
            refine ⟨0, le_rfl, by norm_num, ?_, ?_⟩
            · simp [hx0, hδ]
            · rw [max_eq_left hy.le]; linarith
        · have hy : y ≤ 0 := by
            by_contra hgt; push Not at hgt
            exact hyx ⟨hgt, hx⟩
          refine ⟨0, le_rfl, by norm_num, ?_, ?_⟩
          · rw [max_eq_left hx.le]; linarith
          · rw [max_eq_left hy]; linarith

/-- Quadratic support inequality for `psiPos`: for all `x, y, p` with `0 <= x`, `y <= 0`
(in fact whenever `psiPos x y > 0`), `psiPos x y <= (1 - p)^2 * x - p^2 * y`. -/
lemma psiPos_le_quad {x y p : ℝ} (hx : 0 < x) (hy : y < 0) :
    psiPos x y ≤ (1 - p) ^ 2 * x - p ^ 2 * y := by
  have hden : 0 < x - y := by linarith
  simp only [psiPos, hx, hy, and_self, ↓reduceIte]
  rw [div_le_iff₀ hden]
  have hsq : 0 ≤ ((1 - p) * x + p * y) ^ 2 := sq_nonneg _
  nlinarith

/-- For any mixture `q` on a finite index set `ι` and any `p in ℝ`,
`psiPos (∑ q_i v_i) (∑ q_i w_i) <= t` whenever `(1-p)^2 v_i - p^2 w_i <= t` for all `i`
and `0 <= t`. -/
theorem dual_upper_bound {ι : Type*} [Fintype ι] {v w : ι → ℝ} {q : ι → ℝ} {p t : ℝ}
    (ht : 0 ≤ t) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hbound : ∀ i, (1 - p) ^ 2 * v i - p ^ 2 * w i ≤ t) :
    psiPos (∑ i, q i * v i) (∑ i, q i * w i) ≤ t := by
  by_cases hsign : 0 < ∑ i, q i * v i ∧ ∑ i, q i * w i < 0
  · refine le_trans (psiPos_le_quad (p := p) hsign.1 hsign.2) ?_
    have hlin : (1 - p) ^ 2 * (∑ i, q i * v i) - p ^ 2 * (∑ i, q i * w i) =
        ∑ i, q i * ((1 - p) ^ 2 * v i - p ^ 2 * w i) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hlin]
    calc ∑ i, q i * ((1 - p) ^ 2 * v i - p ^ 2 * w i)
        ≤ ∑ i, q i * t := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hbound i) (hq0 i)
      _ = (∑ i, q i) * t := by rw [← Finset.sum_mul]
      _ = t := by rw [hq1, one_mul]
  · simp [psiPos, hsign, ht]

/-- Helper: for a finite maximum `F(p) = max_i ((1-p)^2 v_i - p^2 w_i)`, if every active index
at `p0` has strictly negative derivative `d_i < 0` and `p0 < 1`, then `F` is not minimized at `p0`. -/
private lemma exists_lt_right_of_active_deriv_neg {ι : Type*} [Fintype ι] [Nonempty ι]
    (v w : ι → ℝ) (p0 : ℝ) (hp0 : p0 < 1)
    (hderiv : ∀ i : ι,
      (1 - p0) ^ 2 * v i - p0 ^ 2 * w i =
        (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - p0) ^ 2 * v j - p0 ^ 2 * w j) →
      -2 * (1 - p0) * v i - 2 * p0 * w i < 0) :
    ∃ p ∈ Set.Icc p0 1,
      (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - p) ^ 2 * v j - p ^ 2 * w j) <
      (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - p0) ^ 2 * v j - p0 ^ 2 * w j) := by
  let φ : ι → ℝ → ℝ := fun i p => (1 - p) ^ 2 * v i - p ^ 2 * w i
  let d : ι → ℝ := fun i => -2 * (1 - p0) * v i - 2 * p0 * w i
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j => φ j p0
  -- For every i, there exists ε_i > 0 such that for all h in (0, ε_i], φ i (p0 + h) < M
  have hex : ∀ i : ι, ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h ≤ ε → φ i (p0 + h) < M := by
    intro i
    have hle : φ i p0 ≤ M := Finset.le_sup' (fun j => φ j p0) (Finset.mem_univ i)
    have hpoly : ∀ h : ℝ, φ i (p0 + h) = φ i p0 + h * (d i + h * (v i - w i)) := by
      intro h; simp only [φ, d]; ring
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hdi : d i < 0 := hderiv i heq
      let K : ℝ := 1 + |v i - w i|
      have hK : 0 < K := by positivity
      refine ⟨(-d i) / (2 * K), div_pos (by linarith) (by linarith), fun h hh hleε => ?_⟩
      rw [hpoly h, heq]
      have hvw : v i - w i ≤ K := by linarith [le_abs_self (v i - w i)]
      have h1 : h * (v i - w i) ≤ h * K := mul_le_mul_of_nonneg_left hvw hh.le
      have h2 : h * K ≤ (-d i) / 2 := by
        have := mul_le_mul_of_nonneg_right hleε hK.le
        have h3 : (-d i) / (2 * K) * K = (-d i) / 2 := by field_simp
        linarith
      have h3 : d i + h * (v i - w i) < 0 := by linarith
      nlinarith
    · let K : ℝ := 1 + |d i| + |v i - w i|
      have hK : 0 < K := by positivity
      let ε : ℝ := min 1 ((M - φ i p0) / (2 * K))
      have hε : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
      refine ⟨ε, hε, fun h hh hleε => ?_⟩
      rw [hpoly h]
      have hh1 : h ≤ 1 := le_trans hleε (min_le_left _ _)
      have hbd : d i + h * (v i - w i) ≤ K := by
        have h1 : d i ≤ |d i| := le_abs_self _
        have h2 : h * (v i - w i) ≤ 1 * |v i - w i| := by
          have : v i - w i ≤ |v i - w i| := le_abs_self _
          nlinarith [abs_nonneg (v i - w i)]
        linarith
      have hmul : h * (d i + h * (v i - w i)) ≤ h * K :=
        mul_le_mul_of_nonneg_left hbd hh.le
      have hεK : ε * K ≤ (M - φ i p0) / 2 := by
        have h1 : ε ≤ (M - φ i p0) / (2 * K) := min_le_right _ _
        have := mul_le_mul_of_nonneg_right h1 hK.le
        have h2 : (M - φ i p0) / (2 * K) * K = (M - φ i p0) / 2 := by field_simp
        linarith
      have hhK : h * K ≤ ε * K := mul_le_mul_of_nonneg_right hleε hK.le
      linarith
  choose ε hε_pos hε_lt using hex
  let δ : ℝ := min (1 - p0) (Finset.univ.inf' Finset.univ_nonempty ε)
  have hδ_pos : 0 < δ := by
    apply lt_min (by linarith)
    rw [Finset.lt_inf'_iff]
    intro i _; exact hε_pos i
  refine ⟨p0 + δ, ⟨by linarith, by linarith [min_le_left (1 - p0) (Finset.univ.inf' Finset.univ_nonempty ε)]⟩, ?_⟩
  rw [Finset.sup'_lt_iff]
  intro i _
  have hδ_le : δ ≤ ε i :=
    le_trans (min_le_right _ _) (Finset.inf'_le ε (Finset.mem_univ i))
  exact hε_lt i δ hδ_pos hδ_le

/-- Left-step counterpart: if every active index at `p0 > 0` has strictly positive
derivative `d_i > 0`, then `F` is not minimized at `p0`. -/
private lemma exists_lt_left_of_active_deriv_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (v w : ι → ℝ) (p0 : ℝ) (hp0 : 0 < p0)
    (hderiv : ∀ i : ι,
      (1 - p0) ^ 2 * v i - p0 ^ 2 * w i =
        (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - p0) ^ 2 * v j - p0 ^ 2 * w j) →
      0 < -2 * (1 - p0) * v i - 2 * p0 * w i) :
    ∃ p ∈ Set.Icc 0 p0,
      (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - p) ^ 2 * v j - p ^ 2 * w j) <
      (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - p0) ^ 2 * v j - p0 ^ 2 * w j) := by
  -- Apply the right-step lemma to `(v', w') = (-w, -v)` at `q0 = 1 - p0`!
  have hswap : ∀ (q : ℝ) (i : ι),
      (1 - q) ^ 2 * (-w i) - q ^ 2 * (-v i) = (1 - (1 - q)) ^ 2 * v i - (1 - q) ^ 2 * w i := by
    intro q i; ring
  have hres := exists_lt_right_of_active_deriv_neg (fun i => -w i) (fun i => -v i) (1 - p0)
    (by linarith) (by
      intro i heq
      have hM : (Finset.univ.sup' Finset.univ_nonempty fun j =>
          (1 - (1 - p0)) ^ 2 * (-w j) - (1 - p0) ^ 2 * (-v j)) =
        (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - p0) ^ 2 * v j - p0 ^ 2 * w j) := by
        congr 1; funext j; ring
      have heq' : (1 - p0) ^ 2 * v i - p0 ^ 2 * w i =
          (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - p0) ^ 2 * v j - p0 ^ 2 * w j) := by
        rw [← hM, ← heq]; ring
      have hpos := hderiv i heq'
      linarith)
  obtain ⟨q, ⟨hq1, hq2⟩, hlt⟩ := hres
  refine ⟨1 - q, ⟨by linarith, by linarith⟩, ?_⟩
  have h1 : (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - q) ^ 2 * (-w j) - q ^ 2 * (-v j)) =
      (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - (1 - q)) ^ 2 * v j - (1 - q) ^ 2 * w j) := by
    congr 1; funext j; ring
  have h2 : (Finset.univ.sup' Finset.univ_nonempty fun j =>
        (1 - (1 - p0)) ^ 2 * (-w j) - (1 - p0) ^ 2 * (-v j)) =
      (Finset.univ.sup' Finset.univ_nonempty fun j => (1 - p0) ^ 2 * v j - p0 ^ 2 * w j) := by
    congr 1; funext j; ring
  linarith

/-- Elementary 1D primal-dual & two-profile segment theorem:
if `max_i v_i > 0` and `min_i w_i < 0`, and `F(p) = max_i ((1-p)^2 v_i - p^2 w_i)`
attains a positive minimum `M* > 0` on `[0, 1]`, then there exist TWO indices
`i1, i2` and a convex weight `t in [0, 1]` whose two-profile mixture achieves
`psiPos ((1-t) v_{i1} + t v_{i2}, (1-t) w_{i1} + t w_{i2}) = M*`. -/
theorem dual_attained_two_profile {ι : Type*} [Fintype ι] [Nonempty ι]
    (v w : ι → ℝ) :
    ∃ pStar : ℝ, pStar ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,
        (Finset.univ.sup' Finset.univ_nonempty fun i => (1 - pStar) ^ 2 * v i - pStar ^ 2 * w i) ≤
        (Finset.univ.sup' Finset.univ_nonempty fun i => (1 - p) ^ 2 * v i - p ^ 2 * w i)) ∧
      (0 < (Finset.univ.sup' Finset.univ_nonempty fun i => (1 - pStar) ^ 2 * v i - pStar ^ 2 * w i) →
        ∃ (i1 i2 : ι) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
          psiPos ((1 - t) * v i1 + t * v i2) ((1 - t) * w i1 + t * w i2) =
            Finset.univ.sup' Finset.univ_nonempty fun i => (1 - pStar) ^ 2 * v i - pStar ^ 2 * w i) := by
  let φ : ι → ℝ → ℝ := fun i p => (1 - p) ^ 2 * v i - p ^ 2 * w i
  let F : ℝ → ℝ := fun p => Finset.univ.sup' Finset.univ_nonempty fun i => φ i p
  have hF_cont : Continuous F := by
    have hphi : ∀ i : ι, Continuous (fun p : ℝ => φ i p) := by
      intro i
      dsimp only [φ]
      fun_prop
    have hgen : ∀ (s : Finset ι) (hs : s.Nonempty),
        Continuous (fun p => s.sup' hs fun i => φ i p) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton i =>
        simpa [Finset.sup'_singleton] using hphi i
      | cons i s hi hs ih =>
        have hne : (Finset.cons i s hi).Nonempty := ⟨i, Finset.mem_cons_self i s⟩
        have heq : (fun p => (Finset.cons i s hi).sup' hne fun j => φ j p) =
            (fun p => max (φ i p) (s.sup' hs fun j => φ j p)) := by
          funext p; exact Finset.sup'_cons (f := fun j => φ j p) hs
        rw [heq]
        exact (hphi i).max ih
    exact hgen Finset.univ Finset.univ_nonempty
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨0, by norm_num, by norm_num⟩ hF_cont.continuousOn
  refine ⟨pStar, hpStar_mem, fun p hp => hpStar_min hp, ?_⟩
  intro hMpos
  set M := F pStar
  -- Step 1: pStar lies strictly in (0, 1)
  have hp0_lt : 0 < pStar := by
    by_contra hle; push Not at hle
    have hp0 : pStar = 0 := le_antisymm hle hpStar_mem.1
    obtain ⟨p, hp, hlt⟩ := exists_lt_right_of_active_deriv_neg v w 0 (by norm_num) (by
      intro i heq
      have hvi : v i = M := by
        have h1 : φ i 0 = M := by simpa [φ, M, F, hp0] using heq
        simpa [φ] using h1
      linarith)
    have hmin : M ≤ F p := by
      have := hpStar_min ⟨hp.1, hp.2⟩
      simpa [M, F, φ] using this
    have : F p < M := by simpa [M, F, φ, hp0] using hlt
    linarith
  have hp1_lt : pStar < 1 := by
    by_contra hge; push Not at hge
    have hp1 : pStar = 1 := le_antisymm hpStar_mem.2 hge
    obtain ⟨p, hp, hlt⟩ := exists_lt_left_of_active_deriv_pos v w 1 (by norm_num) (by
      intro i heq
      have hwi : -w i = M := by
        have h1 : φ i 1 = M := by simpa [φ, M, F, hp1] using heq
        simpa [φ] using h1
      linarith)
    have hmin : M ≤ F p := by
      have := hpStar_min ⟨hp.1, hp.2⟩
      simpa [M, F, φ] using this
    have : F p < M := by simpa [M, F, φ, hp1] using hlt
    linarith
  -- Step 2: active indices with nonpositive and nonnegative derivatives exist
  have hex_le : ∃ i1 : ι, φ i1 pStar = M ∧ -2 * (1 - pStar) * v i1 - 2 * pStar * w i1 ≤ 0 := by
    by_contra h; push Not at h
    obtain ⟨p, hp, hlt⟩ := exists_lt_left_of_active_deriv_pos v w pStar hp0_lt (fun i heq => h i heq)
    have hmin : M ≤ F p := hpStar_min ⟨hp.1, le_trans hp.2 hpStar_mem.2⟩
    linarith
  have hex_ge : ∃ i2 : ι, φ i2 pStar = M ∧ 0 ≤ -2 * (1 - pStar) * v i2 - 2 * pStar * w i2 := by
    by_contra h; push Not at h
    obtain ⟨p, hp, hlt⟩ := exists_lt_right_of_active_deriv_neg v w pStar hp1_lt (fun i heq => h i heq)
    have hmin : M ≤ F p := hpStar_min ⟨le_trans hpStar_mem.1 hp.1, hp.2⟩
    linarith
  obtain ⟨i1, hact1, hd1⟩ := hex_le
  obtain ⟨i2, hact2, hd2⟩ := hex_ge
  let d1 := -2 * (1 - pStar) * v i1 - 2 * pStar * w i1
  let d2 := -2 * (1 - pStar) * v i2 - 2 * pStar * w i2
  -- Step 3: convex weight t in [0, 1] cancelling the derivative
  have hex_t : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * d1 + t * d2 = 0 := by
    by_cases h0 : d2 - d1 = 0
    · exact ⟨0, le_rfl, by norm_num, by linarith⟩
    · have hpos : 0 < d2 - d1 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      refine ⟨(-d1) / (d2 - d1), div_nonneg (by linarith) hpos.le,
        (div_le_one hpos).mpr (by linarith), ?_⟩
      field_simp; ring
  obtain ⟨t, ht0, ht1, hdzero⟩ := hex_t
  refine ⟨i1, i2, t, ht0, ht1, ?_⟩
  set x := (1 - t) * v i1 + t * v i2
  set y := (1 - t) * w i1 + t * w i2
  have hval : (1 - pStar) ^ 2 * x - pStar ^ 2 * y = M := by
    have h1 : (1 - pStar) ^ 2 * v i1 - pStar ^ 2 * w i1 = M := hact1
    have h2 : (1 - pStar) ^ 2 * v i2 - pStar ^ 2 * w i2 = M := hact2
    calc (1 - pStar) ^ 2 * x - pStar ^ 2 * y
        = (1 - t) * ((1 - pStar) ^ 2 * v i1 - pStar ^ 2 * w i1) +
          t * ((1 - pStar) ^ 2 * v i2 - pStar ^ 2 * w i2) := by simp only [x, y]; ring
      _ = (1 - t) * M + t * M := by rw [h1, h2]
      _ = M := by ring
  have hder : (1 - pStar) * x + pStar * y = 0 := by
    have hlin : -2 * ((1 - pStar) * x + pStar * y) = (1 - t) * d1 + t * d2 := by
      simp only [x, y, d1, d2]; ring
    linarith
  -- From hval and hder: (1 - pStar) * x = M and pStar * (-y) = M!
  have hx_eq : (1 - pStar) * x = M := by
    have : (1 - pStar) * x = ((1 - pStar) ^ 2 * x - pStar ^ 2 * y) + pStar * ((1 - pStar) * x + pStar * y) := by ring
    nlinarith
  have hy_eq : pStar * (-y) = M := by
    have : pStar * (-y) = ((1 - pStar) ^ 2 * x - pStar ^ 2 * y) - (1 - pStar) * ((1 - pStar) * x + pStar * y) := by ring
    nlinarith
  have h1p : 0 < 1 - pStar := by linarith
  have hx_pos : 0 < x := by nlinarith
  have hy_neg : y < 0 := by nlinarith
  have hden : 0 < x - y := by linarith
  simp only [psiPos, hx_pos, hy_neg, and_self, ↓reduceIte]
  rw [div_eq_iff hden.ne']
  have hprod : x * (-y) = M * (x - y) := by
    have h1 : pStar * (1 - pStar) * (x * (-y)) = M * M := by
      calc pStar * (1 - pStar) * (x * (-y)) = ((1 - pStar) * x) * (pStar * (-y)) := by ring
        _ = M * M := by rw [hx_eq, hy_eq]
    have h2 : pStar * (1 - pStar) * (M * (x - y)) = M * M := by
      calc pStar * (1 - pStar) * (M * (x - y))
          = M * (pStar * ((1 - pStar) * x) + (1 - pStar) * (pStar * (-y))) := by ring
        _ = M * (pStar * M + (1 - pStar) * M) := by rw [hx_eq, hy_eq]
        _ = M * M := by ring
    have hne : pStar * (1 - pStar) ≠ 0 := mul_ne_zero hp0_lt.ne' h1p.ne'
    exact mul_left_cancel₀ hne (h1.trans h2.symm)
  exact hprod

/-- If `v` and `w` share a positive anchor and a negative anchor, then `F(p) >= 0` for all `p`. -/
lemma shared_anchors_F_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (v w : ι → ℝ) (iPos iNeg : ι)
    (hpos : 0 < v iPos ∧ w iPos = v iPos) (hneg : v iNeg < 0 ∧ w iNeg = v iNeg) (p : ℝ) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i => (1 - p) ^ 2 * v i - p ^ 2 * w i := by
  rcases le_or_gt p (1 / 2) with h | h
  · have h1 : 0 ≤ (1 - p) ^ 2 * v iPos - p ^ 2 * w iPos := by
      rw [hpos.2]
      have : (1 - p) ^ 2 * v iPos - p ^ 2 * v iPos = (1 - 2 * p) * v iPos := by ring
      rw [this]; exact mul_nonneg (by linarith) hpos.1.le
    exact le_trans h1 (Finset.le_sup' (fun i => (1 - p) ^ 2 * v i - p ^ 2 * w i) (Finset.mem_univ iPos))
  · have h2 : 0 ≤ (1 - p) ^ 2 * v iNeg - p ^ 2 * w iNeg := by
      rw [hneg.2]
      have : (1 - p) ^ 2 * v iNeg - p ^ 2 * v iNeg = (2 * p - 1) * (-v iNeg) := by ring
      rw [this]; exact mul_nonneg (by linarith) (by linarith)
    exact le_trans h2 (Finset.le_sup' (fun i => (1 - p) ^ 2 * v i - p ^ 2 * w i) (Finset.mem_univ iNeg))

/-- Complete equivalence: a common `delta`-optimal policy family exists across all mixtures
iff the dual 2-parameter certificate `(p_+, p_-)` holds on all profiles! -/
theorem common_policy_family_iff_dual {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (v w : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
        regret p (∑ i, q i * v i) ≤ δ ∧ regret p (∑ i, q i * w i) ≤ δ) ↔
      (∃ pPlus : ℝ, 0 ≤ pPlus ∧ pPlus ≤ 1 ∧ ∀ i, (1 - pPlus) ^ 2 * v i - pPlus ^ 2 * w i ≤ δ) ∧
      (∃ pMinus : ℝ, 0 ≤ pMinus ∧ pMinus ≤ 1 ∧ ∀ i, (1 - pMinus) ^ 2 * w i - pMinus ^ 2 * v i ≤ δ) := by
  constructor
  · intro hall
    have hdir : ∀ (u1 u2 : ι → ℝ),
        (∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → psiPos (∑ i, q i * u1 i) (∑ i, q i * u2 i) ≤ δ) →
        ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ i, (1 - p) ^ 2 * u1 i - p ^ 2 * u2 i ≤ δ := by
      intro u1 u2 hpsi
      obtain ⟨pStar, hpStar, _, hatt⟩ := dual_attained_two_profile u1 u2
      refine ⟨pStar, hpStar.1, hpStar.2, ?_⟩
      set M := Finset.univ.sup' Finset.univ_nonempty fun i => (1 - pStar) ^ 2 * u1 i - pStar ^ 2 * u2 i
      have hMle : M ≤ δ := by
        by_cases hMpos : 0 < M
        · obtain ⟨i1, i2, t, ht0, ht1, heq⟩ := hatt hMpos
          let q : ι → ℝ := fun i => (if i = i1 then 1 - t else 0) + (if i = i2 then t else 0)
          have hq0 : ∀ i, 0 ≤ q i := by
            intro i; simp only [q]; split_ifs <;> linarith
          have hq1 : ∑ i, q i = 1 := by
            simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          have hqv : ∑ i, q i * u1 i = (1 - t) * u1 i1 + t * u1 i2 := by
            simp only [q, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hqw : ∑ i, q i * u2 i = (1 - t) * u2 i1 + t * u2 i2 := by
            simp only [q, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hle := hpsi q hq0 hq1
          rw [hqv, hqw, heq] at hle
          exact hle
        · linarith
      intro i
      exact le_trans (Finset.le_sup' (fun j => (1 - pStar) ^ 2 * u1 j - pStar ^ 2 * u2 j) (Finset.mem_univ i)) hMle
    constructor
    · exact hdir v w fun q hq0 hq1 =>
        le_trans (le_max_left _ _) ((common_policy_iff_psi hδ).mp (hall q hq0 hq1))
    · exact hdir w v fun q hq0 hq1 =>
        le_trans (le_max_right _ _) ((common_policy_iff_psi hδ).mp (hall q hq0 hq1))
  · rintro ⟨⟨pp, _, _, hpp⟩, ⟨pm, _, _, hpm⟩⟩ q hq0 hq1
    rw [common_policy_iff_psi hδ]
    exact max_le (dual_upper_bound hδ hq0 hq1 hpp) (dual_upper_bound hδ hq0 hq1 hpm)

/-! ## Section 4: Global bi-Lipschitz bounds, first-order diagonal expansion, and limiting radius -/

/-- Dual feasibility predicate: `v` and `w` are `δ`-indistinguishable via `(p_+, p_-)`. -/
def DualFeas {ι : Type*} (v w : ι → ℝ) (δ : ℝ) : Prop :=
  (∃ pPlus : ℝ, 0 ≤ pPlus ∧ pPlus ≤ 1 ∧ ∀ i, (1 - pPlus) ^ 2 * v i - pPlus ^ 2 * w i ≤ δ) ∧
  (∃ pMinus : ℝ, 0 ≤ pMinus ∧ pMinus ≤ 1 ∧ ∀ i, (1 - pMinus) ^ 2 * w i - pMinus ^ 2 * v i ≤ δ)

/-- Global upper bound: if `|v_i - w_i| <= M` for all `i`, then `DualFeas v w (M / 4)`
(taking `p_+ = p_- = 1/2`). -/
theorem dualFeas_of_sup_le {ι : Type*} {v w : ι → ℝ} {M : ℝ}
    (h : ∀ i, |v i - w i| ≤ M) : DualFeas v w (M / 4) := by
  constructor
  · refine ⟨1 / 2, by norm_num, by norm_num, fun i => ?_⟩
    have hi := (abs_le.mp (h i)).2
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, fun i => ?_⟩
    have hi := (abs_le.mp (h i)).1
    linarith

/-- Global lower bound with shared opposite-sign anchors: if `v, w` lie in `[gmin, gmax]`
with `gmin < 0 < gmax`, share anchor indices attaining `gmin` and `gmax`, and satisfy
`DualFeas v w δ` (with `δ >= 0`), then for EVERY index `i`:
`δ >= min(gmax, -gmin) / (4 * (gmax - gmin)) * |v_i - w_i|`. -/
theorem dualFeas_ge_linf_with_anchors {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {v w : ι → ℝ} {gmin gmax δ : ℝ}
    (hneg : gmin < 0) (hpos : 0 < gmax) (hδ : 0 ≤ δ)
    (iMin iMax : ι)
    (hmin : v iMin = gmin ∧ w iMin = gmin)
    (hmax : v iMax = gmax ∧ w iMax = gmax)
    (hrange : ∀ i, gmin ≤ v i ∧ v i ≤ gmax ∧ gmin ≤ w i ∧ w i ≤ gmax)
    (hfeas : DualFeas v w δ) (i : ι) :
    min gmax (-gmin) / (4 * (gmax - gmin)) * |v i - w i| ≤ δ := by
  have hpsi_le : ∀ (u1 u2 : ι → ℝ),
      (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ j, (1 - p) ^ 2 * u1 j - p ^ 2 * u2 j ≤ δ) →
      ∀ (j1 j2 : ι) (t : ℝ), 0 ≤ t → t ≤ 1 →
        psiPos ((1 - t) * u1 j1 + t * u1 j2) ((1 - t) * u2 j1 + t * u2 j2) ≤ δ := by
    intro u1 u2 ⟨p, _, _, hp⟩ j1 j2 t ht0 ht1
    let q : ι → ℝ := fun k => (if k = j1 then 1 - t else 0) + (if k = j2 then t else 0)
    have hq0 : ∀ k, 0 ≤ q k := by intro k; simp only [q]; split_ifs <;> linarith
    have hq1 : ∑ k, q k = 1 := by
      simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hu1 : ∑ k, q k * u1 k = (1 - t) * u1 j1 + t * u1 j2 := by
      simp only [q, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hu2 : ∑ k, q k * u2 k = (1 - t) * u2 j1 + t * u2 j2 := by
      simp only [q, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have := dual_upper_bound (q := q) (p := p) hδ hq0 hq1 hp
    rwa [hu1, hu2] at this
  have h1dir : ∀ (u1 u2 : ι → ℝ),
      (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ j, (1 - p) ^ 2 * u1 j - p ^ 2 * u2 j ≤ δ) →
      u1 iMin = gmin → u2 iMin = gmin → u1 iMax = gmax → u2 iMax = gmax →
      gmin ≤ u1 i → u1 i ≤ gmax → gmin ≤ u2 i → u2 i ≤ gmax →
      u2 i ≤ u1 i →
      min gmax (-gmin) / (4 * (gmax - gmin)) * (u1 i - u2 i) ≤ δ := by
    intro u1 u2 hp hm1 hm2 hM1 hM2 h1l h1u h2l h2u hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, sub_self, mul_zero]; exact hδ
    · set m := (u1 i + u2 i) / 2
      set η := u1 i - u2 i
      have hη : 0 < η := by linarith
      have hR : 0 < gmax - gmin := by linarith
      by_cases hm : 0 ≤ m
      · have hden : 0 < m - gmin := by linarith
        set t := (-gmin) / (m - gmin)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hstep := hpsi_le u1 u2 hp iMin i t ht0 ht1
        rw [hm1, hm2] at hstep
        have hx : (1 - t) * gmin + t * u1 i = t * η / 2 := by
          have hne : m - gmin ≠ 0 := hden.ne'
          simp only [t, η]; field_simp [hne]; simp only [m]; ring
        have hy : (1 - t) * gmin + t * u2 i = -(t * η / 2) := by
          have hne : m - gmin ≠ 0 := hden.ne'
          simp only [t, η]; field_simp [hne]; simp only [m]; ring
        have htpos : 0 < t := div_pos (by linarith) hden
        have hval : psiPos ((1 - t) * gmin + t * u1 i) ((1 - t) * gmin + t * u2 i) = t * η / 4 := by
          rw [hx, hy]
          have hxp : 0 < t * η / 2 := by positivity
          have hyn : -(t * η / 2) < 0 := by linarith
          simp only [psiPos, hxp, hyn, and_self, ↓reduceIte]
          field_simp; ring
        rw [hval] at hstep
        have hfrac : min gmax (-gmin) / (4 * (gmax - gmin)) ≤ t / 4 := by
          have h1 : min gmax (-gmin) ≤ -gmin := min_le_right _ _
          have h2 : m - gmin ≤ gmax - gmin := by simp only [m]; linarith
          have h3 : (-gmin) / (gmax - gmin) ≤ (-gmin) / (m - gmin) :=
            div_le_div_of_nonneg_left (by linarith) hden h2
          have h4 : min gmax (-gmin) / (gmax - gmin) ≤ (-gmin) / (gmax - gmin) :=
            div_le_div_of_nonneg_right h1 hR.le
          have h5 : min gmax (-gmin) / (4 * (gmax - gmin)) = (min gmax (-gmin) / (gmax - gmin)) / 4 := by
            rw [div_div, mul_comm 4]
          rw [h5]; linarith
        nlinarith
      · push Not at hm
        have hden : 0 < gmax - m := by linarith
        set t := gmax / (gmax - m)
        have ht0 : 0 ≤ t := div_nonneg hpos.le hden.le
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hstep := hpsi_le u1 u2 hp iMax i t ht0 ht1
        rw [hM1, hM2] at hstep
        have hx : (1 - t) * gmax + t * u1 i = t * η / 2 := by
          have hne : gmax - m ≠ 0 := hden.ne'
          simp only [t, η]; field_simp [hne]; simp only [m]; ring
        have hy : (1 - t) * gmax + t * u2 i = -(t * η / 2) := by
          have hne : gmax - m ≠ 0 := hden.ne'
          simp only [t, η]; field_simp [hne]; simp only [m]; ring
        have htpos : 0 < t := div_pos hpos hden
        have hval : psiPos ((1 - t) * gmax + t * u1 i) ((1 - t) * gmax + t * u2 i) = t * η / 4 := by
          rw [hx, hy]
          have hxp : 0 < t * η / 2 := by positivity
          have hyn : -(t * η / 2) < 0 := by linarith
          simp only [psiPos, hxp, hyn, and_self, ↓reduceIte]
          field_simp; ring
        rw [hval] at hstep
        have hfrac : min gmax (-gmin) / (4 * (gmax - gmin)) ≤ t / 4 := by
          have h1 : min gmax (-gmin) ≤ gmax := min_le_left _ _
          have h2 : gmax - m ≤ gmax - gmin := by simp only [m]; linarith
          have h3 : gmax / (gmax - gmin) ≤ gmax / (gmax - m) :=
            div_le_div_of_nonneg_left hpos.le hden h2
          have h4 : min gmax (-gmin) / (gmax - gmin) ≤ gmax / (gmax - gmin) :=
            div_le_div_of_nonneg_right h1 hR.le
          have h5 : min gmax (-gmin) / (4 * (gmax - gmin)) = (min gmax (-gmin) / (gmax - gmin)) / 4 := by
            rw [div_div, mul_comm 4]
          rw [h5]; linarith
        nlinarith
  rcases hrange i with ⟨hv1, hv2, hw1, hw2⟩
  rcases le_or_gt (w i) (v i) with hvw | hvw
  · rw [abs_of_nonneg (by linarith : 0 ≤ v i - w i)]
    exact h1dir v w hfeas.1 hmin.1 hmin.2 hmax.1 hmax.2 hv1 hv2 hw1 hw2 hvw
  · rw [abs_of_neg (by linarith : v i - w i < 0), show -(v i - w i) = w i - v i by ring]
    exact h1dir w v hfeas.2 hmin.2 hmin.1 hmax.2 hmax.1 hw1 hw2 hv1 hv2 hvw.le

/-- If `-z i + α * v i ≤ L`, the choice `p = 1/2 - ε * α / 8` gives leading term
`(ε/4) * (-z i + α * v i)` and remainder `(ε^2 * α / 8 - ε^3 * α^2 / 64) * z i`.
The inequality below relaxes the absolute linear-in-α coefficient from 1/8 to 1/4. -/
theorem first_order_dual_upper {ι : Type*} {v z : ι → ℝ} {α L ε : ℝ}
    (hε : 0 < ε) (hα : |ε * α| ≤ 4)
    (hL : ∀ i, -z i + α * v i ≤ L) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ i,
      (1 - p) ^ 2 * v i - p ^ 2 * (v i + ε * z i) ≤
        (ε / 4) * L + ε ^ 2 * (|α| / 4 * |z i| + ε * α ^ 2 / 64 * |z i|) := by
  let p : ℝ := 1 / 2 - ε * α / 8
  have hp0 : 0 ≤ p := by
    have := (abs_le.mp hα).2; simp only [p]; linarith
  have hp1 : p ≤ 1 := by
    have := (abs_le.mp hα).1; simp only [p]; linarith
  refine ⟨p, hp0, hp1, fun i => ?_⟩
  have h1 : (1 - p) ^ 2 * v i - p ^ 2 * (v i + ε * z i) =
      (ε / 4) * (-z i + α * v i) + (ε ^ 2 * α / 8) * z i - (ε ^ 3 * α ^ 2 / 64) * z i := by
    simp only [p]; ring
  rw [h1]
  have hterm1 : (ε / 4) * (-z i + α * v i) ≤ (ε / 4) * L :=
    mul_le_mul_of_nonneg_left (hL i) (by linarith)
  have hterm2 : (ε ^ 2 * α / 8) * z i ≤ ε ^ 2 * (|α| / 4 * |z i|) := by
    have ha : α * z i ≤ |α| * |z i| := by
      rw [← abs_mul]; exact le_abs_self _
    have : (ε ^ 2 * α / 8) * z i = (ε ^ 2 / 8) * (α * z i) := by ring
    have h2 : (ε ^ 2 / 8) * (α * z i) ≤ (ε ^ 2 / 8) * (|α| * |z i|) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    have h3 : 0 ≤ ε ^ 2 * (|α| * |z i|) := by positivity
    linarith
  have hterm3 : -(ε ^ 3 * α ^ 2 / 64) * z i ≤ ε ^ 2 * (ε * α ^ 2 / 64 * |z i|) := by
    have hz : -z i ≤ |z i| := neg_le_abs _
    have : -(ε ^ 3 * α ^ 2 / 64) * z i = (ε ^ 3 * α ^ 2 / 64) * (-z i) := by ring
    have h2 : (ε ^ 3 * α ^ 2 / 64) * (-z i) ≤ (ε ^ 3 * α ^ 2 / 64) * |z i| :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  linarith

/-- Exact first-order lower bound at ANY zero-mixture `q` (`∑ q_i v_i = 0`):
given shared opposite-sign anchors `gmin < 0 < gmax` and `DualFeas v (v + ε z) δ`,
we have `max(0, 1/2 - δ / (2 * min(gmax, -gmin)))^2 * ε * |∑ q_i z_i| <= δ`.
In particular, as `ε -> 0+` with `δ = O(ε)`, `(ε / 4) * Λ_v(z) <= δ + O(δ^2)`. -/
theorem first_order_zero_mixture_lower {ι : Type*} [Fintype ι]
    {v z q : ι → ℝ} {gmin gmax ε δ : ℝ}
    (hneg : gmin < 0) (hpos : 0 < gmax) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hδ_small : δ ≤ min gmax (-gmin))
    (iMin iMax : ι)
    (hmin : v iMin = gmin ∧ z iMin = 0)
    (hmax : v iMax = gmax ∧ z iMax = 0)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hqv : ∑ i, q i * v i = 0)
    (hfeas : DualFeas v (fun i => v i + ε * z i) δ) :
    (1 / 2 - δ / (2 * min gmax (-gmin))) ^ 2 * ε * |∑ i, q i * z i| ≤ δ := by
  have hmu : 0 < min gmax (-gmin) := lt_min hpos (by linarith)
  have hhalf_nonneg : 0 ≤ 1 / 2 - δ / (2 * min gmax (-gmin)) := by
    have : δ / (2 * min gmax (-gmin)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  rcases hfeas with ⟨⟨pp, hpp0, hpp1, hpp⟩, ⟨pm, hpm0, hpm1, hpm⟩⟩
  -- Anchor bounds on p_+ and 1 - p_-
  have hdiv2 : δ / (2 * min gmax (-gmin)) = (δ / min gmax (-gmin)) / 2 := by
    rw [div_div, mul_comm 2]
  have hpp_ge : 1 / 2 - δ / (2 * min gmax (-gmin)) ≤ pp := by
    have hM := hpp iMax
    dsimp only at hM
    rw [hmax.1, hmax.2, mul_zero, add_zero] at hM
    have hlin : (1 - 2 * pp) * gmax ≤ δ := by
      have : (1 - pp) ^ 2 * gmax - pp ^ 2 * gmax = (1 - 2 * pp) * gmax := by ring
      linarith
    have h1 : 1 - 2 * pp ≤ δ / gmax := (le_div_iff₀ hpos).mpr hlin
    have h2 : δ / gmax ≤ δ / min gmax (-gmin) :=
      div_le_div_of_nonneg_left hδ hmu (min_le_left _ _)
    linarith
  have hpm_ge : 1 / 2 - δ / (2 * min gmax (-gmin)) ≤ 1 - pm := by
    have hm := hpm iMin
    dsimp only at hm
    rw [hmin.1, hmin.2, mul_zero, add_zero] at hm
    have hlin : (2 * pm - 1) * (-gmin) ≤ δ := by
      have : (1 - pm) ^ 2 * gmin - pm ^ 2 * gmin = (2 * pm - 1) * (-gmin) := by ring
      linarith
    have h1 : 2 * pm - 1 ≤ δ / (-gmin) := (le_div_iff₀ (by linarith)).mpr hlin
    have h2 : δ / (-gmin) ≤ δ / min gmax (-gmin) :=
      div_le_div_of_nonneg_left hδ hmu (min_le_right _ _)
    linarith
  -- Weighted sum of dual inequalities at q
  have hsum_pp : pp ^ 2 * ε * (-(∑ i, q i * z i)) ≤ δ := by
    have hle : ∑ i, q i * ((1 - pp) ^ 2 * v i - pp ^ 2 * (v i + ε * z i)) ≤ δ := by
      calc ∑ i, q i * ((1 - pp) ^ 2 * v i - pp ^ 2 * (v i + ε * z i))
          ≤ ∑ i, q i * δ := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hpp i) (hq0 i)
        _ = (∑ i, q i) * δ := by rw [← Finset.sum_mul]
        _ = δ := by rw [hq1, one_mul]
    have hrew : ∑ i, q i * ((1 - pp) ^ 2 * v i - pp ^ 2 * (v i + ε * z i)) =
        (1 - 2 * pp) * (∑ i, q i * v i) - pp ^ 2 * ε * (∑ i, q i * z i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, hqv, mul_zero, zero_sub] at hle
    linarith
  have hsum_pm : (1 - pm) ^ 2 * ε * (∑ i, q i * z i) ≤ δ := by
    have hle : ∑ i, q i * ((1 - pm) ^ 2 * (v i + ε * z i) - pm ^ 2 * v i) ≤ δ := by
      calc ∑ i, q i * ((1 - pm) ^ 2 * (v i + ε * z i) - pm ^ 2 * v i)
          ≤ ∑ i, q i * δ := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hpm i) (hq0 i)
        _ = (∑ i, q i) * δ := by rw [← Finset.sum_mul]
        _ = δ := by rw [hq1, one_mul]
    have hrew : ∑ i, q i * ((1 - pm) ^ 2 * (v i + ε * z i) - pm ^ 2 * v i) =
        (1 - 2 * pm) * (∑ i, q i * v i) + (1 - pm) ^ 2 * ε * (∑ i, q i * z i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hrew, hqv, mul_zero, zero_add] at hle
    exact hle
  rcases le_or_gt 0 (∑ i, q i * z i) with hqz | hqz
  · rw [abs_of_nonneg hqz]
    have hsq : (1 / 2 - δ / (2 * min gmax (-gmin))) ^ 2 ≤ (1 - pm) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hε.le) hqz
    linarith
  · rw [abs_of_neg hqz]
    have hsq : (1 / 2 - δ / (2 * min gmax (-gmin))) ^ 2 ≤ pp ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hε.le) (by linarith : 0 ≤ -(∑ i, q i * z i))
    linarith

/-- Exact truncated companion-set endpoints `sMin` and `sMax` for `K_lam(t)`. -/
def sMin (lam t : ℝ) : ℝ := if 2 * lam ≤ t then lam else t + lam
def sMax (lam t : ℝ) : ℝ := if t ≤ 1 - 2 * lam then 1 - lam else t - lam

/-- Exact limiting radius formula on the non-singleton same-direction locus:
`max_{s in K_lam(t)} |s - bz| = max(bz - sMin(lam, t), sMax(lam, t) - bz)`. -/
theorem limiting_radius_Kset {lam t bz : ℝ} (hlam : 0 < lam) (hle : lam ≤ 1 / 3)
    (ht : lam ≤ t ∧ t ≤ 1 - lam) (hbz : bz ∈ Kset lam t) :
    (∀ s ∈ Kset lam t, |s - bz| ≤ max (bz - sMin lam t) (sMax lam t - bz)) ∧
    (∃ s ∈ Kset lam t, |s - bz| = max (bz - sMin lam t) (sMax lam t - bz)) := by
  have hne : 2 * lam ≤ t ∨ t ≤ 1 - 2 * lam := (Kset_nonempty_iff hlam hle ht).mp ⟨bz, hbz⟩
  have hsMin_mem : sMin lam t ∈ Kset lam t := by
    unfold sMin Kset
    split_ifs with h
    · exact ⟨le_rfl, by linarith, by rw [abs_of_nonpos (by linarith : lam - t ≤ 0)]; linarith⟩
    · have h2 : t ≤ 1 - 2 * lam := hne.resolve_left h
      exact ⟨by linarith, by linarith, by rw [abs_of_nonneg (by linarith : 0 ≤ t + lam - t)]; linarith⟩
  have hsMax_mem : sMax lam t ∈ Kset lam t := by
    unfold sMax Kset
    split_ifs with h
    · exact ⟨by linarith, le_rfl, by rw [abs_of_nonneg (by linarith : 0 ≤ 1 - lam - t)]; linarith⟩
    · have h1 : 2 * lam ≤ t := hne.resolve_right h
      exact ⟨by linarith, by linarith, by rw [abs_of_nonpos (by linarith : t - lam - t ≤ 0)]; linarith⟩
  have hsMin_le : ∀ s ∈ Kset lam t, sMin lam t ≤ s := by
    intro s ⟨hs1, _, hsep⟩
    unfold sMin
    split_ifs with h
    · exact hs1
    · rcases le_or_gt 0 (s - t) with hst | hst
      · rw [abs_of_nonneg hst] at hsep; linarith
      · rw [abs_of_neg hst] at hsep; linarith
  have hle_sMax : ∀ s ∈ Kset lam t, s ≤ sMax lam t := by
    intro s ⟨_, hs2, hsep⟩
    unfold sMax
    split_ifs with h
    · exact hs2
    · rcases le_or_gt 0 (s - t) with hst | hst
      · rw [abs_of_nonneg hst] at hsep; linarith
      · rw [abs_of_neg hst] at hsep; linarith
  constructor
  · intro s hs
    have hlo := hsMin_le s hs
    have hhi := hle_sMax s hs
    rw [abs_le]
    constructor
    · linarith [le_max_left (bz - sMin lam t) (sMax lam t - bz)]
    · linarith [le_max_right (bz - sMin lam t) (sMax lam t - bz)]
  · rcases le_total (bz - sMin lam t) (sMax lam t - bz) with h | h
    · refine ⟨sMax lam t, hsMax_mem, ?_⟩
      rw [max_eq_right h, abs_of_nonneg (by linarith [hle_sMax bz hbz])]
    · refine ⟨sMin lam t, hsMin_mem, ?_⟩
      rw [max_eq_left h, abs_of_nonpos (by linarith [hsMin_le bz hbz])]; ring

/-- Concrete benchmark check: at `lam = 1/5`, `bz = 1/5`, `b_{1-z} = 13/20`,
the exact limiting radius is `1/4`. -/
theorem limiting_radius_benchmark :
    max ((1 / 5 : ℝ) - sMin (1 / 5) (13 / 20)) (sMax (1 / 5) (13 / 20) - (1 / 5)) = 1 / 4 := by
  unfold sMin sMax
  norm_num

/-! ## Section 5: Global graph threshold — edge saturation, 4-cell involutions, and closed-form bounds -/

/-- Helper: contracting `(b0, b1)` toward `b` with weight `η in [0, 1]` nests every
profile pair `(tilde_v(σ), w(σ))` inside the convex hull of the original 16 profile pairs,
hence preserves `DualFeas` for EVERY `δ` and ANY `(p_+, p_-)`. -/
theorem edge_saturation_to {g : GapTable} {lam δ : ℝ} {θ : ParamsTo} {φ : ParamsFrom}
    (hlam : 0 < lam) (hθ : ValidTo lam θ) (hφ : ValidFrom lam φ)
    (hfeas : DualFeas (deltaTo g θ) (deltaFrom g φ) δ) :
    ∃ θ' : ParamsTo, ValidTo lam θ' ∧ |θ'.b1 - θ'.b0| = lam ∧
      DualFeas (deltaTo g θ') (deltaFrom g φ) δ := by
  set s := |θ.b1 - θ.b0|
  have hs_pos : 0 < s := lt_of_lt_of_le hlam hθ.2.2.2
  set η := lam / s
  have hη0 : 0 ≤ η := div_nonneg hlam.le hs_pos.le
  have hη1 : η ≤ 1 := (div_le_one hs_pos).mpr hθ.2.2.2
  let θ' : ParamsTo := ⟨θ.a, (1 - η) * φ.b + η * θ.b0, (1 - η) * φ.b + η * θ.b1⟩
  have hval : ValidTo lam θ' := by
    refine ⟨hθ.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hφ.1.1, hθ.2.1.1]
    · nlinarith [hφ.1.2, hθ.2.1.2]
    · nlinarith [hφ.1.1, hθ.2.2.1.1]
    · nlinarith [hφ.1.2, hθ.2.2.1.2]
    · have hdiff : θ'.b1 - θ'.b0 = η * (θ.b1 - θ.b0) := by simp only [θ']; ring
      rw [hdiff, abs_mul, abs_of_nonneg hη0]
      have : η * s = lam := div_mul_cancel₀ lam hs_pos.ne'
      linarith
  have hsat : |θ'.b1 - θ'.b0| = lam := by
    have hdiff : θ'.b1 - θ'.b0 = η * (θ.b1 - θ.b0) := by simp only [θ']; ring
    rw [hdiff, abs_mul, abs_of_nonneg hη0]
    exact div_mul_cancel₀ lam hs_pos.ne'
  refine ⟨θ', hval, hsat, ?_⟩
  -- For ANY linear functional L(v, w) = c1 * v + c2 * w bounded by δ on all 16 original pairs,
  -- L(deltaTo g θ' σ, deltaFrom g φ σ) <= δ for every profile σ!
  have hlin : ∀ (c1 c2 : ℝ),
      (∀ σ : Profile, c1 * deltaTo g θ σ + c2 * deltaFrom g φ σ ≤ δ) →
      ∀ σ : Profile, c1 * deltaTo g θ' σ + c2 * deltaFrom g φ σ ≤ δ := by
    intro c1 c2 hbd ⟨fx, fy⟩
    have hb0 : 0 ≤ φ.b := by linarith [hφ.1.1]
    have hb1 : φ.b ≤ 1 := by linarith [hφ.1.2]
    have h1b : 0 ≤ 1 - φ.b := by linarith
    have h1η : 0 ≤ 1 - η := by linarith
    have hcomb3 : ∀ (σ1 σ2 σ3 : Profile) (w1 w2 w3 : ℝ),
        0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
        c1 * (w1 * deltaTo g θ σ1 + w2 * deltaTo g θ σ2 + w3 * deltaTo g θ σ3) +
        c2 * (w1 * deltaFrom g φ σ1 + w2 * deltaFrom g φ σ2 + w3 * deltaFrom g φ σ3) ≤ δ := by
      intro σ1 σ2 σ3 w1 w2 w3 hw1 hw2 hw3 hsum
      have h1 := mul_le_mul_of_nonneg_left (hbd σ1) hw1
      have h2 := mul_le_mul_of_nonneg_left (hbd σ2) hw2
      have h3 := mul_le_mul_of_nonneg_left (hbd σ3) hw3
      calc c1 * (w1 * deltaTo g θ σ1 + w2 * deltaTo g θ σ2 + w3 * deltaTo g θ σ3) +
            c2 * (w1 * deltaFrom g φ σ1 + w2 * deltaFrom g φ σ2 + w3 * deltaFrom g φ σ3)
          = w1 * (c1 * deltaTo g θ σ1 + c2 * deltaFrom g φ σ1) +
            w2 * (c1 * deltaTo g θ σ2 + c2 * deltaFrom g φ σ2) +
            w3 * (c1 * deltaTo g θ σ3 + c2 * deltaFrom g φ σ3) := by ring
        _ ≤ w1 * δ + w2 * δ + w3 * δ := by linarith
        _ = (w1 + w2 + w3) * δ := by ring
        _ = δ := by rw [hsum, one_mul]
    cases fy with
    | do0 =>
      have heq : deltaTo g θ' (fx, .do0) = deltaTo g θ (fx, .do0) := by
        unfold deltaTo applyInt; simp only [θ']
      rw [heq]; exact hbd (fx, .do0)
    | do1 =>
      have heq : deltaTo g θ' (fx, .do1) = deltaTo g θ (fx, .do1) := by
        unfold deltaTo applyInt; simp only [θ']
      rw [heq]; exact hbd (fx, .do1)
    | id =>
      -- Pair (deltaTo θ' (fx, id), deltaFrom φ (fx, id)) is convex combo of
      -- (fx, do0) with (1-η)(1-b), (fx, do1) with (1-η)b, and (fx, id) with η!
      have hv : deltaTo g θ' (fx, .id) =
          ((1 - η) * (1 - φ.b)) * deltaTo g θ (fx, .do0) +
          ((1 - η) * φ.b) * deltaTo g θ (fx, .do1) +
          η * deltaTo g θ (fx, .id) := by
        unfold deltaTo applyInt; simp only [θ']; ring
      have hw : deltaFrom g φ (fx, .id) =
          ((1 - η) * (1 - φ.b)) * deltaFrom g φ (fx, .do0) +
          ((1 - η) * φ.b) * deltaFrom g φ (fx, .do1) +
          η * deltaFrom g φ (fx, .id) := by
        unfold deltaFrom applyInt; ring
      rw [hv, hw]
      exact hcomb3 (fx, .do0) (fx, .do1) (fx, .id) ((1 - η) * (1 - φ.b)) ((1 - η) * φ.b) η
        (mul_nonneg h1η h1b) (mul_nonneg h1η hb0) hη0 (by ring)
    | flip =>
      -- Pair (deltaTo θ' (fx, flip), deltaFrom φ (fx, flip)) is convex combo of
      -- (fx, do0) with (1-η)b, (fx, do1) with (1-η)(1-b), and (fx, flip) with η!
      have hv : deltaTo g θ' (fx, .flip) =
          ((1 - η) * φ.b) * deltaTo g θ (fx, .do0) +
          ((1 - η) * (1 - φ.b)) * deltaTo g θ (fx, .do1) +
          η * deltaTo g θ (fx, .flip) := by
        unfold deltaTo applyInt; simp only [θ']; ring
      have hw : deltaFrom g φ (fx, .flip) =
          ((1 - η) * φ.b) * deltaFrom g φ (fx, .do0) +
          ((1 - η) * (1 - φ.b)) * deltaFrom g φ (fx, .do1) +
          η * deltaFrom g φ (fx, .flip) := by
        unfold deltaFrom applyInt; ring
      rw [hv, hw]
      exact hcomb3 (fx, .do0) (fx, .do1) (fx, .flip) ((1 - η) * φ.b) ((1 - η) * (1 - φ.b)) η
        (mul_nonneg h1η hb0) (mul_nonneg h1η h1b) hη0 (by ring)
  rcases hfeas with ⟨⟨pp, hpp0, hpp1, hpp⟩, ⟨pm, hpm0, hpm1, hpm⟩⟩
  constructor
  · refine ⟨pp, hpp0, hpp1, fun σ => ?_⟩
    have := hlin ((1 - pp) ^ 2) (-(pp ^ 2)) (fun τ => by linarith [hpp τ]) σ
    linarith
  · refine ⟨pm, hpm0, hpm1, fun σ => ?_⟩
    have := hlin (-(pm ^ 2)) ((1 - pm) ^ 2) (fun τ => by linarith [hpm τ]) σ
    linarith

/-- Independent edge saturation for `G_from`: contracting `(a0, a1)` toward `a`
sets `|a1' - a0'| = lam` while preserving feasibility and `DualFeas`. -/
theorem edge_saturation_from {g : GapTable} {lam δ : ℝ} {θ : ParamsTo} {φ : ParamsFrom}
    (hlam : 0 < lam) (hθ : ValidTo lam θ) (hφ : ValidFrom lam φ)
    (hfeas : DualFeas (deltaTo g θ) (deltaFrom g φ) δ) :
    ∃ φ' : ParamsFrom, ValidFrom lam φ' ∧ |φ'.a1 - φ'.a0| = lam ∧
      DualFeas (deltaTo g θ) (deltaFrom g φ') δ := by
  set r := |φ.a1 - φ.a0|
  have hr_pos : 0 < r := lt_of_lt_of_le hlam hφ.2.2.2
  set η := lam / r
  have hη0 : 0 ≤ η := div_nonneg hlam.le hr_pos.le
  have hη1 : η ≤ 1 := (div_le_one hr_pos).mpr hφ.2.2.2
  let φ' : ParamsFrom := ⟨φ.b, (1 - η) * θ.a + η * φ.a0, (1 - η) * θ.a + η * φ.a1⟩
  have hval : ValidFrom lam φ' := by
    refine ⟨hφ.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hθ.1.1, hφ.2.1.1]
    · nlinarith [hθ.1.2, hφ.2.1.2]
    · nlinarith [hθ.1.1, hφ.2.2.1.1]
    · nlinarith [hθ.1.2, hφ.2.2.1.2]
    · have hdiff : φ'.a1 - φ'.a0 = η * (φ.a1 - φ.a0) := by simp only [φ']; ring
      rw [hdiff, abs_mul, abs_of_nonneg hη0]
      have : η * r = lam := div_mul_cancel₀ lam hr_pos.ne'
      linarith
  have hsat : |φ'.a1 - φ'.a0| = lam := by
    have hdiff : φ'.a1 - φ'.a0 = η * (φ.a1 - φ.a0) := by simp only [φ']; ring
    rw [hdiff, abs_mul, abs_of_nonneg hη0]
    exact div_mul_cancel₀ lam hr_pos.ne'
  refine ⟨φ', hval, hsat, ?_⟩
  have hlin : ∀ (c1 c2 : ℝ),
      (∀ σ : Profile, c1 * deltaTo g θ σ + c2 * deltaFrom g φ σ ≤ δ) →
      ∀ σ : Profile, c1 * deltaTo g θ σ + c2 * deltaFrom g φ' σ ≤ δ := by
    intro c1 c2 hbd ⟨fx, fy⟩
    have ha0 : 0 ≤ θ.a := by linarith [hθ.1.1]
    have ha1 : θ.a ≤ 1 := by linarith [hθ.1.2]
    have h1a : 0 ≤ 1 - θ.a := by linarith
    have h1η : 0 ≤ 1 - η := by linarith
    have hcomb3 : ∀ (σ1 σ2 σ3 : Profile) (w1 w2 w3 : ℝ),
        0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = 1 →
        c1 * (w1 * deltaTo g θ σ1 + w2 * deltaTo g θ σ2 + w3 * deltaTo g θ σ3) +
        c2 * (w1 * deltaFrom g φ σ1 + w2 * deltaFrom g φ σ2 + w3 * deltaFrom g φ σ3) ≤ δ := by
      intro σ1 σ2 σ3 w1 w2 w3 hw1 hw2 hw3 hsum
      have h1 := mul_le_mul_of_nonneg_left (hbd σ1) hw1
      have h2 := mul_le_mul_of_nonneg_left (hbd σ2) hw2
      have h3 := mul_le_mul_of_nonneg_left (hbd σ3) hw3
      calc c1 * (w1 * deltaTo g θ σ1 + w2 * deltaTo g θ σ2 + w3 * deltaTo g θ σ3) +
            c2 * (w1 * deltaFrom g φ σ1 + w2 * deltaFrom g φ σ2 + w3 * deltaFrom g φ σ3)
          = w1 * (c1 * deltaTo g θ σ1 + c2 * deltaFrom g φ σ1) +
            w2 * (c1 * deltaTo g θ σ2 + c2 * deltaFrom g φ σ2) +
            w3 * (c1 * deltaTo g θ σ3 + c2 * deltaFrom g φ σ3) := by ring
        _ ≤ w1 * δ + w2 * δ + w3 * δ := by linarith
        _ = (w1 + w2 + w3) * δ := by ring
        _ = δ := by rw [hsum, one_mul]
    cases fx with
    | do0 =>
      have heq : deltaFrom g φ' (.do0, fy) = deltaFrom g φ (.do0, fy) := by
        unfold deltaFrom applyInt; simp only [φ']
      rw [heq]; exact hbd (.do0, fy)
    | do1 =>
      have heq : deltaFrom g φ' (.do1, fy) = deltaFrom g φ (.do1, fy) := by
        unfold deltaFrom applyInt; simp only [φ']
      rw [heq]; exact hbd (.do1, fy)
    | id =>
      have hv : deltaTo g θ (.id, fy) =
          ((1 - η) * (1 - θ.a)) * deltaTo g θ (.do0, fy) +
          ((1 - η) * θ.a) * deltaTo g θ (.do1, fy) +
          η * deltaTo g θ (.id, fy) := by
        unfold deltaTo applyInt; ring
      have hw : deltaFrom g φ' (.id, fy) =
          ((1 - η) * (1 - θ.a)) * deltaFrom g φ (.do0, fy) +
          ((1 - η) * θ.a) * deltaFrom g φ (.do1, fy) +
          η * deltaFrom g φ (.id, fy) := by
        unfold deltaFrom applyInt; simp only [φ']; ring
      rw [hv, hw]
      exact hcomb3 (.do0, fy) (.do1, fy) (.id, fy) ((1 - η) * (1 - θ.a)) ((1 - η) * θ.a) η
        (mul_nonneg h1η h1a) (mul_nonneg h1η ha0) hη0 (by ring)
    | flip =>
      have hv : deltaTo g θ (.flip, fy) =
          ((1 - η) * θ.a) * deltaTo g θ (.do0, fy) +
          ((1 - η) * (1 - θ.a)) * deltaTo g θ (.do1, fy) +
          η * deltaTo g θ (.flip, fy) := by
        unfold deltaTo applyInt; ring
      have hw : deltaFrom g φ' (.flip, fy) =
          ((1 - η) * θ.a) * deltaFrom g φ (.do0, fy) +
          ((1 - η) * (1 - θ.a)) * deltaFrom g φ (.do1, fy) +
          η * deltaFrom g φ (.flip, fy) := by
        unfold deltaFrom applyInt; simp only [φ']; ring
      rw [hv, hw]
      exact hcomb3 (.do0, fy) (.do1, fy) (.flip, fy) ((1 - η) * θ.a) ((1 - η) * (1 - θ.a)) η
        (mul_nonneg h1η ha0) (mul_nonneg h1η h1a) hη0 (by ring)
  rcases hfeas with ⟨⟨pp, hpp0, hpp1, hpp⟩, ⟨pm, hpm0, hpm1, hpm⟩⟩
  constructor
  · refine ⟨pp, hpp0, hpp1, fun σ => ?_⟩
    have := hlin ((1 - pp) ^ 2) (-(pp ^ 2)) (fun τ => by linarith [hpp τ]) σ
    linarith
  · refine ⟨pm, hpm0, hpm1, fun σ => ?_⟩
    have := hlin (-(pm ^ 2)) ((1 - pm) ^ 2) (fun τ => by linarith [hpm τ]) σ
    linarith

/-- Profile involution swapping `id <-> flip` on one variable. -/
def swapIdFlip : LocalInt → LocalInt
  | .do0  => .do0
  | .do1  => .do1
  | .id   => .flip
  | .flip => .id

/-- Four-cell involution `Phi_X`: toggles the sign of `a1 - a0` while leaving `b1 - b0` fixed,
permuting the 16 profiles by `fX |-> swapIdFlip fX` and preserving `DualFeas` identically. -/
theorem four_cell_involution_X {g : GapTable} {lam δ : ℝ} {θ : ParamsTo} {φ : ParamsFrom}
    (hθ : ValidTo lam θ) (hφ : ValidFrom lam φ)
    (hfeas : DualFeas (deltaTo g θ) (deltaFrom g φ) δ) :
    let θ' : ParamsTo := ⟨1 - θ.a, θ.b0, θ.b1⟩
    let φ' : ParamsFrom := ⟨φ.b, 1 - φ.a0, 1 - φ.a1⟩
    ValidTo lam θ' ∧ ValidFrom lam φ' ∧
      θ'.b1 - θ'.b0 = θ.b1 - θ.b0 ∧ φ'.a1 - φ'.a0 = -(φ.a1 - φ.a0) ∧
      DualFeas (deltaTo g θ') (deltaFrom g φ') δ := by
  intro θ' φ'
  have hperm_to : ∀ σ : Profile, deltaTo g θ' σ = deltaTo g θ (swapIdFlip σ.1, σ.2) := by
    rintro ⟨fx, fy⟩
    cases fx <;> unfold deltaTo swapIdFlip applyInt <;> simp only [θ']
    all_goals ring
  have hperm_from : ∀ σ : Profile, deltaFrom g φ' σ = deltaFrom g φ (swapIdFlip σ.1, σ.2) := by
    rintro ⟨fx, fy⟩
    cases fx <;> unfold deltaFrom swapIdFlip applyInt <;> simp only [φ']
    all_goals ring
  refine ⟨⟨⟨by linarith [hθ.1.2], by linarith [hθ.1.1]⟩, hθ.2.1, hθ.2.2.1, hθ.2.2.2⟩,
    ⟨hφ.1, ⟨by linarith [hφ.2.1.2], by linarith [hφ.2.1.1]⟩,
      ⟨by linarith [hφ.2.2.1.2], by linarith [hφ.2.2.1.1]⟩,
      by rw [show (1 - φ.a1) - (1 - φ.a0) = -(φ.a1 - φ.a0) by ring, abs_neg]; exact hφ.2.2.2⟩,
    rfl, by ring, ?_⟩
  rcases hfeas with ⟨⟨pp, hpp0, hpp1, hpp⟩, ⟨pm, hpm0, hpm1, hpm⟩⟩
  refine ⟨⟨pp, hpp0, hpp1, fun σ => ?_⟩, ⟨pm, hpm0, hpm1, fun σ => ?_⟩⟩
  · rw [hperm_to, hperm_from]; exact hpp (swapIdFlip σ.1, σ.2)
  · rw [hperm_to, hperm_from]; exact hpm (swapIdFlip σ.1, σ.2)

/-- Four-cell involution `Phi_Y`: toggles the sign of `b1 - b0` while leaving `a1 - a0` fixed,
permuting the 16 profiles by `fY |-> swapIdFlip fY` and preserving `DualFeas` identically. -/
theorem four_cell_involution_Y {g : GapTable} {lam δ : ℝ} {θ : ParamsTo} {φ : ParamsFrom}
    (hθ : ValidTo lam θ) (hφ : ValidFrom lam φ)
    (hfeas : DualFeas (deltaTo g θ) (deltaFrom g φ) δ) :
    let θ' : ParamsTo := ⟨θ.a, 1 - θ.b0, 1 - θ.b1⟩
    let φ' : ParamsFrom := ⟨1 - φ.b, φ.a0, φ.a1⟩
    ValidTo lam θ' ∧ ValidFrom lam φ' ∧
      θ'.b1 - θ'.b0 = -(θ.b1 - θ.b0) ∧ φ'.a1 - φ'.a0 = φ.a1 - φ.a0 ∧
      DualFeas (deltaTo g θ') (deltaFrom g φ') δ := by
  intro θ' φ'
  have hperm_to : ∀ σ : Profile, deltaTo g θ' σ = deltaTo g θ (σ.1, swapIdFlip σ.2) := by
    rintro ⟨fx, fy⟩
    cases fy <;> unfold deltaTo swapIdFlip applyInt <;> simp only [θ']
    all_goals ring
  have hperm_from : ∀ σ : Profile, deltaFrom g φ' σ = deltaFrom g φ (σ.1, swapIdFlip σ.2) := by
    rintro ⟨fx, fy⟩
    cases fy <;> unfold deltaFrom swapIdFlip applyInt <;> simp only [φ']
    all_goals ring
  refine ⟨⟨hθ.1, ⟨by linarith [hθ.2.1.2], by linarith [hθ.2.1.1]⟩,
      ⟨by linarith [hθ.2.2.1.2], by linarith [hθ.2.2.1.1]⟩,
      by rw [show (1 - θ.b1) - (1 - θ.b0) = -(θ.b1 - θ.b0) by ring, abs_neg]; exact hθ.2.2.2⟩,
    ⟨⟨by linarith [hφ.1.2], by linarith [hφ.1.1]⟩, hφ.2.1, hφ.2.2.1, hφ.2.2.2⟩,
    by ring, rfl, ?_⟩
  rcases hfeas with ⟨⟨pp, hpp0, hpp1, hpp⟩, ⟨pm, hpm0, hpm1, hpm⟩⟩
  refine ⟨⟨pp, hpp0, hpp1, fun σ => ?_⟩, ⟨pm, hpm0, hpm1, fun σ => ?_⟩⟩
  · rw [hperm_to, hperm_from]; exact hpp (σ.1, swapIdFlip σ.2)
  · rw [hperm_to, hperm_from]; exact hpm (σ.1, swapIdFlip σ.2)

/-- Exact 12-profile Fourier-Motzkin elimination (`X`-edge, positive cell `a1 - a0 >= lam`):
for ANY feasible pair `(θ, φ)` with `DualFeas (deltaTo g θ) (deltaFrom g φ) δ` and `e0 * e1 != 0`,
if `a1 - a0 >= lam` then the dual variables `p_+` and `p_-` satisfy the two parameter-free
quadratic inequalities:
  `(1 - 2 p_+) * (min(g00,g10)/|e0| + max(g01,g11)/|e1|) + p_+^2 * lam <= (1/|e0| + 1/|e1|) * δ`,
  `(1 - 2 p_-) * (max(g00,g10)/|e0| + min(g01,g11)/|e1|) + (1 - p_-)^2 * lam <= (1/|e0| + 1/|e1|) * δ`,
together with the hard-hard anchor bounds `(1 - 2 p) * gmax <= δ` and `(1 - 2 p) * gmin <= δ`. -/
theorem quad_lower_bound_X {g : GapTable} {lam δ : ℝ} {θ : ParamsTo} {φ : ParamsFrom}
    (he0 : g.e0 ≠ 0) (he1 : g.e1 ≠ 0) (ha_pos : lam ≤ φ.a1 - φ.a0)
    (hfeas : DualFeas (deltaTo g θ) (deltaFrom g φ) δ) :
    (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (1 - 2 * p) * g.gmax ≤ δ ∧ (1 - 2 * p) * g.gmin ≤ δ ∧
      (1 - 2 * p) * (min g.g00 g.g10 / |g.e0| + max g.g01 g.g11 / |g.e1|) + p ^ 2 * lam ≤
        (1 / |g.e0| + 1 / |g.e1|) * δ) ∧
    (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (1 - 2 * p) * g.gmax ≤ δ ∧ (1 - 2 * p) * g.gmin ≤ δ ∧
      (1 - 2 * p) * (max g.g00 g.g10 / |g.e0| + min g.g01 g.g11 / |g.e1|) + (1 - p) ^ 2 * lam ≤
        (1 / |g.e0| + 1 / |g.e1|) * δ) := by
  have he0p : 0 < |g.e0| := abs_pos.mpr he0
  have he1p : 0 < |g.e1| := abs_pos.mpr he1
  have hhh : ∀ {p : ℝ},
      (∀ σ : Profile, (1 - p) ^ 2 * deltaTo g θ σ - p ^ 2 * deltaFrom g φ σ ≤ δ) →
      (1 - 2 * p) * g.gmax ≤ δ ∧ (1 - 2 * p) * g.gmin ≤ δ := by
    intro p hp
    have h00 : (1 - 2 * p) * g.g00 ≤ δ := by
      have := hp (.do0, .do0); unfold deltaTo deltaFrom applyInt at this; linarith
    have h01 : (1 - 2 * p) * g.g01 ≤ δ := by
      have := hp (.do0, .do1); unfold deltaTo deltaFrom applyInt at this; linarith
    have h10 : (1 - 2 * p) * g.g10 ≤ δ := by
      have := hp (.do1, .do0); unfold deltaTo deltaFrom applyInt at this; linarith
    have h11 : (1 - 2 * p) * g.g11 ≤ δ := by
      have := hp (.do1, .do1); unfold deltaTo deltaFrom applyInt at this; linarith
    unfold GapTable.gmax GapTable.gmin
    constructor
    · rcases le_or_gt 0 (1 - 2 * p) with h | h
      · simp only [max_le_iff, mul_max_of_nonneg _ _ h]; exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
      · have hle : ∀ x y : ℝ, (1 - 2 * p) * x ≤ δ → (1 - 2 * p) * y ≤ δ →
            (1 - 2 * p) * max x y ≤ δ := fun x y hx hy => by
          rcases le_total x y with hxy | hxy
          · rwa [max_eq_right hxy]
          · rwa [max_eq_left hxy]
        exact hle _ _ (hle _ _ h00 h01) (hle _ _ h10 h11)
    · have hle : ∀ x y : ℝ, (1 - 2 * p) * x ≤ δ → (1 - 2 * p) * y ≤ δ →
          (1 - 2 * p) * min x y ≤ δ := fun x y hx hy => by
        rcases le_total x y with hxy | hxy
        · rwa [min_eq_left hxy]
        · rwa [min_eq_right hxy]
      exact hle _ _ (hle _ _ h00 h01) (hle _ _ h10 h11)
  rcases hfeas with ⟨⟨pp, hpp0, hpp1, hpp⟩, ⟨pm, hpm0, hpm1, hpm⟩⟩
  constructor
  · obtain ⟨hmax, hmin⟩ := hhh hpp
    refine ⟨pp, hpp0, hpp1, hmax, hmin, ?_⟩
    -- Pick the y=0 profile with coefficient +((1-pp)^2 a - pp^2 a0)
    have hy0 : (1 - 2 * pp) * (min g.g00 g.g10 / |g.e0|) + ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a0) ≤ δ / |g.e0| := by
      rcases lt_or_gt_of_ne he0 with hneg | hpos
      · have h := hpp (.flip, .do0)
        unfold deltaTo deltaFrom applyInt at h
        rw [abs_of_neg hneg, min_eq_right (by unfold GapTable.e0 at hneg; linarith)]
        have heq : (1 - 2 * pp) * g.g10 + ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a0) * (-g.e0) =
            (1 - pp) ^ 2 * ((1 - (1 - θ.a)) * g.g00 + (1 - θ.a) * g.g10) -
            pp ^ 2 * ((1 - (1 - φ.a0)) * g.g00 + (1 - φ.a0) * g.g10) := by
          unfold GapTable.e0; ring
        have hle : (1 - 2 * pp) * g.g10 + ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a0) * (-g.e0) ≤ δ := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hle (by linarith : 0 ≤ -g.e0)
        have hrew : ((1 - 2 * pp) * g.g10 + ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a0) * (-g.e0)) / (-g.e0) =
            (1 - 2 * pp) * (g.g10 / (-g.e0)) + ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a0) := by
          have hne : -g.e0 ≠ 0 := by linarith
          field_simp [hne]; ring
        linarith
      · have h := hpp (.id, .do0)
        unfold deltaTo deltaFrom applyInt at h
        rw [abs_of_pos hpos, min_eq_left (by unfold GapTable.e0 at hpos; linarith)]
        have heq : (1 - 2 * pp) * g.g00 + ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a0) * g.e0 =
            (1 - pp) ^ 2 * ((1 - θ.a) * g.g00 + θ.a * g.g10) -
            pp ^ 2 * ((1 - φ.a0) * g.g00 + φ.a0 * g.g10) := by
          unfold GapTable.e0; ring
        have hle : (1 - 2 * pp) * g.g00 + ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a0) * g.e0 ≤ δ := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hle hpos.le
        have hrew : ((1 - 2 * pp) * g.g00 + ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a0) * g.e0) / g.e0 =
            (1 - 2 * pp) * (g.g00 / g.e0) + ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a0) := by
          field_simp
        linarith
    -- Pick the y=1 profile with coefficient -((1-pp)^2 a - pp^2 a1)
    have hy1 : (1 - 2 * pp) * (max g.g01 g.g11 / |g.e1|) - ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a1) ≤ δ / |g.e1| := by
      rcases lt_or_gt_of_ne he1 with hneg | hpos
      · have h := hpp (.id, .do1)
        unfold deltaTo deltaFrom applyInt at h
        rw [abs_of_neg hneg, max_eq_left (by unfold GapTable.e1 at hneg; linarith)]
        have heq : (1 - 2 * pp) * g.g01 - ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a1) * (-g.e1) =
            (1 - pp) ^ 2 * ((1 - θ.a) * g.g01 + θ.a * g.g11) -
            pp ^ 2 * ((1 - φ.a1) * g.g01 + φ.a1 * g.g11) := by
          unfold GapTable.e1; ring
        have hle : (1 - 2 * pp) * g.g01 - ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a1) * (-g.e1) ≤ δ := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hle (by linarith : 0 ≤ -g.e1)
        have hrew : ((1 - 2 * pp) * g.g01 - ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a1) * (-g.e1)) / (-g.e1) =
            (1 - 2 * pp) * (g.g01 / (-g.e1)) - ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a1) := by
          have hne : -g.e1 ≠ 0 := by linarith
          field_simp [hne]; ring
        linarith
      · have h := hpp (.flip, .do1)
        unfold deltaTo deltaFrom applyInt at h
        rw [abs_of_pos hpos, max_eq_right (by unfold GapTable.e1 at hpos; linarith)]
        have heq : (1 - 2 * pp) * g.g11 - ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a1) * g.e1 =
            (1 - pp) ^ 2 * ((1 - (1 - θ.a)) * g.g01 + (1 - θ.a) * g.g11) -
            pp ^ 2 * ((1 - (1 - φ.a1)) * g.g01 + (1 - φ.a1) * g.g11) := by
          unfold GapTable.e1; ring
        have hle : (1 - 2 * pp) * g.g11 - ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a1) * g.e1 ≤ δ := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hle hpos.le
        have hrew : ((1 - 2 * pp) * g.g11 - ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a1) * g.e1) / g.e1 =
            (1 - 2 * pp) * (g.g11 / g.e1) - ((1 - pp) ^ 2 * θ.a - pp ^ 2 * φ.a1) := by
          field_simp
        linarith
    have hlam_le : pp ^ 2 * lam ≤ pp ^ 2 * (φ.a1 - φ.a0) :=
      mul_le_mul_of_nonneg_left ha_pos (sq_nonneg pp)
    have hsum_rhs : δ / |g.e0| + δ / |g.e1| = (1 / |g.e0| + 1 / |g.e1|) * δ := by ring
    linarith
  · -- Opposite orientation L^-
    have hhh' : (1 - 2 * pm) * g.gmax ≤ δ ∧ (1 - 2 * pm) * g.gmin ≤ δ := by
      have h00 : (1 - 2 * pm) * g.g00 ≤ δ := by
        have := hpm (.do0, .do0); unfold deltaTo deltaFrom applyInt at this; linarith
      have h01 : (1 - 2 * pm) * g.g01 ≤ δ := by
        have := hpm (.do0, .do1); unfold deltaTo deltaFrom applyInt at this; linarith
      have h10 : (1 - 2 * pm) * g.g10 ≤ δ := by
        have := hpm (.do1, .do0); unfold deltaTo deltaFrom applyInt at this; linarith
      have h11 : (1 - 2 * pm) * g.g11 ≤ δ := by
        have := hpm (.do1, .do1); unfold deltaTo deltaFrom applyInt at this; linarith
      unfold GapTable.gmax GapTable.gmin
      have hleM : ∀ x y : ℝ, (1 - 2 * pm) * x ≤ δ → (1 - 2 * pm) * y ≤ δ →
          (1 - 2 * pm) * max x y ≤ δ := fun x y hx hy => by
        rcases le_total x y with hxy | hxy
        · rwa [max_eq_right hxy]
        · rwa [max_eq_left hxy]
      have hlem : ∀ x y : ℝ, (1 - 2 * pm) * x ≤ δ → (1 - 2 * pm) * y ≤ δ →
          (1 - 2 * pm) * min x y ≤ δ := fun x y hx hy => by
        rcases le_total x y with hxy | hxy
        · rwa [min_eq_left hxy]
        · rwa [min_eq_right hxy]
      exact ⟨hleM _ _ (hleM _ _ h00 h01) (hleM _ _ h10 h11),
        hlem _ _ (hlem _ _ h00 h01) (hlem _ _ h10 h11)⟩
    refine ⟨pm, hpm0, hpm1, hhh'.1, hhh'.2, ?_⟩
    have hy0 : (1 - 2 * pm) * (max g.g00 g.g10 / |g.e0|) - ((1 - pm) ^ 2 * φ.a0 - pm ^ 2 * θ.a) ≤ δ / |g.e0| := by
      rcases lt_or_gt_of_ne he0 with hneg | hpos
      · have h := hpm (.id, .do0)
        unfold deltaTo deltaFrom applyInt at h
        rw [abs_of_neg hneg, max_eq_left (by unfold GapTable.e0 at hneg; linarith)]
        have heq : (1 - 2 * pm) * g.g00 - ((1 - pm) ^ 2 * φ.a0 - pm ^ 2 * θ.a) * (-g.e0) =
            (1 - pm) ^ 2 * ((1 - φ.a0) * g.g00 + φ.a0 * g.g10) -
            pm ^ 2 * ((1 - θ.a) * g.g00 + θ.a * g.g10) := by
          unfold GapTable.e0; ring
        have hle : (1 - 2 * pm) * g.g00 - ((1 - pm) ^ 2 * φ.a0 - pm ^ 2 * θ.a) * (-g.e0) ≤ δ := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hle (by linarith : 0 ≤ -g.e0)
        have hrew : ((1 - 2 * pm) * g.g00 - ((1 - pm) ^ 2 * φ.a0 - pm ^ 2 * θ.a) * (-g.e0)) / (-g.e0) =
            (1 - 2 * pm) * (g.g00 / (-g.e0)) - ((1 - pm) ^ 2 * φ.a0 - pm ^ 2 * θ.a) := by
          have hne : -g.e0 ≠ 0 := by linarith
          field_simp [hne]; ring
        linarith
      · have h := hpm (.flip, .do0)
        unfold deltaTo deltaFrom applyInt at h
        rw [abs_of_pos hpos, max_eq_right (by unfold GapTable.e0 at hpos; linarith)]
        have heq : (1 - 2 * pm) * g.g10 - ((1 - pm) ^ 2 * φ.a0 - pm ^ 2 * θ.a) * g.e0 =
            (1 - pm) ^ 2 * ((1 - (1 - φ.a0)) * g.g00 + (1 - φ.a0) * g.g10) -
            pm ^ 2 * ((1 - (1 - θ.a)) * g.g00 + (1 - θ.a) * g.g10) := by
          unfold GapTable.e0; ring
        have hle : (1 - 2 * pm) * g.g10 - ((1 - pm) ^ 2 * φ.a0 - pm ^ 2 * θ.a) * g.e0 ≤ δ := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hle hpos.le
        have hrew : ((1 - 2 * pm) * g.g10 - ((1 - pm) ^ 2 * φ.a0 - pm ^ 2 * θ.a) * g.e0) / g.e0 =
            (1 - 2 * pm) * (g.g10 / g.e0) - ((1 - pm) ^ 2 * φ.a0 - pm ^ 2 * θ.a) := by
          field_simp
        linarith
    have hy1 : (1 - 2 * pm) * (min g.g01 g.g11 / |g.e1|) + ((1 - pm) ^ 2 * φ.a1 - pm ^ 2 * θ.a) ≤ δ / |g.e1| := by
      rcases lt_or_gt_of_ne he1 with hneg | hpos
      · have h := hpm (.flip, .do1)
        unfold deltaTo deltaFrom applyInt at h
        rw [abs_of_neg hneg, min_eq_right (by unfold GapTable.e1 at hneg; linarith)]
        have heq : (1 - 2 * pm) * g.g11 + ((1 - pm) ^ 2 * φ.a1 - pm ^ 2 * θ.a) * (-g.e1) =
            (1 - pm) ^ 2 * ((1 - (1 - φ.a1)) * g.g01 + (1 - φ.a1) * g.g11) -
            pm ^ 2 * ((1 - (1 - θ.a)) * g.g01 + (1 - θ.a) * g.g11) := by
          unfold GapTable.e1; ring
        have hle : (1 - 2 * pm) * g.g11 + ((1 - pm) ^ 2 * φ.a1 - pm ^ 2 * θ.a) * (-g.e1) ≤ δ := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hle (by linarith : 0 ≤ -g.e1)
        have hrew : ((1 - 2 * pm) * g.g11 + ((1 - pm) ^ 2 * φ.a1 - pm ^ 2 * θ.a) * (-g.e1)) / (-g.e1) =
            (1 - 2 * pm) * (g.g11 / (-g.e1)) + ((1 - pm) ^ 2 * φ.a1 - pm ^ 2 * θ.a) := by
          have hne : -g.e1 ≠ 0 := by linarith
          field_simp [hne]; ring
        linarith
      · have h := hpm (.id, .do1)
        unfold deltaTo deltaFrom applyInt at h
        rw [abs_of_pos hpos, min_eq_left (by unfold GapTable.e1 at hpos; linarith)]
        have heq : (1 - 2 * pm) * g.g01 + ((1 - pm) ^ 2 * φ.a1 - pm ^ 2 * θ.a) * g.e1 =
            (1 - pm) ^ 2 * ((1 - φ.a1) * g.g01 + φ.a1 * g.g11) -
            pm ^ 2 * ((1 - θ.a) * g.g01 + θ.a * g.g11) := by
          unfold GapTable.e1; ring
        have hle : (1 - 2 * pm) * g.g01 + ((1 - pm) ^ 2 * φ.a1 - pm ^ 2 * θ.a) * g.e1 ≤ δ := by
          linarith
        have hdiv := div_le_div_of_nonneg_right hle hpos.le
        have hrew : ((1 - 2 * pm) * g.g01 + ((1 - pm) ^ 2 * φ.a1 - pm ^ 2 * θ.a) * g.e1) / g.e1 =
            (1 - 2 * pm) * (g.g01 / g.e1) + ((1 - pm) ^ 2 * φ.a1 - pm ^ 2 * θ.a) := by
          field_simp
        linarith
    have hlam_le : (1 - pm) ^ 2 * lam ≤ (1 - pm) ^ 2 * (φ.a1 - φ.a0) :=
      mul_le_mul_of_nonneg_left ha_pos (sq_nonneg (1 - pm))
    have hsum_rhs : δ / |g.e0| + δ / |g.e1| = (1 / |g.e0| + 1 / |g.e1|) * δ := by ring
    linarith

/-- Exact 12-profile Fourier-Motzkin elimination (`Y`-edge, positive cell `b1 - b0 >= lam`),
obtained by transposing `X <-> Y` and invoking `quad_lower_bound_X`. -/
theorem quad_lower_bound_Y {g : GapTable} {lam δ : ℝ} {θ : ParamsTo} {φ : ParamsFrom}
    (hd0 : g.d0 ≠ 0) (hd1 : g.d1 ≠ 0) (hb_pos : lam ≤ θ.b1 - θ.b0)
    (hfeas : DualFeas (deltaTo g θ) (deltaFrom g φ) δ) :
    (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (1 - 2 * p) * g.gmax ≤ δ ∧ (1 - 2 * p) * g.gmin ≤ δ ∧
      (1 - 2 * p) * (max g.g00 g.g01 / |g.d0| + min g.g10 g.g11 / |g.d1|) + (1 - p) ^ 2 * lam ≤
        (1 / |g.d0| + 1 / |g.d1|) * δ) ∧
    (∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (1 - 2 * p) * g.gmax ≤ δ ∧ (1 - 2 * p) * g.gmin ≤ δ ∧
      (1 - 2 * p) * (min g.g00 g.g01 / |g.d0| + max g.g10 g.g11 / |g.d1|) + p ^ 2 * lam ≤
        (1 / |g.d0| + 1 / |g.d1|) * δ) := by
  let θT : ParamsTo := ⟨φ.b, φ.a0, φ.a1⟩
  let φT : ParamsFrom := ⟨θ.a, θ.b0, θ.b1⟩
  have htoT : ∀ σ : Profile, deltaTo g.transpose θT σ = deltaFrom g φ (σ.2, σ.1) := by
    rintro ⟨fx, fy⟩; unfold deltaTo deltaFrom GapTable.transpose; dsimp only [θT]
  have hfrT : ∀ σ : Profile, deltaFrom g.transpose φT σ = deltaTo g θ (σ.2, σ.1) := by
    rintro ⟨fx, fy⟩; unfold deltaTo deltaFrom GapTable.transpose; dsimp only [φT]
  have hfeasT : DualFeas (deltaTo g.transpose θT) (deltaFrom g.transpose φT) δ := by
    rcases hfeas with ⟨⟨pp, hpp0, hpp1, hpp⟩, ⟨pm, hpm0, hpm1, hpm⟩⟩
    refine ⟨⟨pm, hpm0, hpm1, fun σ => ?_⟩, ⟨pp, hpp0, hpp1, fun σ => ?_⟩⟩
    · rw [htoT, hfrT]; exact hpm (σ.2, σ.1)
    · rw [htoT, hfrT]; exact hpp (σ.2, σ.1)
  have hres := quad_lower_bound_X (g := g.transpose) (θ := θT) (φ := φT) hd0 hd1 hb_pos hfeasT
  rw [g.transpose_gmax, g.transpose_gmin] at hres
  exact ⟨hres.2, hres.1⟩

/-- Complete quantifier-free semialgebraic global-singleton criterion for `G_from` in `M_2(lam)`,
obtained by `X <-> Y` transposition from `global_singleton_to_iff`. -/
theorem global_singleton_from_iff {g : GapTable} {lam : ℝ} {φ : ParamsFrom}
    (hlam : 0 < lam) (hle : lam ≤ 1 / 3) (hg : g.MarginValid lam) (hφ : ValidFrom lam φ) :
    ((∀ φ' : ParamsFrom, ValidFrom lam φ' → deltaFrom g φ' = deltaFrom g φ → φ' = φ) ∧
     (∀ θ : ParamsTo, ValidTo lam θ → deltaTo g θ ≠ deltaFrom g φ)) ↔
      (g.e0 ≠ 0 ∧ g.e1 ≠ 0) ∨
      (1 / 4 < lam ∧
        ((g.e0 = 0 ∧ (φ.a1 = 2 * lam ∨ φ.a1 = 1 - 2 * lam)) ∨
         (g.e1 = 0 ∧ (φ.a0 = 2 * lam ∨ φ.a0 = 1 - 2 * lam))) ∧
        ((g.d0 ≠ 0 ∧ g.d1 ≠ 0) ∨ (1 - 2 * lam < φ.b ∧ φ.b < 2 * lam))) := by
  let θT : ParamsTo := ⟨φ.b, φ.a0, φ.a1⟩
  have hθT : ValidTo lam θT := hφ
  have htoT : ∀ (ψ : ParamsFrom) (σ : Profile),
      deltaTo g.transpose ⟨ψ.b, ψ.a0, ψ.a1⟩ σ = deltaFrom g ψ (σ.2, σ.1) := by
    intro ψ ⟨fx, fy⟩; unfold deltaTo deltaFrom GapTable.transpose; ring
  have hfrT : ∀ (ψ : ParamsTo) (σ : Profile),
      deltaFrom g.transpose ⟨ψ.a, ψ.b0, ψ.b1⟩ σ = deltaTo g ψ (σ.2, σ.1) := by
    intro ψ ⟨fx, fy⟩; unfold deltaTo deltaFrom GapTable.transpose; ring
  have hiff := global_singleton_to_iff hlam hle (g.transpose_marginValid hg) hθT
  refine Iff.trans ?_ hiff
  constructor
  · rintro ⟨hsame, hcross⟩
    constructor
    · intro θ' hθ' heq
      let φ' : ParamsFrom := ⟨θ'.a, θ'.b0, θ'.b1⟩
      have hφ' : ValidFrom lam φ' := hθ'
      have heq' : deltaFrom g φ' = deltaFrom g φ := by
        funext ⟨fx, fy⟩
        have := congrFun heq (fy, fx)
        rw [htoT φ' (fy, fx), htoT φ (fy, fx)] at this
        exact this
      have heq_f := hsame φ' hφ' heq'
      cases θ' with | mk a b0 b1 =>
      cases φ with | mk b a0 a1 =>
      simp only [φ', θT, ParamsFrom.mk.injEq, ParamsTo.mk.injEq] at heq_f ⊢
      exact heq_f
    · intro φ' hφ' heq
      let θ' : ParamsTo := ⟨φ'.b, φ'.a0, φ'.a1⟩
      have hθ' : ValidTo lam θ' := hφ'
      have heq' : deltaTo g θ' = deltaFrom g φ := by
        funext ⟨fx, fy⟩
        have := congrFun heq (fy, fx)
        rw [hfrT θ' (fy, fx), htoT φ (fy, fx)] at this
        exact this
      exact hcross θ' hθ' heq'
  · rintro ⟨hsame, hcross⟩
    constructor
    · intro φ' hφ' heq
      let θ' : ParamsTo := ⟨φ'.b, φ'.a0, φ'.a1⟩
      have heq' : deltaTo g.transpose θ' = deltaTo g.transpose θT := by
        funext ⟨fx, fy⟩
        rw [htoT φ' (fx, fy), htoT φ (fx, fy)]
        exact congrFun heq (fy, fx)
      have heq_t := hsame θ' hφ' heq'
      cases φ' with | mk b a0 a1 =>
      cases φ with | mk b' a0' a1' =>
      simp only [θ', θT, ParamsFrom.mk.injEq, ParamsTo.mk.injEq] at heq_t ⊢
      exact heq_t
    · intro θ' hθ' heq
      let φ' : ParamsFrom := ⟨θ'.a, θ'.b0, θ'.b1⟩
      have heq' : deltaFrom g.transpose φ' = deltaTo g.transpose θT := by
        funext ⟨fx, fy⟩
        rw [hfrT θ' (fx, fy), htoT φ (fx, fy)]
        exact congrFun heq (fy, fx)
      exact hcross φ' hθ' heq'

/-- Helper: every entry of `deltaTo` and `deltaFrom` lies in `[g.gmin, g.gmax]`. -/
lemma delta_range {g : GapTable} {lam : ℝ} {θ : ParamsTo} {φ : ParamsFrom}
    (hlam : 0 < lam) (hθ : ValidTo lam θ) (hφ : ValidFrom lam φ) (σ : Profile) :
    g.gmin ≤ deltaTo g θ σ ∧ deltaTo g θ σ ≤ g.gmax ∧
    g.gmin ≤ deltaFrom g φ σ ∧ deltaFrom g φ σ ≤ g.gmax := by
  have h1 : ∀ f : LocalInt, ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ applyInt f p ∧ applyInt f p ≤ 1 := by
    intro f p hp0 hp1
    cases f <;> simp only [applyInt] <;> constructor <;> linarith
  have hconv : ∀ (u v c : ℝ), 0 ≤ c → c ≤ 1 → g.gmin ≤ u → u ≤ g.gmax → g.gmin ≤ v → v ≤ g.gmax →
      g.gmin ≤ (1 - c) * u + c * v ∧ (1 - c) * u + c * v ≤ g.gmax := by
    intro u v c hc0 hc1 hu1 hu2 hv1 hv2
    constructor <;> nlinarith
  have hg00 : g.gmin ≤ g.g00 ∧ g.g00 ≤ g.gmax := by
    unfold GapTable.gmin GapTable.gmax
    exact ⟨le_trans (min_le_left _ _) (min_le_left _ _), le_trans (le_max_left _ _) (le_max_left _ _)⟩
  have hg01 : g.gmin ≤ g.g01 ∧ g.g01 ≤ g.gmax := by
    unfold GapTable.gmin GapTable.gmax
    exact ⟨le_trans (min_le_left _ _) (min_le_right _ _), le_trans (le_max_right _ _) (le_max_left _ _)⟩
  have hg10 : g.gmin ≤ g.g10 ∧ g.g10 ≤ g.gmax := by
    unfold GapTable.gmin GapTable.gmax
    exact ⟨le_trans (min_le_right _ _) (min_le_left _ _), le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hg11 : g.gmin ≤ g.g11 ∧ g.g11 ≤ g.gmax := by
    unfold GapTable.gmin GapTable.gmax
    exact ⟨le_trans (min_le_right _ _) (min_le_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hpx := h1 σ.1 θ.a (by linarith [hθ.1.1]) (by linarith [hθ.1.2])
  have hpy0 := h1 σ.2 θ.b0 (by linarith [hθ.2.1.1]) (by linarith [hθ.2.1.2])
  have hpy1 := h1 σ.2 θ.b1 (by linarith [hθ.2.2.1.1]) (by linarith [hθ.2.2.1.2])
  have hpy := h1 σ.2 φ.b (by linarith [hφ.1.1]) (by linarith [hφ.1.2])
  have hpx0 := h1 σ.1 φ.a0 (by linarith [hφ.2.1.1]) (by linarith [hφ.2.1.2])
  have hpx1 := h1 σ.1 φ.a1 (by linarith [hφ.2.2.1.1]) (by linarith [hφ.2.2.1.2])
  have hto0 := hconv g.g00 g.g01 (applyInt σ.2 θ.b0) hpy0.1 hpy0.2 hg00.1 hg00.2 hg01.1 hg01.2
  have hto1 := hconv g.g10 g.g11 (applyInt σ.2 θ.b1) hpy1.1 hpy1.2 hg10.1 hg10.2 hg11.1 hg11.2
  have hto := hconv _ _ (applyInt σ.1 θ.a) hpx.1 hpx.2 hto0.1 hto0.2 hto1.1 hto1.2
  have hfr0 := hconv g.g00 g.g10 (applyInt σ.1 φ.a0) hpx0.1 hpx0.2 hg00.1 hg00.2 hg10.1 hg10.2
  have hfr1 := hconv g.g01 g.g11 (applyInt σ.1 φ.a1) hpx1.1 hpx1.2 hg01.1 hg01.2 hg11.1 hg11.2
  have hfr := hconv _ _ (applyInt σ.2 φ.b) hpy.1 hpy.2 hfr0.1 hfr0.2 hfr1.1 hfr1.2
  exact ⟨hto.1, hto.2, hfr.1, hfr.2⟩

/-- Hard-hard profiles attain `g.gmin` and `g.gmax` identically for both `G_to` and `G_from`. -/
lemma exists_hard_anchors (g : GapTable) (θ : ParamsTo) (φ : ParamsFrom) :
    (∃ σ : Profile, deltaTo g θ σ = g.gmin ∧ deltaFrom g φ σ = g.gmin) ∧
    (∃ σ : Profile, deltaTo g θ σ = g.gmax ∧ deltaFrom g φ σ = g.gmax) := by
  have h00 : deltaTo g θ (.do0, .do0) = g.g00 ∧ deltaFrom g φ (.do0, .do0) = g.g00 := by
    unfold deltaTo deltaFrom applyInt; constructor <;> ring
  have h01 : deltaTo g θ (.do0, .do1) = g.g01 ∧ deltaFrom g φ (.do0, .do1) = g.g01 := by
    unfold deltaTo deltaFrom applyInt; constructor <;> ring
  have h10 : deltaTo g θ (.do1, .do0) = g.g10 ∧ deltaFrom g φ (.do1, .do0) = g.g10 := by
    unfold deltaTo deltaFrom applyInt; constructor <;> ring
  have h11 : deltaTo g θ (.do1, .do1) = g.g11 ∧ deltaFrom g φ (.do1, .do1) = g.g11 := by
    unfold deltaTo deltaFrom applyInt; constructor <;> ring
  unfold GapTable.gmin GapTable.gmax
  constructor
  · rcases min_choice (min g.g00 g.g01) (min g.g10 g.g11) with h | h
    · rw [h]; rcases min_choice g.g00 g.g01 with h' | h'
      · exact ⟨(.do0, .do0), by rw [h']; exact h00⟩
      · exact ⟨(.do0, .do1), by rw [h']; exact h01⟩
    · rw [h]; rcases min_choice g.g10 g.g11 with h' | h'
      · exact ⟨(.do1, .do0), by rw [h']; exact h10⟩
      · exact ⟨(.do1, .do1), by rw [h']; exact h11⟩
  · rcases max_choice (max g.g00 g.g01) (max g.g10 g.g11) with h | h
    · rw [h]; rcases max_choice g.g00 g.g01 with h' | h'
      · exact ⟨(.do0, .do0), by rw [h']; exact h00⟩
      · exact ⟨(.do0, .do1), by rw [h']; exact h01⟩
    · rw [h]; rcases max_choice g.g10 g.g11 with h' | h'
      · exact ⟨(.do1, .do0), by rw [h']; exact h10⟩
      · exact ⟨(.do1, .do1), by rw [h']; exact h11⟩

/-- Harmonic-mean edge sensitivity: `|d0|*|d1|/(|d0|+|d1|)` (0 if either is 0). -/
def hmSens (u v : ℝ) : ℝ :=
  if u = 0 ∨ v = 0 then 0 else |u| * |v| / (|u| + |v|)

/-- Universal closed-form lower bound on the global graph threshold:
for ANY margin-valid `g`, ANY `lam > 0`, ANY feasible opposite-graph pair `(θ, φ)`,
and ANY `δ >= 0` with `DualFeas (deltaTo g θ) (deltaFrom g φ) δ`,
`δ >= min(gmax, -gmin) / (4 * (gmax - gmin)) * lam * max(hmSens d0 d1, hmSens e0 e1)`. -/
theorem universal_linear_lower_bound {g : GapTable} {lam δ : ℝ} {θ : ParamsTo} {φ : ParamsFrom}
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hg : g.MarginValid lam)
    (hθ : ValidTo lam θ) (hφ : ValidFrom lam φ)
    (hfeas : DualFeas (deltaTo g θ) (deltaFrom g φ) δ) :
    min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin)) * lam *
      max (hmSens g.d0 g.d1) (hmSens g.e0 g.e1) ≤ δ := by
  obtain ⟨⟨iMin, hmin⟩, ⟨iMax, hmax⟩⟩ := exists_hard_anchors g θ φ
  have hbd : ∀ σ : Profile,
      min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin)) * |deltaTo g θ σ - deltaFrom g φ σ| ≤ δ :=
    dualFeas_ge_linf_with_anchors hg.2.2.1.1 hg.2.2.1.2 hδ iMin iMax hmin hmax
      (delta_range hlam hθ hφ) hfeas
  have hcoef_nonneg : 0 ≤ min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin)) := by
    have h1 : 0 < min g.gmax (-g.gmin) := lt_min hg.2.2.1.2 (by linarith [hg.2.2.1.1])
    have h2 : 0 < 4 * (g.gmax - g.gmin) := by linarith [hg.2.2.1.1, hg.2.2.1.2]
    exact div_nonneg h1.le h2.le
  have hpair : ∀ (x0 x1 r u0 u1 : ℝ) (σ0 σ1 : Profile),
      lam ≤ |x1 - x0| →
      |deltaTo g θ σ0 - deltaFrom g φ σ0| = |x0 - r| * |u0| →
      |deltaTo g θ σ1 - deltaFrom g φ σ1| = |x1 - r| * |u1| →
      lam * hmSens u0 u1 ≤ max |deltaTo g θ σ0 - deltaFrom g φ σ0| |deltaTo g θ σ1 - deltaFrom g φ σ1| := by
    intro x0 x1 r u0 u1 σ0 σ1 hsep h0 h1
    unfold hmSens
    split_ifs with hz
    · rw [mul_zero]; exact le_trans (abs_nonneg _) (le_max_left _ _)
    · push Not at hz
      have hu0 : 0 < |u0| := abs_pos.mpr hz.1
      have hu1 : 0 < |u1| := abs_pos.mpr hz.2
      have hden : 0 < |u0| + |u1| := by linarith
      set M := max |deltaTo g θ σ0 - deltaFrom g φ σ0| |deltaTo g θ σ1 - deltaFrom g φ σ1|
      have hM0 : |x0 - r| * |u0| ≤ M := by rw [← h0]; exact le_max_left _ _
      have hM1 : |x1 - r| * |u1| ≤ M := by rw [← h1]; exact le_max_right _ _
      have htri : lam ≤ |x0 - r| + |x1 - r| := by
        have : x1 - x0 = (x1 - r) - (x0 - r) := by ring
        calc lam ≤ |x1 - x0| := hsep
          _ = |(x1 - r) - (x0 - r)| := by rw [this]
          _ ≤ |x1 - r| + |x0 - r| := abs_sub _ _
          _ = |x0 - r| + |x1 - r| := add_comm _ _
      have hprod : lam * (|u0| * |u1|) ≤ M * (|u0| + |u1|) := by
        calc lam * (|u0| * |u1|) ≤ (|x0 - r| + |x1 - r|) * (|u0| * |u1|) :=
              mul_le_mul_of_nonneg_right htri (mul_nonneg hu0.le hu1.le)
          _ = (|x0 - r| * |u0|) * |u1| + (|x1 - r| * |u1|) * |u0| := by ring
          _ ≤ M * |u1| + M * |u0| := add_le_add
              (mul_le_mul_of_nonneg_right hM0 hu1.le)
              (mul_le_mul_of_nonneg_right hM1 hu0.le)
          _ = M * (|u0| + |u1|) := by ring
      rw [mul_div_assoc', div_le_iff₀ hden]
      exact hprod
  have hY : lam * hmSens g.d0 g.d1 ≤
      max |deltaTo g θ (.do0, .id) - deltaFrom g φ (.do0, .id)|
          |deltaTo g θ (.do1, .id) - deltaFrom g φ (.do1, .id)| := by
    refine hpair θ.b0 θ.b1 φ.b g.d0 g.d1 (.do0, .id) (.do1, .id) hθ.2.2.2 ?_ ?_
    · rw [deltaTo_do0_id, deltaFrom_do0_id, show (g.g00 + θ.b0 * g.d0) - (g.g00 + φ.b * g.d0) = (θ.b0 - φ.b) * g.d0 by ring, abs_mul]
    · rw [deltaTo_do1_id, deltaFrom_do1_id, show (g.g10 + θ.b1 * g.d1) - (g.g10 + φ.b * g.d1) = (θ.b1 - φ.b) * g.d1 by ring, abs_mul]
  have hX : lam * hmSens g.e0 g.e1 ≤
      max |deltaTo g θ (.id, .do0) - deltaFrom g φ (.id, .do0)|
          |deltaTo g θ (.id, .do1) - deltaFrom g φ (.id, .do1)| := by
    refine hpair φ.a0 φ.a1 θ.a g.e0 g.e1 (.id, .do0) (.id, .do1) hφ.2.2.2 ?_ ?_
    · rw [deltaTo_id_do0, deltaFrom_id_do0, show (g.g00 + θ.a * g.e0) - (g.g00 + φ.a0 * g.e0) = -(φ.a0 - θ.a) * g.e0 by ring, neg_mul, abs_neg, abs_mul]
    · rw [deltaTo_id_do1, deltaFrom_id_do1, show (g.g01 + θ.a * g.e1) - (g.g01 + φ.a1 * g.e1) = -(φ.a1 - θ.a) * g.e1 by ring, neg_mul, abs_neg, abs_mul]
  rcases le_total (hmSens g.d0 g.d1) (hmSens g.e0 g.e1) with hle | hle
  · rw [max_eq_right hle, mul_assoc]
    have hmax_le : max |deltaTo g θ (.id, .do0) - deltaFrom g φ (.id, .do0)|
        |deltaTo g θ (.id, .do1) - deltaFrom g φ (.id, .do1)| *
        (min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin))) ≤ δ := by
      rcases le_total |deltaTo g θ (.id, .do0) - deltaFrom g φ (.id, .do0)|
          |deltaTo g θ (.id, .do1) - deltaFrom g φ (.id, .do1)| with h | h
      · rw [max_eq_right h, mul_comm]; exact hbd (.id, .do1)
      · rw [max_eq_left h, mul_comm]; exact hbd (.id, .do0)
    calc min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin)) * (lam * hmSens g.e0 g.e1)
        ≤ min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin)) *
            max |deltaTo g θ (.id, .do0) - deltaFrom g φ (.id, .do0)|
                |deltaTo g θ (.id, .do1) - deltaFrom g φ (.id, .do1)| :=
          mul_le_mul_of_nonneg_left hX hcoef_nonneg
      _ ≤ δ := by linarith
  · rw [max_eq_left hle, mul_assoc]
    have hmax_le : max |deltaTo g θ (.do0, .id) - deltaFrom g φ (.do0, .id)|
        |deltaTo g θ (.do1, .id) - deltaFrom g φ (.do1, .id)| *
        (min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin))) ≤ δ := by
      rcases le_total |deltaTo g θ (.do0, .id) - deltaFrom g φ (.do0, .id)|
          |deltaTo g θ (.do1, .id) - deltaFrom g φ (.do1, .id)| with h | h
      · rw [max_eq_right h, mul_comm]; exact hbd (.do1, .id)
      · rw [max_eq_left h, mul_comm]; exact hbd (.do0, .id)
    calc min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin)) * (lam * hmSens g.d0 g.d1)
        ≤ min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin)) *
            max |deltaTo g θ (.do0, .id) - deltaFrom g φ (.do0, .id)|
                |deltaTo g θ (.do1, .id) - deltaFrom g φ (.do1, .id)| :=
          mul_le_mul_of_nonneg_left hY hcoef_nonneg
      _ ≤ δ := by linarith

/-- Universal closed-form upper bound on the global graph threshold:
for EVERY `0 < lam <= 1/3` and EVERY `g`, the midpoint opposite-graph pair
`θ_mid = (1/2, (1-lam)/2, (1+lam)/2)`, `φ_mid = (1/2, (1-lam)/2, (1+lam)/2)`
is feasible in `M_2(lam)` and satisfies `DualFeas` at
`δ = (lam / 8) * max(|d0|, |d1|, |e0|, |e1|, |h|)`. -/
theorem universal_upper_bound {g : GapTable} {lam : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ 1 / 3) :
    let θ : ParamsTo := ⟨1 / 2, (1 - lam) / 2, (1 + lam) / 2⟩
    let φ : ParamsFrom := ⟨1 / 2, (1 - lam) / 2, (1 + lam) / 2⟩
    let M : ℝ := max (max |g.d0| |g.d1|) (max (max |g.e0| |g.e1|) |g.h|)
    ValidTo lam θ ∧ ValidFrom lam φ ∧
      DualFeas (deltaTo g θ) (deltaFrom g φ) (lam * M / 8) := by
  intro θ φ M
  have hval_to : ValidTo lam θ := by
    dsimp only [ValidTo, θ]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ?_⟩
    rw [show (1 + lam) / 2 - (1 - lam) / 2 = lam by ring, abs_of_pos hlam]
  have hval_from : ValidFrom lam φ := by
    dsimp only [ValidFrom, φ]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ?_⟩
    rw [show (1 + lam) / 2 - (1 - lam) / 2 = lam by ring, abs_of_pos hlam]
  refine ⟨hval_to, hval_from, ?_⟩
  have hrew : lam * M / 8 = (lam * M / 2) / 4 := by ring
  rw [hrew]
  refine dualFeas_of_sup_le fun ⟨fx, fy⟩ => ?_
  have hd0 : |g.d0| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hd1 : |g.d1| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have he0 : |g.e0| ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have he1 : |g.e1| ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hh  : |g.h|  ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg g.d0) hd0
  cases fx <;> cases fy <;> unfold deltaTo deltaFrom applyInt <;> simp only [θ, φ]
  · rw [show (1 - (0 : ℝ)) * ((1 - 0) * g.g00 + 0 * g.g01) + 0 * ((1 - 0) * g.g10 + 0 * g.g11) -
      ((1 - 0) * ((1 - 0) * g.g00 + 0 * g.g10) + 0 * ((1 - 0) * g.g01 + 0 * g.g11)) = 0 by ring, abs_zero]
    positivity
  · rw [show (1 - (0 : ℝ)) * ((1 - 1) * g.g00 + 1 * g.g01) + 0 * ((1 - 1) * g.g10 + 1 * g.g11) -
      ((1 - 1) * ((1 - 0) * g.g00 + 0 * g.g10) + 1 * ((1 - 0) * g.g01 + 0 * g.g11)) = 0 by ring, abs_zero]
    positivity
  · have h : (1 - (0 : ℝ)) * ((1 - (1 - lam) / 2) * g.g00 + (1 - lam) / 2 * g.g01) +
      0 * ((1 - (1 + lam) / 2) * g.g10 + (1 + lam) / 2 * g.g11) -
      ((1 - 1 / 2) * ((1 - 0) * g.g00 + 0 * g.g10) + 1 / 2 * ((1 - 0) * g.g01 + 0 * g.g11)) =
      -(lam / 2) * g.d0 := by unfold GapTable.d0; ring
    rw [h, neg_mul, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · have h : (1 - (0 : ℝ)) * ((1 - (1 - (1 - lam) / 2)) * g.g00 + (1 - (1 - lam) / 2) * g.g01) +
      0 * ((1 - (1 - (1 + lam) / 2)) * g.g10 + (1 - (1 + lam) / 2) * g.g11) -
      ((1 - (1 - 1 / 2)) * ((1 - 0) * g.g00 + 0 * g.g10) + (1 - 1 / 2) * ((1 - 0) * g.g01 + 0 * g.g11)) =
      (lam / 2) * g.d0 := by unfold GapTable.d0; ring
    rw [h, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · rw [show (1 - (1 : ℝ)) * ((1 - 0) * g.g00 + 0 * g.g01) + 1 * ((1 - 0) * g.g10 + 0 * g.g11) -
      ((1 - 0) * ((1 - 1) * g.g00 + 1 * g.g10) + 0 * ((1 - 1) * g.g01 + 1 * g.g11)) = 0 by ring, abs_zero]
    positivity
  · rw [show (1 - (1 : ℝ)) * ((1 - 1) * g.g00 + 1 * g.g01) + 1 * ((1 - 1) * g.g10 + 1 * g.g11) -
      ((1 - 1) * ((1 - 1) * g.g00 + 1 * g.g10) + 1 * ((1 - 1) * g.g01 + 1 * g.g11)) = 0 by ring, abs_zero]
    positivity
  · have h : (1 - (1 : ℝ)) * ((1 - (1 - lam) / 2) * g.g00 + (1 - lam) / 2 * g.g01) +
      1 * ((1 - (1 + lam) / 2) * g.g10 + (1 + lam) / 2 * g.g11) -
      ((1 - 1 / 2) * ((1 - 1) * g.g00 + 1 * g.g10) + 1 / 2 * ((1 - 1) * g.g01 + 1 * g.g11)) =
      (lam / 2) * g.d1 := by unfold GapTable.d1; ring
    rw [h, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · have h : (1 - (1 : ℝ)) * ((1 - (1 - (1 - lam) / 2)) * g.g00 + (1 - (1 - lam) / 2) * g.g01) +
      1 * ((1 - (1 - (1 + lam) / 2)) * g.g10 + (1 - (1 + lam) / 2) * g.g11) -
      ((1 - (1 - 1 / 2)) * ((1 - 1) * g.g00 + 1 * g.g10) + (1 - 1 / 2) * ((1 - 1) * g.g01 + 1 * g.g11)) =
      -(lam / 2) * g.d1 := by unfold GapTable.d1; ring
    rw [h, neg_mul, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · have h : (1 - (1 / 2 : ℝ)) * ((1 - 0) * g.g00 + 0 * g.g01) +
      1 / 2 * ((1 - 0) * g.g10 + 0 * g.g11) -
      ((1 - 0) * ((1 - (1 - lam) / 2) * g.g00 + (1 - lam) / 2 * g.g10) +
        0 * ((1 - (1 + lam) / 2) * g.g01 + (1 + lam) / 2 * g.g11)) =
      (lam / 2) * g.e0 := by unfold GapTable.e0; ring
    rw [h, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · have h : (1 - (1 / 2 : ℝ)) * ((1 - 1) * g.g00 + 1 * g.g01) +
      1 / 2 * ((1 - 1) * g.g10 + 1 * g.g11) -
      ((1 - 1) * ((1 - (1 - lam) / 2) * g.g00 + (1 - lam) / 2 * g.g10) +
        1 * ((1 - (1 + lam) / 2) * g.g01 + (1 + lam) / 2 * g.g11)) =
      -(lam / 2) * g.e1 := by unfold GapTable.e1; ring
    rw [h, neg_mul, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · rw [show (1 - (1 / 2 : ℝ)) * ((1 - (1 - lam) / 2) * g.g00 + (1 - lam) / 2 * g.g01) +
      1 / 2 * ((1 - (1 + lam) / 2) * g.g10 + (1 + lam) / 2 * g.g11) -
      ((1 - 1 / 2) * ((1 - (1 - lam) / 2) * g.g00 + (1 - lam) / 2 * g.g10) +
        1 / 2 * ((1 - (1 + lam) / 2) * g.g01 + (1 + lam) / 2 * g.g11)) = 0 by ring, abs_zero]
    positivity
  · have h : (1 - (1 / 2 : ℝ)) * ((1 - (1 - (1 - lam) / 2)) * g.g00 + (1 - (1 - lam) / 2) * g.g01) +
      1 / 2 * ((1 - (1 - (1 + lam) / 2)) * g.g10 + (1 - (1 + lam) / 2) * g.g11) -
      ((1 - (1 - 1 / 2)) * ((1 - (1 - lam) / 2) * g.g00 + (1 - lam) / 2 * g.g10) +
        (1 - 1 / 2) * ((1 - (1 + lam) / 2) * g.g01 + (1 + lam) / 2 * g.g11)) =
      -(lam / 2) * g.h := by unfold GapTable.h; ring
    rw [h, neg_mul, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · have h : (1 - (1 - 1 / 2 : ℝ)) * ((1 - 0) * g.g00 + 0 * g.g01) +
      (1 - 1 / 2) * ((1 - 0) * g.g10 + 0 * g.g11) -
      ((1 - 0) * ((1 - (1 - (1 - lam) / 2)) * g.g00 + (1 - (1 - lam) / 2) * g.g10) +
        0 * ((1 - (1 - (1 + lam) / 2)) * g.g01 + (1 - (1 + lam) / 2) * g.g11)) =
      -(lam / 2) * g.e0 := by unfold GapTable.e0; ring
    rw [h, neg_mul, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · have h : (1 - (1 - 1 / 2 : ℝ)) * ((1 - 1) * g.g00 + 1 * g.g01) +
      (1 - 1 / 2) * ((1 - 1) * g.g10 + 1 * g.g11) -
      ((1 - 1) * ((1 - (1 - (1 - lam) / 2)) * g.g00 + (1 - (1 - lam) / 2) * g.g10) +
        1 * ((1 - (1 - (1 + lam) / 2)) * g.g01 + (1 - (1 + lam) / 2) * g.g11)) =
      (lam / 2) * g.e1 := by unfold GapTable.e1; ring
    rw [h, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · have h : (1 - (1 - 1 / 2 : ℝ)) * ((1 - (1 - lam) / 2) * g.g00 + (1 - lam) / 2 * g.g01) +
      (1 - 1 / 2) * ((1 - (1 + lam) / 2) * g.g10 + (1 + lam) / 2 * g.g11) -
      ((1 - 1 / 2) * ((1 - (1 - (1 - lam) / 2)) * g.g00 + (1 - (1 - lam) / 2) * g.g10) +
        1 / 2 * ((1 - (1 - (1 + lam) / 2)) * g.g01 + (1 - (1 + lam) / 2) * g.g11)) =
      (lam / 2) * g.h := by unfold GapTable.h; ring
    rw [h, abs_mul, abs_of_pos (by linarith : 0 < lam / 2)]; nlinarith
  · rw [show (1 - (1 - 1 / 2 : ℝ)) * ((1 - (1 - (1 - lam) / 2)) * g.g00 + (1 - (1 - lam) / 2) * g.g01) +
      (1 - 1 / 2) * ((1 - (1 - (1 + lam) / 2)) * g.g10 + (1 - (1 + lam) / 2) * g.g11) -
      ((1 - (1 - 1 / 2)) * ((1 - (1 - (1 - lam) / 2)) * g.g00 + (1 - (1 - lam) / 2) * g.g10) +
        (1 - 1 / 2) * ((1 - (1 - (1 + lam) / 2)) * g.g01 + (1 - (1 + lam) / 2) * g.g11)) = 0 by ring, abs_zero]
    positivity

/-- Exact positivity dichotomy for the global graph threshold:
there exists a positive regret `δ > 0` below which no opposite-graph pair is
`δ`-indistinguishable iff `(d0 != 0 ∧ d1 != 0) ∨ (e0 != 0 ∧ e1 != 0)`. -/
theorem graph_threshold_pos_iff {g : GapTable} {lam : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ 1 / 3) (hg : g.MarginValid lam) :
    (∃ δ > 0, ∀ (θ : ParamsTo) (φ : ParamsFrom),
      ValidTo lam θ → ValidFrom lam φ → ¬ DualFeas (deltaTo g θ) (deltaFrom g φ) δ) ↔
      ((g.d0 ≠ 0 ∧ g.d1 ≠ 0) ∨ (g.e0 ≠ 0 ∧ g.e1 ≠ 0)) := by
  constructor
  · rintro ⟨δ, hδ, hno⟩
    by_contra h
    push Not at h
    have hrow : g.d0 = 0 ∨ g.d1 = 0 := by tauto
    have hcol : g.e0 = 0 ∨ g.e1 = 0 := by tauto
    let θ0 : ParamsTo := ⟨lam, lam, 1 - lam⟩
    have hθ0 : ValidTo lam θ0 :=
      ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩,
        by rw [abs_of_nonneg (by linarith : 0 ≤ 1 - lam - lam)]; linarith⟩
    have ha_cond : 2 * lam ≤ θ0.a ∨ θ0.a ≤ 1 - 2 * lam := Or.inr (by simp only [θ0]; linarith)
    obtain ⟨φ0, hφ0, heq⟩ := (cross_dir_collision_to_iff hlam hle hg hθ0).mpr ⟨hrow, hcol, ha_cond⟩
    have hfeas : DualFeas (deltaTo g θ0) (deltaFrom g φ0) δ := by
      have h0 : DualFeas (deltaTo g θ0) (deltaFrom g φ0) 0 := by
        rw [heq]; simpa using dualFeas_of_sup_le (v := deltaTo g θ0) (w := deltaTo g θ0) (M := 0)
          (fun σ => by rw [sub_self, abs_zero])
      rcases h0 with ⟨⟨pp, hpp0, hpp1, hpp⟩, ⟨pm, hpm0, hpm1, hpm⟩⟩
      exact ⟨⟨pp, hpp0, hpp1, fun σ => le_trans (hpp σ) hδ.le⟩,
        ⟨pm, hpm0, hpm1, fun σ => le_trans (hpm σ) hδ.le⟩⟩
    exact hno θ0 φ0 hθ0 hφ0 hfeas
  · intro hne
    set L := min g.gmax (-g.gmin) / (4 * (g.gmax - g.gmin)) * lam *
      max (hmSens g.d0 g.d1) (hmSens g.e0 g.e1)
    have hL_pos : 0 < L := by
      have h1 : 0 < min g.gmax (-g.gmin) := lt_min hg.2.2.1.2 (by linarith [hg.2.2.1.1])
      have h2 : 0 < 4 * (g.gmax - g.gmin) := by linarith [hg.2.2.1.1, hg.2.2.1.2]
      have h3 : 0 < max (hmSens g.d0 g.d1) (hmSens g.e0 g.e1) := by
        rcases hne with ⟨hd0, hd1⟩ | ⟨he0, he1⟩
        · refine lt_of_lt_of_le ?_ (le_max_left _ _)
          have h0 : 0 < |g.d0| := abs_pos.mpr hd0
          have h1' : 0 < |g.d1| := abs_pos.mpr hd1
          unfold hmSens; simp [hd0, hd1]; positivity
        · refine lt_of_lt_of_le ?_ (le_max_right _ _)
          have h0 : 0 < |g.e0| := abs_pos.mpr he0
          have h1' : 0 < |g.e1| := abs_pos.mpr he1
          unfold hmSens; simp [he0, he1]; positivity
      exact mul_pos (mul_pos (div_pos h1 h2) hlam) h3
    refine ⟨L / 2, by linarith, fun θ φ hθ hφ hfeas => ?_⟩
    have hlb := universal_linear_lower_bound hlam (by linarith) hg hθ hφ hfeas
    linarith

end

end TwoVarCausal

-- Axiom audit for all core theorems
#print axioms TwoVarCausal.nonempty_ValidTo_iff
#print axioms TwoVarCausal.deltaTo_eq_iff
#print axioms TwoVarCausal.deltaCross_eq_iff
#print axioms TwoVarCausal.global_singleton_to_iff
#print axioms TwoVarCausal.margin_alone_insufficient
#print axioms TwoVarCausal.lambda_one_third_no_same_dir_collision
#print axioms TwoVarCausal.common_policy_iff_psi
#print axioms TwoVarCausal.dual_attained_two_profile
#print axioms TwoVarCausal.common_policy_family_iff_dual
#print axioms TwoVarCausal.dualFeas_ge_linf_with_anchors
#print axioms TwoVarCausal.first_order_dual_upper
#print axioms TwoVarCausal.first_order_zero_mixture_lower
#print axioms TwoVarCausal.limiting_radius_Kset
#print axioms TwoVarCausal.edge_saturation_to
#print axioms TwoVarCausal.edge_saturation_from
#print axioms TwoVarCausal.four_cell_involution_X
#print axioms TwoVarCausal.four_cell_involution_Y
#print axioms TwoVarCausal.quad_lower_bound_X
#print axioms TwoVarCausal.quad_lower_bound_Y
#print axioms TwoVarCausal.global_singleton_from_iff
#print axioms TwoVarCausal.universal_linear_lower_bound
#print axioms TwoVarCausal.universal_upper_bound
#print axioms TwoVarCausal.graph_threshold_pos_iff


