import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# MAIS-O27: Exact Regret Floor and Graph Identifiability Threshold

Lean 4.33.0 component lemmas for the proof note:
- One-slice optimum, multi-slice weak duality, mask and Lipschitz inequalities.
- Noisy-AND profile identities, sink-switch identity and parameter implications.
- Scalar sensitivity, branch inversion, jump and takeover inequalities.
- Pair and mixture formulas, finite profile duals, dominance and crossing inequalities.
The arbitrary-skeleton reductions, asymptotic limit and graph threshold are in prose.
-/

namespace MaisO27

open Finset BigOperators

/-! ## Pillar 1: Shared Regret Minimax, Lipschitz Control, and Mask Reduction -/

/-- Exact 1-coordinate shared regret: when `a > 0 > b`, the minimax regret
`min_{π ∈ [0,1]} max(a(1-π), (-b)π)` equals `a * (-b) / (a - b)`. -/
theorem sharedRegret_single_exact (a b : ℝ) (ha : 0 < a) (hb : b < 0) :
    (∃ π : ℝ, 0 ≤ π ∧ π ≤ 1 ∧
      a * (1 - π) = a * (-b) / (a - b) ∧
      (-b) * π = a * (-b) / (a - b)) ∧
    (∀ π : ℝ, 0 ≤ π → π ≤ 1 →
      a * (-b) / (a - b) ≤ max (a * (1 - π)) ((-b) * π)) := by
  have hab : 0 < a - b := by linarith
  have hab_ne : a - b ≠ 0 := hab.ne'
  refine ⟨⟨a / (a - b), div_nonneg ha.le hab.le, (div_le_one hab).mpr (by linarith), ?_, ?_⟩, ?_⟩
  · field_simp; ring
  · field_simp
  · intro π _ _
    have hcomb : a * (-b) / (a - b) =
        (-b / (a - b)) * (a * (1 - π)) + (a / (a - b)) * ((-b) * π) := by
      field_simp; ring
    have hc1 : 0 ≤ -b / (a - b) := div_nonneg (by linarith) hab.le
    have hc2 : 0 ≤ a / (a - b) := div_nonneg ha.le hab.le
    have hsum : -b / (a - b) + a / (a - b) = 1 := by field_simp; ring
    rw [hcomb]
    calc (-b / (a - b)) * (a * (1 - π)) + (a / (a - b)) * ((-b) * π)
        ≤ (-b / (a - b)) * max (a * (1 - π)) ((-b) * π) +
          (a / (a - b)) * max (a * (1 - π)) ((-b) * π) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (-b / (a - b) + a / (a - b)) * max (a * (1 - π)) ((-b) * π) := by ring
      _ = max (a * (1 - π)) ((-b) * π) := by rw [hsum, one_mul]

/-- AM-GM quarter-difference upper bound: `a * (-b) / (a - b) ≤ (a - b) / 4`. -/
theorem sharedRegret_quarter_bound (a b : ℝ) (ha : 0 < a) (hb : b < 0) :
    a * (-b) / (a - b) ≤ (a - b) / 4 := by
  have hab : 0 < a - b := by linarith
  rw [div_le_div_iff₀ hab (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (a + b)]

/-- Exact dual formula on one coordinate: `min(α a, (1-α)(-b)) ≤ a(-b)/(a-b)`. -/
theorem sharedRegret_dual_single (a b α : ℝ) (ha : 0 < a) (hb : b < 0) :
    min (α * a) ((1 - α) * (-b)) ≤ a * (-b) / (a - b) := by
  have hab : 0 < a - b := by linarith
  have hab_ne : a - b ≠ 0 := hab.ne'
  have h1 : (-b / (a - b)) * (α * a) + (a / (a - b)) * ((1 - α) * (-b)) =
      a * (-b) / (a - b) := by field_simp; ring
  have hc1 : 0 ≤ -b / (a - b) := div_nonneg (by linarith) hab.le
  have hc2 : 0 ≤ a / (a - b) := div_nonneg ha.le hab.le
  have hsum : -b / (a - b) + a / (a - b) = 1 := by field_simp; ring
  calc min (α * a) ((1 - α) * (-b))
      = (-b / (a - b) + a / (a - b)) * min (α * a) ((1 - α) * (-b)) := by rw [hsum, one_mul]
    _ = (-b / (a - b)) * min (α * a) ((1 - α) * (-b)) +
        (a / (a - b)) * min (α * a) ((1 - α) * (-b)) := by ring
    _ ≤ (-b / (a - b)) * (α * a) + (a / (a - b)) * ((1 - α) * (-b)) := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ = a * (-b) / (a - b) := h1

/-- Multi-coordinate weak duality: for any `α ∈ [0,1]` and any policy `t_w ∈ [0,1]`,
`∑ min(α A_w, (1-α) B_w) ≤ max(∑ t_w A_w, ∑ (1-t_w) B_w)`. -/
theorem sharedRegret_multi_weak_duality {ι : Type*} (S : Finset ι)
    (A B t : ι → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ht0 : ∀ w ∈ S, 0 ≤ t w) (ht1 : ∀ w ∈ S, t w ≤ 1) :
    ∑ w ∈ S, min (α * A w) ((1 - α) * B w) ≤
      max (∑ w ∈ S, t w * A w) (∑ w ∈ S, (1 - t w) * B w) := by
  have h1α : 0 ≤ 1 - α := by linarith
  have hterm : ∀ w ∈ S,
      min (α * A w) ((1 - α) * B w) ≤ α * (t w * A w) + (1 - α) * ((1 - t w) * B w) := by
    intro w hw
    have ht0' := ht0 w hw
    have ht1' : 0 ≤ 1 - t w := by linarith [ht1 w hw]
    calc min (α * A w) ((1 - α) * B w)
        = t w * min (α * A w) ((1 - α) * B w) +
          (1 - t w) * min (α * A w) ((1 - α) * B w) := by ring
      _ ≤ t w * (α * A w) + (1 - t w) * ((1 - α) * B w) := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
      _ = α * (t w * A w) + (1 - α) * ((1 - t w) * B w) := by ring
  calc ∑ w ∈ S, min (α * A w) ((1 - α) * B w)
      ≤ ∑ w ∈ S, (α * (t w * A w) + (1 - α) * ((1 - t w) * B w)) := Finset.sum_le_sum hterm
    _ = α * (∑ w ∈ S, t w * A w) + (1 - α) * (∑ w ∈ S, (1 - t w) * B w) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ α * max (∑ w ∈ S, t w * A w) (∑ w ∈ S, (1 - t w) * B w) +
        (1 - α) * max (∑ w ∈ S, t w * A w) (∑ w ∈ S, (1 - t w) * B w) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max (∑ w ∈ S, t w * A w) (∑ w ∈ S, (1 - t w) * B w) := by ring

/-- Mask Reduction inequality: convex combinations of slice objectives are bounded by the max. -/
theorem mask_reduction_ineq {ι : Type*} (S : Finset ι) (w f : ι → ℝ) (M : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsum : ∑ i ∈ S, w i = 1) (hf : ∀ i ∈ S, f i ≤ M) :
    ∑ i ∈ S, w i * f i ≤ M := by
  calc ∑ i ∈ S, w i * f i
      ≤ ∑ i ∈ S, w i * M := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi))
    _ = (∑ i ∈ S, w i) * M := by rw [← Finset.sum_mul]
    _ = M := by rw [hsum, one_mul]

/-- Lipschitz control of the behavioral transform (Proposition 4.2):
mixing `a ≥ b` (with midpoint `m = (a+b)/2 ∈ [0, 1]`) against a hard profile `-G ≤ -λ` gives
`a - b ≤ 4 * (1 + λ) / λ * δ`. -/
theorem lipschitz_transform_bound (a b G lam δ : ℝ)
    (hlam : 0 < lam) (hG : lam ≤ G) (hδ : 0 ≤ δ) (hb : b ≤ a)
    (hm0 : 0 ≤ (a + b) / 2) (hm1 : (a + b) / 2 ≤ 1)
    (hreg : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      0 < (1 - q) * a - q * G → (1 - q) * b - q * G < 0 →
      ((1 - q) * a - q * G) * (-((1 - q) * b - q * G)) /
        (((1 - q) * a - q * G) - ((1 - q) * b - q * G)) ≤ δ) :
    a - b ≤ 4 * (1 + lam) / lam * δ := by
  by_cases hab : a = b
  · rw [hab, sub_self]; positivity
  · have hlt : b < a := lt_of_le_of_ne hb (Ne.symm hab)
    set m := (a + b) / 2
    have hmG : 0 < m + G := by linarith
    have hmG_ne : m + G ≠ 0 := hmG.ne'
    set q := m / (m + G)
    have hq0 : 0 ≤ q := div_nonneg hm0 hmG.le
    have hq1 : q ≤ 1 := (div_le_one hmG).mpr (by linarith)
    have haq : (1 - q) * a - q * G = G * (a - b) / (2 * (m + G)) := by
      have hm_def : 2 * m = a + b := by dsimp only [m]; ring
      dsimp only [q]
      field_simp [hmG_ne]
      nlinarith
    have hbq : (1 - q) * b - q * G = -(G * (a - b) / (2 * (m + G))) := by
      have hm_def : 2 * m = a + b := by dsimp only [m]; ring
      dsimp only [q]
      field_simp [hmG_ne]
      nlinarith
    have hpos : 0 < G * (a - b) / (2 * (m + G)) := by
      apply div_pos <;> nlinarith
    have h1 := hreg q hq0 hq1 (by rw [haq]; exact hpos) (by rw [hbq]; linarith)
    have hval : ((1 - q) * a - q * G) * (-((1 - q) * b - q * G)) /
        (((1 - q) * a - q * G) - ((1 - q) * b - q * G)) =
        G * (a - b) / (4 * (m + G)) := by
      rw [haq, hbq]
      set x := G * (a - b) / (2 * (m + G))
      have hx : x ≠ 0 := hpos.ne'
      have hsimp : x * -(-x) / (x - -x) = x / 2 := by field_simp [hx]; ring
      rw [hsimp]
      dsimp only [x]
      field_simp [hmG_ne]
      ring
    rw [hval] at h1
    have hmon : lam / (4 * (1 + lam)) ≤ G / (4 * (m + G)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h2 : lam / (4 * (1 + lam)) * (a - b) ≤ δ := by
      calc lam / (4 * (1 + lam)) * (a - b)
          ≤ G / (4 * (m + G)) * (a - b) := by gcongr
        _ = G * (a - b) / (4 * (m + G)) := by ring
        _ ≤ δ := h1
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have h1l_ne : 1 + lam ≠ 0 := by linarith
    have h3 : (4 * (1 + lam) / lam) * (lam / (4 * (1 + lam)) * (a - b)) = a - b := by
      field_simp [hlam_ne, h1l_ne]
    calc a - b = (4 * (1 + lam) / lam) * (lam / (4 * (1 + lam)) * (a - b)) := h3.symm
      _ ≤ 4 * (1 + lam) / lam * δ := by gcongr

/-! ## Pillar 2: Complete Part (a) 0–1 Dichotomy & Exact Counterexamples -/

/-- `(M1)` + `(M4)` implies `λ ≤ 1/3` and edge strength `|p - p'| ≤ 1 - 2λ`. -/
theorem edge_requires_lambda_le_third (lam p p' : ℝ)
    (hp0 : lam ≤ p) (hp1 : p ≤ 1 - lam)
    (hp'0 : lam ≤ p') (hp'1 : p' ≤ 1 - lam)
    (hm4 : lam ≤ |p - p'|) :
    lam ≤ 1 / 3 ∧ |p - p'| ≤ 1 - 2 * lam := by
  have h1 : |p - p'| ≤ 1 - 2 * lam := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨by linarith, h1⟩

/-- The four local interventions on a binary variable: `id`, `do(0)`, `do(1)`, `neg`. -/
inductive LocalMap : Type
  | id | do0 | do1 | neg
  deriving DecidableEq

/-- Post-intervention probability `P(V = 1 | pa; f)` given pre-intervention probability `p`. -/
def applyLocal (f : LocalMap) (p : ℝ) : ℝ :=
  match f with
  | .id  => p
  | .do0 => 0
  | .do1 => 1
  | .neg => 1 - p

/-- Binary Bernoulli mass `P(V = v)` given `P(V = 1) = p`. -/
def bern (v : Bool) (p : ℝ) : ℝ := if v then p else 1 - p

/-- Noisy-AND mechanism for `Y` given `(W, H1)`: equals `1 - λ` iff `W = true ∧ H1 = true`,
and `λ` otherwise. -/
def noisyAndCPT (lam : ℝ) (w h : Bool) : ℝ :=
  if w && h then 1 - lam else lam

/-- Marginal `P(W = w, Y = y; fW, fH, fY)` in `M1` (edge `W → H1` with strength `1 - 2λ`,
`P(H1 = 1 | W = false) = λ`, `P(H1 = 1 | W = true) = 1 - λ`). -/
def noisyAndMarg1 (pW lam : ℝ) (fW fH fY : LocalMap) (w y : Bool) : ℝ :=
  let pw := bern w (applyLocal fW pW)
  let ph1 := applyLocal fH (if w then 1 - lam else lam)
  pw * (bern false ph1 * bern y (applyLocal fY (noisyAndCPT lam w false)) +
        bern true  ph1 * bern y (applyLocal fY (noisyAndCPT lam w true)))

/-- Marginal `P(W = w, Y = y; fW, fH, fY)` in `M2` (edge `W → H1` omitted,
`P(H1 = 1) = 1 - λ`). -/
def noisyAndMarg2 (pW lam : ℝ) (fW fH fY : LocalMap) (w y : Bool) : ℝ :=
  let pw := bern w (applyLocal fW pW)
  let ph1 := applyLocal fH (1 - lam)
  pw * (bern false ph1 * bern y (applyLocal fY (noisyAndCPT lam w false)) +
        bern true  ph1 * bern y (applyLocal fY (noisyAndCPT lam w true)))

/-- Universal Regime IIb counterexample (Proposition N1): across all `4^3 = 64` local
intervention profiles `(fW, fH, fY)` and all outcomes `(w, y) ∈ {0,1}^2`, models `M1`
(with `W → H1` of strength `1 - 2λ`) and `M2` (omitting `W → H1`) induce identical
marginal distributions on `(W, Y)`, hence identical behavioral transforms for every utility. -/
theorem noisyAnd_64_profile_invariance (pW lam : ℝ) (fW fH fY : LocalMap) (w y : Bool) :
    noisyAndMarg1 pW lam fW fH fY w y = noisyAndMarg2 pW lam fW fH fY w y := by
  cases w
  · cases y <;> simp [noisyAndMarg1, noisyAndMarg2, noisyAndCPT, bern] <;> exact Or.inl (by ring)
  · rfl

/-- Regime IIIb counterexample (Proposition N2): when a hidden utility parent `H` has a
vanishing utility-difference slice `g(z*, 0) = g(z*, 1)`, switching `P(H = 1 | z*)` from
`λ` to `1 - λ` leaves the `H`-marginalized utility expectation unchanged under every local map. -/
theorem regime_IIIb_sink_switch_invariance (g0 g1 lam : ℝ) (fH : LocalMap) (hvan : g0 = g1) :
    bern false (applyLocal fH (1 - lam)) * g0 + bern true (applyLocal fH (1 - lam)) * g1 =
    bern false (applyLocal fH lam) * g0 + bern true (applyLocal fH lam) * g1 := by
  subst hvan
  simp [bern]; ring

/-- Regime IIa exact recovery (Theorem 4.4): in `X → Y` with `O = ∅, Z = {Y}` and
`g(1) ≠ g(0)`, `|b1 - b0| ≥ λ > 0`, the three observational/interventional transform values
uniquely determine `(b0, b1, a)`. -/
theorem regime_IIa_exact_recovery (g0 g1 a b0 b1 a' b0' b1' : ℝ)
    (hg : g1 ≠ g0) (hb : b1 ≠ b0)
    (h0 : g0 + b0 * (g1 - g0) = g0 + b0' * (g1 - g0))
    (h1 : g0 + b1 * (g1 - g0) = g0 + b1' * (g1 - g0))
    (h2 : g0 + (b0 + a * (b1 - b0)) * (g1 - g0) = g0 + (b0' + a' * (b1' - b0')) * (g1 - g0)) :
    b0 = b0' ∧ b1 = b1' ∧ a = a' := by
  have hg' : g1 - g0 ≠ 0 := sub_ne_zero.mpr hg
  have hb0 : b0 = b0' := by
    have : (b0 - b0') * (g1 - g0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hg'
  have hb1 : b1 = b1' := by
    have : (b1 - b1') * (g1 - g0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hg'
  subst hb0; subst hb1
  have ha : a = a' := by
    have : (a - a') * (b1 - b0) * (g1 - g0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · exact absurd h' (sub_ne_zero.mpr hb)
    · exact absurd h hg'
  exact ⟨rfl, rfl, ha⟩

/-- Regime IIIa exact single-profile recovery (Theorem 4.4): observed variables (`|g| > 0`)
and hidden utility variables under `(NVD)` (`g1 ≠ g0`) recover their CPT rows uniquely. -/
theorem regime_IIIa_exact_recovery (g0 g1 p p' : ℝ) :
    (g1 ≠ 0 → p * g1 = p' * g1 → p = p') ∧
    (g1 ≠ g0 → g0 + p * (g1 - g0) = g0 + p' * (g1 - g0) → p = p') := by
  refine ⟨fun h1 heq => mul_right_cancel₀ h1 heq, fun h2 heq => ?_⟩
  have hsub : g1 - g0 ≠ 0 := sub_ne_zero.mpr h2
  have : (p - p') * (g1 - g0) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hsub

/-! ## Pillar 3: Part (b) Exact Constants, General `m = 1` Finite-`δ` Curve, and Jump -/

/-- Exact `m = 1` worst-case sensitivity bound (Theorem 5.3(1)-(2)):
for `g0 ≥ g1 > 0` and `p ∈ [1/2, 1-λ]`, `min(g0/p, g1/(1-p)) ≥ min(2*g1, g0/(1-λ))`. -/
theorem m1_sensitivity_min (g0 g1 lam p : ℝ)
    (hg1 : 0 < g1) (hg : g1 ≤ g0) (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1 - lam) :
    min (2 * g1) (g0 / (1 - lam)) ≤ min (g0 / p) (g1 / (1 - p)) := by
  rw [le_min_iff]
  constructor
  · exact le_trans (min_le_right _ _) (div_le_div_of_nonneg_left (by linarith) (by linarith) hp1)
  · have h1mp : 0 < 1 - p := by linarith
    have h2 : 2 * g1 ≤ g1 / (1 - p) := by
      rw [le_div_iff₀ h1mp]; nlinarith
    exact le_trans (min_le_left _ _) h2

/-- General unbalanced `m = 1` dominance on the vertex region (Piece 2):
for `p + q ≥ 1` and `p* ≥ 1/2`, `(p - p*)(p* - q) ≥ (1 - q - p*)(p* - (1 - p))`. -/
theorem m1_id_dominates_neg_piece2 (p q ps : ℝ) (hpq : 1 ≤ p + q) (hps : 1 / 2 ≤ ps) :
    (1 - q - ps) * (ps - (1 - p)) ≤ (p - ps) * (ps - q) := by
  have h : (p - ps) * (ps - q) - (1 - q - ps) * (ps - (1 - p)) =
      (p + q - 1) * (2 * ps - 1) := by ring
  nlinarith

/-- General unbalanced `m = 1` dominance on the mixed Piece 1 / Piece 2 endpoints:
for `a = √p, b = √q` with `a^2 + b^2 ≥ 1`, the concave quadratic
`Q(ps) = (a^2 - ps)(ps - b^2) - (1 - ps)(a - b)^2` is nonnegative at both left endpoints
`ps = 1 - ab` (when `ab ≤ 1/2`) and `ps = ab` (when `ab ≥ 1/2`). -/
theorem m1_id_dominates_neg_mixed_endpoints (a b : ℝ)
    (hab_sum : 1 ≤ a ^ 2 + b ^ 2) :
    (a * b ≤ 1 / 2 →
      (1 - (1 - a * b)) * (a - b) ^ 2 ≤ (a ^ 2 - (1 - a * b)) * ((1 - a * b) - b ^ 2)) ∧
    (1 / 2 ≤ a * b →
      (1 - a * b) * (a - b) ^ 2 ≤ (a ^ 2 - a * b) * (a * b - b ^ 2)) := by
  constructor
  · intro hle
    have h : (a ^ 2 - (1 - a * b)) * ((1 - a * b) - b ^ 2) -
        (1 - (1 - a * b)) * (a - b) ^ 2 = (1 - 2 * a * b) * (a ^ 2 + b ^ 2 - 1) := by ring
    nlinarith
  · intro hge
    have h : (a ^ 2 - a * b) * (a * b - b ^ 2) - (1 - a * b) * (a - b) ^ 2 =
        (a - b) ^ 2 * (2 * a * b - 1) := by ring
    nlinarith [sq_nonneg (a - b)]

/-- Exact branch inversion and junction for `m = 1` equal-magnitude finite-`δ` radius
(Theorem 5.3(3)): verifies Branch 1 inversion, Branch 2 inversion, exact continuity at
`δ_crit = g(1 - 2λ)/(3 - 2λ)`, and diameter saturation at `g(1 - 2λ)/2`. -/
theorem m1_equal_mag_finite_delta (g lam δ : ℝ) (hg : 0 < g) (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    let t := δ / g
    let eps1 := 4 * (1 - lam) * t / (1 + t) ^ 2
    let eps2 := (1 - 2 * lam) ^ 2 / (2 * ((1 - 2 * lam) - t))
    let tcrit := (1 - 2 * lam) / (3 - 2 * lam)
    (0 ≤ δ → (1 - lam) - eps1 = (1 - lam) * ((1 - t) / (1 + t)) ^ 2) ∧
    (t < 1 - 2 * lam →
      g * (1 - 2 * lam) * (2 * eps2 - (1 - 2 * lam)) / (2 * eps2) = δ) ∧
    (4 * (1 - lam) * tcrit / (1 + tcrit) ^ 2 =
      (1 - 2 * lam) ^ 2 / (2 * ((1 - 2 * lam) - tcrit))) ∧
    ((1 - 2 * lam) ^ 2 / (2 * ((1 - 2 * lam) - (1 - 2 * lam) / 2)) = 1 - 2 * lam) := by
  dsimp only
  have hg_ne : g ≠ 0 := hg.ne'
  have h12 : 0 < 1 - 2 * lam := by linarith
  have h12_ne : 1 - 2 * lam ≠ 0 := h12.ne'
  have h32 : 0 < 3 - 2 * lam := by linarith
  have h32_ne : 3 - 2 * lam ≠ 0 := h32.ne'
  have h1l : 0 < 1 - lam := by linarith
  have h1l_ne : 1 - lam ≠ 0 := h1l.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hδ
    have ht0 : 0 ≤ δ / g := div_nonneg hδ hg.le
    have hden : 1 + δ / g ≠ 0 := by linarith
    field_simp [hden]
    ring
  · intro hlt
    have hsub : 0 < (1 - 2 * lam) - δ / g := by linarith
    have hsub_ne : (1 - 2 * lam) - δ / g ≠ 0 := hsub.ne'
    set A := 1 - 2 * lam
    set B := A - δ / g
    have hA_ne : A ≠ 0 := h12_ne
    have hB_ne : B ≠ 0 := hsub_ne
    have h2e : 2 * (A ^ 2 / (2 * B)) = A ^ 2 / B := by field_simp [hB_ne]
    change g * A * (2 * (A ^ 2 / (2 * B)) - A) / (2 * (A ^ 2 / (2 * B))) = δ
    rw [h2e]
    have hnum : A ^ 2 / B - A = A * (δ / g) / B := by
      have hBdef : B = A - δ / g := rfl
      have hB_ne' : A - δ / g ≠ 0 := hB_ne
      have hAg : A * g - δ ≠ 0 := by
        have : δ < A * g := (div_lt_iff₀ hg).mp hlt
        linarith
      rw [hBdef]; field_simp [hB_ne', hg_ne, hAg]; ring
    rw [hnum]
    field_simp [hg_ne, hA_ne, hB_ne]
  · have hadd : 1 + (1 - 2 * lam) / (3 - 2 * lam) = 4 * (1 - lam) / (3 - 2 * lam) := by
      field_simp [h32_ne]; ring
    have hdiff : (1 - 2 * lam) - (1 - 2 * lam) / (3 - 2 * lam) =
        2 * (1 - 2 * lam) * (1 - lam) / (3 - 2 * lam) := by
      field_simp [h32_ne]; ring
    rw [hadd, hdiff]
    field_simp [h32_ne, h1l_ne, h12_ne]
    ring
  · field_simp [h12_ne]
    ring

/-- General unbalanced `m = 1` center branch inversion (Breakthrough 2):
for `t = δ / g1 ∈ [0, 1)`, `ε = 2t / (1 + t^2)` satisfies `ε / (1 + √(1 - ε^2)) = t`. -/
theorem m1_general_ctr_invert (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let eps := 2 * t / (1 + t ^ 2)
    eps / (1 + Real.sqrt (1 - eps ^ 2)) = t := by
  dsimp only
  have hd : 0 < 1 + t ^ 2 := by positivity
  have hd_ne : 1 + t ^ 2 ≠ 0 := hd.ne'
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith
  have hsq : 1 - (2 * t / (1 + t ^ 2)) ^ 2 = ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 := by
    field_simp [hd_ne]; ring
  rw [hsq, Real.sqrt_sq (div_nonneg h1mt.le hd.le)]
  have hden : 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by
    field_simp [hd_ne]; ring
  rw [hden]
  field_simp [hd_ne]

/-- General unbalanced `m = 1` boundary Piece 1 inversion (Breakthrough 2):
for `t = δ / g1 ∈ [0, 1)` and `λ > 0`, `ε = 4λt / (1 - t)^2` satisfies
`λ + ε = λ ((1 + t)/(1 - t))^2`. -/
theorem m1_general_bdy_piece1_invert (lam t : ℝ) (ht1 : t < 1) :
    let eps := 4 * lam * t / (1 - t) ^ 2
    lam + eps = lam * ((1 + t) / (1 - t)) ^ 2 := by
  dsimp only
  have hne : 1 - t ≠ 0 := by linarith
  field_simp [hne]; ring

/-- Theorem 5.2: Jensen center identity and the arithmetic of the jump for `g = (-1, 1)`.
At `λ = 1/3` the first branch extends to `8`, whereas the endpoint gives `20/3`. -/
theorem regime_IIa_jensen_and_jump (a d : ℝ) (ha : 0 < a) :
    let P1 := (1 + (2 * a - 1) * d) / 2
    let P2 := (1 - d) / 2
    (1 / (2 * a)) * P1 + ((2 * a - 1) / (2 * a)) * P2 = 1 / 2 ∧
    8 * (1 - 1 / 3 : ℝ) / ((1 / 3) * (1 + 1)) = 8 ∧
    max (20 / (3 * (1 : ℝ))) (6 / (1 : ℝ)) = 20 / 3 ∧ (20 / 3 : ℝ) < 8 := by
  dsimp only
  have ha_ne : a ≠ 0 := ha.ne'
  constructor
  · field_simp [ha_ne]; ring
  · norm_num

/-- Observed non-utility sink single-coordinate takeover (Proposition N5):
at `r = 4, p = 3/20`, the single-coordinate bound gives `1/ψ = 32/5 = 6.4 < 10`. -/
theorem observed_sink_takeover :
    (4 : ℝ) / ((1 : ℝ) / (1 + (3 / 20 : ℝ) * 4)) < 2 / (1 : ℝ) + 2 / (1 / 4 : ℝ) := by
  norm_num

/-! ## Pillar 4: Part (c) Pairwise 2D Closed Form, Subcase (2b) `X → Y`, and General Unbalanced `Y → X` -/

/-- Exact 2D pairwise closed form (Proposition 6.2): for any two points `(a0, b0)` and `(a1, b1)`
with `a1 > a0`, `b1 > b0`, and `D = a0 b1 - a1 b0 > 0`, any convex combination `(a(w), b(w))`
in the fourth quadrant `a(w) > 0 > b(w)` satisfies
`a(w)(-b(w))/(a(w) - b(w)) ≤ (a0 b1 - a1 b0) / (√(a1 - a0) + √(b1 - b0))^2`,
with equality at `w* = -(√(b1-b0) a0 + √(a1-a0) b0) / (√(b1-b0)(a1-a0) + √(a1-a0)(b1-b0))`. -/
theorem f_pair_exact (a0 b0 a1 b1 : ℝ)
    (hA : 0 < a1 - a0) (hB : 0 < b1 - b0) (hD : 0 < a0 * b1 - a1 * b0) :
    let sA := Real.sqrt (a1 - a0)
    let sB := Real.sqrt (b1 - b0)
    let val := (a0 * b1 - a1 * b0) / (sA + sB) ^ 2
    (∀ w : ℝ,
      let aw := (1 - w) * a0 + w * a1
      let bw := (1 - w) * b0 + w * b1
      0 < aw → bw < 0 → aw * (-bw) / (aw - bw) ≤ val) ∧
    (let wstar := -(sB * a0 + sA * b0) / (sB * (a1 - a0) + sA * (b1 - b0))
     let aw := (1 - wstar) * a0 + wstar * a1
     let bw := (1 - wstar) * b0 + wstar * b1
     aw * (-bw) / (aw - bw) = val) := by
  dsimp only
  set sA := Real.sqrt (a1 - a0)
  set sB := Real.sqrt (b1 - b0)
  have hsA : 0 < sA := Real.sqrt_pos.mpr hA
  have hsB : 0 < sB := Real.sqrt_pos.mpr hB
  have hsA2 : sA ^ 2 = a1 - a0 := Real.sq_sqrt hA.le
  have hsB2 : sB ^ 2 = b1 - b0 := Real.sq_sqrt hB.le
  have hsum : 0 < sA + sB := by linarith
  constructor
  · intro w haw hbw
    set x := (1 - w) * a0 + w * a1
    set y := -((1 - w) * b0 + w * b1)
    have hx : 0 < x := haw
    have hy : 0 < y := by linarith
    have hxy : 0 < x + y := by linarith
    have hlin : (a1 - a0) * y + (b1 - b0) * x = a0 * b1 - a1 * b0 := by
      dsimp only [x, y]; ring
    have hdiff : (a0 * b1 - a1 * b0) * (x + y) - x * y * (sA + sB) ^ 2 =
        (sA * y - sB * x) ^ 2 := by
      rw [← hlin, ← hsA2, ← hsB2]; ring
    have hgoal : x * y / (x + y) ≤ (a0 * b1 - a1 * b0) / (sA + sB) ^ 2 := by
      rw [div_le_div_iff₀ hxy (sq_pos_of_pos hsum)]
      nlinarith [sq_nonneg (sA * y - sB * x)]
    have heq : ((1 - w) * a0 + w * a1) * -((1 - w) * b0 + w * b1) /
        (((1 - w) * a0 + w * a1) - ((1 - w) * b0 + w * b1)) = x * y / (x + y) := by
      dsimp only [x, y]; ring_nf
    rw [heq]; exact hgoal
  · have hden_pos : 0 < sB * (a1 - a0) + sA * (b1 - b0) := by positivity
    have hden_ne : sB * (a1 - a0) + sA * (b1 - b0) ≠ 0 := hden_pos.ne'
    set wstar := -(sB * a0 + sA * b0) / (sB * (a1 - a0) + sA * (b1 - b0))
    have haw_eq : (1 - wstar) * a0 + wstar * a1 =
        sA * (a0 * b1 - a1 * b0) / (sB * (a1 - a0) + sA * (b1 - b0)) := by
      dsimp only [wstar]; field_simp [hden_ne]; ring
    have hbw_eq : -((1 - wstar) * b0 + wstar * b1) =
        sB * (a0 * b1 - a1 * b0) / (sB * (a1 - a0) + sA * (b1 - b0)) := by
      dsimp only [wstar]; field_simp [hden_ne]; ring
    have hden_fac : sB * (a1 - a0) + sA * (b1 - b0) = sA * sB * (sA + sB) := by
      rw [← hsA2, ← hsB2]; ring
    have hdiff_eq : ((1 - wstar) * a0 + wstar * a1) - ((1 - wstar) * b0 + wstar * b1) =
        (sA + sB) * (a0 * b1 - a1 * b0) / (sB * (a1 - a0) + sA * (b1 - b0)) := by
      have : ((1 - wstar) * a0 + wstar * a1) - ((1 - wstar) * b0 + wstar * b1) =
          ((1 - wstar) * a0 + wstar * a1) + (-((1 - wstar) * b0 + wstar * b1)) := by ring
      rw [this, haw_eq, hbw_eq]; ring
    have hrew : ((1 - wstar) * a0 + wstar * a1) * -((1 - wstar) * b0 + wstar * b1) /
        (((1 - wstar) * a0 + wstar * a1) - ((1 - wstar) * b0 + wstar * b1)) =
        (sA * (a0 * b1 - a1 * b0) / (sB * (a1 - a0) + sA * (b1 - b0))) *
        (sB * (a0 * b1 - a1 * b0) / (sB * (a1 - a0) + sA * (b1 - b0))) /
        ((sA + sB) * (a0 * b1 - a1 * b0) / (sB * (a1 - a0) + sA * (b1 - b0))) := by
      rw [hdiff_eq, haw_eq, hbw_eq]
    rw [hrew, hden_fac]
    have hD_ne : a0 * b1 - a1 * b0 ≠ 0 := hD.ne'
    have hsA_ne : sA ≠ 0 := hsA.ne'
    have hsB_ne : sB ≠ 0 := hsB.ne'
    have hsum_ne : sA + sB ≠ 0 := hsum.ne'
    field_simp [hD_ne, hsA_ne, hsB_ne, hsum_ne]

/-- Exact Subcase (2b) `X → Y` center-averaging identity (Theorem 6.4(1)):
the 50-50 mixture `τ = (σ_id(1) + σ_neg(0))/2` yields `P_M = (1+d)/2`, `P_M' = 1/2`,
independent of `(p0, p1, q)`. -/
theorem subcase2b_x_to_y_mix (p0 p1 q : ℝ) :
    (p1 + (1 - p0)) / 2 = (1 + (p1 - p0)) / 2 ∧
    (q + (1 - q)) / 2 = 1 / 2 := by
  constructor <;> ring

/-! ### Exact Closed-Form Theory for General Unbalanced `Y → X` (Breakthrough 1) -/

/-- Exact two-coordinate lower-bound function `F_two^(1)` (from `{I0, I1, D10}`). -/
noncomputable def Ftwo1 (g0 g1 p0 p1 q : ℝ) : ℝ :=
  let H := g0 * g1 / (g0 + g1)
  2 * H * (p1 - p0) * (1 - q) / (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2

/-- Exact two-coordinate lower-bound function `F_two^(2)` (from `{I0, I1, D01}`). -/
noncomputable def Ftwo2 (g0 g1 p0 p1 q : ℝ) : ℝ :=
  let H := g0 * g1 / (g0 + g1)
  2 * H * (p1 - p0) * q / (Real.sqrt p1 + Real.sqrt q) ^ 2

/-- Exact single-coordinate pairwise function `F(I0, I1)` at `w = 1`. -/
noncomputable def FI0I1 (g0 g1 p0 p1 q : ℝ) : ℝ :=
  g0 * g1 * q * (p1 - p0) / (Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1))) ^ 2

/-- Exact single-coordinate pairwise function `F(I0, D11)` at `w = 1`. -/
noncomputable def FI0D11 (g0 g1 p0 q : ℝ) : ℝ :=
  g0 * g1 * (q - p0) / (Real.sqrt (g1 + p0 * g0) + Real.sqrt (g1 + q * g0)) ^ 2

/-- Exact single-coordinate pairwise function `F(D10, I1)` at `w = 1`. -/
noncomputable def FD10I1 (g0 g1 p1 q : ℝ) : ℝ :=
  g0 * g1 * (p1 - q) / (Real.sqrt (g0 + p1 * g1) + Real.sqrt (g0 + q * g1)) ^ 2

/-- Exact single-coordinate pairwise function `F_swap(N0, N1)` at `w = 1`. -/
noncomputable def FN0N1 (g0 g1 p0 p1 q : ℝ) : ℝ :=
  g0 * g1 * (1 - q) * (p1 - p0) /
    (Real.sqrt ((1 - p0) * g0 + (1 - p1) * g1) + Real.sqrt ((1 - q) * (g0 + g1))) ^ 2

/-- Exact single-coordinate pairwise function `F_swap(N0, D11)` at `w = 1`. -/
noncomputable def FN0D11 (g0 g1 p0 q : ℝ) : ℝ :=
  g0 * g1 * (q - p0) / (Real.sqrt (g1 + (1 - p0) * g0) + Real.sqrt (g1 + (1 - q) * g0)) ^ 2

/-- Exact single-coordinate pairwise function `F_swap(D10, N1)` at `w = 1`. -/
noncomputable def FD10N1 (g0 g1 p1 q : ℝ) : ℝ :=
  g0 * g1 * (p1 - q) / (Real.sqrt (g0 + (1 - p1) * g1) + Real.sqrt (g0 + (1 - q) * g1)) ^ 2

/-- Universal two-coordinate bound: `max(Ftwo1, Ftwo2) ≥ 2H (√(1+s) - 1)/(√(1+s) + 1)`
for all `0 < p0 < p1 < 1` and all `q ∈ (0, 1)`, with equality at `q = p1 / (1 + s)`. -/
theorem subcase2b_y_to_x_two_coord_lb (g0 g1 p0 p1 q : ℝ)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hp0 : 0 < p0) (hs : 0 < p1 - p0) (hp1 : p1 < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let H := g0 * g1 / (g0 + g1)
    let s := p1 - p0
    2 * H * s / (Real.sqrt (1 + s) + 1) ^ 2 ≤ max (Ftwo1 g0 g1 p0 p1 q) (Ftwo2 g0 g1 p0 p1 q) := by
  dsimp only
  set H := g0 * g1 / (g0 + g1)
  set s := p1 - p0
  have hH : 0 < H := by positivity
  have h1s : 0 < 1 + s := by linarith
  have h1p0 : 0 < 1 - p0 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hp1_pos : 0 < p1 := by linarith
  by_cases hcmp : q * (1 + s) ≤ p1
  · refine le_trans ?_ (le_max_left _ _)
    unfold Ftwo1
    have hrat : (1 - p0) / (1 - q) ≤ 1 + s := by
      rw [div_le_iff₀ h1q]; nlinarith
    have hsqrt : Real.sqrt (1 - p0) / Real.sqrt (1 - q) ≤ Real.sqrt (1 + s) := by
      rw [← Real.sqrt_div h1p0.le]; exact Real.sqrt_le_sqrt hrat
    have hden : Real.sqrt (1 - p0) + Real.sqrt (1 - q) ≤
        (Real.sqrt (1 + s) + 1) * Real.sqrt (1 - q) := by
      have hsq_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q
      have := (div_le_iff₀ hsq_pos).mp hsqrt
      linarith
    have hden2 : (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2 ≤
        (Real.sqrt (1 + s) + 1) ^ 2 * (1 - q) := by
      have h1 : 0 ≤ Real.sqrt (1 - p0) + Real.sqrt (1 - q) := by positivity
      calc (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2
          ≤ ((Real.sqrt (1 + s) + 1) * Real.sqrt (1 - q)) ^ 2 := by nlinarith
        _ = (Real.sqrt (1 + s) + 1) ^ 2 * Real.sqrt (1 - q) ^ 2 := by ring
        _ = (Real.sqrt (1 + s) + 1) ^ 2 * (1 - q) := by rw [Real.sq_sqrt h1q.le]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hH hs]
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hcmp
    unfold Ftwo2
    have hrat : p1 / q ≤ 1 + s := by
      rw [div_le_iff₀ hq0]; linarith
    have hsqrt : Real.sqrt p1 / Real.sqrt q ≤ Real.sqrt (1 + s) := by
      rw [← Real.sqrt_div hp1_pos.le]; exact Real.sqrt_le_sqrt hrat
    have hden : Real.sqrt p1 + Real.sqrt q ≤ (Real.sqrt (1 + s) + 1) * Real.sqrt q := by
      have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
      have := (div_le_iff₀ hsq_pos).mp hsqrt
      linarith
    have hden2 : (Real.sqrt p1 + Real.sqrt q) ^ 2 ≤ (Real.sqrt (1 + s) + 1) ^ 2 * q := by
      have h1 : 0 ≤ Real.sqrt p1 + Real.sqrt q := by positivity
      calc (Real.sqrt p1 + Real.sqrt q) ^ 2
          ≤ ((Real.sqrt (1 + s) + 1) * Real.sqrt q) ^ 2 := by nlinarith
        _ = (Real.sqrt (1 + s) + 1) ^ 2 * Real.sqrt q ^ 2 := by ring
        _ = (Real.sqrt (1 + s) + 1) ^ 2 * q := by rw [Real.sq_sqrt hq0.le]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hH hs]

/-- Unconditional validity of the 3-profile mixture `τ_t` (`{I0, I1, D10}`) for EVERY `q ∈ (0, 1)`
(no restriction `p0 ≤ q ≤ p1` required!): attains `Ftwo1(g0, g1, p0, p1, q)`. -/
theorem subcase2b_y_to_x_tau_lb (g0 g1 p0 p1 q : ℝ)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hs : 0 < p1 - p0) (hp1 : p1 < 1) (hq1 : q < 1) :
    let H := g0 * g1 / (g0 + g1)
    let r := Real.sqrt ((1 - q) / (1 - p0))
    let t := (1 - p1 + r * (1 - p0)) / ((1 + r) * (1 - p0))
    (1 - p1) / (1 - p0) < t ∧ t < 1 ∧
    let A := H * ((1 - p0) * t - (1 - p1))
    let B := H * (1 - q) * (1 - t)
    0 < A ∧ 0 < B ∧ 2 * (A * B / (A + B)) = Ftwo1 g0 g1 p0 p1 q := by
  dsimp only
  have h1p0 : 0 < 1 - p0 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hH : 0 < g0 * g1 / (g0 + g1) := by positivity
  set sA := Real.sqrt (1 - p0)
  set sB := Real.sqrt (1 - q)
  have hsA : 0 < sA := Real.sqrt_pos.mpr h1p0
  have hsB : 0 < sB := Real.sqrt_pos.mpr h1q
  have hr_eq : Real.sqrt ((1 - q) / (1 - p0)) = sB / sA := Real.sqrt_div h1q.le (1 - p0)
  set r := Real.sqrt ((1 - q) / (1 - p0))
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hden_pos : 0 < (1 + r) * (1 - p0) := by positivity
  have hden_ne : (1 + r) * (1 - p0) ≠ 0 := hden_pos.ne'
  set t := (1 - p1 + r * (1 - p0)) / ((1 + r) * (1 - p0))
  have ht_lo : (1 - p1) / (1 - p0) < t := by
    dsimp only [t]
    rw [div_lt_div_iff₀ h1p0 hden_pos]
    nlinarith [mul_pos hr_pos (mul_pos hs h1p0)]
  have ht_hi : t < 1 := by
    dsimp only [t]
    rw [div_lt_one hden_pos]
    nlinarith
  have hA_eq : (1 - p0) * t - (1 - p1) = r * (p1 - p0) / (1 + r) := by
    dsimp only [t]; field_simp [hden_ne, h1p0.ne']; ring
  have hB_eq : (1 - q) * (1 - t) = (1 - q) * (p1 - p0) / ((1 + r) * (1 - p0)) := by
    dsimp only [t]; field_simp [hden_ne, h1p0.ne']; ring
  have hA_pos : 0 < g0 * g1 / (g0 + g1) * ((1 - p0) * t - (1 - p1)) := by
    rw [hA_eq]; positivity
  have hB_pos : 0 < g0 * g1 / (g0 + g1) * (1 - q) * (1 - t) := by
    have : g0 * g1 / (g0 + g1) * (1 - q) * (1 - t) =
        g0 * g1 / (g0 + g1) * ((1 - q) * (1 - t)) := by ring
    rw [this, hB_eq]; positivity
  refine ⟨ht_lo, ht_hi, hA_pos, hB_pos, ?_⟩
  unfold Ftwo1
  have hmul : g0 * g1 / (g0 + g1) * (1 - q) * (1 - t) =
      g0 * g1 / (g0 + g1) * ((1 - q) * (1 - t)) := by ring
  rw [hmul, hA_eq, hB_eq, hr_eq]
  have hsA2 : sA ^ 2 = 1 - p0 := Real.sq_sqrt h1p0.le
  have hsB2 : sB ^ 2 = 1 - q := Real.sq_sqrt h1q.le
  change 2 * (g0 * g1 / (g0 + g1) * (sB / sA * (p1 - p0) / (1 + sB / sA)) *
      (g0 * g1 / (g0 + g1) * ((1 - q) * (p1 - p0) / ((1 + sB / sA) * (1 - p0)))) /
      (g0 * g1 / (g0 + g1) * (sB / sA * (p1 - p0) / (1 + sB / sA)) +
       g0 * g1 / (g0 + g1) * ((1 - q) * (p1 - p0) / ((1 + sB / sA) * (1 - p0))))) =
      2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * (1 - q) / (sA + sB) ^ 2
  rw [← hsA2, ← hsB2]
  have hg_ne : g0 + g1 ≠ 0 := by linarith
  have hs_ne : p1 - p0 ≠ 0 := hs.ne'
  have hsA_ne : sA ≠ 0 := hsA.ne'
  have hsB_ne : sB ≠ 0 := hsB.ne'
  have hsum_ne : sA + sB ≠ 0 := by linarith
  field_simp [hg_ne, hs_ne, hsA_ne, hsB_ne, hsum_ne]

/-- The 8 profiles of `Q_{Y → X}` indexed by `Fin 8`, returning `(b0, b1, d)` where
`a0 = b0 - d` and `a1 = b1 + d`:
0: `I0`, 1: `N0`, 2: `I1`, 3: `N1`, 4: `D00`, 5: `D01`, 6: `D10`, 7: `D11`. -/
def yxProfile (g0 g1 p0 p1 q : ℝ) : Fin 8 → ℝ × ℝ × ℝ
  | 0 => (-(1 - q) * g0, -q * g0, (q - p0) * g0)
  | 1 => (-q * g0, -(1 - q) * g0, -(q - p0) * g0)
  | 2 => ((1 - q) * g1, q * g1, (p1 - q) * g1)
  | 3 => (q * g1, (1 - q) * g1, -(p1 - q) * g1)
  | 4 => (-g0, 0, 0)
  | 5 => (g1, 0, 0)
  | 6 => (0, -g0, 0)
  | 7 => (0, g1, 0)

/-- Elementary `α`-maximization lemma: for `A, B > 0` and `α ∈ (0, 1)`,
`α(1 - α) / ((1 - α) A + α B) ≤ 1 / (√A + √B)^2`. -/
theorem alpha_quad_max (A B α : ℝ) (hA : 0 < A) (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1) :
    α * (1 - α) / ((1 - α) * A + α * B) ≤ 1 / (Real.sqrt A + Real.sqrt B) ^ 2 := by
  have hden : 0 < (1 - α) * A + α * B := by nlinarith
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  rw [div_le_div_iff₀ hden (sq_pos_of_pos (by linarith))]
  have hsq : ((1 - α) * A + α * B) - α * (1 - α) * (Real.sqrt A + Real.sqrt B) ^ 2 =
      ((1 - α) * Real.sqrt A - α * Real.sqrt B) ^ 2 := by
    have h1 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
    have h2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
    nlinarith [h1, h2]
  nlinarith [sq_nonneg ((1 - α) * Real.sqrt A - α * Real.sqrt B)]

/-- Helper for Breakthrough 1A: 8-profile check using abstract `(K, M, c0, c1, θ0, θ1)`
to keep elaboration instantaneous. -/
lemma subcase2b_y_to_x_dual_regime1_profiles (g0 g1 p0 p1 q α K M c0 c1 θ0 θ1 : ℝ)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hpq : p0 ≤ q) (hqp : q ≤ p1)
    (hq0 : 0 < q) (h1q : 0 < 1 - q) (hα0 : 0 < α) (hα1 : α < 1)
    (hK0 : 0 ≤ K) (hM0 : 0 ≤ M)
    (hc1_def : c1 = M / g0)
    (hc0_def : c0 = 2 * α * (1 - α) * K / (1 + α * K) - c1)
    (hθ0_def : θ0 = 1 - α - c0) (hθ1_def : θ1 = 1 - α - c1)
    (hsum_th : θ0 + θ1 = 2 * (1 - α) / (1 + α * K))
    (hc0_g1 : c0 * g1 ≤ M)
    (hKq : K * (1 - q) = q - p0)
    (hMg1 : 2 * α * (1 - α) * (p1 - p0) * g1 / (1 + α * K) = M * (g0 + g1) / g0) :
    ∀ k : Fin 8,
      let (b0, b1, d) := yxProfile g0 g1 p0 p1 q k
      θ0 * (α * (d - b0)) + (1 - θ0) * ((1 - α) * b0) +
      θ1 * (α * (d + b1)) + (1 - θ1) * ((1 - α) * (-b1)) ≤ M := by
  have hc1_ge : 0 ≤ c1 := by rw [hc1_def]; positivity
  have hlin_id : ∀ b0 b1 d : ℝ,
      θ0 * (α * (d - b0)) + (1 - θ0) * ((1 - α) * b0) +
      θ1 * (α * (d + b1)) + (1 - θ1) * ((1 - α) * (-b1)) =
      (θ0 + θ1) * α * d + c0 * b0 - c1 * b1 := by
    intro b0 b1 d; rw [hθ0_def, hθ1_def]; ring
  intro k
  fin_cases k <;> simp only [yxProfile] <;> rw [hlin_id]
  · -- k = 0: I0
    rw [hsum_th, hc0_def, hc1_def]
    have h0 : 2 * (1 - α) / (1 + α * K) * α * ((q - p0) * g0) +
        (2 * α * (1 - α) * K / (1 + α * K) - M / g0) * (-(1 - q) * g0) - M / g0 * (-q * g0) =
        2 * α * (1 - α) * ((q - p0) - K * (1 - q)) * g0 / (1 + α * K) + M := by
      field_simp [hg0.ne']; ring
    rw [h0, hKq]; ring_nf; linarith
  · -- k = 1: N0
    have hd_le : (θ0 + θ1) * α * (-(q - p0) * g0) ≤ 0 := by
      rw [hsum_th]; have : 0 ≤ q - p0 := by linarith
      have hpos : 0 ≤ 2 * (1 - α) / (1 + α * K) * α * ((q - p0) * g0) := by positivity
      linarith
    have hid : M - (c0 * (-q * g0) - c1 * (-(1 - q) * g0)) =
        q * g0 * (2 * α * (1 - α) * K / (1 + α * K)) := by
      rw [hc0_def, hc1_def]; field_simp [hg0.ne']; ring
    have hnn : 0 ≤ q * g0 * (2 * α * (1 - α) * K / (1 + α * K)) := by positivity
    linarith
  · -- k = 2: I1
    rw [hsum_th, hc0_def, hc1_def]
    have h2 : 2 * (1 - α) / (1 + α * K) * α * ((p1 - q) * g1) +
        (2 * α * (1 - α) * K / (1 + α * K) - M / g0) * ((1 - q) * g1) - M / g0 * (q * g1) =
        2 * α * (1 - α) * ((p1 - q) + K * (1 - q)) * g1 / (1 + α * K) - M * g1 / g0 := by
      field_simp [hg0.ne']; ring
    rw [h2, hKq]
    have hsum_s : p1 - q + (q - p0) = p1 - p0 := by ring
    rw [hsum_s, hMg1]; field_simp [hg0.ne']; ring_nf; linarith
  · -- k = 3: N1
    have hd_le : (θ0 + θ1) * α * (-(p1 - q) * g1) ≤ 0 := by
      rw [hsum_th]; have : 0 ≤ p1 - q := by linarith
      have hpos : 0 ≤ 2 * (1 - α) / (1 + α * K) * α * ((p1 - q) * g1) := by positivity
      linarith
    have h1 : c0 * (q * g1) = q * (c0 * g1) := by ring
    have h2 : 0 ≤ c1 * ((1 - q) * g1) := by positivity
    nlinarith
  · -- k = 4: D00
    have hid : M - ((θ0 + θ1) * α * 0 + c0 * (-g0) - c1 * 0) =
        g0 * (2 * α * (1 - α) * K / (1 + α * K)) := by
      rw [hc0_def, hc1_def]; field_simp [hg0.ne']; ring
    have hnn : 0 ≤ g0 * (2 * α * (1 - α) * K / (1 + α * K)) := by positivity
    linarith
  · -- k = 5: D01
    linarith
  · -- k = 6: D10
    have h6 : (θ0 + θ1) * α * 0 + c0 * 0 - c1 * (-g0) = M := by
      rw [hc1_def]; field_simp [hg0.ne']; ring
    linarith
  · -- k = 7: D11
    have hnn : 0 ≤ c1 * g1 := mul_nonneg hc1_ge hg1.le
    linarith

/-- **Breakthrough 1A (Unconditional 8-profile dual certificate for `q(1 + s) ≤ p1`):**
For EVERY `g0 ≥ g1 > 0`, EVERY `0 < p0 ≤ q ≤ p1 < 1` with `q(1 + s) ≤ p1`, and EVERY
`α ∈ (0, 1)`, there exist dual weights `θ0, θ1 ∈ (0, 1)` bounding the 2-coordinate linear
functional on ALL 8 profiles of `Q_{Y → X}` by `M1(α) ≤ Ftwo1(g0, g1, p0, p1, q)`. -/
theorem subcase2b_y_to_x_dual_regime1 (g0 g1 p0 p1 q α : ℝ)
    (hg1 : 0 < g1) (hg : g1 ≤ g0)
    (hp0 : 0 < p0) (hpq : p0 ≤ q) (hqp : q ≤ p1) (hp1 : p1 < 1)
    (hs : 0 < p1 - p0) (hreg : q * (1 + (p1 - p0)) ≤ p1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ θ0 θ1 M : ℝ, 0 ≤ θ0 ∧ θ0 ≤ 1 ∧ 0 ≤ θ1 ∧ θ1 ≤ 1 ∧
      M ≤ Ftwo1 g0 g1 p0 p1 q ∧
      ∀ k : Fin 8,
        let (b0, b1, d) := yxProfile g0 g1 p0 p1 q k
        θ0 * (α * (d - b0)) + (1 - θ0) * ((1 - α) * b0) +
        θ1 * (α * (d + b1)) + (1 - θ1) * ((1 - α) * (-b1)) ≤ M := by
  set s := p1 - p0
  set H := g0 * g1 / (g0 + g1)
  have hg0 : 0 < g0 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h1p0 : 0 < 1 - p0 := by linarith
  have hH : 0 < H := by positivity
  set K := (q - p0) / (1 - q)
  have hK0 : 0 ≤ K := div_nonneg (by linarith) h1q.le
  have hKs : K ≤ s := by rw [div_le_iff₀ h1q]; nlinarith
  have hK1 : K < 1 := by linarith
  have h1aK : 0 < 1 + α * K := by nlinarith
  set M := 2 * H * s * α * (1 - α) / (1 + α * K)
  have hM0 : 0 ≤ M := by positivity
  set c1 := M / g0
  set c0 := 2 * α * (1 - α) * K / (1 + α * K) - c1
  set θ0 := 1 - α - c0
  set θ1 := 1 - α - c1
  have h2Hs_g0 : 2 * H * s / g0 ≤ s := by
    have : 2 * H * s / g0 = 2 * g1 / (g0 + g1) * s := by
      dsimp only [H]; field_simp [hg0.ne', (show g0 + g1 ≠ 0 by linarith)]
    rw [this]
    have hfrac : 2 * g1 / (g0 + g1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hc1_le : c1 ≤ 1 - α := by
    dsimp only [c1, M]
    have h1 : 2 * H * s * α * (1 - α) / (1 + α * K) / g0 =
        (2 * H * s / g0) * (α / (1 + α * K)) * (1 - α) := by ring
    rw [h1]
    have h2 : α / (1 + α * K) ≤ 1 := by rw [div_le_one h1aK]; nlinarith
    have h2Hs_pos : 0 ≤ 2 * H * s / g0 := by positivity
    have ha_pos : 0 ≤ α / (1 + α * K) := by positivity
    have h3 : (2 * H * s / g0) * (α / (1 + α * K)) ≤ 1 := by nlinarith
    nlinarith
  have hc1_ge : 0 ≤ c1 := by positivity
  have hc0_le : c0 ≤ 1 - α := by
    dsimp only [c0]
    have h2aK : 2 * α * K / (1 + α * K) ≤ 1 := by
      rw [div_le_one h1aK]; nlinarith
    have : 2 * α * (1 - α) * K / (1 + α * K) ≤ 1 - α := by
      have eq1 : 2 * α * (1 - α) * K / (1 + α * K) = (2 * α * K / (1 + α * K)) * (1 - α) := by ring
      rw [eq1]; nlinarith
    linarith
  have hc0_ge : -α ≤ c0 := by
    dsimp only [c0, c1, M]
    have hterm : 0 ≤ 2 * α * (1 - α) * K / (1 + α * K) := by positivity
    have h1 : 2 * H * s * α * (1 - α) / (1 + α * K) / g0 =
        (2 * H * s / g0) * ((1 - α) / (1 + α * K)) * α := by ring
    have h2 : (1 - α) / (1 + α * K) ≤ 1 := by rw [div_le_one h1aK]; nlinarith
    have h2Hs_pos : 0 ≤ 2 * H * s / g0 := by positivity
    have h1a_pos : 0 ≤ (1 - α) / (1 + α * K) := by positivity
    have hprod : (2 * H * s / g0) * ((1 - α) / (1 + α * K)) ≤ 1 := by nlinarith
    have h3 : 2 * H * s * α * (1 - α) / (1 + α * K) / g0 ≤ α := by rw [h1]; nlinarith
    linarith
  refine ⟨θ0, θ1, M, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · -- Prove M ≤ Ftwo1
    unfold Ftwo1
    have hrewrite : M = 2 * H * s * (1 - q) *
        (α * (1 - α) / ((1 - α) * (1 - q) + α * (1 - p0))) := by
      have hden_eq : (1 - α) * (1 - q) + α * (1 - p0) = (1 - q) * (1 + α * K) := by
        dsimp only [K]; field_simp [h1q.ne']; ring
      rw [hden_eq]
      dsimp only [M]
      field_simp [h1q.ne', h1aK.ne']
    rw [hrewrite]
    have hbound := alpha_quad_max (1 - q) (1 - p0) α h1q h1p0 hα0 hα1
    have hcomm : Real.sqrt (1 - q) + Real.sqrt (1 - p0) = Real.sqrt (1 - p0) + Real.sqrt (1 - q) := add_comm _ _
    rw [hcomm] at hbound
    calc 2 * H * s * (1 - q) * (α * (1 - α) / ((1 - α) * (1 - q) + α * (1 - p0)))
        ≤ 2 * H * s * (1 - q) * (1 / (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2) := by
          gcongr
      _ = 2 * H * s * (1 - q) / (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2 := by ring
  · -- Verify all 8 profiles!
    have hsum_th : θ0 + θ1 = 2 * (1 - α) / (1 + α * K) := by
      dsimp only [θ0, θ1, c0]
      field_simp [h1aK.ne']; ring
    have hc0_g1 : c0 * g1 ≤ M := by
      have hdiff : M - c0 * g1 =
          2 * g1 * α * (1 - α) * (p1 - q * (1 + s)) / ((1 - q) * (1 + α * K)) := by
        dsimp only [c0, c1, M, H, K]
        field_simp [hg0.ne', (show g0 + g1 ≠ 0 by linarith), h1q.ne', h1aK.ne']
        ring
      have hnn : 0 ≤ 2 * g1 * α * (1 - α) * (p1 - q * (1 + s)) / ((1 - q) * (1 + α * K)) := by
        apply div_nonneg
        · nlinarith [mul_pos hg1 (mul_pos hα0 (show 0 < 1 - α by linarith))]
        · positivity
      linarith
    have hKq : K * (1 - q) = q - p0 := by dsimp only [K]; field_simp [h1q.ne']
    have hMg1 : 2 * α * (1 - α) * s * g1 / (1 + α * K) = M * (g0 + g1) / g0 := by
      dsimp only [M, H]; field_simp [hg0.ne', (show g0 + g1 ≠ 0 by linarith), h1aK.ne']
    exact subcase2b_y_to_x_dual_regime1_profiles g0 g1 p0 p1 q α K M c0 c1 θ0 θ1
      hg0 hg1 hpq hqp (by linarith) h1q hα0 hα1 hK0 hM0 rfl rfl rfl rfl
      hsum_th hc0_g1 hKq hMg1

/-- Helper for Breakthrough 1B (HI interval): `θ0 = 0, φ0 ≥ 1, θ1 ∈ [0,1], φ1 = 1 - θ1`. -/
lemma subcase2b_y_to_x_dual_regime2_hi (g0 g1 p0 p1 q α : ℝ)
    (hg1 : 0 < g1) (hg : g1 ≤ g0)
    (hp0 : 0 < p0) (hpq : p0 ≤ q) (hqp : q ≤ p1) (hp1 : p1 < 1)
    (hs : 0 < p1 - p0) (hreg : p1 ≤ q * (1 + (p1 - p0)))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hhi_num : (g0 + g1) * (q + α * (p1 - q)) ≤ 2 * α * g0 * q * (p1 - p0)) :
    ∃ θ0 φ0 θ1 φ1 M : ℝ,
      0 ≤ θ0 ∧ 0 ≤ φ0 ∧ 1 ≤ θ0 + φ0 ∧
      0 ≤ θ1 ∧ 0 ≤ φ1 ∧ 1 ≤ θ1 + φ1 ∧
      M ≤ FI0I1 g0 g1 p0 p1 q ∧
      ∀ k : Fin 8,
        let (b0, b1, d) := yxProfile g0 g1 p0 p1 q k
        θ0 * (α * (d - b0)) + φ0 * ((1 - α) * b0) +
        θ1 * (α * (d + b1)) + φ1 * ((1 - α) * (-b1)) ≤ M := by
  have hg0 : 0 < g0 := by linarith
  have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hp1_pos : 0 < p1 := by linarith
  have hgsum : 0 < g0 + g1 := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hB1 : 0 < p1 - q * (p1 - p0) := by
    have : p1 - q * (p1 - p0) = p1 * (1 - q) + q * p0 := by ring
    nlinarith
  have hB_pos : 0 < g0 * (p1 - q * (p1 - p0)) + g1 * p1 := by positivity
  have hA_pos : 0 < q * (g0 + g1) := by positivity
  set Dhi := (1 - α) * (q * (g0 + g1)) + α * (g0 * (p1 - q * (p1 - p0)) + g1 * p1)
  have hDhi : 0 < Dhi := by positivity
  have hDhi_ne : Dhi ≠ 0 := hDhi.ne'
  set Mhi := α * (1 - α) * g0 * g1 * q * (p1 - p0) / Dhi
  set φ0 := Mhi / ((1 - α) * g1)
  set θ1 := (1 - α) * q * (g0 + g1) / Dhi
  set φ1 := α * (g0 * (p1 - q * (p1 - p0)) + g1 * p1) / Dhi
  have hφ0_eq : φ0 = α * g0 * q * (p1 - p0) / Dhi := by
    dsimp only [φ0, Mhi]; field_simp [h1α.ne', hg1.ne', hDhi_ne]
  have hφ0_ge1 : 1 ≤ φ0 := by
    rw [hφ0_eq, one_le_div hDhi]
    dsimp only [Dhi]; linarith
  have hθ1_0 : 0 ≤ θ1 := by positivity
  have hφ1_0 : 0 ≤ φ1 := by positivity
  have hsum1 : θ1 + φ1 = 1 := by
    dsimp only [θ1, φ1]
    rw [← add_div, div_eq_one_iff_eq hDhi_ne]
    dsimp only [Dhi]; ring
  have hMhi_le : Mhi ≤ FI0I1 g0 g1 p0 p1 q := by
    unfold FI0I1
    have h1 : Mhi = g0 * g1 * q * (p1 - p0) *
        (α * (1 - α) / ((1 - α) * (q * (g0 + g1)) + α * (g0 * (p1 - q * (p1 - p0)) + g1 * p1))) := by
      dsimp only [Mhi, Dhi]; ring
    rw [h1]
    have h2 := alpha_quad_max (q * (g0 + g1)) (g0 * (p1 - q * (p1 - p0)) + g1 * p1) α hA_pos hB_pos hα0 hα1
    have hB_gt : p0 * g0 + p1 * g1 ≤ g0 * (p1 - q * (p1 - p0)) + g1 * p1 := by
      have : (g0 * (p1 - q * (p1 - p0)) + g1 * p1) - (p0 * g0 + p1 * g1) = g0 * (p1 - p0) * (1 - q) := by ring
      have hnn : 0 ≤ g0 * (p1 - p0) * (1 - q) := by positivity
      linarith
    have hsqrt_le : Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1)) ≤
        Real.sqrt (q * (g0 + g1)) + Real.sqrt (g0 * (p1 - q * (p1 - p0)) + g1 * p1) := by
      linarith [Real.sqrt_le_sqrt hB_gt]
    have hinv : 1 / (Real.sqrt (q * (g0 + g1)) + Real.sqrt (g0 * (p1 - q * (p1 - p0)) + g1 * p1)) ^ 2 ≤
        1 / (Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1))) ^ 2 := by
      have hpos1 : 0 < Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1)) := by positivity
      exact one_div_le_one_div_of_le (sq_pos_of_pos hpos1) (pow_le_pow_left₀ hpos1.le hsqrt_le 2)
    calc g0 * g1 * q * (p1 - p0) * (α * (1 - α) / ((1 - α) * (q * (g0 + g1)) + α * (g0 * (p1 - q * (p1 - p0)) + g1 * p1)))
        ≤ g0 * g1 * q * (p1 - p0) * (1 / (Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1))) ^ 2) := by
          exact mul_le_mul_of_nonneg_left (le_trans h2 hinv) (by positivity)
      _ = g0 * g1 * q * (p1 - p0) / (Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1))) ^ 2 := by ring
  refine ⟨0, φ0, θ1, φ1, Mhi, le_rfl, by linarith, by linarith, hθ1_0, hφ1_0, by linarith, hMhi_le, ?_⟩
  have hlin : ∀ b0 b1 d : ℝ,
      0 * (α * (d - b0)) + φ0 * ((1 - α) * b0) + θ1 * (α * (d + b1)) + φ1 * ((1 - α) * (-b1)) =
      (α * (1 - α) * (g0 * q * (p1 - p0) * b0 + q * (g0 + g1) * (d + b1) -
        (g0 * (p1 - q * (p1 - p0)) + g1 * p1) * b1)) / Dhi := by
    intro b0 b1 d; rw [hφ0_eq]; dsimp only [θ1, φ1]; ring
  intro k
  fin_cases k <;> simp only [yxProfile] <;> rw [hlin] <;>
    dsimp only [Mhi] <;> rw [div_le_div_iff_of_pos_right hDhi]
  · linarith [show α * (1 - α) * (g0 * q * (p1 - p0) * (-(1 - q) * g0) +
      q * (g0 + g1) * ((q - p0) * g0 + -q * g0) - (g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (-q * g0)) =
      α * (1 - α) * g0 * g1 * q * (p1 - p0) by ring]
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * (g0 * q * (p1 - p0) * (-q * g0) +
          q * (g0 + g1) * (-(q - p0) * g0 + -(1 - q) * g0) -
          (g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (-(1 - q) * g0)) =
        α * (1 - α) * g0 * (g0 + g1) * (q * (1 + 2 * (p1 - p0)) - p1) := by ring
    have hnn : 0 ≤ α * (1 - α) * g0 * (g0 + g1) * (q * (1 + 2 * (p1 - p0)) - p1) := by
      have : 0 ≤ q * (1 + 2 * (p1 - p0)) - p1 := by nlinarith
      positivity
    linarith
  · linarith [show α * (1 - α) * (g0 * q * (p1 - p0) * ((1 - q) * g1) +
      q * (g0 + g1) * ((p1 - q) * g1 + q * g1) - (g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (q * g1)) =
      α * (1 - α) * g0 * g1 * q * (p1 - p0) by ring]
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * (g0 * q * (p1 - p0) * (q * g1) +
          q * (g0 + g1) * (-(p1 - q) * g1 + (1 - q) * g1) -
          (g0 * (p1 - q * (p1 - p0)) + g1 * p1) * ((1 - q) * g1)) =
        α * (1 - α) * g1 * (g0 + g1) * (p1 - q) := by ring
    have hnn : 0 ≤ α * (1 - α) * g1 * (g0 + g1) * (p1 - q) := by
      have : 0 ≤ p1 - q := by linarith
      positivity
    linarith
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * (g0 * q * (p1 - p0) * -g0 + q * (g0 + g1) * (0 + 0) -
          (g0 * (p1 - q * (p1 - p0)) + g1 * p1) * 0) =
        α * (1 - α) * g0 * q * (g0 + g1) * (p1 - p0) := by ring
    have hnn : 0 ≤ α * (1 - α) * g0 * q * (g0 + g1) * (p1 - p0) := by positivity
    linarith
  · linarith [show α * (1 - α) * (g0 * q * (p1 - p0) * g1 + q * (g0 + g1) * (0 + 0) -
      (g0 * (p1 - q * (p1 - p0)) + g1 * p1) * 0) = α * (1 - α) * g0 * g1 * q * (p1 - p0) by ring]
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * (g0 * q * (p1 - p0) * 0 + q * (g0 + g1) * (0 + -g0) -
          (g0 * (p1 - q * (p1 - p0)) + g1 * p1) * -g0) =
        α * (1 - α) * g0 * (g0 + g1) * (q * (1 + (p1 - p0)) - p1) := by ring
    have hnn : 0 ≤ α * (1 - α) * g0 * (g0 + g1) * (q * (1 + (p1 - p0)) - p1) := by
      have : 0 ≤ q * (1 + (p1 - p0)) - p1 := by linarith
      positivity
    linarith
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * (g0 * q * (p1 - p0) * 0 + q * (g0 + g1) * (0 + g1) -
          (g0 * (p1 - q * (p1 - p0)) + g1 * p1) * g1) =
        α * (1 - α) * g1 * (g0 + g1) * (p1 - q) := by ring
    have hnn : 0 ≤ α * (1 - α) * g1 * (g0 + g1) * (p1 - q) := by
      have : 0 ≤ p1 - q := by linarith
      positivity
    linarith

/-- Helper for Breakthrough 1B (LO interval): `φ1 = 0, θ1 ≥ 1, θ0 ∈ [0,1], φ0 = 1 - θ0`. -/
lemma subcase2b_y_to_x_dual_regime2_lo (g0 g1 p0 p1 q α : ℝ)
    (hg1 : 0 < g1) (hg : g1 ≤ g0)
    (hp0 : 0 < p0) (hpq : p0 ≤ q) (hqp : q ≤ p1) (hp1 : p1 < 1)
    (hs : 0 < p1 - p0) (hreg : p1 ≤ q * (1 + (p1 - p0)))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hlo_num : (g0 + g1) * (q + α * (p1 - q)) ≤ 2 * (1 - α) * (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q))) :
    ∃ θ0 φ0 θ1 φ1 M : ℝ,
      0 ≤ θ0 ∧ 0 ≤ φ0 ∧ 1 ≤ θ0 + φ0 ∧
      0 ≤ θ1 ∧ 0 ≤ φ1 ∧ 1 ≤ θ1 + φ1 ∧
      M ≤ FI0I1 g0 g1 p0 p1 q ∧
      ∀ k : Fin 8,
        let (b0, b1, d) := yxProfile g0 g1 p0 p1 q k
        θ0 * (α * (d - b0)) + φ0 * ((1 - α) * b0) +
        θ1 * (α * (d + b1)) + φ1 * ((1 - α) * (-b1)) ≤ M := by
  have hg0 : 0 < g0 := by linarith
  have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hp1_pos : 0 < p1 := by linarith
  have hgsum : 0 < g0 + g1 := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hA1 : 0 < p1 - q * (p1 - p0) := by
    have : p1 - q * (p1 - p0) = p1 * (1 - q) + q * p0 := by ring
    nlinarith
  have hA_pos : 0 < g0 * (p1 - q * (p1 - p0)) + g1 * p1 := by positivity
  have hB_pos : 0 < p1 * (g0 + g1) := by positivity
  set Dlo := (1 - α) * (g0 * (p1 - q * (p1 - p0)) + g1 * p1) + α * (p1 * (g0 + g1))
  have hDlo : 0 < Dlo := by positivity
  have hDlo_ne : Dlo ≠ 0 := hDlo.ne'
  set Mlo := α * (1 - α) * g0 * g1 * q * (p1 - p0) / Dlo
  set θ0 := (1 - α) * (g0 * (p1 - q * (p1 - p0)) + g1 * p1) / Dlo
  set φ0 := α * (p1 * (g0 + g1)) / Dlo
  set θ1 := (Dlo + (2 * (1 - α) * (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) -
      (g0 + g1) * (q + α * (p1 - q)))) / Dlo
  have hθ0_0 : 0 ≤ θ0 := by positivity
  have hφ0_0 : 0 ≤ φ0 := by positivity
  have hsum0 : θ0 + φ0 = 1 := by
    dsimp only [θ0, φ0]
    rw [← add_div, div_eq_one_iff_eq hDlo_ne]
  have hθ1_ge1 : 1 ≤ θ1 := by
    dsimp only [θ1]; rw [one_le_div hDlo]; linarith
  have hMlo_le : Mlo ≤ FI0I1 g0 g1 p0 p1 q := by
    unfold FI0I1
    have h1 : Mlo = g0 * g1 * q * (p1 - p0) *
        (α * (1 - α) / ((1 - α) * (g0 * (p1 - q * (p1 - p0)) + g1 * p1) + α * (p1 * (g0 + g1)))) := by
      dsimp only [Mlo, Dlo]; ring
    rw [h1]
    have h2 := alpha_quad_max (g0 * (p1 - q * (p1 - p0)) + g1 * p1) (p1 * (g0 + g1)) α hA_pos hB_pos hα0 hα1
    have hA_gt : p0 * g0 + p1 * g1 ≤ g0 * (p1 - q * (p1 - p0)) + g1 * p1 := by
      have : (g0 * (p1 - q * (p1 - p0)) + g1 * p1) - (p0 * g0 + p1 * g1) = g0 * (p1 - p0) * (1 - q) := by ring
      have hnn : 0 ≤ g0 * (p1 - p0) * (1 - q) := by positivity
      linarith
    have hB_gt : q * (g0 + g1) ≤ p1 * (g0 + g1) := by nlinarith
    have hsqrt_le : Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1)) ≤
        Real.sqrt (g0 * (p1 - q * (p1 - p0)) + g1 * p1) + Real.sqrt (p1 * (g0 + g1)) :=
      add_le_add (Real.sqrt_le_sqrt hA_gt) (Real.sqrt_le_sqrt hB_gt)
    have hinv : 1 / (Real.sqrt (g0 * (p1 - q * (p1 - p0)) + g1 * p1) + Real.sqrt (p1 * (g0 + g1))) ^ 2 ≤
        1 / (Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1))) ^ 2 := by
      have hpos1 : 0 < Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1)) := by positivity
      exact one_div_le_one_div_of_le (sq_pos_of_pos hpos1) (pow_le_pow_left₀ hpos1.le hsqrt_le 2)
    calc g0 * g1 * q * (p1 - p0) * (α * (1 - α) / ((1 - α) * (g0 * (p1 - q * (p1 - p0)) + g1 * p1) + α * (p1 * (g0 + g1))))
        ≤ g0 * g1 * q * (p1 - p0) * (1 / (Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1))) ^ 2) := by
          exact mul_le_mul_of_nonneg_left (le_trans h2 hinv) (by positivity)
      _ = g0 * g1 * q * (p1 - p0) / (Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1))) ^ 2 := by ring
  refine ⟨θ0, φ0, θ1, 0, Mlo, hθ0_0, hφ0_0, by linarith, by linarith, le_rfl, by linarith, hMlo_le, ?_⟩
  have hθ1_simp : θ1 = (1 - α) * (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) / Dlo := by
    dsimp only [θ1, Dlo]; congr 1; ring
  have hlin : ∀ b0 b1 d : ℝ,
      θ0 * (α * (d - b0)) + φ0 * ((1 - α) * b0) + θ1 * (α * (d + b1)) + 0 * ((1 - α) * (-b1)) =
      (α * (1 - α) * ((g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (d - b0) +
        p1 * (g0 + g1) * b0 +
        (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) * (d + b1))) / Dlo := by
    intro b0 b1 d; rw [hθ1_simp]; dsimp only [θ0, φ0]; ring
  intro k
  fin_cases k <;> simp only [yxProfile] <;> rw [hlin] <;>
    dsimp only [Mlo] <;> rw [div_le_div_iff_of_pos_right hDlo]
  · linarith [show α * (1 - α) * ((g0 * (p1 - q * (p1 - p0)) + g1 * p1) * ((q - p0) * g0 - -(1 - q) * g0) +
      p1 * (g0 + g1) * (-(1 - q) * g0) +
      (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) * ((q - p0) * g0 + -q * g0)) =
      α * (1 - α) * g0 * g1 * q * (p1 - p0) by ring]
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * ((g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (-(q - p0) * g0 - -q * g0) +
          p1 * (g0 + g1) * (-q * g0) +
          (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) * (-(q - p0) * g0 + -(1 - q) * g0)) =
        α * (1 - α) * g0 * (g0 + g1) * (q * (1 + 2 * (p1 - p0)) - p1) := by ring
    have hnn : 0 ≤ α * (1 - α) * g0 * (g0 + g1) * (q * (1 + 2 * (p1 - p0)) - p1) := by
      have : 0 ≤ q * (1 + 2 * (p1 - p0)) - p1 := by nlinarith
      positivity
    linarith
  · linarith [show α * (1 - α) * ((g0 * (p1 - q * (p1 - p0)) + g1 * p1) * ((p1 - q) * g1 - (1 - q) * g1) +
      p1 * (g0 + g1) * ((1 - q) * g1) +
      (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) * ((p1 - q) * g1 + q * g1)) =
      α * (1 - α) * g0 * g1 * q * (p1 - p0) by ring]
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * ((g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (-(p1 - q) * g1 - q * g1) +
          p1 * (g0 + g1) * (q * g1) +
          (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) * (-(p1 - q) * g1 + (1 - q) * g1)) =
        α * (1 - α) * g1 * (g0 + g1) * (p1 - q) := by ring
    have hnn : 0 ≤ α * (1 - α) * g1 * (g0 + g1) * (p1 - q) := by
      have : 0 ≤ p1 - q := by linarith
      positivity
    linarith
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * ((g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (0 - -g0) +
          p1 * (g0 + g1) * -g0 +
          (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) * (0 + 0)) =
        α * (1 - α) * g0 * q * (g0 + g1) * (p1 - p0) := by ring
    have hnn : 0 ≤ α * (1 - α) * g0 * q * (g0 + g1) * (p1 - p0) := by positivity
    linarith
  · linarith [show α * (1 - α) * ((g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (0 - g1) +
      p1 * (g0 + g1) * g1 +
      (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) * (0 + 0)) =
      α * (1 - α) * g0 * g1 * q * (p1 - p0) by ring]
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * ((g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (0 - 0) +
          p1 * (g0 + g1) * 0 +
          (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) * (0 + -g0)) =
        α * (1 - α) * g0 * (g0 + g1) * (q * (1 + (p1 - p0)) - p1) := by ring
    have hnn : 0 ≤ α * (1 - α) * g0 * (g0 + g1) * (q * (1 + (p1 - p0)) - p1) := by
      have : 0 ≤ q * (1 + (p1 - p0)) - p1 := by linarith
      positivity
    linarith
  · have hid : α * (1 - α) * g0 * g1 * q * (p1 - p0) -
        α * (1 - α) * ((g0 * (p1 - q * (p1 - p0)) + g1 * p1) * (0 - 0) +
          p1 * (g0 + g1) * 0 +
          (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) * (0 + g1)) =
        α * (1 - α) * g1 * (g0 + g1) * (p1 - q) := by ring
    have hnn : 0 ≤ α * (1 - α) * g1 * (g0 + g1) * (p1 - q) := by
      have : 0 ≤ p1 - q := by linarith
      positivity
    linarith

/-- Helper for Breakthrough 1B (middle interval): `θ0, θ1 ∈ [0,1]`, bounding all 8 profiles by `Ftwo2`. -/
lemma subcase2b_y_to_x_dual_regime2_mid (g0 g1 p0 p1 q α : ℝ)
    (hg1 : 0 < g1) (hg : g1 ≤ g0)
    (hp0 : 0 < p0) (hpq : p0 ≤ q) (hqp : q ≤ p1) (hp1 : p1 < 1)
    (hs : 0 < p1 - p0) (hreg : p1 ≤ q * (1 + (p1 - p0)))
    (hα0 : 0 < α) (hα1 : α < 1)
    (hhi_le : 2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * α * (1 - α) / (1 + α * ((p1 - q) / q)) / g1 ≤ 1 - α)
    (hlo_le : -(2 * α * (1 - α) * ((p1 - q) / q) / (1 + α * ((p1 - q) / q)) -
      2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * α * (1 - α) / (1 + α * ((p1 - q) / q)) / g1) ≤ α) :
    ∃ θ0 φ0 θ1 φ1 M : ℝ,
      0 ≤ θ0 ∧ 0 ≤ φ0 ∧ 1 ≤ θ0 + φ0 ∧
      0 ≤ θ1 ∧ 0 ≤ φ1 ∧ 1 ≤ θ1 + φ1 ∧
      M ≤ Ftwo2 g0 g1 p0 p1 q ∧
      ∀ k : Fin 8,
        let (b0, b1, d) := yxProfile g0 g1 p0 p1 q k
        θ0 * (α * (d - b0)) + φ0 * ((1 - α) * b0) +
        θ1 * (α * (d + b1)) + φ1 * ((1 - α) * (-b1)) ≤ M := by
  set s := p1 - p0
  set H := g0 * g1 / (g0 + g1)
  have hg0 : 0 < g0 := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hp1_pos : 0 < p1 := by linarith
  have hgsum : 0 < g0 + g1 := by linarith
  have hH : 0 < H := by positivity
  set K2 := (p1 - q) / q
  have hK20 : 0 ≤ K2 := div_nonneg (by linarith) hq0.le
  have hK2s : K2 ≤ s := by rw [div_le_iff₀ hq0]; nlinarith
  have hK21 : K2 < 1 := by linarith
  have h1aK : 0 < 1 + α * K2 := by nlinarith
  set M2 := 2 * H * s * α * (1 - α) / (1 + α * K2)
  set c0 := M2 / g1
  set c1 := 2 * α * (1 - α) * K2 / (1 + α * K2) - c0
  set θ0 := 1 - α - c0
  set θ1 := 1 - α - c1
  have hc0_0 : 0 ≤ c0 := by positivity
  have hc1_le : c1 ≤ 1 - α := by
    dsimp only [c1]
    have h2aK : 2 * α * K2 / (1 + α * K2) ≤ 1 := by rw [div_le_one h1aK]; nlinarith
    have : 2 * α * (1 - α) * K2 / (1 + α * K2) ≤ 1 - α := by
      have eq1 : 2 * α * (1 - α) * K2 / (1 + α * K2) = (2 * α * K2 / (1 + α * K2)) * (1 - α) := by ring
      rw [eq1]; nlinarith
    linarith
  have hM2_le : M2 ≤ Ftwo2 g0 g1 p0 p1 q := by
    unfold Ftwo2
    have hrewrite : M2 = 2 * H * s * q * (α * (1 - α) / ((1 - α) * q + α * p1)) := by
      have hden_eq : (1 - α) * q + α * p1 = q * (1 + α * K2) := by
        dsimp only [K2]; field_simp [hq0.ne']; ring
      rw [hden_eq]; dsimp only [M2]; field_simp [hq0.ne', h1aK.ne']
    rw [hrewrite]
    have hbound := alpha_quad_max q p1 α hq0 hp1_pos hα0 hα1
    have hcomm : Real.sqrt q + Real.sqrt p1 = Real.sqrt p1 + Real.sqrt q := add_comm _ _
    rw [hcomm] at hbound
    calc 2 * H * s * q * (α * (1 - α) / ((1 - α) * q + α * p1))
        ≤ 2 * H * s * q * (1 / (Real.sqrt p1 + Real.sqrt q) ^ 2) := by gcongr
      _ = 2 * H * s * q / (Real.sqrt p1 + Real.sqrt q) ^ 2 := by ring
  have hsum_th : θ0 + θ1 = 2 * (1 - α) / (1 + α * K2) := by
    dsimp only [θ0, θ1, c1]; field_simp [h1aK.ne']; ring
  have hc1_g0 : c1 * g0 ≤ M2 := by
    have hdiff : M2 - c1 * g0 =
        2 * g0 * α * (1 - α) * (q * (1 + s) - p1) / (q * (1 + α * K2)) := by
      dsimp only [c1, c0, M2, H, K2]
      field_simp [hg1.ne', hgsum.ne', hq0.ne', h1aK.ne']; ring
    have hnn : 0 ≤ 2 * g0 * α * (1 - α) * (q * (1 + s) - p1) / (q * (1 + α * K2)) := by
      apply div_nonneg _ (by positivity)
      have : 0 ≤ q * (1 + s) - p1 := by linarith
      positivity
    linarith
  refine ⟨θ0, 1 - θ0, θ1, 1 - θ1, M2, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, hM2_le, ?_⟩
  intro k
  have hlin_id : ∀ b0 b1 d : ℝ,
      θ0 * (α * (d - b0)) + (1 - θ0) * ((1 - α) * b0) +
      θ1 * (α * (d + b1)) + (1 - θ1) * ((1 - α) * (-b1)) =
      (θ0 + θ1) * α * d + c0 * b0 - c1 * b1 := by
    intro b0 b1 d; dsimp only [θ0, θ1]; ring
  fin_cases k <;> simp only [yxProfile] <;> rw [hlin_id]
  · rw [hsum_th]; dsimp only [c1, c0, M2, H, K2]
    have : 2 * (1 - α) / (1 + α * ((p1 - q) / q)) * α * ((q - p0) * g0) +
        2 * (g0 * g1 / (g0 + g1)) * s * α * (1 - α) / (1 + α * ((p1 - q) / q)) / g1 * (-(1 - q) * g0) -
        (2 * α * (1 - α) * ((p1 - q) / q) / (1 + α * ((p1 - q) / q)) -
          2 * (g0 * g1 / (g0 + g1)) * s * α * (1 - α) / (1 + α * ((p1 - q) / q)) / g1) * (-q * g0) =
        2 * (g0 * g1 / (g0 + g1)) * s * α * (1 - α) / (1 + α * ((p1 - q) / q)) := by
      field_simp [hg1.ne', hgsum.ne', hq0.ne', h1aK.ne']; ring
    linarith
  · have hd_le : (θ0 + θ1) * α * (-(q - p0) * g0) ≤ 0 := by
      rw [hsum_th]; have : 0 ≤ q - p0 := by linarith
      have hpos : 0 ≤ 2 * (1 - α) / (1 + α * K2) * α * ((q - p0) * g0) := by positivity
      linarith
    have hrest : c0 * (-q * g0) - c1 * (-(1 - q) * g0) ≤ M2 := by
      have h1 : 0 ≤ c0 * (q * g0) := by positivity
      have h2 : c1 * ((1 - q) * g0) = (1 - q) * (c1 * g0) := by ring
      nlinarith [show 0 ≤ M2 by positivity]
    linarith
  · rw [hsum_th]; dsimp only [c1, c0, M2, H, K2]
    have : 2 * (1 - α) / (1 + α * ((p1 - q) / q)) * α * ((p1 - q) * g1) +
        2 * (g0 * g1 / (g0 + g1)) * s * α * (1 - α) / (1 + α * ((p1 - q) / q)) / g1 * ((1 - q) * g1) -
        (2 * α * (1 - α) * ((p1 - q) / q) / (1 + α * ((p1 - q) / q)) -
          2 * (g0 * g1 / (g0 + g1)) * s * α * (1 - α) / (1 + α * ((p1 - q) / q)) / g1) * (q * g1) =
        2 * (g0 * g1 / (g0 + g1)) * s * α * (1 - α) / (1 + α * ((p1 - q) / q)) := by
      field_simp [hg1.ne', hgsum.ne', hq0.ne', h1aK.ne']; ring
    linarith
  · have hd_le : (θ0 + θ1) * α * (-(p1 - q) * g1) ≤ 0 := by
      rw [hsum_th]; have : 0 ≤ p1 - q := by linarith
      have hpos : 0 ≤ 2 * (1 - α) / (1 + α * K2) * α * ((p1 - q) * g1) := by positivity
      linarith
    have hrest : c0 * (q * g1) - c1 * ((1 - q) * g1) ≤ M2 := by
      have hid : M2 - (c0 * (q * g1) - c1 * ((1 - q) * g1)) =
          (1 - q) * g1 * (2 * α * (1 - α) * K2 / (1 + α * K2)) := by
        dsimp only [c1, c0]; field_simp [hg1.ne']; ring
      have hnn : 0 ≤ (1 - q) * g1 * (2 * α * (1 - α) * K2 / (1 + α * K2)) := by positivity
      linarith
    linarith
  · have hnn : 0 ≤ c0 * g0 := by positivity
    linarith [show 0 ≤ M2 by positivity]
  · dsimp only [c0]; field_simp [hg1.ne']; ring_nf; linarith
  · linarith
  · have hid : M2 - ((θ0 + θ1) * α * 0 + c0 * 0 - c1 * g1) =
        g1 * (2 * α * (1 - α) * K2 / (1 + α * K2)) := by
      dsimp only [c1, c0]; field_simp [hg1.ne']; ring
    have hnn : 0 ≤ g1 * (2 * α * (1 - α) * K2 / (1 + α * K2)) := by positivity
    linarith

/-- **Breakthrough 1B (Complete 3-interval 8-profile dual certificate for `q(1 + s) ≥ p1`):**
For EVERY `g0 ≥ g1 > 0`, EVERY `0 < p0 ≤ q ≤ p1 < 1` with `q(1 + s) ≥ p1`, and EVERY
`α ∈ (0, 1)`, there exist nonnegative dual weights `θ0, φ0, θ1, φ1 ≥ 0` with
`θ0 + φ0 ≥ 1` and `θ1 + φ1 ≥ 1` bounding all 8 profiles of `Q_{Y → X}` by
`M ≤ max(Ftwo2(g0, g1, p0, p1, q), FI0I1(g0, g1, p0, p1, q))`. -/
theorem subcase2b_y_to_x_dual_regime2 (g0 g1 p0 p1 q α : ℝ)
    (hg1 : 0 < g1) (hg : g1 ≤ g0)
    (hp0 : 0 < p0) (hpq : p0 ≤ q) (hqp : q ≤ p1) (hp1 : p1 < 1)
    (hs : 0 < p1 - p0) (hreg : p1 ≤ q * (1 + (p1 - p0)))
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ θ0 φ0 θ1 φ1 M : ℝ,
      0 ≤ θ0 ∧ 0 ≤ φ0 ∧ 1 ≤ θ0 + φ0 ∧
      0 ≤ θ1 ∧ 0 ≤ φ1 ∧ 1 ≤ θ1 + φ1 ∧
      M ≤ max (Ftwo2 g0 g1 p0 p1 q) (FI0I1 g0 g1 p0 p1 q) ∧
      ∀ k : Fin 8,
        let (b0, b1, d) := yxProfile g0 g1 p0 p1 q k
        θ0 * (α * (d - b0)) + φ0 * ((1 - α) * b0) +
        θ1 * (α * (d + b1)) + φ1 * ((1 - α) * (-b1)) ≤ M := by
  have hg0 : 0 < g0 := by linarith
  have hq0 : 0 < q := by linarith
  have hgsum : 0 < g0 + g1 := by linarith
  have h1α : 0 < 1 - α := by linarith
  set K2 := (p1 - q) / q
  have hK20 : 0 ≤ K2 := div_nonneg (by linarith) hq0.le
  have h1aK : 0 < 1 + α * K2 := by nlinarith
  have hqK : q * (1 + α * K2) = q + α * (p1 - q) := by dsimp only [K2]; field_simp [hq0.ne']
  set c0 := 2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * α * (1 - α) / (1 + α * K2) / g1
  set c1 := 2 * α * (1 - α) * K2 / (1 + α * K2) - c0
  have hc0_eq : c0 = 2 * g0 * (p1 - p0) * α * (1 - α) / ((g0 + g1) * (1 + α * K2)) := by
    dsimp only [c0]; field_simp [hg1.ne', hgsum.ne', h1aK.ne']
  by_cases hhi : 1 - α < c0
  · have hhi_num : (g0 + g1) * (q + α * (p1 - q)) ≤ 2 * α * g0 * q * (p1 - p0) := by
      rw [hc0_eq] at hhi
      have h2 := (lt_div_iff₀ (by positivity : 0 < (g0 + g1) * (1 + α * K2))).mp hhi
      have h3 : (g0 + g1) * (1 + α * K2) < 2 * g0 * (p1 - p0) * α := by nlinarith
      have h4 := mul_lt_mul_of_pos_left h3 hq0
      have h5 : q * ((g0 + g1) * (1 + α * K2)) = (g0 + g1) * (q * (1 + α * K2)) := by ring
      rw [h5, hqK] at h4; linarith
    rcases subcase2b_y_to_x_dual_regime2_hi g0 g1 p0 p1 q α hg1 hg hp0 hpq hqp hp1 hs hreg hα0 hα1 hhi_num
      with ⟨θ0, φ0, θ1, φ1, M, h1, h2, h3, h4, h5, h6, hM, hall⟩
    exact ⟨θ0, φ0, θ1, φ1, M, h1, h2, h3, h4, h5, h6, le_trans hM (le_max_right _ _), hall⟩
  · push Not at hhi
    by_cases hlo : α < -c1
    · have hlo_num : (g0 + g1) * (q + α * (p1 - q)) ≤
          2 * (1 - α) * (g0 * q * (p1 - p0) - (g0 + g1) * (p1 - q)) := by
        have h1 : α < c0 - 2 * α * (1 - α) * K2 / (1 + α * K2) := by dsimp only [c1] at hlo; linarith
        rw [hc0_eq] at h1
        have hrew : 2 * g0 * (p1 - p0) * α * (1 - α) / ((g0 + g1) * (1 + α * K2)) -
            2 * α * (1 - α) * K2 / (1 + α * K2) =
            (2 * g0 * (p1 - p0) * α * (1 - α) - 2 * α * (1 - α) * K2 * (g0 + g1)) /
            ((g0 + g1) * (1 + α * K2)) := by field_simp [hgsum.ne', h1aK.ne']
        rw [hrew] at h1
        have h2 := (lt_div_iff₀ (by positivity : 0 < (g0 + g1) * (1 + α * K2))).mp h1
        have h3 : (g0 + g1) * (1 + α * K2) < 2 * (1 - α) * (g0 * (p1 - p0) - K2 * (g0 + g1)) := by nlinarith
        have h4 := mul_lt_mul_of_pos_left h3 hq0
        have h5 : q * ((g0 + g1) * (1 + α * K2)) = (g0 + g1) * (q * (1 + α * K2)) := by ring
        have h6 : q * K2 = p1 - q := by dsimp only [K2]; field_simp [hq0.ne']
        rw [h5, hqK] at h4
        have h7 : q * (2 * (1 - α) * (g0 * (p1 - p0) - K2 * (g0 + g1))) =
            2 * (1 - α) * (g0 * q * (p1 - p0) - (q * K2) * (g0 + g1)) := by ring
        rw [h7, h6] at h4; linarith
      rcases subcase2b_y_to_x_dual_regime2_lo g0 g1 p0 p1 q α hg1 hg hp0 hpq hqp hp1 hs hreg hα0 hα1 hlo_num
        with ⟨θ0, φ0, θ1, φ1, M, h1, h2, h3, h4, h5, h6, hM, hall⟩
      exact ⟨θ0, φ0, θ1, φ1, M, h1, h2, h3, h4, h5, h6, le_trans hM (le_max_right _ _), hall⟩
    · push Not at hlo
      rcases subcase2b_y_to_x_dual_regime2_mid g0 g1 p0 p1 q α hg1 hg hp0 hpq hqp hp1 hs hreg hα0 hα1 hhi hlo
        with ⟨θ0, φ0, θ1, φ1, M, h1, h2, h3, h4, h5, h6, hM, hall⟩
      exact ⟨θ0, φ0, θ1, φ1, M, h1, h2, h3, h4, h5, h6, le_trans hM (le_max_left _ _), hall⟩

/-- **Breakthrough 1C (All Five Elementary Single-Coordinate Dominance Theorems):**
For `g0 ≥ g1 > 0`, `0 < p0 ≤ q ≤ p1 < 1` with `p0 + p1 ≥ 1` and `q(1 + s) ≤ p1`,
all five auxiliary single-coordinate terms are bounded by `max(Ftwo1, FI0I1)`. -/
theorem subcase2b_y_to_x_five_dominance (g0 g1 p0 p1 q : ℝ)
    (hg1 : 0 < g1) (hg : g1 ≤ g0)
    (hp0 : 0 < p0) (hpq : p0 ≤ q) (hqp : q ≤ p1) (hp1 : p1 < 1)
    (hs : 0 < p1 - p0) (hsum : 1 ≤ p0 + p1) (hreg : q * (1 + (p1 - p0)) ≤ p1) :
    FN0N1 g0 g1 p0 p1 q ≤ Ftwo1 g0 g1 p0 p1 q ∧
    FN0D11 g0 g1 p0 q ≤ Ftwo1 g0 g1 p0 p1 q ∧
    FD10I1 g0 g1 p1 q ≤ Ftwo1 g0 g1 p0 p1 q ∧
    FD10N1 g0 g1 p1 q ≤ Ftwo1 g0 g1 p0 p1 q ∧
    FI0D11 g0 g1 p0 q ≤ FI0I1 g0 g1 p0 p1 q := by
  have hg0 : 0 < g0 := by linarith
  have h1p0 : 0 < 1 - p0 := by linarith
  have h1p1 : 0 < 1 - p1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hq0 : 0 < q := by linarith
  have hgsum : 0 < g0 + g1 := by linarith
  have h2g0 : g0 + g1 ≤ 2 * g0 := by linarith
  have hs2_ge : Real.sqrt ((g0 + g1) / 2) ≤ Real.sqrt g0 :=
    Real.sqrt_le_sqrt (by linarith)
  have h_poly_d10 : (p1 - q) * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2 ≤
      4 * (p1 - p0) * (1 - q) := by
    set a := Real.sqrt (1 - p0)
    set b := Real.sqrt (1 - q)
    set c := Real.sqrt (1 - p1)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
    have ha2 : a ^ 2 = 1 - p0 := Real.sq_sqrt h1p0.le
    have hb2 : b ^ 2 = 1 - q := Real.sq_sqrt h1q.le
    have hc2 : c ^ 2 = 1 - p1 := Real.sq_sqrt h1p1.le
    have hdiff : 4 * (p1 - p0) * (1 - q) - (p1 - q) * (a + b) ^ 2 =
        (a - b) * (b ^ 2 * (3 * a + b) + c ^ 2 * (a + 3 * b)) := by
      have hp1q : p1 - q = b ^ 2 - c ^ 2 := by linarith
      have hp1p0 : p1 - p0 = a ^ 2 - c ^ 2 := by linarith
      rw [hp1q, hp1p0, ← hb2]; ring
    have hnn : 0 ≤ (a - b) * (b ^ 2 * (3 * a + b) + c ^ 2 * (a + 3 * b)) := by
      have : 0 ≤ a - b := by linarith
      positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. FN0N1 ≤ Ftwo1
    unfold FN0N1 Ftwo1
    have h1 : (g0 + g1) / 2 * (1 - p0) ≤ (1 - p0) * g0 + (1 - p1) * g1 := by nlinarith
    have h2 : (g0 + g1) / 2 * (1 - q) ≤ (1 - q) * (g0 + g1) := by nlinarith
    have hd1 : Real.sqrt ((g0 + g1) / 2) * Real.sqrt (1 - p0) ≤
        Real.sqrt ((1 - p0) * g0 + (1 - p1) * g1) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt h1
    have hd2 : Real.sqrt ((g0 + g1) / 2) * Real.sqrt (1 - q) ≤
        Real.sqrt ((1 - q) * (g0 + g1)) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt h2
    have hd_sum : Real.sqrt ((g0 + g1) / 2) * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ≤
        Real.sqrt ((1 - p0) * g0 + (1 - p1) * g1) + Real.sqrt ((1 - q) * (g0 + g1)) := by linarith
    have hd_sq : (g0 + g1) / 2 * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2 ≤
        (Real.sqrt ((1 - p0) * g0 + (1 - p1) * g1) + Real.sqrt ((1 - q) * (g0 + g1))) ^ 2 := by
      have hsq1 : Real.sqrt ((g0 + g1) / 2) ^ 2 = (g0 + g1) / 2 := Real.sq_sqrt (by positivity)
      have hpos : 0 ≤ Real.sqrt ((g0 + g1) / 2) * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) := by positivity
      calc (g0 + g1) / 2 * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2
          = (Real.sqrt ((g0 + g1) / 2) * (Real.sqrt (1 - p0) + Real.sqrt (1 - q))) ^ 2 := by
            rw [mul_pow, hsq1]
        _ ≤ _ := by nlinarith
    have hrew : 2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * (1 - q) /
        (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2 =
        g0 * g1 * (1 - q) * (p1 - p0) /
        ((g0 + g1) / 2 * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2) := by
      field_simp [hgsum.ne', (show Real.sqrt (1 - p0) + Real.sqrt (1 - q) ≠ 0 by positivity)]
    rw [hrew]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd_sq
  · -- 2. FN0D11 ≤ Ftwo1
    unfold FN0D11 Ftwo1
    have hnum : q - p0 ≤ (p1 - p0) * (1 - q) := by nlinarith
    have h1 : (g0 + g1) / 2 * (1 - p0) ≤ g1 + (1 - p0) * g0 := by nlinarith
    have h2 : (g0 + g1) / 2 * (1 - q) ≤ g1 + (1 - q) * g0 := by nlinarith
    have hd1 : Real.sqrt ((g0 + g1) / 2) * Real.sqrt (1 - p0) ≤
        Real.sqrt (g1 + (1 - p0) * g0) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt h1
    have hd2 : Real.sqrt ((g0 + g1) / 2) * Real.sqrt (1 - q) ≤
        Real.sqrt (g1 + (1 - q) * g0) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt h2
    have hd_sum : Real.sqrt ((g0 + g1) / 2) * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ≤
        Real.sqrt (g1 + (1 - p0) * g0) + Real.sqrt (g1 + (1 - q) * g0) := by linarith
    have hd_sq : (g0 + g1) / 2 * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2 ≤
        (Real.sqrt (g1 + (1 - p0) * g0) + Real.sqrt (g1 + (1 - q) * g0)) ^ 2 := by
      have hsq1 : Real.sqrt ((g0 + g1) / 2) ^ 2 = (g0 + g1) / 2 := Real.sq_sqrt (by positivity)
      have hpos : 0 ≤ Real.sqrt ((g0 + g1) / 2) * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) := by positivity
      calc (g0 + g1) / 2 * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2
          = (Real.sqrt ((g0 + g1) / 2) * (Real.sqrt (1 - p0) + Real.sqrt (1 - q))) ^ 2 := by
            rw [mul_pow, hsq1]
        _ ≤ _ := by nlinarith
    have hrew : 2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * (1 - q) /
        (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2 =
        g0 * g1 * ((p1 - p0) * (1 - q)) /
        ((g0 + g1) / 2 * (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2) := by
      field_simp [hgsum.ne', (show Real.sqrt (1 - p0) + Real.sqrt (1 - q) ≠ 0 by positivity)]
    rw [hrew]
    calc g0 * g1 * (q - p0) / (Real.sqrt (g1 + (1 - p0) * g0) + Real.sqrt (g1 + (1 - q) * g0)) ^ 2
        ≤ g0 * g1 * ((p1 - p0) * (1 - q)) /
          (Real.sqrt (g1 + (1 - p0) * g0) + Real.sqrt (g1 + (1 - q) * g0)) ^ 2 := by
          gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hd_sq
  · -- 3. FD10I1 ≤ Ftwo1
    unfold FD10I1 Ftwo1
    have hd : 4 * g0 ≤ (Real.sqrt (g0 + p1 * g1) + Real.sqrt (g0 + q * g1)) ^ 2 := by
      have h1 : Real.sqrt g0 ≤ Real.sqrt (g0 + p1 * g1) := Real.sqrt_le_sqrt (by nlinarith)
      have h2 : Real.sqrt g0 ≤ Real.sqrt (g0 + q * g1) := Real.sqrt_le_sqrt (by nlinarith)
      have h3 : 2 * Real.sqrt g0 ≤ Real.sqrt (g0 + p1 * g1) + Real.sqrt (g0 + q * g1) := by linarith
      have hsq : (2 * Real.sqrt g0) ^ 2 = 4 * g0 := by rw [mul_pow, Real.sq_sqrt hg0.le]; ring
      nlinarith [Real.sqrt_nonneg g0]
    have hstep1 : g0 * g1 * (p1 - q) / (Real.sqrt (g0 + p1 * g1) + Real.sqrt (g0 + q * g1)) ^ 2 ≤
        g0 * g1 * (p1 - q) / (2 * (g0 + g1)) := by
      apply div_le_div_of_nonneg_left (by nlinarith [mul_pos hg0 hg1]) (by positivity)
      linarith
    have hstep2 : g0 * g1 * (p1 - q) / (2 * (g0 + g1)) ≤
        2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * (1 - q) /
        (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * (1 - q) * (2 * (g0 + g1)) =
          g0 * g1 * (4 * (p1 - p0) * (1 - q)) := by field_simp [hgsum.ne']; ring
      rw [this]
      nlinarith [mul_pos hg0 hg1]
    exact le_trans hstep1 hstep2
  · -- 4. FD10N1 ≤ Ftwo1
    unfold FD10N1 Ftwo1
    have hd : 4 * g0 ≤ (Real.sqrt (g0 + (1 - p1) * g1) + Real.sqrt (g0 + (1 - q) * g1)) ^ 2 := by
      have h1 : Real.sqrt g0 ≤ Real.sqrt (g0 + (1 - p1) * g1) := Real.sqrt_le_sqrt (by nlinarith)
      have h2 : Real.sqrt g0 ≤ Real.sqrt (g0 + (1 - q) * g1) := Real.sqrt_le_sqrt (by nlinarith)
      have h3 : 2 * Real.sqrt g0 ≤ Real.sqrt (g0 + (1 - p1) * g1) + Real.sqrt (g0 + (1 - q) * g1) := by linarith
      have hsq : (2 * Real.sqrt g0) ^ 2 = 4 * g0 := by rw [mul_pow, Real.sq_sqrt hg0.le]; ring
      nlinarith [Real.sqrt_nonneg g0]
    have hstep1 : g0 * g1 * (p1 - q) / (Real.sqrt (g0 + (1 - p1) * g1) + Real.sqrt (g0 + (1 - q) * g1)) ^ 2 ≤
        g0 * g1 * (p1 - q) / (2 * (g0 + g1)) := by
      apply div_le_div_of_nonneg_left (by nlinarith [mul_pos hg0 hg1]) (by positivity)
      linarith
    have hstep2 : g0 * g1 * (p1 - q) / (2 * (g0 + g1)) ≤
        2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * (1 - q) /
        (Real.sqrt (1 - p0) + Real.sqrt (1 - q)) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 2 * (g0 * g1 / (g0 + g1)) * (p1 - p0) * (1 - q) * (2 * (g0 + g1)) =
          g0 * g1 * (4 * (p1 - p0) * (1 - q)) := by field_simp [hgsum.ne']; ring
      rw [this]
      nlinarith [mul_pos hg0 hg1]
    exact le_trans hstep1 hstep2
  · -- 5. FI0D11 ≤ FI0I1
    unfold FI0D11 FI0I1
    have hnum : q - p0 ≤ q * (p1 - p0) := by
      have h1ms : 0 < 1 - (p1 - p0) := by linarith
      have h1s : 0 < 1 + (p1 - p0) := by linarith
      have h1 : (q * (1 + (p1 - p0))) * (1 - (p1 - p0)) ≤ p1 * (1 - (p1 - p0)) :=
        mul_le_mul_of_nonneg_right hreg h1ms.le
      have h2 : p1 * (1 - (p1 - p0)) ≤ p0 * (1 + (p1 - p0)) := by
        have hid : p0 * (1 + (p1 - p0)) - p1 * (1 - (p1 - p0)) =
            (p1 - p0) * (p0 + p1 - 1) := by ring
        have hnn : 0 ≤ (p1 - p0) * (p0 + p1 - 1) := mul_nonneg hs.le (by linarith)
        linarith
      have h3 : (1 + (p1 - p0)) * (q * (1 - (p1 - p0)) - p0) ≤ 0 := by linarith
      have h4 : q * (1 - (p1 - p0)) - p0 ≤ 0 := nonpos_of_mul_nonpos_right h3 h1s
      linarith
    have hd1 : Real.sqrt (p0 * g0 + p1 * g1) ≤ Real.sqrt (g1 + p0 * g0) :=
      Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_right hp1.le hg1.le; linarith)
    have hd2 : Real.sqrt (q * (g0 + g1)) ≤ Real.sqrt (g1 + q * g0) :=
      Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_right (show q ≤ 1 by linarith) hg1.le; linarith)
    have hd_sq : (Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1))) ^ 2 ≤
        (Real.sqrt (g1 + p0 * g0) + Real.sqrt (g1 + q * g0)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add hd1 hd2) 2
    calc g0 * g1 * (q - p0) / (Real.sqrt (g1 + p0 * g0) + Real.sqrt (g1 + q * g0)) ^ 2
        ≤ g0 * g1 * (q * (p1 - p0)) / (Real.sqrt (g1 + p0 * g0) + Real.sqrt (g1 + q * g0)) ^ 2 := by
          gcongr
      _ ≤ g0 * g1 * q * (p1 - p0) / (Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (q * (g0 + g1))) ^ 2 := by
          have : g0 * g1 * (q * (p1 - p0)) = g0 * g1 * q * (p1 - p0) := by ring
          rw [this]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd_sq

/-- **Breakthrough 1D (Exact Quartic Crossing Equation and Monotonicity):**
For `W > 1`, `g0 ≥ g1 > 0`, `0 < p0 < p1 < 1` (`d = p1 - p0`), setting
`pbar = (p0 g0 + p1 g1)/(g0 + g1)`, `q = pbar / (W - 1)^2`:
1. Whenever `pbar/(W - 1)^2 + (1 - p0)/(√2 W - 1)^2 = 1`, we have exact equality
   `Ftwo1(g0, g1, p0, p1, q) = FI0I1(g0, g1, p0, p1, q) = H d / W^2`.
2. For all `W > 1`, `1/(W - 1)^2 > 2/(√2 W - 1)^2 > 1/(√2 W - 1)^2`, proving strict
   monotonicity of the crossing root `W` in `p0` (increasing), `d` (decreasing at `p1 = 1 - λ`),
   and `λ` (decreasing at `p1 = 1 - λ, d = s`), hence strict `λ`-increase of `δ_thr^{Y → X}`
   in Regime B. -/
theorem subcase2b_y_to_x_quartic_crossing (g0 g1 p0 p1 W : ℝ)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hp0 : 0 < p0) (hs : 0 < p1 - p0) (hp1 : p1 < 1)
    (hW : 1 < W)
    (hcross : ((p0 * g0 + p1 * g1) / (g0 + g1)) / (W - 1) ^ 2 +
              (1 - p0) / (Real.sqrt 2 * W - 1) ^ 2 = 1) :
    let H := g0 * g1 / (g0 + g1)
    let q := ((p0 * g0 + p1 * g1) / (g0 + g1)) / (W - 1) ^ 2
    0 < q ∧ q < 1 ∧
    Ftwo1 g0 g1 p0 p1 q = H * (p1 - p0) / W ^ 2 ∧
    FI0I1 g0 g1 p0 p1 q = H * (p1 - p0) / W ^ 2 ∧
    2 / (Real.sqrt 2 * W - 1) ^ 2 < 1 / (W - 1) ^ 2 := by
  dsimp only
  have hgsum : 0 < g0 + g1 := by linarith
  have hp1_pos : 0 < p1 := by linarith
  have h1p0 : 0 < 1 - p0 := by linarith
  have hW1 : 0 < W - 1 := by linarith
  have hs2 : 1 < Real.sqrt 2 := by
    have : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have hs2W : 0 < Real.sqrt 2 * W - 1 := by nlinarith
  set pbar := (p0 * g0 + p1 * g1) / (g0 + g1)
  have hpbar : 0 < pbar := by positivity
  set q := pbar / (W - 1) ^ 2
  have hq0 : 0 < q := by positivity
  have h1q_eq : 1 - q = (1 - p0) / (Real.sqrt 2 * W - 1) ^ 2 := by linarith
  have hq1 : q < 1 := by
    have : 0 < (1 - p0) / (Real.sqrt 2 * W - 1) ^ 2 := by positivity
    linarith
  refine ⟨hq0, hq1, ?_, ?_, ?_⟩
  · -- Ftwo1 = H * (p1 - p0) / W^2
    unfold Ftwo1
    rw [h1q_eq]
    have hsqrt_1q : Real.sqrt ((1 - p0) / (Real.sqrt 2 * W - 1) ^ 2) =
        Real.sqrt (1 - p0) / (Real.sqrt 2 * W - 1) := by
      rw [Real.sqrt_div h1p0.le, Real.sqrt_sq hs2W.le]
    rw [hsqrt_1q]
    have hden_eq : Real.sqrt (1 - p0) + Real.sqrt (1 - p0) / (Real.sqrt 2 * W - 1) =
        Real.sqrt (1 - p0) * (Real.sqrt 2 * W) / (Real.sqrt 2 * W - 1) := by
      field_simp [hs2W.ne']; ring
    rw [hden_eq]
    have hsq1 : Real.sqrt (1 - p0) ^ 2 = 1 - p0 := Real.sq_sqrt h1p0.le
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden_sq : (Real.sqrt (1 - p0) * (Real.sqrt 2 * W) / (Real.sqrt 2 * W - 1)) ^ 2 =
        2 * (1 - p0) * W ^ 2 / (Real.sqrt 2 * W - 1) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, hsq1, hsq2]; ring
    rw [hden_sq]
    field_simp [hgsum.ne', h1p0.ne', hs2W.ne', (show W ≠ 0 by linarith)]
  · -- FI0I1 = H * (p1 - p0) / W^2
    unfold FI0I1
    have hq_gsum : q * (g0 + g1) = (p0 * g0 + p1 * g1) / (W - 1) ^ 2 := by
      dsimp only [q, pbar]; field_simp [hgsum.ne']
    rw [hq_gsum]
    have hnum_pos : 0 < p0 * g0 + p1 * g1 := by positivity
    have hsqrt_q : Real.sqrt ((p0 * g0 + p1 * g1) / (W - 1) ^ 2) =
        Real.sqrt (p0 * g0 + p1 * g1) / (W - 1) := by
      rw [Real.sqrt_div hnum_pos.le, Real.sqrt_sq hW1.le]
    rw [hsqrt_q]
    have hden_eq : Real.sqrt (p0 * g0 + p1 * g1) + Real.sqrt (p0 * g0 + p1 * g1) / (W - 1) =
        Real.sqrt (p0 * g0 + p1 * g1) * W / (W - 1) := by
      field_simp [hW1.ne']; ring
    rw [hden_eq]
    have hsq : Real.sqrt (p0 * g0 + p1 * g1) ^ 2 = p0 * g0 + p1 * g1 := Real.sq_sqrt hnum_pos.le
    have hden_sq : (Real.sqrt (p0 * g0 + p1 * g1) * W / (W - 1)) ^ 2 =
        (p0 * g0 + p1 * g1) * W ^ 2 / (W - 1) ^ 2 := by
      rw [div_pow, mul_pow, hsq]
    rw [hden_sq]
    have hq_def : q = (p0 * g0 + p1 * g1) / ((g0 + g1) * (W - 1) ^ 2) := by
      dsimp only [q, pbar]; rw [div_div]
    rw [hq_def]
    field_simp [hgsum.ne', hnum_pos.ne', hW1.ne', (show W ≠ 0 by linarith)]
  · -- Strict monotonicity inequality: 2 / (√2 W - 1)^2 < 1 / (W - 1)^2
    rw [div_lt_div_iff₀ (sq_pos_of_pos hs2W) (sq_pos_of_pos hW1)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiff : (Real.sqrt 2 * W - 1) ^ 2 - 2 * (W - 1) ^ 2 =
        2 * W * (2 - Real.sqrt 2) - 1 := by nlinarith [hsq2]
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by
      have : Real.sqrt 2 < Real.sqrt (9 / 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    nlinarith

/-- Factor-of-2 separation against the naive exchange rate `s / (2 C*)` (Proposition N3):
for equal-magnitude utility `g0 = g1 = g` on Subcase (2b), `δ_thr(s) = g(√(1+s)-1)/(√(1+s)+1)
= g s / (√(1+s) + 1)^2`, strictly above `g s / 8` for all `s ∈ (0, 1)`. -/
theorem factor_two_separation (g s : ℝ) (hg : 0 < g) (hs0 : 0 < s) (hs1 : s < 1) :
    g * (Real.sqrt (1 + s) - 1) / (Real.sqrt (1 + s) + 1) =
      g * s / (Real.sqrt (1 + s) + 1) ^ 2 ∧
    g * s / 8 < g * s / (Real.sqrt (1 + s) + 1) ^ 2 := by
  have h1s : 0 < 1 + s := by linarith
  have hsq : Real.sqrt (1 + s) ^ 2 = 1 + s := Real.sq_sqrt h1s.le
  have hpos : 0 < Real.sqrt (1 + s) + 1 := by positivity
  constructor
  · field_simp [hpos.ne']
    nlinarith [hsq]
  · have hlt : Real.sqrt (1 + s) < Real.sqrt 2 := Real.sqrt_lt_sqrt h1s.le (by linarith)
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by
      have : Real.sqrt 2 < Real.sqrt (9 / 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hden_lt : (Real.sqrt (1 + s) + 1) ^ 2 < 8 := by nlinarith [Real.sqrt_nonneg (1 + s)]
    exact div_lt_div_of_pos_left (mul_pos hg hs0) (sq_pos_of_pos hpos) hden_lt

/-- Small-`s` exchange-rate sandwich (Proposition 6.5): for `ψ0, ψ1 > 0`,
`min_{t ∈ [0,1]} max(t ψ0, (1 - t) ψ1) = ψ0 ψ1 / (ψ0 + ψ1) ≤ min(ψ0, ψ1)`. -/
theorem small_s_exchange_sandwich (ψ0 ψ1 : ℝ) (h0 : 0 < ψ0) (h1 : 0 < ψ1) :
    (∀ t : ℝ, ψ0 * ψ1 / (ψ0 + ψ1) ≤ max (t * ψ0) ((1 - t) * ψ1)) ∧
    ψ0 * ψ1 / (ψ0 + ψ1) ≤ min ψ0 ψ1 := by
  have hsum : 0 < ψ0 + ψ1 := by linarith
  constructor
  · intro t
    have hcomb : ψ0 * ψ1 / (ψ0 + ψ1) =
        (ψ1 / (ψ0 + ψ1)) * (t * ψ0) + (ψ0 / (ψ0 + ψ1)) * ((1 - t) * ψ1) := by
      field_simp [hsum.ne']; ring
    rw [hcomb]
    have hc1 : 0 ≤ ψ1 / (ψ0 + ψ1) := div_nonneg h1.le hsum.le
    have hc2 : 0 ≤ ψ0 / (ψ0 + ψ1) := div_nonneg h0.le hsum.le
    have hcsum : ψ1 / (ψ0 + ψ1) + ψ0 / (ψ0 + ψ1) = 1 := by field_simp [hsum.ne']; ring
    calc (ψ1 / (ψ0 + ψ1)) * (t * ψ0) + (ψ0 / (ψ0 + ψ1)) * ((1 - t) * ψ1)
        ≤ (ψ1 / (ψ0 + ψ1)) * max (t * ψ0) ((1 - t) * ψ1) +
          (ψ0 / (ψ0 + ψ1)) * max (t * ψ0) ((1 - t) * ψ1) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (ψ1 / (ψ0 + ψ1) + ψ0 / (ψ0 + ψ1)) * max (t * ψ0) ((1 - t) * ψ1) := by ring
      _ = max (t * ψ0) ((1 - t) * ψ1) := by rw [hcsum, one_mul]
  · rw [le_min_iff]
    constructor
    · rw [div_le_iff₀ hsum]; nlinarith
    · rw [div_le_iff₀ hsum]; nlinarith

end MaisO27
