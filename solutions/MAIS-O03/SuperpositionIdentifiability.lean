import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry and Identifiability of Superposition (MAIS-O3)

Formal Lean 4.33.0 verification of the core algebraic, geometric, combinatorial, and
analytic inequalities used in the proof note:
1. Weak duality, radial cost lower bound, and directional forcing excess.
2. The Dual Solo-Tilt Lower Bound in arbitrary real inner product spaces (covering
   arbitrary overcomplete dimensions `m > n`).
3. Overcomplete localization geometry: cap disjointness, atom counting identity,
   coherence-controlled Bessel cardinality and `l2` frame bounds, pairwise product
   lower bound, Schur co-occurrence inequality, and quadratic slack / risk gap bounds.
4. General coefficient-law extreme-ray merge `w_{a,b}` and exact aspect-ratio
   merge strength `delta(kappa, theta)`.
5. Half-space containment for the noise-penalty lower bound, widened-cone
   exact `l1` identity, exponential sample lower bound algebra, and exact rational
   margins for summary-indistinguishable witnesses.
-/

namespace SuperpositionIdentifiability

open Real Finset
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! ## Pillar 1: Weak Duality, Radial Cost, and Directional Forcing -/

/-- The radial lower-bound function `g_lam(r) = r^2 / 2 - max(r - lam, 0)^2 / 2`. -/
def gLam (lam r : ℝ) : ℝ :=
  r ^ 2 / 2 - (max (r - lam) 0) ^ 2 / 2

/-- The nonnegative `l1`-penalized coding objective for a given vector `y`, dictionary `u`,
penalty `lam`, and code `z`. -/
def codingObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (y : E) (u : Fin m → E) (lam : ℝ) (z : Fin m → ℝ) : ℝ :=
  ‖y - ∑ j, z j • u j‖ ^ 2 / 2 + lam * ∑ j, z j

/-- Weak duality of the nonnegative `l1`-penalized coding objective in any real inner
product space `E`: any dual vector `r` with `⟪u j, r⟫ ≤ lam` yields a universal lower bound. -/
theorem dual_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (y r : E) (u : Fin m → E) (lam : ℝ) (z : Fin m → ℝ)
    (hz : ∀ j, 0 ≤ z j) (hr : ∀ j, ⟪u j, r⟫ ≤ lam) :
    ⟪y, r⟫ - ‖r‖ ^ 2 / 2 ≤ codingObj y u lam z := by
  unfold codingObj
  set Uz : E := ∑ j, z j • u j
  have hinner : ⟪Uz, r⟫ ≤ lam * ∑ j, z j := by
    rw [show Uz = ∑ j, z j • u j from rfl, sum_inner, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [real_inner_smul_left]
    linarith [mul_le_mul_of_nonneg_left (hr j) (hz j)]
  have hsq : 0 ≤ ‖y - Uz - r‖ ^ 2 := sq_nonneg _
  have hexp : ‖y - Uz - r‖ ^ 2 = ‖y - Uz‖ ^ 2 - 2 * ⟪y - Uz, r⟫ + ‖r‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have hlin : ⟪y - Uz, r⟫ = ⟪y, r⟫ - ⟪Uz, r⟫ := inner_sub_left y Uz r
  linarith

/-- Radial cost lower bound: for any unit-column dictionary `u` and nonnegative code `z`,
`codingObj y u lam z ≥ gLam lam ‖y‖`. -/
theorem radial_cost_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (y : E) (u : Fin m → E) (lam : ℝ) (z : Fin m → ℝ)
    (hlam : 0 < lam) (hu : ∀ j, ‖u j‖ = 1) (hz : ∀ j, 0 ≤ z j) :
    gLam lam ‖y‖ ≤ codingObj y u lam z := by
  by_cases hy : ‖y‖ = 0
  · have hy0 : y = 0 := norm_eq_zero.mp hy
    subst hy0
    have hmax : max ((0 : ℝ) - lam) 0 = 0 := max_eq_right (by linarith)
    unfold gLam codingObj
    rw [norm_zero, hmax]
    have hsum : 0 ≤ ∑ j, z j := sum_nonneg fun j _ => hz j
    have hsq : 0 ≤ ‖(0 : E) - ∑ j, z j • u j‖ ^ 2 := sq_nonneg _
    nlinarith
  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    set t : ℝ := min ‖y‖ lam
    have ht0 : 0 ≤ t := le_min hypos.le hlam.le
    set r : E := (t / ‖y‖) • y
    have hfeas : ∀ j, ⟪u j, r⟫ ≤ lam := by
      intro j
      rw [real_inner_smul_right]
      have hcs : ⟪u j, y⟫ ≤ ‖u j‖ * ‖y‖ := real_inner_le_norm (u j) y
      rw [hu j, one_mul] at hcs
      have hdiv : 0 ≤ t / ‖y‖ := div_nonneg ht0 hypos.le
      calc
        (t / ‖y‖) * ⟪u j, y⟫ ≤ (t / ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_left hcs hdiv
        _ = t := by field_simp [hy]
        _ ≤ lam := min_le_right _ _
    have hdual := dual_lower_bound y r u lam z hz hfeas
    have hval : ⟪y, r⟫ - ‖r‖ ^ 2 / 2 = gLam lam ‖y‖ := by
      have h1 : ⟪y, r⟫ = t * ‖y‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hy]
      have h2 : ‖r‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht0 hypos.le)]
        field_simp [hy]
      rw [h1, h2]
      unfold gLam
      by_cases hle : ‖y‖ ≤ lam
      · have ht_eq : t = ‖y‖ := min_eq_left hle
        have hmax : max (‖y‖ - lam) 0 = 0 := max_eq_right (by linarith)
        rw [ht_eq, hmax]; ring
      · push Not at hle
        have ht_eq : t = lam := min_eq_right hle.le
        have hmax : max (‖y‖ - lam) 0 = ‖y‖ - lam := max_eq_left (by linarith)
        rw [ht_eq, hmax]; ring
    linarith

/-- Exact directional forcing excess identity for `g_{lam/d}(r) - g_lam(r)`. -/
theorem directional_forcing_excess (lam d r : ℝ)
    (hlam : 0 < lam) (hd0 : 0 < d) (hd1 : d < 1) (hr : lam / d ≤ r) :
    gLam (lam / d) r - gLam lam r =
      lam * (1 / d - 1) * (r - lam * (1 + 1 / d) / 2) := by
  have h1 : lam ≤ lam / d := by
    rw [le_div_iff₀ hd0]
    nlinarith
  have hm1 : max (r - lam / d) 0 = r - lam / d := max_eq_left (by linarith)
  have hm2 : max (r - lam) 0 = r - lam := max_eq_left (by linarith)
  unfold gLam
  rw [hm1, hm2]
  field_simp [hd0.ne']
  ring

/-- Universal nonnegative lower bound for `g_{lam/d}(r) - g_lam(r)` valid for all `r ≥ 0`. -/
theorem directional_forcing_lower_bound (lam d r : ℝ)
    (hlam : 0 < lam) (hd0 : 0 < d) (hd1 : d < 1) :
    lam * ((1 - d) / d) * max (r - lam / d) 0 ≤ gLam (lam / d) r - gLam lam r := by
  by_cases hle : r ≤ lam / d
  · have hm : max (r - lam / d) 0 = 0 := max_eq_right (by linarith)
    rw [hm, mul_zero]
    unfold gLam
    have hmono : max (r - lam / d) 0 ≤ max (r - lam) 0 := by
      have hlamle : lam ≤ lam / d := by
        rw [le_div_iff₀ hd0]; nlinarith
      exact max_le_max (by linarith) le_rfl
    have hnn : 0 ≤ max (r - lam / d) 0 := le_max_right _ _
    nlinarith
  · push Not at hle
    have hm : max (r - lam / d) 0 = r - lam / d := max_eq_left (by linarith)
    rw [hm, directional_forcing_excess lam d r hlam hd0 hd1 hle.le]
    have hcoeff : 0 ≤ lam * (1 / d - 1) := by
      have : 0 < 1 / d - 1 := by
        rw [sub_pos, lt_div_iff₀ hd0]; linarith
      nlinarith
    have hdiff : r - lam / d ≤ r - lam * (1 + 1 / d) / 2 := by
      have : lam * (1 + 1 / d) / 2 ≤ lam / d := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd0]
        have : lam * (1 / d) * d = lam := by field_simp [hd0.ne']
        nlinarith [show lam * d < lam by nlinarith]
      linarith
    have heq : (1 - d) / d = 1 / d - 1 := by field_simp [hd0.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hdiff hcoeff

/-! ## Pillar 2: Missed-Feature Solo Bound and Dual Solo-Tilt Lower Bound -/

/-- Missed-feature solo lower bound: if every atom satisfies `⟪u j, v⟫ ≤ 4/5`, then on a
solo datum `x • v` every nonnegative code pays excess at least `(lam / 4) * max(x - 5/4 lam, 0)`. -/
theorem solo_missed_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (v : E) (u : Fin m → E) (lam x : ℝ) (z : Fin m → ℝ)
    (hv : ‖v‖ = 1) (hlam : 0 < lam) (hx : 0 ≤ x) (hz : ∀ j, 0 ≤ z j)
    (hmiss : ∀ j, ⟪u j, v⟫ ≤ 4 / 5) :
    (lam / 4) * max (x - (5 / 4) * lam) 0 ≤ codingObj (x • v) u lam z - gLam lam x := by
  set t : ℝ := min x ((5 / 4) * lam)
  have ht0 : 0 ≤ t := le_min hx (by linarith)
  set r : E := t • v
  have hfeas : ∀ j, ⟪u j, r⟫ ≤ lam := by
    intro j
    rw [real_inner_smul_right]
    calc
      t * ⟪u j, v⟫ ≤ t * (4 / 5) := mul_le_mul_of_nonneg_left (hmiss j) ht0
      _ ≤ ((5 / 4) * lam) * (4 / 5) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = lam := by ring
  have hdual := dual_lower_bound (x • v) r u lam z hz hfeas
  have hval : ⟪x • v, r⟫ - ‖r‖ ^ 2 / 2 = gLam (lam / (4 / 5)) x := by
    have h1 : ⟪x • v, r⟫ = x * t := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
      ring
    have h2 : ‖r‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht0, hv, mul_one]
    rw [h1, h2]
    have h54 : lam / (4 / 5 : ℝ) = (5 / 4) * lam := by ring
    rw [h54]
    unfold gLam
    by_cases hle : x ≤ (5 / 4) * lam
    · have ht_eq : t = x := min_eq_left hle
      rw [ht_eq, max_eq_right (by linarith)]; ring
    · push Not at hle
      have ht_eq : t = (5 / 4) * lam := min_eq_right hle.le
      rw [ht_eq, max_eq_left (by linarith)]; ring
  have hforce := directional_forcing_lower_bound lam (4 / 5) x hlam (by norm_num) (by norm_num)
  have h54 : lam / (4 / 5 : ℝ) = (5 / 4) * lam := by ring
  have h14 : lam * ((1 - (4 / 5 : ℝ)) / (4 / 5 : ℝ)) = lam / 4 := by ring
  rw [h54, h14] at hforce
  rw [h54] at hval
  linarith

private lemma dual_quad_identity (c s x lam beta : ℝ)
    (hc : c ≠ 0) (hcs : s ^ 2 = 1 - c ^ 2) (hxc : lam / c ≤ x) :
    let alpha := (lam + beta * s) / c
    let bstar := (x * c - lam) * s
    (alpha * x - (alpha ^ 2 + beta ^ 2) / 2) - gLam (lam / c) x =
      beta * (2 * bstar - beta) / (2 * c ^ 2) := by
  intro alpha bstar
  unfold gLam
  rw [max_eq_left (by linarith : 0 ≤ x - lam / c)]
  dsimp only [alpha, bstar]
  field_simp [hc]
  linear_combination -beta ^ 2 * hcs

private lemma gLam_mono_lam (lam1 lam2 x : ℝ) (hle : lam1 ≤ lam2) :
    gLam lam1 x ≤ gLam lam2 x := by
  unfold gLam
  have hm1 : max (x - lam2) 0 ≤ max (x - lam1) 0 := max_le_max (by linarith) le_rfl
  have hnn : 0 ≤ max (x - lam2) 0 := le_max_right _ _
  nlinarith

/-- Core Dual Solo-Tilt Lower Bound in arbitrary real inner product spaces `E`:
If `u j0` is the unique atom in the `1/5`-cap of unit vector `v` (`c = ⟪u j0, v⟫ > 4/5`,
and `⟪u j, v⟫ ≤ 4/5` for all `j ≠ j0`), then with `s = √(1 - c^2)`, every nonnegative code
for `x • v` incurs excess at least `min((1/2)(x - 5/4 lam)_+^2 s^2, (lam/30)(x - 5/4 lam)_+ s)`. -/
theorem dual_solo_tilt_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (v : E) (u : Fin m → E) (j0 : Fin m) (lam x : ℝ) (z : Fin m → ℝ)
    (hv : ‖v‖ = 1) (hu : ∀ j, ‖u j‖ = 1) (hlam : 0 < lam) (hx : 0 ≤ x) (hz : ∀ j, 0 ≤ z j)
    (hc_gt : 4 / 5 < ⟪u j0, v⟫) (hother : ∀ j, j ≠ j0 → ⟪u j, v⟫ ≤ 4 / 5) :
    min ((max (x - (5 / 4) * lam) 0) ^ 2 * (1 - ⟪u j0, v⟫ ^ 2) / 2)
        ((lam / 30) * max (x - (5 / 4) * lam) 0 * Real.sqrt (1 - ⟪u j0, v⟫ ^ 2))
      ≤ codingObj (x • v) u lam z - gLam lam x := by
  set c : ℝ := ⟪u j0, v⟫
  have hc_le1 : c ≤ 1 := by
    have hcs := real_inner_le_norm (u j0) v
    rw [hu j0, hv, mul_one] at hcs
    exact hcs
  have hc_pos : 0 < c := by linarith
  have hs_nonneg : 0 ≤ 1 - c ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hs_nonneg
  have hs_lt35 : s < 3 / 5 := by
    have h1 : s ^ 2 < (3 / 5 : ℝ) ^ 2 := by rw [hs_sq]; nlinarith
    nlinarith [sq_nonneg (s - 3 / 5)]
  -- First handle x ≤ (5/4)*lam or s = 0, where the RHS is ≥ 0 by radial_cost_lower_bound
  have hrad : 0 ≤ codingObj (x • v) u lam z - gLam lam x := by
    have hr := radial_cost_lower_bound (x • v) u lam z hlam hu hz
    rw [norm_smul, Real.norm_of_nonneg hx, hv, mul_one] at hr
    linarith
  by_cases hxle : x ≤ (5 / 4) * lam
  · have hm : max (x - (5 / 4) * lam) 0 = 0 := max_eq_right (by linarith)
    rw [hm]; simp [hrad]
  push Not at hxle
  have hm : max (x - (5 / 4) * lam) 0 = x - (5 / 4) * lam := max_eq_left (by linarith)
  rw [hm]
  by_cases hs_zero : s = 0
  · have h1c : 1 - c ^ 2 = 0 := by rw [← hs_sq, hs_zero]; norm_num
    rw [h1c, hs_zero]; simp [hrad]
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
  have hxc_gt : lam / c < x := by
    have : lam / c < (5 / 4) * lam := by
      rw [div_lt_iff₀ hc_pos]; nlinarith
    linarith
  -- Subcase 1: 4/5 < c < 9/10 — the radial-directional bound alone already beats the linear branch!
  by_cases hc_mid : c < 9 / 10
  · refine le_trans (min_le_right _ _) ?_
    set r0 : E := (lam / c) • v
    have hfeas0 : ∀ j, ⟪u j, r0⟫ ≤ lam := by
      intro j
      rw [real_inner_smul_right]
      have hj : ⟪u j, v⟫ ≤ c := by
        by_cases hjeq : j = j0
        · rw [hjeq]
        · linarith [hother j hjeq]
      calc
        (lam / c) * ⟪u j, v⟫ ≤ (lam / c) * c :=
          mul_le_mul_of_nonneg_left hj (div_nonneg hlam.le hc_pos.le)
        _ = lam := by field_simp [hc_pos.ne']
    have hdual0 := dual_lower_bound (x • v) r0 u lam z hz hfeas0
    have hval0 : ⟪x • v, r0⟫ - ‖r0‖ ^ 2 / 2 = gLam (lam / c) x := by
      have h1 : ⟪x • v, r0⟫ = x * (lam / c) := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
      have h2 : ‖r0‖ = lam / c := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hlam.le hc_pos.le), hv, mul_one]
      rw [h1, h2]
      unfold gLam
      rw [max_eq_left (by linarith : 0 ≤ x - lam / c)]; ring
    have hforce := directional_forcing_lower_bound lam c x hlam hc_pos (by linarith)
    have hmaxc : max (x - lam / c) 0 = x - lam / c := max_eq_left (by linarith)
    rw [hmaxc] at hforce
    have hcmp1 : x - (5 / 4) * lam ≤ x - lam / c := by
      have : lam / c < (5 / 4) * lam := by rw [div_lt_iff₀ hc_pos]; nlinarith
      linarith
    have hcmp2 : (1 - c) / c ≥ 1 / 9 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) hc_pos]; linarith
    have hxm_pos : 0 < x - (5 / 4) * lam := by linarith
    have hprod : (lam / 30) * (x - (5 / 4) * lam) * s ≤ lam * ((1 - c) / c) * (x - lam / c) := by
      have h30 : lam / 30 * s ≤ lam * ((1 - c) / c) := by nlinarith
      have hstep1 : (lam / 30) * (x - (5 / 4) * lam) * s = (lam / 30 * s) * (x - (5 / 4) * lam) := by ring
      rw [hstep1]
      calc
        (lam / 30 * s) * (x - (5 / 4) * lam)
            ≤ (lam * ((1 - c) / c)) * (x - (5 / 4) * lam) :=
              mul_le_mul_of_nonneg_right h30 hxm_pos.le
        _ ≤ (lam * ((1 - c) / c)) * (x - lam / c) :=
              mul_le_mul_of_nonneg_left hcmp1 (by nlinarith)
    linarith
  -- Subcase 2: c ≥ 9/10 — use the explicit 2D dual vector r(beta) = alpha(beta) v + beta e_perp!
  push Not at hc_mid
  set wperp : E := u j0 - c • v
  have hw_orth : ⟪wperp, v⟫ = 0 := by
    rw [show wperp = u j0 - c • v from rfl, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv]
    ring
  have hw_norm_sq : ‖wperp‖ ^ 2 = s ^ 2 := by
    rw [show wperp = u j0 - c • v from rfl, norm_sub_sq_real, hu j0,
        norm_smul, Real.norm_of_nonneg hc_pos.le, hv, mul_one,
        real_inner_smul_right, hs_sq]
    ring
  have hw_norm : ‖wperp‖ = s := by
    nlinarith [norm_nonneg wperp, hs0]
  set eperp : E := (-(1 / s)) • wperp
  have he_norm : ‖eperp‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hs_pos), hw_norm]
    field_simp [hs_pos.ne']
  have he_orth : ⟪eperp, v⟫ = 0 := by
    rw [real_inner_smul_left, hw_orth, mul_zero]
  have hv_orth : ⟪v, eperp⟫ = 0 := by
    rw [real_inner_comm]; exact he_orth
  have hu0_eperp : ⟪u j0, eperp⟫ = -s := by
    have hdecomp : u j0 = c • v + wperp := by simp [wperp]
    rw [hdecomp, inner_add_left, real_inner_smul_left, hv_orth, mul_zero, zero_add]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm_sq]
    field_simp [hs_pos.ne']
  -- Define beta_max and beta_star
  set bmax : ℝ := lam * (c - 4 / 5) / (c + (4 / 5) * s)
  have hden_pos : 0 < c + (4 / 5) * s := by linarith
  have hbmax_ge : lam / 15 ≤ bmax := by
    rw [show bmax = lam * (c - 4 / 5) / (c + (4 / 5) * s) from rfl,
        div_le_div_iff₀ (by norm_num : (0 : ℝ) < 15) hden_pos]
    nlinarith
  have hbmax_pos : 0 < bmax := by linarith
  set bstar : ℝ := (x * c - lam) * s
  have hbstar_pos : 0 < bstar := by
    have : lam < x * c := by
      have := (div_lt_iff₀ hc_pos).mp hxc_gt
      linarith
    exact mul_pos (by linarith) hs_pos
  set beta : ℝ := min bstar bmax
  have hbeta_pos : 0 < beta := lt_min hbstar_pos hbmax_pos
  set alpha : ℝ := (lam + beta * s) / c
  have halpha_pos : 0 < alpha := div_pos (by nlinarith) hc_pos
  set r : E := alpha • v + beta • eperp
  -- Verify dual feasibility of r against all atoms u j
  have hfeas : ∀ j, ⟪u j, r⟫ ≤ lam := by
    intro j
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    by_cases hjeq : j = j0
    · rw [hjeq, hu0_eperp]
      have : alpha * c + beta * (-s) = lam := by
        rw [show alpha = (lam + beta * s) / c from rfl]
        field_simp [hc_pos.ne']; ring
      linarith
    · have h1 : ⟪u j, v⟫ ≤ 4 / 5 := hother j hjeq
      have h2 : ⟪u j, eperp⟫ ≤ 1 := by
        have hcs := real_inner_le_norm (u j) eperp
        rw [hu j, he_norm, mul_one] at hcs
        exact hcs
      have hbound : alpha * ⟪u j, v⟫ + beta * ⟪u j, eperp⟫ ≤ alpha * (4 / 5) + beta := by
        nlinarith [mul_le_mul_of_nonneg_left h1 halpha_pos.le,
                   mul_le_mul_of_nonneg_left h2 hbeta_pos.le]
      have hle_bmax : beta ≤ bmax := min_le_right _ _
      have hlin_b : beta * (c + (4 / 5) * s) ≤ lam * (c - 4 / 5) :=
        (le_div_iff₀ hden_pos).mp hle_bmax
      have hcalc : alpha * (4 / 5) + beta ≤ lam := by
        rw [show alpha = (lam + beta * s) / c from rfl, div_mul_eq_mul_div,
            div_add' _ _ _ hc_pos.ne', div_le_iff₀ hc_pos]
        linarith
      linarith
  have hdual := dual_lower_bound (x • v) r u lam z hz hfeas
  -- Compute ⟪x • v, r⟫ - ‖r‖^2 / 2 - gLam lam x explicitly!
  have hr_inner : ⟪x • v, r⟫ = alpha * x := by
    rw [inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv, hv_orth]
    ring
  have hr_norm_sq : ‖r‖ ^ 2 = alpha ^ 2 + beta ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg halpha_pos.le,
        Real.norm_of_nonneg hbeta_pos.le, hv, he_norm, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hv_orth]
    ring
  -- Exact polynomial identity: (alpha*x - (alpha^2 + beta^2)/2) - gLam (lam/c) x = beta*(2*bstar - beta)/(2*c^2)
  have hq_id : (alpha * x - (alpha ^ 2 + beta ^ 2) / 2) - gLam (lam / c) x =
      beta * (2 * bstar - beta) / (2 * c ^ 2) :=
    dual_quad_identity c s x lam beta hc_pos.ne' hs_sq hxc_gt.le
  have hglam_diff : 0 ≤ gLam (lam / c) x - gLam lam x := by
    have hmono : lam ≤ lam / c := (le_div_iff₀ hc_pos).mpr (by
      calc lam * c ≤ lam * 1 := mul_le_mul_of_nonneg_left hc_le1 hlam.le
      _ = lam := mul_one lam)
    linarith [gLam_mono_lam lam (lam / c) x hmono]
  have hge_q : beta * (2 * bstar - beta) / (2 * c ^ 2) ≤ codingObj (x • v) u lam z - gLam lam x := by
    linarith
  -- Now lower-bound beta * (2 * bstar - beta) / (2 * c^2) by the minimum of the two branches
  have hxm_le : x - (5 / 4) * lam ≤ x - lam / c := by
    have hdiv : lam / c < (5 / 4) * lam := (div_lt_iff₀ hc_pos).mpr (by
      have h1 : (1 : ℝ) < (5 / 4) * c := by linarith
      calc lam = 1 * lam := (one_mul lam).symm
      _ < ((5 / 4) * c) * lam := mul_lt_mul_of_pos_right h1 hlam
      _ = (5 / 4) * lam * c := by ring)
    linarith
  have hxm_pos : 0 < x - (5 / 4) * lam := by linarith
  by_cases hbranch : bstar ≤ bmax
  · refine le_trans (min_le_left _ _) ?_
    have hbeq : beta = bstar := min_eq_left hbranch
    rw [hbeq] at hge_q
    have hsimp : bstar * (2 * bstar - bstar) / (2 * c ^ 2) = (x - lam / c) ^ 2 * s ^ 2 / 2 := by
      rw [show bstar = (x * c - lam) * s from rfl]
      field_simp [hc_pos.ne']; ring
    rw [hsimp, hs_sq] at hge_q
    have hsq_le : (x - (5 / 4) * lam) ^ 2 ≤ (x - lam / c) ^ 2 :=
      pow_le_pow_left₀ hxm_pos.le hxm_le 2
    have hmul : (x - (5 / 4) * lam) ^ 2 * (1 - c ^ 2) / 2 ≤ (x - lam / c) ^ 2 * (1 - c ^ 2) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_le hs_nonneg) (by norm_num)
    exact le_trans hmul hge_q
  · push Not at hbranch
    refine le_trans (min_le_right _ _) ?_
    have hbeq : beta = bmax := min_eq_right hbranch.le
    rw [hbeq] at hge_q
    have h2b : bstar ≤ 2 * bstar - bmax := by linarith
    have hstep1 : bmax * bstar / (2 * c ^ 2) ≤ bmax * (2 * bstar - bmax) / (2 * c ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h2b hbmax_pos.le
    have hstep2 : (lam / 30) * (x - (5 / 4) * lam) * s ≤ bmax * bstar / (2 * c ^ 2) := by
      have hrewrite : bmax * bstar / (2 * c ^ 2) = (bmax / (2 * c)) * (x - lam / c) * s := by
        rw [show bstar = (x * c - lam) * s from rfl]
        field_simp [hc_pos.ne']
      rw [hrewrite]
      have hlam30 : lam / 30 ≤ bmax / (2 * c) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 30) (by linarith : 0 < 2 * c)]
        calc lam * (2 * c) ≤ lam * 2 := by linarith [mul_le_mul_of_nonneg_left hc_le1 hlam.le]
        _ = (lam / 15) * 30 := by ring
        _ ≤ bmax * 30 := mul_le_mul_of_nonneg_right hbmax_ge (by norm_num)
      have h1 : (lam / 30) * (x - (5 / 4) * lam) ≤ (bmax / (2 * c)) * (x - (5 / 4) * lam) :=
        mul_le_mul_of_nonneg_right hlam30 hxm_pos.le
      have h2 : (bmax / (2 * c)) * (x - (5 / 4) * lam) ≤ (bmax / (2 * c)) * (x - lam / c) :=
        mul_le_mul_of_nonneg_left hxm_le (div_nonneg hbmax_pos.le (by linarith : 0 ≤ 2 * c))
      exact mul_le_mul_of_nonneg_right (le_trans h1 h2) hs0
    exact le_trans hstep2 (le_trans hstep1 hge_q)

/-! ## Pillar 3: Overcomplete Localization Geometry & Bessel/Schur Bounds -/

/-- Pairwise disjointness of `1/5`-caps when coherence `mu < 1/5`. -/
theorem cap_disjointness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v1 v2 : E) (mu : ℝ)
    (hu : ‖u‖ = 1) (hv1 : ‖v1‖ = 1) (hv2 : ‖v2‖ = 1)
    (hmu : mu < 1 / 5) (hcoh : ⟪v1, v2⟫ ≤ mu)
    (h1 : 4 / 5 < ⟪u, v1⟫) (h2 : 4 / 5 < ⟪u, v2⟫) : False := by
  have hd1 : ‖v1 - u‖ ^ 2 < 2 / 5 := by
    rw [norm_sub_sq_real, hv1, hu, real_inner_comm]
    linarith
  have hd2 : ‖u - v2‖ ^ 2 < 2 / 5 := by
    rw [norm_sub_sq_real, hu, hv2]
    linarith
  have htri : ‖v1 - v2‖ ≤ ‖v1 - u‖ + ‖u - v2‖ := by
    have heq : v1 - v2 = (v1 - u) + (u - v2) := by abel
    rw [heq]
    exact norm_add_le _ _
  have hsq : ‖v1 - v2‖ ^ 2 ≤ 2 * (‖v1 - u‖ ^ 2 + ‖u - v2‖ ^ 2) := by
    have hnn0 := norm_nonneg (v1 - v2)
    have hnn1 := norm_nonneg (v1 - u)
    have hnn2 := norm_nonneg (u - v2)
    nlinarith [sq_nonneg (‖v1 - u‖ - ‖u - v2‖)]
  have h12 : ‖v1 - v2‖ ^ 2 = 2 - 2 * ⟪v1, v2⟫ := by
    rw [norm_sub_sq_real, hv1, hv2]; ring
  linarith

/-- Exact atom counting identity for any pairwise-disjoint family of cap sets `C : Fin m → Finset (Fin m)`. -/
theorem atom_counting_identity {m : ℕ} (C : Fin m → Finset (Fin m))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) :
    let Ufree := univ \ (univ.biUnion C)
    let R2 := univ.filter fun i => 2 ≤ (C i).card
    let B := univ.filter fun i => C i = ∅
    Ufree.card + ∑ i ∈ R2, ((C i).card - 1) = B.card ∧
    Ufree.card ≤ B.card ∧
    ∑ i ∈ R2, (C i).card ≤ 2 * B.card := by
  intro Ufree R2 B
  have hbi : (univ.biUnion C).card = ∑ i : Fin m, (C i).card :=
    card_biUnion fun i _ j _ hij => hdisj hij
  have hsub : univ.biUnion C ⊆ (univ : Finset (Fin m)) := subset_univ _
  have hufree : Ufree.card + (univ.biUnion C).card = m := by
    have := card_sdiff_add_card_eq_card hsub
    simpa [Ufree] using this
  -- Partition univ into B (card 0), R1 (card 1), and R2 (card ≥ 2)
  set R1 := univ.filter fun i => (C i).card = 1
  have hpart : ∀ i : Fin m,
      (if C i = ∅ then 1 else 0) + (C i).card =
        1 + if 2 ≤ (C i).card then (C i).card - 1 else 0 := by
    intro i
    by_cases h0 : C i = ∅
    · simp [h0]
    · have hpos : 1 ≤ (C i).card :=
        Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h0))
      by_cases h2 : 2 ≤ (C i).card
      · simp [h0, h2]; omega
      · have h1 : (C i).card = 1 := by omega
        simp [h0, h1]
  have hsum_eq : (∑ i : Fin m, if C i = ∅ then 1 else 0) + ∑ i : Fin m, (C i).card =
      (∑ _i : Fin m, 1) + ∑ i : Fin m, if 2 ≤ (C i).card then (C i).card - 1 else 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => hpart i
  have hB : (∑ i : Fin m, if C i = ∅ then 1 else 0) = B.card := by
    simp [B]
  have hR2 : (∑ i : Fin m, if 2 ≤ (C i).card then (C i).card - 1 else 0) =
      ∑ i ∈ R2, ((C i).card - 1) := by
    rw [← sum_filter]
  have hm : (∑ _i : Fin m, 1) = m := by simp
  rw [hB, hR2, hm] at hsum_eq
  have hid : Ufree.card + ∑ i ∈ R2, ((C i).card - 1) = B.card := by omega
  have hR2_le : ∑ i ∈ R2, (C i).card ≤ 2 * ∑ i ∈ R2, ((C i).card - 1) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h2 : 2 ≤ (C i).card := (mem_filter.mp hi).2
    omega
  exact ⟨hid, by omega, by omega⟩

/-- Coherence-controlled Bessel cardinality bound: for unit vector `u` and coherence-`mu`
unit vectors `v i` (`i ∈ H`) with `⟪u, v i⟫ ≥ tau > 0` and `mu ≤ tau^2 / 2`, `|H| ≤ 2 / tau^2`. -/
theorem bessel_cardinality_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (u : E) (v : Fin m → E) (H : Finset (Fin m)) (mu tau : ℝ)
    (hu : ‖u‖ = 1) (hv : ∀ i ∈ H, ‖v i‖ = 1) (htau : 0 < tau)
    (hmu : mu ≤ tau ^ 2 / 2)
    (hcoh : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ⟪v i, v j⟫ ≤ mu)
    (halign : ∀ i ∈ H, tau ≤ ⟪u, v i⟫) :
    (H.card : ℝ) ≤ 2 / tau ^ 2 := by
  set z : E := ∑ i ∈ H, v i
  have hlhs : (H.card : ℝ) * tau ≤ ⟪u, z⟫ := by
    rw [show z = ∑ i ∈ H, v i from rfl, inner_sum]
    calc
      (H.card : ℝ) * tau = ∑ _i ∈ H, tau := by simp
      _ ≤ ∑ i ∈ H, ⟪u, v i⟫ := sum_le_sum fun i hi => halign i hi
  have hnorm_sq : ‖z‖ ^ 2 ≤ (H.card : ℝ) + (H.card : ℝ) * ((H.card : ℝ) - 1) * mu := by
    rw [← real_inner_self_eq_norm_sq, show z = ∑ i ∈ H, v i from rfl, sum_inner]
    have hinner_exp : ∑ i ∈ H, ⟪v i, ∑ j ∈ H, v j⟫ =
        ∑ i ∈ H, (⟪v i, v i⟫ + ∑ j ∈ H.erase i, ⟪v i, v j⟫) := by
      refine sum_congr rfl fun i hi => ?_
      rw [inner_sum, ← add_sum_erase _ _ hi]
    rw [hinner_exp]
    have hbound_i : ∀ i ∈ H, ⟪v i, v i⟫ + ∑ j ∈ H.erase i, ⟪v i, v j⟫ ≤
        1 + ((H.card : ℝ) - 1) * mu := by
      intro i hi
      rw [real_inner_self_eq_norm_sq, hv i hi, one_pow]
      have hcard : ((H.erase i).card : ℝ) = (H.card : ℝ) - 1 := by
        rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
      have hsum : ∑ j ∈ H.erase i, ⟪v i, v j⟫ ≤ ∑ _j ∈ H.erase i, mu :=
        sum_le_sum fun j hj => hcoh i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
      rw [sum_const, nsmul_eq_mul, hcard] at hsum
      linarith
    calc
      ∑ i ∈ H, (⟪v i, v i⟫ + ∑ j ∈ H.erase i, ⟪v i, v j⟫)
          ≤ ∑ _i ∈ H, (1 + ((H.card : ℝ) - 1) * mu) := sum_le_sum hbound_i
      _ = (H.card : ℝ) * (1 + ((H.card : ℝ) - 1) * mu) := by rw [sum_const, nsmul_eq_mul]
      _ = (H.card : ℝ) + (H.card : ℝ) * ((H.card : ℝ) - 1) * mu := by ring
  have hcs : ⟪u, z⟫ ^ 2 ≤ ‖z‖ ^ 2 := by
    have h1 := real_inner_le_norm u z
    rw [hu, one_mul] at h1
    have h0 : 0 ≤ (H.card : ℝ) * tau := mul_nonneg (Nat.cast_nonneg _) htau.le
    nlinarith
  have hcard_nn : 0 ≤ (H.card : ℝ) := Nat.cast_nonneg _
  by_cases hH0 : H.card = 0
  · rw [hH0, Nat.cast_zero]; positivity
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH0)
  have hH_ge1 : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hH0
  have hquad : ((H.card : ℝ) * tau) ^ 2 ≤ (H.card : ℝ) + (H.card : ℝ) * ((H.card : ℝ) - 1) * mu := by
    have h0 : 0 ≤ (H.card : ℝ) * tau := mul_nonneg hcard_nn htau.le
    nlinarith
  have hmu_term : (H.card : ℝ) * ((H.card : ℝ) - 1) * mu ≤ (H.card : ℝ) ^ 2 * (tau ^ 2 / 2) := by
    have h1 : (H.card : ℝ) * ((H.card : ℝ) - 1) * mu ≤ (H.card : ℝ) * ((H.card : ℝ) - 1) * (tau ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hmu (mul_nonneg hcard_nn (by linarith))
    nlinarith
  have hlin : (H.card : ℝ) * (tau ^ 2 / 2) ≤ 1 := by
    nlinarith
  rw [le_div_iff₀ (sq_pos_of_pos htau)]
  linarith

/-- Coherence-controlled `l2` frame bound on `H`: if `(|H| - 1) * mu ≤ 1` and `a i = ⟪u, v i⟫ ≥ 0`,
then `∑ i ∈ H, a i ^ 2 ≤ 2`. -/
theorem bessel_l2_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (u : E) (v : Fin m → E) (H : Finset (Fin m)) (mu : ℝ)
    (hu : ‖u‖ = 1) (hv : ∀ i ∈ H, ‖v i‖ = 1) (hmu0 : 0 ≤ mu)
    (hcoh : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ⟪v i, v j⟫ ≤ mu)
    (ha : ∀ i ∈ H, 0 ≤ ⟪u, v i⟫)
    (hsize : ((H.card : ℝ) - 1) * mu ≤ 1) :
    ∑ i ∈ H, ⟪u, v i⟫ ^ 2 ≤ 2 := by
  set a : Fin m → ℝ := fun i => ⟪u, v i⟫
  set S2 : ℝ := ∑ i ∈ H, a i ^ 2
  have hS2_nn : 0 ≤ S2 := sum_nonneg fun i _ => sq_nonneg _
  set w : E := ∑ i ∈ H, a i • v i
  have hinner : ⟪u, w⟫ = S2 := by
    rw [show w = ∑ i ∈ H, a i • v i from rfl, inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]; ring
  have hwnorm : ‖w‖ ^ 2 ≤ 2 * S2 := by
    rw [← real_inner_self_eq_norm_sq, show w = ∑ i ∈ H, a i • v i from rfl, sum_inner]
    have hexp : ∑ i ∈ H, ⟪a i • v i, ∑ j ∈ H, a j • v j⟫ =
        ∑ i ∈ H, (a i ^ 2 + ∑ j ∈ H.erase i, a i * a j * ⟪v i, v j⟫) := by
      refine sum_congr rfl fun i hi => ?_
      rw [inner_sum, ← add_sum_erase _ _ hi]
      congr 1
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv i hi]
        ring
      · refine sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hexp, sum_add_distrib]
    have hoff : ∑ i ∈ H, ∑ j ∈ H.erase i, a i * a j * ⟪v i, v j⟫ ≤
        ∑ i ∈ H, ∑ j ∈ H.erase i, ((a i ^ 2 + a j ^ 2) / 2) * mu := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have hjH : j ∈ H := mem_of_mem_erase hj
      have hij : i ≠ j := (ne_of_mem_erase hj).symm
      have h1 : a i * a j * ⟪v i, v j⟫ ≤ a i * a j * mu :=
        mul_le_mul_of_nonneg_left (hcoh i hi j hjH hij) (mul_nonneg (ha i hi) (ha j hjH))
      have ham : a i * a j ≤ (a i ^ 2 + a j ^ 2) / 2 := by nlinarith [sq_nonneg (a i - a j)]
      calc
        a i * a j * ⟪v i, v j⟫ ≤ a i * a j * mu := h1
        _ ≤ ((a i ^ 2 + a j ^ 2) / 2) * mu := mul_le_mul_of_nonneg_right ham hmu0
    -- Compute ∑ i ∈ H, ∑ j ∈ H.erase i, ((a i^2 + a j^2)/2)*mu = ((|H| - 1) * mu) * S2
    have hsum_ai : ∑ i ∈ H, ∑ _j ∈ H.erase i, a i ^ 2 = ((H.card : ℝ) - 1) * S2 := by
      by_cases hH0 : H.card = 0
      · have hHe : H = ∅ := card_eq_zero.mp hH0
        simp [hHe, S2]
      have hne : H.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hH0)
      calc
        ∑ i ∈ H, ∑ _j ∈ H.erase i, a i ^ 2
            = ∑ i ∈ H, ((H.erase i).card : ℝ) * a i ^ 2 := by
              refine sum_congr rfl fun i _ => by simp
        _ = ∑ i ∈ H, ((H.card : ℝ) - 1) * a i ^ 2 := by
              refine sum_congr rfl fun i hi => ?_
              rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr hne), Nat.cast_one]
        _ = ((H.card : ℝ) - 1) * S2 := by rw [← mul_sum]
    have hsum_aj : ∑ i ∈ H, ∑ j ∈ H.erase i, a j ^ 2 = ((H.card : ℝ) - 1) * S2 := by
      have hswap : ∑ i ∈ H, ∑ j ∈ H.erase i, a j ^ 2 = ∑ i ∈ H, ∑ j ∈ H, (if j ≠ i then a j ^ 2 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter]; congr 1; ext j; simp [and_comm]
      rw [hswap, sum_comm]
      have hinner2 : ∀ j ∈ H, ∑ i ∈ H, (if j ≠ i then a j ^ 2 else 0) =
          ∑ _i ∈ H.erase j, a j ^ 2 := by
        intro j _
        rw [← sum_filter]; congr 1; ext i; simp [ne_comm, and_comm]
      rw [sum_congr rfl hinner2]
      exact hsum_ai
    have hoff_eq : ∑ i ∈ H, ∑ j ∈ H.erase i, ((a i ^ 2 + a j ^ 2) / 2) * mu =
        (((H.card : ℝ) - 1) * mu) * S2 := by
      have h1 : ∀ i ∈ H, ∑ j ∈ H.erase i, ((a i ^ 2 + a j ^ 2) / 2) * mu =
          ((∑ _j ∈ H.erase i, a i ^ 2) + (∑ j ∈ H.erase i, a j ^ 2)) * (mu / 2) := by
        intro i _
        rw [← sum_add_distrib, sum_mul]
        refine sum_congr rfl fun j _ => by ring
      rw [sum_congr rfl h1, ← sum_mul, sum_add_distrib, hsum_ai, hsum_aj]
      ring
    have hbound : (((H.card : ℝ) - 1) * mu) * S2 ≤ S2 := by
      nlinarith [mul_le_mul_of_nonneg_right hsize hS2_nn]
    linarith
  have hcs : ⟪u, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 := real_inner_le_norm u w
    rw [hu, one_mul] at h1
    nlinarith [hinner, hS2_nn]
  rw [hinner] at hcs
  nlinarith

/-- Pairwise product lower bound: if `∑_{i ∈ S} a i ≥ 9/10` and `0 ≤ a i ≤ 4/5`,
then the off-diagonal sum `∑_{i ∈ S} ∑_{j ∈ S.erase i} a i * a j ≥ 9/100`. -/
theorem pairwise_product_lower_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℝ)
    (hnn : ∀ i ∈ S, 0 ≤ a i) (hub : ∀ i ∈ S, a i ≤ 4 / 5)
    (hsum : 9 / 10 ≤ ∑ i ∈ S, a i) :
    9 / 100 ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, a i * a j := by
  set T : ℝ := ∑ i ∈ S, a i
  have hdiag : ∑ i ∈ S, a i ^ 2 ≤ (4 / 5) * T := by
    rw [show T = ∑ i ∈ S, a i from rfl, mul_sum]
    refine sum_le_sum fun i hi => ?_
    nlinarith [hnn i hi, hub i hi]
  have hid : T ^ 2 = (∑ i ∈ S, a i ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, a i * a j := by
    rw [sq, show T = ∑ i ∈ S, a i from rfl, sum_mul]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, ← add_sum_erase _ _ hi, sq]
  nlinarith

/-- Schur co-occurrence bound: for nonnegative `q i j = q j i` with row sums `≤ R` on `H`,
`∑_{i ∈ H} ∑_{j ∈ H.erase i} q i j * a i * a j ≤ R * ∑_{i ∈ H} a i ^ 2`. -/
theorem schur_cooccurrence_bound {ι : Type*} [DecidableEq ι] (H : Finset ι)
    (q : ι → ι → ℝ) (a : ι → ℝ) (R : ℝ)
    (hq_nn : ∀ i ∈ H, ∀ j ∈ H, 0 ≤ q i j)
    (hq_comm : ∀ i ∈ H, ∀ j ∈ H, q i j = q j i)
    (hrow : ∀ i ∈ H, ∑ j ∈ H.erase i, q i j ≤ R) :
    ∑ i ∈ H, ∑ j ∈ H.erase i, q i j * a i * a j ≤ R * ∑ i ∈ H, a i ^ 2 := by
  have ham : ∑ i ∈ H, ∑ j ∈ H.erase i, q i j * a i * a j ≤
      ∑ i ∈ H, ∑ j ∈ H.erase i, q i j * ((a i ^ 2 + a j ^ 2) / 2) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have hjH : j ∈ H := mem_of_mem_erase hj
    have hq := hq_nn i hi j hjH
    nlinarith [sq_nonneg (a i - a j)]
  have hsplit : ∑ i ∈ H, ∑ j ∈ H.erase i, q i j * ((a i ^ 2 + a j ^ 2) / 2) =
      (∑ i ∈ H, ∑ j ∈ H.erase i, q i j * a i ^ 2) / 2 +
      (∑ i ∈ H, ∑ j ∈ H.erase i, q i j * a j ^ 2) / 2 := by
    rw [← add_div, ← sum_add_distrib]
    have h1 : ∀ i ∈ H, ∑ j ∈ H.erase i, q i j * ((a i ^ 2 + a j ^ 2) / 2) =
        ((∑ j ∈ H.erase i, q i j * a i ^ 2) + (∑ j ∈ H.erase i, q i j * a j ^ 2)) / 2 := by
      intro i _
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl h1, sum_div]
  have hswap : ∑ i ∈ H, ∑ j ∈ H.erase i, q i j * a j ^ 2 =
      ∑ i ∈ H, ∑ j ∈ H.erase i, q i j * a i ^ 2 := by
    have h1 : ∑ i ∈ H, ∑ j ∈ H.erase i, q i j * a j ^ 2 =
        ∑ i ∈ H, ∑ j ∈ H, (if j ≠ i then q i j * a j ^ 2 else 0) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]; congr 1; ext j; simp [and_comm]
    rw [h1, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have h2 : ∑ i ∈ H, (if j ≠ i then q i j * a j ^ 2 else 0) =
        ∑ i ∈ H.erase j, q j i * a j ^ 2 := by
      rw [← sum_filter]
      have hfilt : H.filter (fun i => j ≠ i) = H.erase j := by
        ext i; simp [ne_comm, and_comm]
      rw [hfilt]
      refine sum_congr rfl fun i hi => ?_
      rw [hq_comm i (mem_of_mem_erase hi) j hj]
    exact h2
  have hrow_bound : ∑ i ∈ H, ∑ j ∈ H.erase i, q i j * a i ^ 2 ≤ R * ∑ i ∈ H, a i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  linarith

/-- Elementary quadratic slack bound and angle-to-tolerance conversion. -/
theorem quadratic_slack_and_angle (A B s c eps : ℝ)
    (hA : 0 < A) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (heps : 0 ≤ eps) :
    -(B ^ 2 / (4 * A)) ≤ A * s ^ 2 - B * s ∧
    (1 - c > eps → Real.sqrt eps < Real.sqrt (1 - c ^ 2)) ∧
    (1 - c ≤ 1 - c ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsq : 0 ≤ (2 * A * s - B) ^ 2 := sq_nonneg _
    rw [neg_le_iff_add_nonneg, show A * s ^ 2 - B * s + B ^ 2 / (4 * A) =
      (2 * A * s - B) ^ 2 / (4 * A) by field_simp [hA.ne']; ring]
    exact div_nonneg hsq (by linarith)
  · intro hgt
    have h1 : eps < 1 - c ^ 2 := by nlinarith
    exact Real.sqrt_lt_sqrt heps h1
  · nlinarith

/-! ## Pillar 4: General Coefficient-Law Extreme-Ray Merge (`kappa(nu) > 0`) -/

private lemma align_from_sq_bound (ip delta a b kappa s_val u_norm : ℝ)
    (hb : 0 < b) (hu : 0 < u_norm) (hk : 0 < kappa) (hka : kappa = a / b)
    (hab : a ≤ b) (ha : 0 < a) (hden : u_norm ≤ b * (1 + kappa))
    (hip_le : ip ≤ 1) (hdelta : delta = kappa ^ 2 * s_val ^ 2 / (2 * (1 + kappa) ^ 2))
    (hsq_ge : a ^ 2 * s_val ^ 2 / u_norm ^ 2 ≤ 1 - ip ^ 2) :
    ip ≤ 1 - delta := by
  have h1k : 0 < 1 + kappa := by linarith
  have hu2 : 0 < u_norm ^ 2 := sq_pos_of_pos hu
  have hden2 : u_norm ^ 2 ≤ (b * (1 + kappa)) ^ 2 := by nlinarith
  have hk2 : kappa ^ 2 * b ^ 2 = a ^ 2 := by rw [hka]; field_simp [hb.ne']
  have hstep : 2 * delta ≤ a ^ 2 * s_val ^ 2 / u_norm ^ 2 := by
    have h2d : 2 * delta = kappa ^ 2 * s_val ^ 2 / (1 + kappa) ^ 2 := by
      rw [hdelta]; field_simp [h1k.ne']
    rw [h2d, div_le_div_iff₀ (sq_pos_of_pos h1k) hu2]
    have h1 : kappa ^ 2 * s_val ^ 2 * u_norm ^ 2 ≤
        kappa ^ 2 * s_val ^ 2 * (b * (1 + kappa)) ^ 2 :=
      mul_le_mul_of_nonneg_left hden2 (by positivity)
    have h2 : kappa ^ 2 * s_val ^ 2 * (b * (1 + kappa)) ^ 2 =
        a ^ 2 * s_val ^ 2 * (1 + kappa) ^ 2 := by
      linear_combination s_val ^ 2 * (1 + kappa) ^ 2 * hk2
    linarith
  have _ := hab; have _ := ha
  nlinarith

/-- For unit vectors `v1, v2` at angle `theta ∈ (0, pi)` and support bounds `0 < a ≤ b`
with aspect ratio `kappa = a / b`, the extreme ray `w = (a v1 + b v2) / ‖a v1 + b v2‖`:
1. is a well-defined unit vector,
2. positively spans every `x1 v1 + x2 v2` for `x1, x2 ∈ [a, b]` together with `v1` at
   strictly lower `l1` cost than `x1 + x2`,
3. is a `(0, delta)`-merge of `(v1, v2)` with `delta = kappa^2 * sin(theta)^2 / (2*(1 + kappa)^2) > 0`. -/
theorem extreme_ray_merge_properties {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v1 v2 : E) (theta a b : ℝ)
    (hv1 : ‖v1‖ = 1) (hv2 : ‖v2‖ = 1)
    (ht0 : 0 < theta) (htpi : theta < π) (hip : ⟪v1, v2⟫ = Real.cos theta)
    (ha : 0 < a) (hab : a ≤ b) :
    let u := a • v1 + b • v2
    let kappa := a / b
    let delta := kappa ^ 2 * Real.sin theta ^ 2 / (2 * (1 + kappa) ^ 2)
    0 < ‖u‖ ∧ 0 < delta ∧
    let w := (1 / ‖u‖) • u
    ‖w‖ = 1 ∧
    (∀ x1 x2 : ℝ, a ≤ x1 → x1 ≤ b → a ≤ x2 → x2 ≤ b →
      0 ≤ x1 - kappa * x2 ∧ 0 ≤ (‖u‖ / b) * x2 ∧
      (x1 - kappa * x2) • v1 + ((‖u‖ / b) * x2) • w = x1 • v1 + x2 • v2 ∧
      (x1 - kappa * x2) + (‖u‖ / b) * x2 < x1 + x2) ∧
    (delta ≤ a / ‖u‖ ∧ delta ≤ b / ‖u‖ ∧ ⟪w, v1⟫ ≤ 1 - delta ∧ ⟪w, v2⟫ ≤ 1 - delta) := by
  intro u kappa delta
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsin_pos : 0 < Real.sin theta := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hcos_lt1 : Real.cos theta < 1 := by
    have hsc := Real.sin_sq_add_cos_sq theta
    nlinarith [sq_pos_of_pos hsin_pos, Real.cos_le_one theta]
  have hcos_gt : -1 < Real.cos theta := by
    have hsc := Real.sin_sq_add_cos_sq theta
    nlinarith [sq_pos_of_pos hsin_pos, Real.neg_one_le_cos theta]
  have hu_sq : ‖u‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos theta := by
    rw [show u = a • v1 + b • v2 from rfl, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, hv1, hv2, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hip]
    ring
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := by
    have h1 : (a - b) ^ 2 + 2 * a * b * (1 + Real.cos theta) = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos theta := by ring
    nlinarith [sq_nonneg (a - b), mul_pos (mul_pos ha hb) (by linarith : 0 < 1 + Real.cos theta)]
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (fun h => by rw [← h] at hu_sq_pos; norm_num at hu_sq_pos)
  have hu_lt_ab : ‖u‖ < a + b := by
    have hsq_lt : ‖u‖ ^ 2 < (a + b) ^ 2 := by
      rw [hu_sq]; nlinarith [mul_pos ha hb]
    nlinarith [sq_nonneg (‖u‖ - (a + b))]
  have hkappa_pos : 0 < kappa := div_pos ha hb
  have hkappa_le1 : kappa ≤ 1 := (div_le_one hb).mpr hab
  have hdelta_pos : 0 < delta := by positivity
  set w : E := (1 / ‖u‖) • u
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hu_pos.le)]
    field_simp [hu_pos.ne']
  refine ⟨hu_pos, hdelta_pos, hw_norm, ?_, ?_⟩
  · intro x1 x2 hx1a _hx1b hx2a hx2b
    have hcoeff1 : 0 ≤ x1 - kappa * x2 := by
      have : kappa * x2 ≤ a := by
        rw [show kappa = a / b from rfl, div_mul_eq_mul_div, div_le_iff₀ hb]
        nlinarith
      linarith
    have hx2_pos : 0 < x2 := lt_of_lt_of_le ha hx2a
    have hcoeff2 : 0 ≤ (‖u‖ / b) * x2 := by positivity
    have hrep : (x1 - kappa * x2) • v1 + ((‖u‖ / b) * x2) • w = x1 • v1 + x2 • v2 := by
      rw [show w = (1 / ‖u‖) • (a • v1 + b • v2) from rfl, smul_smul]
      have hsimp : (‖u‖ / b) * x2 * (1 / ‖u‖) = x2 / b := by field_simp [hu_pos.ne', hb.ne']
      rw [hsimp, smul_add, smul_smul, smul_smul]
      have h1 : (x2 / b) * a = kappa * x2 := by rw [show kappa = a / b from rfl]; field_simp [hb.ne']
      have h2 : (x2 / b) * b = x2 := by field_simp [hb.ne']
      rw [h1, h2, ← add_assoc, ← add_smul]
      simp
    have hstrict : (x1 - kappa * x2) + (‖u‖ / b) * x2 < x1 + x2 := by
      have hdiff : (‖u‖ / b - kappa) * x2 < x2 := by
        have hlt : ‖u‖ / b - kappa < 1 := by
          rw [show kappa = a / b from rfl, ← sub_div, div_lt_one hb]; linarith
        nlinarith [lt_of_lt_of_le ha hx2a]
      linarith
    exact ⟨hcoeff1, hcoeff2, hrep, hstrict⟩
  · -- Verify merge parameters: coefficients ≥ delta and alignments ≤ 1 - delta
    have hnorm_div : ‖u‖ / b ≤ 1 + kappa := by
      rw [show kappa = a / b from rfl, show 1 + a / b = (b + a) / b by field_simp [hb.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hb.le
    have hsin_le1 : Real.sin theta ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq theta, sq_nonneg (Real.cos theta)]
    have ha_ge : delta ≤ a / ‖u‖ := by
      have h1 : a / ‖u‖ = kappa / (‖u‖ / b) := by
        rw [show kappa = a / b from rfl]; field_simp [hb.ne', hu_pos.ne']
      rw [h1]
      have h2 : kappa / (1 + kappa) ≤ kappa / (‖u‖ / b) :=
        div_le_div_of_nonneg_left hkappa_pos.le (div_pos hu_pos hb) hnorm_div
      have h3 : delta ≤ kappa / (1 + kappa) := by
        rw [show delta = kappa ^ 2 * Real.sin theta ^ 2 / (2 * (1 + kappa) ^ 2) from rfl,
            div_le_div_iff₀ (by positivity) (by positivity)]
        have hk_sin : kappa ^ 2 * Real.sin theta ^ 2 ≤ kappa := by
          have : kappa ^ 2 ≤ kappa := by nlinarith
          nlinarith [sq_nonneg (Real.sin theta)]
        nlinarith [mul_le_mul_of_nonneg_right hk_sin (by linarith : 0 ≤ 1 + kappa)]
      linarith
    have hb_ge : delta ≤ b / ‖u‖ := by
      have : a / ‖u‖ ≤ b / ‖u‖ := div_le_div_of_nonneg_right hab hu_pos.le
      linarith
    have h21 : ⟪v2, v1⟫ = Real.cos theta := by rw [real_inner_comm]; exact hip
    have hw_v1 : ⟪w, v1⟫ = (a + b * Real.cos theta) / ‖u‖ := by
      rw [show w = (1 / ‖u‖) • (a • v1 + b • v2) from rfl, real_inner_smul_left,
          inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv1, h21]
      field_simp [hu_pos.ne']
    have hw_v2 : ⟪w, v2⟫ = (a * Real.cos theta + b) / ‖u‖ := by
      rw [show w = (1 / ‖u‖) • (a • v1 + b • v2) from rfl, real_inner_smul_left,
          inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv2, hip]
      field_simp [hu_pos.ne']
    have h1_w1_sq : 1 - ⟪w, v1⟫ ^ 2 = b ^ 2 * Real.sin theta ^ 2 / ‖u‖ ^ 2 := by
      rw [hw_v1]
      have hsc := Real.sin_sq_add_cos_sq theta
      field_simp [hu_pos.ne']
      linear_combination hu_sq - b ^ 2 * hsc
    have h1_w2_sq : 1 - ⟪w, v2⟫ ^ 2 = a ^ 2 * Real.sin theta ^ 2 / ‖u‖ ^ 2 := by
      rw [hw_v2]
      have hsc := Real.sin_sq_add_cos_sq theta
      field_simp [hu_pos.ne']
      linear_combination hu_sq - a ^ 2 * hsc
    have hw1_le1 : ⟪w, v1⟫ ≤ 1 := by
      have hcs := real_inner_le_norm w v1; rw [hw_norm, hv1, mul_one] at hcs; exact hcs
    have hw2_le1 : ⟪w, v2⟫ ≤ 1 := by
      have hcs := real_inner_le_norm w v2; rw [hw_norm, hv2, mul_one] at hcs; exact hcs
    have hden_ub : ‖u‖ ≤ b * (1 + kappa) := by
      have := (div_le_iff₀ hb).mp hnorm_div
      linarith
    have halign1 : ⟪w, v1⟫ ≤ 1 - delta := by
      have hsq : a ^ 2 * Real.sin theta ^ 2 / ‖u‖ ^ 2 ≤ 1 - ⟪w, v1⟫ ^ 2 := by
        rw [h1_w1_sq]
        apply div_le_div_of_nonneg_right _ hu_sq_pos.le
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab 2) (sq_nonneg (Real.sin theta))
      exact align_from_sq_bound ⟪w, v1⟫ delta a b kappa (Real.sin theta) ‖u‖
        hb hu_pos hkappa_pos rfl hab ha hden_ub hw1_le1 rfl hsq
    have halign2 : ⟪w, v2⟫ ≤ 1 - delta :=
      align_from_sq_bound ⟪w, v2⟫ delta a b kappa (Real.sin theta) ‖u‖
        hb hu_pos hkappa_pos rfl hab ha hden_ub hw2_le1 rfl (le_of_eq h1_w2_sq.symm)
    exact ⟨ha_ge, hb_ge, halign1, halign2⟩

/-! ## Pillar 5: Noise Half-Space Containment, Widened Comparator, Sample & Witness Bounds -/

/-- Half-space containment for the sharp `sigma^2 log(sigma/lam)` noise lower bound:
every `eps`-recovering dictionary of `(e1, e2)` with `eps ≤ 1/200` has both atoms inside
the closed half-space `y2 + t * y1 ≥ 0` where `t = (10/9) * √(2 eps)`. -/
theorem noise_halfspace_containment (u11 u12 u21 u22 eps : ℝ)
    (hu1 : u11 ^ 2 + u12 ^ 2 = 1) (hu2 : u21 ^ 2 + u22 ^ 2 = 1)
    (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / 200)
    (h1 : 1 - eps ≤ u11) (h2 : 1 - eps ≤ u22) :
    let t := (10 / 9) * Real.sqrt (2 * eps)
    0 ≤ u12 + t * u11 ∧ 0 ≤ u22 + t * u21 := by
  intro t
  set a : ℝ := Real.sqrt (2 * eps)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = 2 * eps := Real.sq_sqrt (by linarith)
  have ha_le : a ≤ 1 / 10 := by
    have : a ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by rw [ha_sq]; linarith
    nlinarith [sq_nonneg (a - 1 / 10)]
  have hu12_sq : u12 ^ 2 ≤ a ^ 2 := by nlinarith
  have hu21_sq : u21 ^ 2 ≤ a ^ 2 := by nlinarith
  have hu12_ge : -a ≤ u12 := by nlinarith [sq_nonneg (u12 + a)]
  have hu21_ge : -a ≤ u21 := by nlinarith [sq_nonneg (u21 + a)]
  constructor
  · have h11_ge : 199 / 200 ≤ u11 := by linarith
    have ht_eq : t = (10 / 9) * a := rfl
    rw [ht_eq]
    nlinarith
  · have h22_ge : 199 / 200 ≤ u22 := by linarith
    have ht_eq : t = (10 / 9) * a := rfl
    rw [ht_eq]
    nlinarith

/-- Exact `l1` coefficient sum identity for the widened orthogonal comparator
`w1 = (cos beta, -sin beta)`, `w2 = (-sin beta, cos beta)`. -/
theorem widened_comparator_exact_l1 (beta y1 y2 z1 z2 : ℝ)
    (hb0 : 0 < beta) (hb4 : beta < π / 4)
    (hy1 : y1 = z1 * Real.cos beta - z2 * Real.sin beta)
    (hy2 : y2 = -z1 * Real.sin beta + z2 * Real.cos beta) :
    0 < Real.cos beta - Real.sin beta ∧
    z1 + z2 = (y1 + y2) / (Real.cos beta - Real.sin beta) := by
  have hcos_gt_sin : Real.sin beta < Real.cos beta := by
    have hcos_pos : 0 < Real.cos beta := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin_pos : 0 < Real.sin beta := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
    have hsub : Real.cos (2 * beta) = Real.cos beta ^ 2 - Real.sin beta ^ 2 := Real.cos_two_mul' beta
    have h2pos : 0 < Real.cos (2 * beta) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    nlinarith
  refine ⟨by linarith, ?_⟩
  rw [eq_div_iff (by linarith : Real.cos beta - Real.sin beta ≠ 0)]
  linarith

/-- Exponential sample lower bound algebra: if `(1 - a)^N ≤ eta` with `0 < a < 1` and `0 < eta < 1`,
then `N ≥ ((1 - a) / a) * log(1 / eta)`. -/
theorem exp_sample_lower_bound (a eta : ℝ) (N : ℕ)
    (ha0 : 0 < a) (ha1 : a < 1)
    (hfail : (1 - a) ^ N ≤ eta) :
    ((1 - a) / a) * Real.log (1 / eta) ≤ (N : ℝ) := by
  have h1a : 0 < 1 - a := by linarith
  have hlog_le : Real.log ((1 - a) ^ N) ≤ Real.log eta :=
    Real.log_le_log (pow_pos h1a N) hfail
  rw [Real.log_pow] at hlog_le
  -- Use elementary log bound: log(1/(1-a)) ≤ a / (1 - a), i.e., -log(1 - a) ≤ a / (1 - a)
  have hinv_pos : 0 < 1 / (1 - a) := div_pos one_pos h1a
  have hlog_bound : Real.log (1 / (1 - a)) ≤ 1 / (1 - a) - 1 :=
    Real.log_le_sub_one_of_pos hinv_pos
  have hneg_log : -Real.log (1 - a) ≤ a / (1 - a) := by
    rw [← Real.log_inv, show (1 - a)⁻¹ = 1 / (1 - a) from one_div (1 - a) |>.symm]
    have : 1 / (1 - a) - 1 = a / (1 - a) := by field_simp [h1a.ne']; ring
    linarith
  have hlog_eta : Real.log (1 / eta) = -Real.log eta := by
    rw [one_div, Real.log_inv]
  have hN_mul : Real.log (1 / eta) ≤ (N : ℝ) * (-Real.log (1 - a)) := by
    rw [hlog_eta]; linarith
  have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hchain : Real.log (1 / eta) ≤ (N : ℝ) * (a / (1 - a)) := by
    calc
      Real.log (1 / eta) ≤ (N : ℝ) * (-Real.log (1 - a)) := hN_mul
      _ ≤ (N : ℝ) * (a / (1 - a)) := mul_le_mul_of_nonneg_left hneg_log hN_nn
  have hcoeff : 0 < (1 - a) / a := div_pos h1a ha0
  calc
    ((1 - a) / a) * Real.log (1 / eta)
        ≤ ((1 - a) / a) * ((N : ℝ) * (a / (1 - a))) :=
          mul_le_mul_of_nonneg_left hchain hcoeff.le
    _ = (N : ℝ) := by field_simp [ha0.ne', h1a.ne']

/-- Exact rational verification of the strict forcing margins in the two
summary-indistinguishable separation witnesses (absolute-Gram/full-pi and
signed-Gram/all-scalar-summaries). -/
theorem same_summary_separation_margins :
    let a1 : ℚ := 1 / 1000
    let d1 : ℚ := 199 / 200
    let m1 : ℚ := (1 - 3 * a1) * ((1 / d1 - 1) * (8 / 5 - (1 + 1 / d1) / 4)) - (17 / 5) * a1
    let a2 : ℚ := 1 / 10000
    let b2 : ℚ := (1 - 6 * a2) / 2
    let d2 : ℚ := 99 / 100
    let m2 : ℚ := b2 * ((1 / d2 - 1) * (7 / 5 - (1 + 1 / d2) / 4)) - (22 / 3) * a2
    m1 = 1667013 / 792020000 ∧ 0 < m1 ∧ m2 = 7442189 / 1960200000 ∧ 0 < m2 := by
  norm_num

/-- The Gaussian moment bound C exp(-u/4) at the cutoff used in Theorem 7.1.
`budget` denotes the permitted omitted second moment divided by two. -/
theorem gaussian_cutoff (C budget : ℝ) (hC : 0 ≤ C) (hb : 0 < budget) :
    let u := 4 * Real.log (1 + C / budget)
    0 ≤ u ∧ C * Real.exp (-(u / 4)) ≤ budget := by
  have ht : 0 ≤ C / budget := div_nonneg hC hb.le
  have h : 0 < 1 + C / budget := by linarith
  dsimp only
  constructor
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  · rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      Real.exp_neg, Real.exp_log h, ← div_eq_mul_inv, div_le_iff₀ h]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hb.ne']
    linarith

#print axioms gaussian_cutoff
#print axioms dual_lower_bound
#print axioms radial_cost_lower_bound
#print axioms directional_forcing_excess
#print axioms directional_forcing_lower_bound
#print axioms solo_missed_lower_bound
#print axioms dual_solo_tilt_lower_bound
#print axioms cap_disjointness
#print axioms atom_counting_identity
#print axioms bessel_cardinality_bound
#print axioms bessel_l2_bound
#print axioms pairwise_product_lower_bound
#print axioms schur_cooccurrence_bound
#print axioms quadratic_slack_and_angle
#print axioms extreme_ray_merge_properties
#print axioms noise_halfspace_containment
#print axioms widened_comparator_exact_l1
#print axioms exp_sample_lower_bound
#print axioms same_summary_separation_margins

end
end SuperpositionIdentifiability
