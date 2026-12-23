import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Calculus, time-selection and comparison lemmas for MAIS-O54.
`PROOF_NOTE.md` proves the flow and population hypotheses. -/
namespace Clock
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

/-- On the positive-margin branch the reciprocal radius must decrease. -/
theorem cubic_tail (R R₀ g g₀ v : ℝ) (hR : 0 < R)
    (h : g₀ / R₀^3 ≤ g / R^3) (hv : 3*g ≤ v*R) :
    3*g₀/R₀^3 ≤ v/R^2 := by
  have h₁ : 3*g/R^3 ≤ v/R^2 := by field_simp; linarith
  calc
    _ = 3*(g₀/R₀^3) := by ring
    _ ≤ 3*(g/R^3) := by gcongr
    _ = 3*g/R^3 := by ring
    _ ≤ _ := h₁

/-- The large-block squared norm divided by margin loses at least two
units per clock unit after crossing the threshold. -/
theorem large_decay (Y g : ℝ → ℝ) (s A D : ℝ) (hg : 0 < g s)
    (hy : HasDerivAt Y (6*A) s) (hd : HasDerivAt g D s)
    (hA : 19*g s ≤ 20*A) (hc : 9*A^2 ≤ Y s * D) :
    deriv (Y/g) s ≤ -2 := by
  rw [(hy.div hd hg.ne').deriv, div_le_iff₀ (sq_pos_of_pos hg)]
  have h₁ : 0 ≤ (20*A - 19*g s)*(20*A - 19*g s) := mul_self_nonneg _
  have h₂ : 0 ≤ (20*A - 19*g s)*g s := mul_nonneg (by linarith) hg.le
  nlinarith [sq_nonneg (g s)]

/-- A nonnegative ratio with slope at most -2 bounds the time to escape. -/
theorem escape_deadline (f : ℝ → ℝ) (s t : ℝ) (hst : s ≤ t)
    (hc : DifferentiableOn ℝ f (Icc s t)) (ht : 0 ≤ f t)
    (hd : ∀ x ∈ Ioo s t, deriv f x ≤ -2) : 2*(t-s) ≤ f s := by
  have he := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le hc.continuousOn
    (hc.mono interior_subset) (C := -2) (by rw [interior_Icc]; exact hd)
    s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
  linarith

/-- The weighted displacement may contract any subset of the neuron blocks. -/
theorem variance_budget {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : ℝ → ℝ) (s err : ℝ) (v z pz : H) (hs : 0 < s)
    (he : HasDerivAt E (‖v‖^2) s) (hz : ‖pz‖ ≤ ‖z‖)
    (h : E s ≤ ⟪v,pz⟫ + err) :
    (E s - ‖z‖^2/s) / s^2 ≤ deriv (fun r => E r/r) s + 2*err/s^2 := by
  have hd : HasDerivAt (fun r => E r/r) ((‖v‖^2*s-E s*1)/s^2) s :=
    he.div (hasDerivAt_id s) hs.ne'
  rw [hd.deriv]
  have hyn := sq_nonneg ‖s • v - pz‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs] at hyn
  have hsq : ‖pz‖^2 ≤ ‖z‖^2 := by gcongr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hs.le]

/-- A finite weighted variance integral gives windows of arbitrarily small
mean-square variation at the initial endpoint. -/
theorem small_window (V : ℝ → ℝ) (b η : ℝ) (hb : 0 < b) (hη : 0 < η)
    (hf : IntegrableOn (fun s => V s / s^2) (Ioo 0 b)) :
    ∃ s ∈ Ioo 0 b, V s / s < η := by
  by_contra! h
  have hh : IntegrableOn (fun x : ℝ => x ^ (-1:ℝ)) (Ioo 0 b) := by
    simp_rw [Real.rpow_neg_one]
    apply (Integrable.const_mul hf η⁻¹).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 < s := hs.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0)]
    have hl := (le_div_iff₀ hs0).mp (h s hs)
    field_simp
    linarith
  exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hh)

/-- The finite-window estimate used for the actual width-dependent controls. -/
theorem log_window (V : ℝ → ℝ) (a b η C : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hi : IntervalIntegrable (fun s => V s / s^2) volume a b)
    (hb : (∫ s in a..b, V s/s^2) ≤ C) (hlog : C < η * Real.log (b/a)) :
    ∃ s ∈ Icc a b, V s/s < η := by
  by_contra! h
  have h0 : 0 ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun hh => ha.not_ge hh.1
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) :=
    (continuousOn_id' _).inv₀ (fun x hx he => h0 (he ▸ hx))
  have hle := intervalIntegral.integral_mono_on hab
    ((hcont.intervalIntegrable (μ := volume)).const_mul η) hi (by
      intro s hs
      have hs0 : 0 < s := ha.trans_le hs.1
      have hm := (le_div_iff₀ hs0).mp (h s hs)
      field_simp
      linarith)
  rw [intervalIntegral.integral_const_mul, integral_inv h0] at hle
  exact hlog.not_ge (hle.trans hb)

/-- Combine the pointwise budget, its integral and the finite logarithmic
window. The functions `v`, `z`, `w` are velocity, displacement, and its
contraction. Continuity and integrability can be checked away from zero. -/
theorem budget_to_window {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E err : ℝ → ℝ) (v z w : ℝ → H) (a b η : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (he : ∀ s ∈ Icc a b, HasDerivAt E (‖v s‖^2) s)
    (hz : ∀ s ∈ Icc a b, ‖w s‖ ≤ ‖z s‖)
    (h : ∀ s ∈ Icc a b, E s ≤ ⟪v s,w s⟫ + err s)
    (hi : IntervalIntegrable (fun s => (E s - ‖z s‖^2/s) / s^2) volume a b)
    (hj : IntervalIntegrable (deriv (fun r => E r/r)) volume a b)
    (hk : IntervalIntegrable (fun s => 2*err s/s^2) volume a b)
    (hlog : E b/b - E a/a + (∫ s in a..b, 2*err s/s^2) < η * Real.log (b/a)) :
    ∃ s ∈ Icc a b, (E s - ‖z s‖^2/s)/s < η := by
  refine log_window (fun s => E s - ‖z s‖^2/s) a b η _ ha hab hi ?_ hlog
  have hle := intervalIntegral.integral_mono_on hab hi (hj.add hk) (fun s hs =>
    variance_budget E s (err s) (v s) (z s) (w s) (ha.trans_le hs.1) (he s hs) (hz s hs) (h s hs))
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun r => E r/r) (deriv (fun r => E r/r) s) s := by
    rw [uIcc_of_le hab]
    intro s hs
    have hh : DifferentiableAt ℝ (fun r => E r/r) s :=
      ((he s hs).div (hasDerivAt_id s) (ha.trans_le hs.1).ne').differentiableAt
    exact hh.hasDerivAt
  rw [intervalIntegral.integral_add hj hk,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hj] at hle
  exact hle

/-- Taking the minimizer of the centered primitive controls every suffix at once. -/
theorem suffix_control (F : ℝ → ℝ) (S η : ℝ) (hS : 0 < S)
    (hF : ContinuousOn F (Icc 0 S)) (hend : F S - F 0 < η*S) :
    ∃ T ∈ Ioc 0 S, ∀ s ∈ Icc 0 T, F T - F s ≤ η*(T-s) := by
  obtain ⟨T, hT, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hS.le)
    (show ContinuousOn (fun t => F t - η*t) (Icc 0 S) from
      hF.sub (continuousOn_const.mul (continuousOn_id' _)))
  have ht : 0 < T := by
    rcases hT.1.eq_or_lt with hh | hh
    · have hk : F T - η*T ≤ F S - η*S := hm (right_mem_Icc.mpr hS.le)
      rw [← hh] at hk
      linarith
    · exact hh
  refine ⟨T, ⟨ht, hT.2⟩, ?_⟩
  intro s hs
  have hh : F T - η*T ≤ F s - η*s := hm ⟨hs.1, hs.2.trans hT.2⟩
  linarith

/-- A logarithmic drift estimate of the note prevents crossing a regular level band. -/
theorem band_barrier (l u a e L gain : ℝ) (hL : 0 ≤ L)
    (ha : e ≤ a) (he : e < u-l) (hg : a*L-e*(1+L) ≤ gain) : l-u < gain := by
  nlinarith

/-- The exponent for growth of a nearby trajectory can be chosen below three. -/
theorem stability_exponent (M d : ℝ) (hM : 0 < M) (hd : d ≤ M/8) :
    (25*M/4+d)/(5*M/2) < 13/5 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- A tube of radial thickness at least c*u^(k-1) and squared radius at least
b/u² contradicts a fixed second moment when k < 3. -/
theorem tube_contradiction (b c k L : ℝ) (hb : 0 < b) (hc : 0 < c) (hk : k < 3)
    (h : ∀ᶠ u : ℝ in 𝓝[>] 0, c * u^(k-1) * (b/u^2) ≤ L) : False := by
  have ht := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hk)).const_mul_atTop (mul_pos hc hb)
  obtain ⟨u, hu, he, hlt⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and
    (h.and (ht.eventually (eventually_gt_atTop L)))).exists
  have hs : u^(k-3) = u^(k-1) / u^2 := by
    rw [show k-3 = k-1-(↑(2:ℕ):ℝ) by norm_num; ring, Real.rpow_sub_natCast hu.ne']
  change L < c*b*u^(k-3) at hlt
  rw [hs] at hlt
  rw [show c*b*(u^(k-1)/u^2) = c*u^(k-1)*(b/u^2) by ring] at hlt
  exact he.not_gt hlt

/-- The finite-width loss of Gaussian mass and of grid precision still leave
strictly positive exponents on both sides of the second-moment contradiction. -/
theorem mesh_exponents (D κ : ℝ) (hD : 0 ≤ D) (hκ : 0 < κ) (hd : 10*(D+2)*κ = 1) :
    (κ*(13/5-1)*D-1)/2 < -(κ/5 + κ*(13/5-1)) ∧
    0 < κ*(3-13/5)-κ/5 := by
  constructor <;> nlinarith

/-- The conditional Beta split gives a strict ratio inequality. Here `small`
and `large` are the mirrored tail probabilities at the requested cutoff. -/
theorem strict_ratio (a b p small large : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < large) (hp : p < a/(a+b)) (ht : small*(1-p) ≤ large*p) :
    small / a < large / b := by
  have h := (lt_div_iff₀ (by positivity)).mp hp
  have hp1 : p < 1 := lt_of_lt_of_le hp (by rw [div_le_iff₀ (by positivity)]; linarith)
  rw [div_lt_div_iff₀ ha hb]
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hp1.le)
  nlinarith [mul_lt_mul_of_pos_right h hl, mul_le_mul_of_nonneg_left ht hb.le]

/-- The second-order density response at a pure block is positive. -/
theorem pole_gain (D r c : ℝ) (hd : 0 < D) (hr : r < D) (hc : 0 < c) :
    0 < 9*D*(D+2)*(D+4)*c - 3*D*(D+2)*(3*(r+4))*c := by
  rw [show 9*D*(D+2)*(D+4)*c - 3*D*(D+2)*(3*(r+4))*c =
           9*D*(D+2)*(D-r)*c by ring]
  exact mul_pos (mul_pos (by positivity) (sub_pos.mpr hr)) hc

#print axioms cubic_tail
#print axioms large_decay
#print axioms escape_deadline
#print axioms pole_gain
#print axioms variance_budget
#print axioms small_window
#print axioms log_window
#print axioms budget_to_window
#print axioms mesh_exponents
#print axioms suffix_control
#print axioms band_barrier
#print axioms stability_exponent
#print axioms tube_contradiction
#print axioms strict_ratio
end Clock
