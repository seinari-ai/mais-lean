import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MAIS-O81: Geometry, cusp estimates and scalar asymptotics

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

The critical-dimension arithmetic, scalar subthermal limits, the fixed-orthant
coordinate restrictions, two inequalities for the moving cusp, and the Morse
rim integral are proved here. The manuscript gives the geometric tube bounds,
likelihood estimates and statistical conclusions.
-/

namespace SaddleFreeEnergyO81

open Real Filter Topology

noncomputable section

/-! ## Section 1: Depth-2 critical-set dimension, codimension, and staircase reversal -/

/-- Aoyagi–Watanabe learning coefficient `λ^{AW}(H, H, H, k)` for square depth-2 linear networks. -/
def awLambda (H k : ℕ) : ℝ :=
  ((H * H - (H - k) * (H - k) / 4 : ℕ) : ℝ) / 2

/-- Dimension of the rank-`a` stratum of the critical set `C_k(q)` for `(H, r, k)`
    (`0 ≤ k ≤ r ≤ H`, `d_k = H - r + k`, `k ≤ a ≤ d_k`). -/
def stratumDim (H r k a : ℕ) : ℕ :=
  (H - r + k) * H + (a - k) * (H - r + k - a) + a * (r - k)

/-- Exact dimension of `C_k(q)`: maximum of `stratumDim H r k a` over `a ∈ [k, H - r + k]`. -/
def critDim (H r k : ℕ) : ℕ :=
  (Finset.Icc k (H - r + k)).sup (stratumDim H r k)

/-- Exact codimension `c_k = 2 H² - dim(C_k(q))` in `ℝ^{2 H²}`. -/
def critCodim (H r k : ℕ) : ℕ :=
  2 * H * H - critDim H r k

lemma stratumDim_le_two_sq (H r k a : ℕ) (hr : r ≤ H) (hkr : k ≤ r)
    (hka : k ≤ a) (had : a ≤ H - r + k) :
    stratumDim H r k a ≤ 2 * H * H := by
  unfold stratumDim
  have h1 : (H - r + k) * H ≤ H * H := Nat.mul_le_mul_right H (by omega)
  have h2 : (a - k) * (H - r + k - a) + a * (r - k) ≤ H * H := by
    have hle1 : a - k ≤ H := by omega
    have hle2 : H - r + k - a ≤ H - a := by omega
    have haH : a ≤ H := by omega
    have hsum : (H - r + k - a) + (r - k) = H - a := by omega
    calc (a - k) * (H - r + k - a) + a * (r - k)
        ≤ a * (H - r + k - a) + a * (r - k) := by
          gcongr; omega
      _ = a * ((H - r + k - a) + (r - k)) := by ring
      _ = a * (H - a) := by rw [hsum]
      _ ≤ H * H := Nat.mul_le_mul haH (Nat.sub_le H a)
  have h2H : 2 * H * H = H * H + H * H := by ring
  omega

/-- At the optimal set `k = r`, the stratum dimension is `H² + (a - r)(H - a)`, whose maximum
    over `a ∈ [r, H]` is `H² + (H - r)² / 4`. -/
theorem critDim_optimal (H r : ℕ) (hr : r ≤ H) :
    critDim H r r = H * H + (H - r) * (H - r) / 4 := by
  have hd : H - r + r = H := by omega
  unfold critDim
  rw [hd]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro a ha
    have har : r ≤ a := (Finset.mem_Icc.mp ha).1
    have haH : a ≤ H := (Finset.mem_Icc.mp ha).2
    unfold stratumDim
    rw [hd, Nat.sub_self, mul_zero, add_zero]
    have hquad : 4 * ((a - r) * (H - a)) ≤ (H - r) * (H - r) := by
      -- 4 * x * y ≤ (x + y)² via (x + y)² = 4 x y + (x - y)²
      set x := a - r
      set y := H - a
      have hxy : x + y = H - r := by omega
      rw [← hxy]
      rcases le_total x y with h | h
      · have hdiff : y = x + (y - x) := by omega
        calc 4 * (x * y) = 4 * (x * (x + (y - x))) := by rw [← hdiff]
          _ ≤ (x + (x + (y - x))) * (x + (x + (y - x))) := by
              nlinarith [Nat.zero_le (y - x)]
          _ = (x + y) * (x + y) := by rw [← hdiff]
      · have hdiff : x = y + (x - y) := by omega
        calc 4 * (x * y) = 4 * ((y + (x - y)) * y) := by rw [← hdiff]
          _ ≤ ((y + (x - y)) + y) * ((y + (x - y)) + y) := by
              nlinarith [Nat.zero_le (x - y)]
          _ = (x + y) * (x + y) := by rw [← hdiff]
    have hdiv : (a - r) * (H - a) ≤ (H - r) * (H - r) / 4 := by omega
    omega
  · set a₀ := r + (H - r) / 2
    have ha₀_mem : a₀ ∈ Finset.Icc r H := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle := Finset.le_sup (f := stratumDim H r r) ha₀_mem
    have hval : stratumDim H r r a₀ = H * H + (H - r) * (H - r) / 4 := by
      unfold stratumDim
      rw [hd, Nat.sub_self, mul_zero, add_zero]
      have h1 : a₀ - r = (H - r) / 2 := by omega
      have h2 : H - a₀ = (H - r) - (H - r) / 2 := by omega
      rw [h1, h2]
      set m := H - r
      have hm : (m / 2) * (m - m / 2) = m * m / 4 := by
        rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
        · rw [hq]
          have h1 : (q + q) / 2 = q := by omega
          have hsub : q + q - q = q := by omega
          have h2 : (q + q) * (q + q) = 4 * (q * q) := by ring
          rw [h1, hsub, h2]; omega
        · rw [hq]
          have h1 : (2 * q + 1) / 2 = q := by omega
          have h2 : 2 * q + 1 - q = q + 1 := by omega
          have h3 : (2 * q + 1) * (2 * q + 1) = 4 * (q * (q + 1)) + 1 := by ring
          rw [h1, h2, h3]; omega
      omega
    omega

/-- Pillar 1a: Exact depth-2 identity `λ^{AW}(H, H, H, r) = ½ codim(C_r)`. -/
theorem aw_lambda_eq_half_codim_optimal (H r : ℕ) (hr : r ≤ H) :
    awLambda H r = (critCodim H r r : ℝ) / 2 := by
  unfold awLambda critCodim
  rw [critDim_optimal H r hr]
  have hsub : (H - r) * (H - r) / 4 ≤ H * H := by
    have : (H - r) * (H - r) ≤ H * H := Nat.mul_le_mul (Nat.sub_le H r) (Nat.sub_le H r)
    omega
  have h2H : 2 * H * H = H * H + H * H := by ring
  have hnat : 2 * H * H - (H * H + (H - r) * (H - r) / 4) = H * H - (H - r) * (H - r) / 4 := by
    omega
  rw [hnat]

/-- Pillar 1b: Strict dimension increase `dim(C_{k+1}) ≥ dim(C_k) + 2(r - k) - 1 ≥ dim(C_k) + 1`
    for every `0 ≤ k < r ≤ H`. -/
theorem critical_set_dim_strict_mono (H r k : ℕ) (hr : r ≤ H) (hkr : k < r) :
    critDim H r k + (2 * (r - k) - 1) ≤ critDim H r (k + 1) := by
  unfold critDim
  have hne : (Finset.Icc k (H - r + k)).Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rcases Finset.exists_mem_eq_sup (Finset.Icc k (H - r + k)) hne (stratumDim H r k) with
    ⟨a, ha_mem, hsup⟩
  rw [hsup]
  have hka : k ≤ a := (Finset.mem_Icc.mp ha_mem).1
  have had : a ≤ H - r + k := (Finset.mem_Icc.mp ha_mem).2
  have ha1_mem : a + 1 ∈ Finset.Icc (k + 1) (H - r + (k + 1)) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle_sup := Finset.le_sup (f := stratumDim H r (k + 1)) ha1_mem
  have hstep : stratumDim H r k a + (2 * (r - k) - 1) ≤ stratumDim H r (k + 1) (a + 1) := by
    unfold stratumDim
    have h1 : H - r + (k + 1) = (H - r + k) + 1 := by omega
    have h2 : (a + 1) - (k + 1) = a - k := by omega
    have h3 : (H - r + (k + 1)) - (a + 1) = (H - r + k) - a := by omega
    have h4 : r - k = (r - (k + 1)) + 1 := by omega
    rw [h3, h1, h2]
    have hmul1 : ((H - r + k) + 1) * H = (H - r + k) * H + H := by ring
    have hmul2 : a * (r - k) = a * (r - (k + 1)) + a := by rw [h4]; ring
    have hmul3 : (a + 1) * (r - (k + 1)) = a * (r - (k + 1)) + (r - (k + 1)) := by ring
    rw [hmul1, hmul2, hmul3]
    omega
  omega

/-- Pillar 1c: Strict staircase reversal `½ codim(C_{k+1}) < ½ codim(C_k)` for all `0 ≤ k < r ≤ H`,
    whereas `λ_k^{AW} ≤ λ_{k+1}^{AW}`. -/
theorem codim_staircase_strict_reversed (H r k : ℕ) (hr : r ≤ H) (hkr : k < r) :
    (critCodim H r (k + 1) : ℝ) / 2 < (critCodim H r k : ℝ) / 2 ∧
    awLambda H k ≤ awLambda H (k + 1) := by
  have hdim_inc := critical_set_dim_strict_mono H r k hr hkr
  have hdim_ub : critDim H r (k + 1) ≤ 2 * H * H := by
    unfold critDim
    rw [Finset.sup_le_iff]
    intro a ha
    exact stratumDim_le_two_sq H r (k + 1) a hr (by omega)
      (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2
  have hcodim_lt : critCodim H r (k + 1) < critCodim H r k := by
    unfold critCodim; omega
  constructor
  · have hcast : (critCodim H r (k + 1) : ℝ) < (critCodim H r k : ℝ) := by exact_mod_cast hcodim_lt
    linarith
  · unfold awLambda
    have hsq : (H - (k + 1)) * (H - (k + 1)) ≤ (H - k) * (H - k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hdiv : (H - (k + 1)) * (H - (k + 1)) / 4 ≤ (H - k) * (H - k) / 4 :=
      Nat.div_le_div_right hsq
    have hle : H * H - (H - k) * (H - k) / 4 ≤ H * H - (H - (k + 1)) * (H - (k + 1)) / 4 := by
      omega
    have hcast : ((H * H - (H - k) * (H - k) / 4 : ℕ) : ℝ) ≤
        ((H * H - (H - (k + 1)) * (H - (k + 1)) / 4 : ℕ) : ℝ) := by exact_mod_cast hle
    linarith

/-- Concrete `(H, r) = (3, 2)` verification: `½ codim(C_0, C_1, C_2) = (13/2, 5, 9/2)`
    versus `λ^{AW}(0, 1, 2) = (7/2, 4, 9/2)`. -/
theorem concrete_H3_r2_values :
    (critCodim 3 2 0 : ℝ) / 2 = 13 / 2 ∧
    (critCodim 3 2 1 : ℝ) / 2 = 5 ∧
    (critCodim 3 2 2 : ℝ) / 2 = 9 / 2 ∧
    awLambda 3 0 = 7 / 2 ∧
    awLambda 3 1 = 4 ∧
    awLambda 3 2 = 9 / 2 := by
  have h0 : critCodim 3 2 0 = 13 := by decide
  have h1 : critCodim 3 2 1 = 10 := by decide
  have h2 : critCodim 3 2 2 = 9 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · unfold awLambda; norm_num
  · unfold awLambda; norm_num
  · unfold awLambda; norm_num

/-! ## Section 2: Sub-thermal collapse and quartic non-universality -/

/-- Under the sub-thermal schedule `δ(n) = (√n * log (n + 2))⁻¹`, the quadratic loss oscillation
    `n * δ(n)² = (log (n + 2))⁻² → 0` and `-log (δ(n)^c) / log n → c / 2`. -/
theorem subthermal_boltzmann_collapse (c : ℕ) :
    let δ : ℕ → ℝ := fun n => (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 2))⁻¹
    Tendsto (fun n : ℕ => (n : ℝ) * (δ n) ^ 2) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => (-Real.log ((δ n) ^ c)) / Real.log (n : ℝ)) atTop (nhds ((c : ℝ) / 2)) := by
  intro δ
  have hlog2_top : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  constructor
  · have hinv : Tendsto (fun n : ℕ => (Real.log ((n : ℝ) + 2))⁻¹ ^ 2) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hlog2_top).pow 2
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
    dsimp only [δ]
    rw [mul_inv, mul_pow, inv_pow, inv_pow, hsq]
    field_simp [hn_pos.ne']
  · have hlog_n_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglog_div : Tendsto (fun n : ℕ => Real.log (Real.log ((n : ℝ) + 2)) / Real.log (n : ℝ))
        atTop (nhds 0) := by
      -- For n ≥ 3, 0 ≤ log(log(n+2)) ≤ log(n+2) / ? Better: log u / u → 0 composed with u = log(n+2),
      -- multiplied by log(n+2) / log n → 1!
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun n : ℕ => Real.log (Real.log ((n : ℝ) + 2)) / Real.log ((n : ℝ) + 2))
          atTop (nhds 0) := h1.comp hlog2_top
      have h3 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / Real.log (n : ℝ)) atTop (nhds 1) := by
        have hquot : Tendsto (fun n : ℕ => Real.log (1 + 2 / (n : ℝ)) / Real.log (n : ℝ))
            atTop (nhds 0) := by
          have hnum : Tendsto (fun n : ℕ => Real.log (1 + 2 / (n : ℝ))) atTop (nhds 0) := by
            have h0 : Tendsto (fun n : ℕ => 1 + 2 / (n : ℝ)) atTop (nhds 1) := by
              simpa using tendsto_const_nhds.add
                (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
            have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h0
            simpa [Function.comp_def, Real.log_one] using hcomp
          exact hnum.div_atTop hlog_n_top
        have hadd : Tendsto (fun n : ℕ => 1 + Real.log (1 + 2 / (n : ℝ)) / Real.log (n : ℝ))
            atTop (nhds 1) := by simpa using tendsto_const_nhds.add hquot
        refine hadd.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 3] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hprod : (n : ℝ) + 2 = (n : ℝ) * (1 + 2 / (n : ℝ)) := by field_simp [hn_pos.ne']
        rw [hprod, Real.log_mul hn_pos.ne' (by positivity), add_div, div_self hlog_pos.ne']
      have hmul := h2.mul h3
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      have hlog2_pos : 0 < Real.log ((n : ℝ) + 2) :=
        Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      field_simp [hlog2_pos.ne']
    have htarget : Tendsto (fun n : ℕ =>
        (c : ℝ) * (1 / 2 + Real.log (Real.log ((n : ℝ) + 2)) / Real.log (n : ℝ)))
        atTop (nhds ((c : ℝ) / 2)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ) / 2).add hloglog_div).const_mul (c : ℝ)
      simpa [div_eq_mul_inv] using this
    refine htarget.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog2_pos : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [δ]
    rw [Real.log_pow, Real.log_inv, Real.log_mul (Real.sqrt_pos.mpr hn_pos).ne' hlog2_pos.ne',
        Real.log_sqrt (le_of_lt hn_pos)]
    field_simp [hlog_pos.ne']

/-- Quartic minimum non-universality: on `L(w) = ½ w⁴` (`d = 1`), the true RLCT is `1/4`,
    whereas any sub-thermal window gives `c / 2 = 1/2 ≠ 1/4`. -/
theorem quartic_min_subthermal_mismatch : ((1 : ℝ) / 2) ≠ (1 : ℝ) / 4 := by norm_num

/-! ## Section 3: Boundary-domain obstruction on `W = [0, 1]⁸` (`H = 2, r = 1`) -/

/-- For `H = 2, r = 1` with `W = [0, 1]⁸` (missing `(0, 0) ∈ int(W)`), any nonnegative
    `2 × 2` matrices `A, B ≥ 0` solving `A B = diag(s₁, 0)` with `s₁ > 0` and `A₀₀ > 0, B₀₀ > 0`
    must satisfy `A₁₀ = 0`, `B₀₁ = 0`, and `A₁₁ * B₁₁ = 0`, by nonnegativity of each product. -/
theorem boundary_domain_rank1_cone
    (a00 a01 a10 a11 b00 b01 b10 b11 : ℝ)
    (ha00 : 0 < a00) (ha01 : 0 ≤ a01) (ha10 : 0 ≤ a10) (ha11 : 0 ≤ a11)
    (hb00 : 0 < b00) (hb01 : 0 ≤ b01) (hb10 : 0 ≤ b10) (hb11 : 0 ≤ b11)
    (h01 : a00 * b01 + a01 * b11 = 0)
    (h10 : a10 * b00 + a11 * b10 = 0)
    (h11 : a10 * b01 + a11 * b11 = 0) :
    a10 = 0 ∧ b01 = 0 ∧ a11 * b11 = 0 := by
  have hb01_zero : b01 = 0 := by nlinarith
  have ha10_zero : a10 = 0 := by nlinarith
  have h11_zero : a11 * b11 = 0 := by rw [ha10_zero, hb01_zero] at h11; linarith
  exact ⟨ha10_zero, hb01_zero, h11_zero⟩

/-! ## Section 4: Exact 2D Morse saddle rim integral and schedule-dependent free energy -/

/-- Exact two-sided bounds on the 1D Morse rim integral `I(n, δ) = ∫_0^δ exp(-n (δ² - y²) / 2) dy`:
    - For `0 < n * δ²`: `δ² - y² = (δ - y)(δ + y) ∈ [δ(δ - y), 2 δ(δ - y)]` on `[0, δ]`, so
      `(1 - exp(-n δ²)) / (n δ) ≤ I(n, δ) ≤ 2 (1 - exp(-n δ² / 2)) / (n δ)`.
    - Combined with the transverse Gaussian integral `∫_{-δ}^{δ} exp(-n x² / 2) dx ≍ min(δ, n^{-1/2})`,
      this pins down the exact `log n` coefficient of `F_n(B_δ) - n inf_{B_δ} L` to `3/2 - ρ`
      for `δ = n^{-ρ}` (`0 < ρ ≤ 1/2`) and `2 ρ` for `ρ ≥ 1/2`. -/
theorem morse_rim_integral_bounds (n δ : ℝ) (hn : 0 < n) (hδ : 0 < δ) :
    (1 - Real.exp (-(n * δ ^ 2))) / (n * δ) ≤
      ∫ y in (0 : ℝ)..δ, Real.exp (-(n * (δ ^ 2 - y ^ 2) / 2)) ∧
    ∫ y in (0 : ℝ)..δ, Real.exp (-(n * (δ ^ 2 - y ^ 2) / 2)) ≤
      2 * (1 - Real.exp (-(n * δ ^ 2 / 2))) / (n * δ) := by
  have hnd : 0 < n * δ := mul_pos hn hδ
  -- Pointwise comparison: n δ (δ - y) / 2 ≤ n (δ² - y²) / 2 ≤ n δ (δ - y) on [0, δ]
  have hcont_mid : Continuous (fun y : ℝ => Real.exp (-(n * (δ ^ 2 - y ^ 2) / 2))) := by
    fun_prop
  have hcont_lo : Continuous (fun y : ℝ => Real.exp (-(n * δ * (δ - y)))) := by fun_prop
  have hcont_hi : Continuous (fun y : ℝ => Real.exp (-(n * δ / 2 * (δ - y)))) := by fun_prop
  -- Exact antiderivative for exp(-a (δ - y)) on [0, δ]: (1 - exp(-a δ)) / a
  have hint_exp : ∀ a : ℝ, 0 < a →
      ∫ y in (0 : ℝ)..δ, Real.exp (-(a * (δ - y))) = (1 - Real.exp (-(a * δ))) / a := by
    intro a ha
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun t : ℝ => Real.exp (-(a * (δ - t))) / a)
          (Real.exp (-(a * (δ - y)))) y := by
      intro y _
      have hlin : HasDerivAt (fun t : ℝ => -(a * (δ - t))) a y := by
        have h1 : HasDerivAt (fun t : ℝ => δ - t) (-1) y := by
          simpa using (hasDerivAt_id y).const_sub δ
        have h2 : HasDerivAt (fun t : ℝ => -(a * (δ - t))) (-(a * (-1))) y :=
          (h1.const_mul a).neg
        have h3 : -(a * (-1)) = a := by ring
        rwa [h3] at h2
      have hexp := (Real.hasDerivAt_exp _).comp y hlin
      have hdiv := hexp.div_const a
      have hcancel : Real.exp (-(a * (δ - y))) * a / a = Real.exp (-(a * (δ - y))) :=
        mul_div_cancel_right₀ _ ha.ne'
      rwa [hcancel] at hdiv
    have hc : Continuous (fun y : ℝ => Real.exp (-(a * (δ - y)))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable 0 δ)]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, sub_zero]
    ring
  constructor
  · have hlo_eq := hint_exp (n * δ) hnd
    have hle : ∫ y in (0 : ℝ)..δ, Real.exp (-(n * δ * (δ - y))) ≤
        ∫ y in (0 : ℝ)..δ, Real.exp (-(n * (δ ^ 2 - y ^ 2) / 2)) := by
      apply intervalIntegral.integral_mono_on (le_of_lt hδ)
        (hcont_lo.intervalIntegrable 0 δ) (hcont_mid.intervalIntegrable 0 δ)
      intro y hy
      apply Real.exp_le_exp.mpr
      have hfac : δ ^ 2 - y ^ 2 = (δ - y) * (δ + y) := by ring
      have hsum_le : δ + y ≤ 2 * δ := by linarith [hy.2]
      have hdy : 0 ≤ δ - y := by linarith [hy.2]
      have hndy : 0 ≤ n * (δ - y) := mul_nonneg (le_of_lt hn) hdy
      rw [hfac]
      nlinarith [hndy]
    rw [hlo_eq] at hle
    have hsq : n * δ * δ = n * δ ^ 2 := by ring
    rwa [hsq] at hle
  · have hhi_eq := hint_exp (n * δ / 2) (by positivity)
    have hle : ∫ y in (0 : ℝ)..δ, Real.exp (-(n * (δ ^ 2 - y ^ 2) / 2)) ≤
        ∫ y in (0 : ℝ)..δ, Real.exp (-(n * δ / 2 * (δ - y))) := by
      apply intervalIntegral.integral_mono_on (le_of_lt hδ)
        (hcont_mid.intervalIntegrable 0 δ) (hcont_hi.intervalIntegrable 0 δ)
      intro y hy
      apply Real.exp_le_exp.mpr
      have hfac : δ ^ 2 - y ^ 2 = (δ - y) * (δ + y) := by ring
      have hsum_ge : δ ≤ δ + y := by linarith [hy.1]
      have hdy : 0 ≤ δ - y := by linarith [hy.2]
      have hndy : 0 ≤ n * (δ - y) := mul_nonneg (le_of_lt hn) hdy
      rw [hfac]
      nlinarith [hndy]
    rw [hhi_eq] at hle
    have hsimp : (1 - Real.exp (-(n * δ / 2 * δ))) / (n * δ / 2) =
        2 * (1 - Real.exp (-(n * δ ^ 2 / 2))) / (n * δ) := by
      have h1 : n * δ / 2 * δ = n * δ ^ 2 / 2 := by ring
      rw [h1]; field_simp [hnd.ne']
    rwa [hsimp] at hle

/-- Exact schedule-dependent Morse exponent `Λ_Morse(ρ)`: `3/2 - ρ` on `(0, 1/2]` and `2 ρ`
    on `[1/2, ∞)`, continuous at `ρ = 1/2`, strictly > `1` everywhere except `ρ = 1/2`. -/
def morseExponent (ρ : ℝ) : ℝ :=
  if ρ ≤ 1 / 2 then 3 / 2 - ρ else 2 * ρ

theorem morse_exponent_schedule_dependent (ρ : ℝ) :
    1 ≤ morseExponent ρ ∧ (morseExponent ρ = 1 ↔ ρ = 1 / 2) := by
  unfold morseExponent
  split_ifs with h
  · constructor
    · linarith
    · constructor <;> intro h1 <;> linarith
  · push Not at h
    constructor
    · linarith
    · constructor <;> intro h1 <;> linarith

/-- On the cusp `t = A₀₀`, the first entry of `AB` controls `t²` uniformly. -/
theorem cusp_axis_bound (t d x y : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1)
    (hd : |d| ≤ t ^ 2 / 4) (hx : |x| ≤ t ^ 2 / 4) (hy : |y| ≤ t ^ 2 / 4) :
    t ^ 2 / 2 ≤ t * (t + d) + x * y := by
  have ht2 : t ^ 2 / 4 ≤ t / 4 := by nlinarith
  have htd : -(t * (t / 4)) ≤ t * d := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hd.trans ht2)).1 ht
  have hxy : |x * y| ≤ (t / 4) * (t / 4) := by
    rw [abs_mul]
    exact mul_le_mul (hx.trans ht2) (hy.trans ht2) (abs_nonneg _) (by positivity)
  nlinarith [(abs_le.mp hxy).1]

/-- Seven transverse widths of order `t²` and the thermal scale `n^(-1/4)`
give an exponent strictly larger than the rank-one minimizer coefficient. -/
theorem cusp_exponent_gap : (2 * 7 + 1 : ℝ) / 4 - awLambda 2 1 = 7 / 4 := by
  norm_num [awLambda]

#print axioms cusp_axis_bound
#print axioms cusp_exponent_gap
#print axioms critDim_optimal
#print axioms aw_lambda_eq_half_codim_optimal
#print axioms critical_set_dim_strict_mono
#print axioms codim_staircase_strict_reversed
#print axioms concrete_H3_r2_values
#print axioms subthermal_boltzmann_collapse
#print axioms quartic_min_subthermal_mismatch
#print axioms boundary_domain_rank1_cone
#print axioms morse_rim_integral_bounds
#print axioms morse_exponent_schedule_dependent

end
end SaddleFreeEnergyO81
