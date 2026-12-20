/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger

Builds on Mitchell Owen's Lean 4 formalization of `H_min(5) = 8`, `H_min(7) = 12` and `H_min(p) ≥ (3p+1)/2`
(MAIS issue #2, attachment `mais-o62-followup-v2.zip`).
-/
import Mathlib
import MAIS.O62.Width8Sqrt5

/-!
# MAIS-O62: Exact upper bounds via subgroup decomposition and the 3-unit ℤ/3 gadget

We use the exact fit predicate `Fits` of MAIS-O62 (`W_0(p, h) ≠ ∅` in the problem statement):
```
def Fits (p h : ℕ) : Prop :=
  ∃ u v w : Fin h → ZMod p → ℝ, ∀ x y z : ZMod p,
    (∑ j, w j z * (u j x + v j y)^2) = if x + y = z then 1 else 0
```

Main results proved here (0 `sorry`, standard axioms only):
1. `fits_mono`: Zero-padding gives monotonicity `h₁ ≤ h₂ → Fits p h₁ → Fits p h₂`.
2. `fitsConst_three` / `fits_three_four`: Exact width-4 fit at `p = 3` (1 constant unit + 3 rational units).
3. `fitsConst_fourier` / `fits_fourier`: Classical Fourier upper bound `Fits p (2 * p - 1)` for every odd `p ≥ 3`.
4. `fitsConst_of_dvd`: Pulling back a `FitsConst d h` along `ZMod p → ZMod d` gives a constant-unit
   fit of the `d`-subgroup frequencies inside `ZMod p`, yielding `Fits p (2 * p - 2 * d + h + 1)`.
5. `fits_three_mul`: For every odd `p ≥ 3` divisible by `3`, `Fits p (2 * p - 2)`.
   In particular `fits_nine_sixteen : Fits 9 16`.
6. `fitsConst_combine_coprime`: Sharing the single constant unit across two coprime odd divisors
   `d₁, d₂ ∣ p` with `FitsConst d₁ h₁` and `FitsConst d₂ h₂` gives
   `Fits p (h₁ + h₂ + 2 * p - 2 * d₁ - 2 * d₂ + 3)`.
   Combined with `FitsConst 3 3` and Owen's `Q(√5)` width-8 fit `FitsConst 5 7`, this gives
   `Fits p (2 * p - 3)` for every odd multiple of `15` (in particular `Fits 15 27`), refuting
   the conjectured pattern `H_min(p) = 2p - 2` for composite odd moduli.
-/

namespace MAIS.O62Upper

open Finset

/-- Exact fit predicate of MAIS-O62: some width-`h` quadratic network computes addition mod `p`. -/
def Fits (p h : ℕ) : Prop :=
  ∃ u v w : Fin h → ZMod p → ℝ, ∀ x y z : ZMod p,
    (∑ j, w j z * (u j x + v j y) ^ 2) = if x + y = z then 1 else 0

/-- An exact fit of width `h + 1` whose unit `0` is identically `1`. -/
def FitsConst (p h : ℕ) : Prop :=
  ∃ u v w : Fin (h + 1) → ZMod p → ℝ,
    (∀ x y : ZMod p, (u 0 x + v 0 y) ^ 2 = 1) ∧
    ∀ x y z : ZMod p,
      (∑ j, w j z * (u j x + v j y) ^ 2) = if x + y = z then 1 else 0

lemma fits_of_fitsConst {p h : ℕ} (H : FitsConst p h) : Fits p (h + 1) := by
  rcases H with ⟨u, v, w, _, hfit⟩
  exact ⟨u, v, w, hfit⟩

/-- Zero-padding gives monotonicity in width. -/
theorem fits_mono {p h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (hf : Fits p h₁) : Fits p h₂ := by
  rcases hf with ⟨u, v, w, hfit⟩
  let u' : Fin h₂ → ZMod p → ℝ := fun j x => if h : j.1 < h₁ then u ⟨j.1, h⟩ x else 0
  let v' : Fin h₂ → ZMod p → ℝ := fun j y => if h : j.1 < h₁ then v ⟨j.1, h⟩ y else 0
  let w' : Fin h₂ → ZMod p → ℝ := fun j z => if h : j.1 < h₁ then w ⟨j.1, h⟩ z else 0
  refine ⟨u', v', w', fun x y z => ?_⟩
  rw [← hfit x y z]
  let emb : Fin h₁ ↪ Fin h₂ := Fin.castLEEmb hle
  have hsub : (Finset.univ.map emb) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [emb, u', v', w', Fin.eta]
  · intro j _ hj
    have hge : ¬ (j.1 < h₁) := by
      intro hlt
      exact hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [u', v', w', hge]

/-! ### Part 1: The exact 3-unit ℤ/3 gadget (width 4 with constant unit) -/

private noncomputable def z3u (j : Fin 3) (x : ZMod 3) : ℝ :=
  (if x.val = j.1 then (1 : ℝ) else 0) - 1 / 3

private noncomputable def z3v (j : Fin 3) (y : ZMod 3) : ℝ :=
  (if y.val = j.1 then (1 : ℝ) else 0) - 1 / 2

private noncomputable def z3w (j : Fin 3) (z : ZMod 3) : ℝ :=
  if z.val = (2 * j.1) % 3 then 1 else -(1 / 2)

/-- The 3 rational units alone compute `1[x + y = z mod 3] - 1/3`. -/
lemma z3_gadget (x y z : ZMod 3) :
    ∑ j : Fin 3, z3w j z * (z3u j x + z3v j y) ^ 2 = (if x + y = z then (1 : ℝ) else 0) - 1 / 3 := by
  have hxy : (x + y = z) ↔ (x.val + y.val) % 3 = z.val := by
    rw [← (ZMod.val_injective 3).eq_iff, ZMod.val_add]
  simp only [hxy]
  have h012 : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := fun t => by fin_cases t <;> simp <;> tauto
  have hv2 : ZMod.val (2 : ZMod 3) = 2 := by decide
  rcases h012 x with rfl | rfl | rfl <;>
    rcases h012 y with rfl | rfl | rfl <;>
    rcases h012 z with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, z3u, z3v, z3w, ZMod.val_zero, ZMod.val_one, hv2] <;> norm_num

/-- `p = 3` admits an exact width-4 fit with unit `0` identically `1`. -/
theorem fitsConst_three : FitsConst 3 3 := by
  let u : Fin 4 → ZMod 3 → ℝ := Fin.cons (fun _ => 0) z3u
  let v : Fin 4 → ZMod 3 → ℝ := Fin.cons (fun _ => 1) z3v
  let w : Fin 4 → ZMod 3 → ℝ := Fin.cons (fun _ => 1 / 3) z3w
  refine ⟨u, v, w, fun _ _ => by simp [u, v], fun x y z => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [u, v, w, Fin.cons_zero, Fin.cons_succ, zero_add, one_pow, mul_one]
  rw [z3_gadget]
  ring

theorem fits_three_four : Fits 3 4 := fits_of_fitsConst fitsConst_three

/-! ### Part 2: Four-unit Fourier block for a single frequency pair `±k` -/

private lemma fourier_pair_trig (α β γ : ℝ) :
    Real.cos γ * (Real.cos α + Real.cos β) ^ 2 +
    Real.cos γ * (-Real.sin α + Real.sin β) ^ 2 +
    Real.sin γ * (Real.cos (α - Real.pi / 4) + Real.cos (β - Real.pi / 4)) ^ 2 +
    Real.sin γ * (-Real.sin (α - Real.pi / 4) + Real.sin (β - Real.pi / 4)) ^ 2 =
      2 * (Real.cos γ + Real.sin γ) + 2 * Real.cos (α + β - γ) := by
  have h1 : (Real.cos α + Real.cos β) ^ 2 + (-Real.sin α + Real.sin β) ^ 2 =
      2 + 2 * Real.cos (α + β) := by
    have ha := Real.cos_sq_add_sin_sq α
    have hb := Real.cos_sq_add_sin_sq β
    rw [Real.cos_add]
    nlinarith
  have h2 : (Real.cos (α - Real.pi / 4) + Real.cos (β - Real.pi / 4)) ^ 2 +
      (-Real.sin (α - Real.pi / 4) + Real.sin (β - Real.pi / 4)) ^ 2 =
      2 + 2 * Real.sin (α + β) := by
    have ha := Real.cos_sq_add_sin_sq (α - Real.pi / 4)
    have hb := Real.cos_sq_add_sin_sq (β - Real.pi / 4)
    have hcos : Real.cos ((α - Real.pi / 4) + (β - Real.pi / 4)) = Real.sin (α + β) := by
      have : (α - Real.pi / 4) + (β - Real.pi / 4) = (α + β) - Real.pi / 2 := by ring
      rw [this, Real.cos_sub_pi_div_two]
    rw [← hcos, Real.cos_add]
    nlinarith
  rw [Real.cos_sub (α + β) γ]
  linear_combination Real.cos γ * h1 + Real.sin γ * h2

/-- Angle `2π * a.val / p` for `a : ZMod p`. -/
private noncomputable def ang (p : ℕ) (a : ZMod p) : ℝ :=
  2 * Real.pi * (a.val : ℝ) / (p : ℝ)

private lemma stdAddChar_re_eq_cos {p : ℕ} [NeZero p] (t : ZMod p) :
    (ZMod.stdAddChar t : ℂ).re = Real.cos (ang p t) := by
  have ht : t = ((t.val : ℤ) : ZMod p) := by simp
  conv_lhs => rw [ht, ZMod.stdAddChar_coe]
  have harg : (2 * ↑Real.pi * Complex.I * ↑(t.val : ℤ) / ↑p : ℂ) = ((ang p t : ℝ) : ℂ) * Complex.I := by
    unfold ang; push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma cos_ang_mul_eq {p : ℕ} [NeZero p] (k : ZMod p) (x y z : ZMod p) :
    Real.cos ((k.val : ℝ) * ang p x + (k.val : ℝ) * ang p y - (k.val : ℝ) * ang p z) =
      (ZMod.stdAddChar (k * (x + y - z)) : ℂ).re := by
  rw [stdAddChar_re_eq_cos]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  -- Show the two angles differ by an integer multiple of 2π.
  have hmod : ((k.val : ℤ) * ((x.val : ℤ) + (y.val : ℤ) - (z.val : ℤ)) : ℤ) ≡
      ((k * (x + y - z)).val : ℤ) [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp [ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hreal : (k.val : ℝ) * ang p x + (k.val : ℝ) * ang p y - (k.val : ℝ) * ang p z =
      ang p (k * (x + y - z)) + (m : ℝ) * (2 * Real.pi) := by
    unfold ang
    have hm' : ((k.val : ℝ) * ((x.val : ℝ) + (y.val : ℝ) - (z.val : ℝ)) -
        ((k * (x + y - z)).val : ℝ)) = (p : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    have h2pi : (2 * Real.pi) * ((k.val : ℝ) * ((x.val : ℝ) + (y.val : ℝ) - (z.val : ℝ)) -
        ((k * (x + y - z)).val : ℝ)) = (2 * Real.pi) * ((p : ℝ) * (m : ℝ)) := by
      rw [hm']
    field_simp [hp0]
    linarith
  rw [hreal, Real.cos_add_int_mul_two_pi]

/-- Four quadratic units for a frequency `k : ZMod p` produce
`2 * (cos(k·z) + sin(k·z)) + 2 * Re(χ(k(x+y-z)))`. -/
private noncomputable def fU (p : ℕ) (k : ZMod p) (r : Fin 4) (x : ZMod p) : ℝ :=
  match r with
  | 0 => Real.cos ((k.val : ℝ) * ang p x)
  | 1 => -Real.sin ((k.val : ℝ) * ang p x)
  | 2 => Real.cos ((k.val : ℝ) * ang p x - Real.pi / 4)
  | 3 => -Real.sin ((k.val : ℝ) * ang p x - Real.pi / 4)

private noncomputable def fV (p : ℕ) (k : ZMod p) (r : Fin 4) (y : ZMod p) : ℝ :=
  match r with
  | 0 => Real.cos ((k.val : ℝ) * ang p y)
  | 1 => Real.sin ((k.val : ℝ) * ang p y)
  | 2 => Real.cos ((k.val : ℝ) * ang p y - Real.pi / 4)
  | 3 => Real.sin ((k.val : ℝ) * ang p y - Real.pi / 4)

private noncomputable def fW (p : ℕ) (k : ZMod p) (r : Fin 4) (z : ZMod p) : ℝ :=
  match r with
  | 0 => (1 / (p : ℝ)) * Real.cos ((k.val : ℝ) * ang p z)
  | 1 => (1 / (p : ℝ)) * Real.cos ((k.val : ℝ) * ang p z)
  | 2 => (1 / (p : ℝ)) * Real.sin ((k.val : ℝ) * ang p z)
  | 3 => (1 / (p : ℝ)) * Real.sin ((k.val : ℝ) * ang p z)

private noncomputable def fBias (p : ℕ) (k : ZMod p) (z : ZMod p) : ℝ :=
  (2 / (p : ℝ)) * (Real.cos ((k.val : ℝ) * ang p z) + Real.sin ((k.val : ℝ) * ang p z))

private lemma fourier_block_sum {p : ℕ} [NeZero p] (k x y z : ZMod p) :
    ∑ r : Fin 4, fW p k r z * (fU p k r x + fV p k r y) ^ 2 =
      fBias p k z + (1 / (p : ℝ)) *
        ((ZMod.stdAddChar (k * (x + y - z)) : ℂ).re +
         (ZMod.stdAddChar ((-k) * (x + y - z)) : ℂ).re) := by
  have hneg : (ZMod.stdAddChar ((-k) * (x + y - z)) : ℂ).re =
      (ZMod.stdAddChar (k * (x + y - z)) : ℂ).re := by
    rw [neg_mul, AddChar.map_neg_eq_conj, Complex.conj_re]
  rw [hneg, Fin.sum_univ_four]
  simp only [fU, fV, fW, fBias]
  have htrig := fourier_pair_trig ((k.val : ℝ) * ang p x) ((k.val : ℝ) * ang p y)
    ((k.val : ℝ) * ang p z)
  rw [cos_ang_mul_eq] at htrig
  linear_combination (1 / (p : ℝ)) * htrig

/-! ### Part 3: Character inversion over `ZMod p` and general frequency-partition assembly -/

/-- Real character inversion: `1[x + y = z] = (1/p) ∑_k Re(χ(k(x+y-z)))`. -/
lemma indicator_eq_sum_re_ch {p : ℕ} [NeZero p] (x y z : ZMod p) :
    (if x + y = z then (1 : ℝ) else 0) =
      (1 / (p : ℝ)) * ∑ k : ZMod p, (ZMod.stdAddChar (k * (x + y - z)) : ℂ).re := by
  have hsum : ∑ k : ZMod p, (ZMod.stdAddChar (k * (x + y - z)) : ℂ) =
      if x + y - z = 0 then (p : ℂ) else 0 := by
    have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) (x + y - z)
      (ZMod.isPrimitive_stdAddChar p)
    simp only [ZMod.card] at h
    simpa [mul_comm] using h
  have hre := congrArg Complex.re hsum
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.natCast_re, Complex.zero_re] at hre
  have hiff : (x + y - z = 0) ↔ (x + y = z) := sub_eq_zero
  rw [hre]
  simp only [hiff]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  split_ifs <;> simp [hp0]

/-- Character compatibility under the quotient map `ZMod.castHom hd : ZMod p →+ ZMod d`
when `d ∣ p`: for `m : ZMod d`, `χ_d(m · π t) = χ_p((p/d · m) · t)`. -/
lemma stdAddChar_castHom {p d : ℕ} [NeZero p] [NeZero d] (hd : d ∣ p) (m : ZMod d) (t : ZMod p) :
    (ZMod.stdAddChar (m * ZMod.castHom hd (ZMod d) t) : ℂ) =
      ZMod.stdAddChar (((p / d : ℕ) * m.val : ZMod p) * t) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpd : (p / d : ℕ) * d = p := Nat.div_mul_cancel hd
  set a : ℕ := (m * ZMod.castHom hd (ZMod d) t).val
  set b : ℕ := (((p / d : ℕ) * m.val : ZMod p) * t).val
  have ha_eq : m * ZMod.castHom hd (ZMod d) t = ((a : ℤ) : ZMod d) := by simp [a]
  have hb_eq : (((p / d : ℕ) * m.val : ZMod p) * t) = ((b : ℤ) : ZMod p) := by simp [b]
  rw [ha_eq, hb_eq, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.exp_eq_exp_iff_exists_int]
  have hcong : ((p / d : ℕ) : ℤ) * (a : ℤ) ≡ (b : ℤ) [ZMOD (p : ℤ)] := by
    have h1 : (a : ℤ) ≡ (m.val : ℤ) * (t.val : ℤ) [ZMOD (d : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      simp [a, map_natCast]
    have h2 : ((p / d : ℕ) : ℤ) * (a : ℤ) ≡ ((p / d : ℕ) : ℤ) * ((m.val : ℤ) * (t.val : ℤ))
        [ZMOD (p : ℤ)] := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h1.symm
      rw [Int.modEq_iff_dvd]
      refine ⟨-q, ?_⟩
      have hpdz : ((p / d : ℕ) : ℤ) * (d : ℤ) = (p : ℤ) := by exact_mod_cast hpd
      linear_combination -((p / d : ℕ) : ℤ) * hq - q * hpdz
    have h3 : (((p / d : ℕ) : ℤ) * ((m.val : ℤ) * (t.val : ℤ))) ≡ (b : ℤ) [ZMOD (p : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_mul, Int.cast_natCast, b, ZMod.natCast_zmod_val, mul_assoc]
    exact h2.trans h3
  obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp hcong
  refine ⟨-n, ?_⟩
  have hpd_r : ((p / d : ℕ) : ℝ) * (d : ℝ) = (p : ℝ) := by exact_mod_cast hpd
  have hnr : (b : ℝ) - ((p / d : ℕ) : ℝ) * (a : ℝ) = (p : ℝ) * (n : ℝ) := by exact_mod_cast hn
  have hdiv : (a : ℝ) / (d : ℝ) = (b : ℝ) / (p : ℝ) + ((-n : ℤ) : ℝ) := by
    push_cast
    field_simp [hd0, hp0]
    nlinarith
  have hdivC : ((a : ℂ) / (d : ℂ)) = (b : ℂ) / (p : ℂ) + ((-n : ℤ) : ℂ) := by
    have := congrArg Complex.ofReal hdiv
    push_cast at this ⊢
    exact this
  have hmulC : (2 * ↑Real.pi * Complex.I) * ((a : ℂ) / (d : ℂ)) =
      (2 * ↑Real.pi * Complex.I) * ((b : ℂ) / (p : ℂ) + ((-n : ℤ) : ℂ)) := by rw [hdivC]
  push_cast at hmulC ⊢
  linear_combination hmulC

/-- The subgroup of frequencies in `ZMod p` of order dividing `d` (multiples of `p / d`). -/
def subFreqs (p d : ℕ) [NeZero d] : Finset (ZMod p) :=
  Finset.univ.image (fun m : ZMod d => (((p / d) * m.val : ℕ) : ZMod p))

lemma card_subFreqs {p d : ℕ} [NeZero p] [NeZero d] (hd : d ∣ p) :
    (subFreqs p d).card = d := by
  have hpd : (p / d : ℕ) * d = p := Nat.div_mul_cancel hd
  have hinj : Function.Injective (fun m : ZMod d => (((p / d) * m.val : ℕ) : ZMod p)) := by
    intro m₁ m₂ h
    have h1 : ((p / d) * m₁.val) % p = ((p / d) * m₂.val) % p := by
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast] at this
      exact this
    have hlt1 : (p / d) * m₁.val < p := by
      have hm1 := ZMod.val_lt m₁
      have hpos : 0 < p / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos p) hd) (NeZero.pos d)
      calc (p / d) * m₁.val < (p / d) * d := Nat.mul_lt_mul_of_pos_left hm1 hpos
        _ = p := hpd
    have hlt2 : (p / d) * m₂.val < p := by
      have hm2 := ZMod.val_lt m₂
      have hpos : 0 < p / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos p) hd) (NeZero.pos d)
      calc (p / d) * m₂.val < (p / d) * d := Nat.mul_lt_mul_of_pos_left hm2 hpos
        _ = p := hpd
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    have hpos : 0 < p / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos p) hd) (NeZero.pos d)
    have hval := Nat.eq_of_mul_eq_mul_left hpos h1
    exact (ZMod.val_injective d) hval
  rw [subFreqs, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

lemma zero_mem_subFreqs (p d : ℕ) [NeZero d] : (0 : ZMod p) ∈ subFreqs p d :=
  Finset.mem_image.mpr ⟨(0 : ZMod d), Finset.mem_univ _, by simp⟩

lemma neg_mem_subFreqs {p d : ℕ} [NeZero p] [NeZero d] (hd : d ∣ p) {k : ZMod p}
    (hk : k ∈ subFreqs p d) : -k ∈ subFreqs p d := by
  unfold subFreqs at hk ⊢
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hk
  refine Finset.mem_image.mpr ⟨-m, Finset.mem_univ _, ?_⟩
  have hpd : (p / d : ℕ) * d = p := Nat.div_mul_cancel hd
  by_cases hm : m = 0
  · subst hm; simp
  · have hval : (-m).val = d - m.val := by
      rw [ZMod.neg_val, if_neg hm]
    have hle : m.val ≤ d := le_of_lt (ZMod.val_lt m)
    rw [hval]
    have h1 : (p / d) * (d - m.val) + (p / d) * m.val = p := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle, hpd]
    have h2 : (((p / d) * (d - m.val) : ℕ) : ZMod p) + (((p / d) * m.val : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, h1, ZMod.natCast_self]
    push_cast at h2 ⊢
    linear_combination h2

/-- Pulling back a `FitsConst d h` gives `h` non-constant units whose sum (plus a bias) equals
`(1 / p) * ∑_{k ∈ subFreqs p d} Re(χ_p(k(x+y-z)))`. -/
lemma subFreqs_sum_eq {p d : ℕ} [NeZero p] [NeZero d] (hd : d ∣ p) (x y z : ZMod p) :
    ((d : ℝ) / (p : ℝ)) * (if ZMod.castHom hd (ZMod d) x + ZMod.castHom hd (ZMod d) y =
        ZMod.castHom hd (ZMod d) z then (1 : ℝ) else 0) =
      (1 / (p : ℝ)) * ∑ k ∈ subFreqs p d, (ZMod.stdAddChar (k * (x + y - z)) : ℂ).re := by
  rw [indicator_eq_sum_re_ch]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hpd : (p / d : ℕ) * d = p := Nat.div_mul_cancel hd
  have hinj : Function.Injective (fun m : ZMod d => (((p / d) * m.val : ℕ) : ZMod p)) := by
    intro m₁ m₂ h
    have h1 : ((p / d) * m₁.val) % p = ((p / d) * m₂.val) % p := by
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast] at this
      exact this
    have hpos : 0 < p / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos p) hd) (NeZero.pos d)
    have hlt1 : (p / d) * m₁.val < p :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt m₁) hpos) (le_of_eq hpd)
    have hlt2 : (p / d) * m₂.val < p :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt m₂) hpos) (le_of_eq hpd)
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    exact (ZMod.val_injective d) (Nat.eq_of_mul_eq_mul_left hpos h1)
  rw [subFreqs, Finset.sum_image (fun a _ b _ h => hinj h)]
  have hterm : ∀ m : ZMod d,
      (ZMod.stdAddChar (m * (ZMod.castHom hd (ZMod d) x + ZMod.castHom hd (ZMod d) y -
        ZMod.castHom hd (ZMod d) z)) : ℂ).re =
      (ZMod.stdAddChar ((((p / d) * m.val : ℕ) : ZMod p) * (x + y - z)) : ℂ).re := by
    intro m
    rw [← map_add, ← map_sub, stdAddChar_castHom hd]
    simp [Nat.cast_mul]
  simp_rw [hterm]
  field_simp [hd0]

/-- Half-set of nonzero frequencies in `ZMod p` for odd `p`: `{1, ..., (p-1)/2}`. -/
def halfFreqs (p : ℕ) : Finset (ZMod p) :=
  (Finset.range ((p - 1) / 2)).image (fun i => ((i + 1 : ℕ) : ZMod p))

lemma halfFreqs_disjoint_neg {p : ℕ} (hp : Odd p) :
    Disjoint (halfFreqs p) ((halfFreqs p).image (fun k => -k)) := by
  obtain ⟨n, rfl⟩ := hp
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk1
  obtain ⟨k', hk', hk'eq⟩ := Finset.mem_image.mp hk2
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk'
  simp only [Finset.mem_range] at hi hj
  have hsum : (((i + 1) + (j + 1) : ℕ) : ZMod (2 * n + 1)) = 0 := by
    push_cast at hk'eq ⊢
    linear_combination -hk'eq
  rw [ZMod.natCast_eq_zero_iff] at hsum
  have hpos : 0 < (i + 1) + (j + 1) := by omega
  have hlt : (i + 1) + (j + 1) < 2 * n + 1 := by omega
  exact Nat.not_dvd_of_pos_of_lt hpos hlt hsum

lemma zero_not_mem_halfFreqs {p : ℕ} (hp : Odd p) : (0 : ZMod p) ∉ halfFreqs p := by
  obtain ⟨n, rfl⟩ := hp
  intro h
  obtain ⟨i, hi, hi0⟩ := Finset.mem_image.mp h
  simp only [Finset.mem_range] at hi
  rw [ZMod.natCast_eq_zero_iff] at hi0
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hi0

lemma halfFreqs_cover {p : ℕ} (hp : Odd p) (k : ZMod p) (hk : k ≠ 0) :
    k ∈ halfFreqs p ∨ -k ∈ halfFreqs p := by
  obtain ⟨n, rfl⟩ := hp
  haveI : NeZero (2 * n + 1) := ⟨by omega⟩
  have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk (by rw [← ZMod.natCast_zmod_val k, h]; simp))
  have hlt : k.val < 2 * n + 1 := ZMod.val_lt k
  by_cases hle : k.val ≤ n
  · left
    refine Finset.mem_image.mpr ⟨k.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
  · right
    have hnv : (-k).val = (2 * n + 1) - k.val := by rw [ZMod.neg_val, if_neg hk]
    refine Finset.mem_image.mpr ⟨(-k).val - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]

lemma card_halfFreqs {p : ℕ} (hp : Odd p) : (halfFreqs p).card = (p - 1) / 2 := by
  obtain ⟨n, rfl⟩ := hp
  haveI : NeZero (2 * n + 1) := ⟨by omega⟩
  rw [halfFreqs, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    omega

/-- Given any subset `S ⊆ halfFreqs p`, `4 * S.card` Fourier units (plus a bias `b(z)`)
compute `(1 / p) * ∑_{k ∈ S ∪ (-S)} Re(χ(k(x+y-z)))`. -/
lemma fourier_subset_units {p : ℕ} [NeZero p] (hp : Odd p) (S : Finset (ZMod p))
    (hS : S ⊆ halfFreqs p) :
    ∃ (u v w : Fin (4 * S.card) → ZMod p → ℝ) (bias : ZMod p → ℝ),
      ∀ x y z : ZMod p,
        ∑ j, w j z * (u j x + v j y) ^ 2 =
          bias z + (1 / (p : ℝ)) *
            ∑ k ∈ S ∪ S.image (fun t => -t), (ZMod.stdAddChar (k * (x + y - z)) : ℂ).re := by
  classical
  -- Enumerate S by e : Fin S.card ≃ S
  let e : Fin S.card ≃ {k // k ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  -- Equivalently index by Fin S.card × Fin 4 ≃ Fin (4 * S.card)
  let eqv : Fin S.card × Fin 4 ≃ Fin (4 * S.card) :=
    (finProdFinEquiv.trans (finCongr (mul_comm S.card 4)))
  let u : Fin (4 * S.card) → ZMod p → ℝ := fun j x =>
    let p' := eqv.symm j; fU p (e p'.1).1 p'.2 x
  let v : Fin (4 * S.card) → ZMod p → ℝ := fun j y =>
    let p' := eqv.symm j; fV p (e p'.1).1 p'.2 y
  let w : Fin (4 * S.card) → ZMod p → ℝ := fun j z =>
    let p' := eqv.symm j; fW p (e p'.1).1 p'.2 z
  let bias : ZMod p → ℝ := fun z => ∑ i : Fin S.card, fBias p (e i).1 z
  refine ⟨u, v, w, bias, fun x y z => ?_⟩
  rw [← Equiv.sum_comp eqv]
  simp only [u, v, w, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [fourier_block_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  -- Disjointness of S and -S
  have hdisj : Disjoint S (S.image (fun t => -t)) :=
    (halfFreqs_disjoint_neg hp).mono hS (Finset.image_subset_image hS)
  rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => neg_inj.mp h),
    ← Finset.sum_add_distrib]
  -- Convert ∑ i : Fin S.card to ∑ k ∈ S
  rw [← Finset.sum_attach S]
  exact Equiv.sum_comp e (fun k : {k // k ∈ S} =>
    (ZMod.stdAddChar (k.1 * (x + y - z)) : ℂ).re +
    (ZMod.stdAddChar ((-k.1) * (x + y - z)) : ℂ).re)

/-- For any symmetric subset `A ⊆ ZMod p` with `0 ∈ A`, `A` partitions into `{0}`, `A ∩ halfFreqs`,
and its negation. -/
lemma symm_set_partition {p : ℕ} (hp : Odd p) (A : Finset (ZMod p)) (h0 : (0 : ZMod p) ∈ A)
    (hneg : ∀ k ∈ A, -k ∈ A) :
    let H := A ∩ halfFreqs p
    A = insert 0 (H ∪ H.image (fun k => -k)) ∧
    (0 : ZMod p) ∉ H ∪ H.image (fun k => -k) ∧
    Disjoint H (H.image (fun k => -k)) ∧
    A.card = 1 + 2 * H.card := by
  intro H
  have hdisj : Disjoint H (H.image (fun k => -k)) :=
    (halfFreqs_disjoint_neg hp).mono Finset.inter_subset_right
      (Finset.image_subset_image Finset.inter_subset_right)
  have h0H : (0 : ZMod p) ∉ H ∪ H.image (fun k => -k) := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact zero_not_mem_halfFreqs hp (Finset.mem_inter.mp h1).2
    · obtain ⟨k, hk, hk0⟩ := Finset.mem_image.mp h2
      have : k = 0 := neg_eq_zero.mp hk0
      subst this
      exact zero_not_mem_halfFreqs hp (Finset.mem_inter.mp hk).2
  have heq : A = insert 0 (H ∪ H.image (fun k => -k)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, H, Finset.mem_inter]
    constructor
    · intro hkA
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        rcases halfFreqs_cover hp k hk0 with h1 | h2
        · exact Or.inl ⟨hkA, h1⟩
        · exact Or.inr ⟨-k, ⟨hneg k hkA, h2⟩, neg_neg k⟩
    · rintro (rfl | ⟨hkA, _⟩ | ⟨t, ⟨htA, _⟩, rfl⟩)
      · exact h0
      · exact hkA
      · exact hneg t htA
  refine ⟨heq, h0H, hdisj, ?_⟩
  rw [heq, Finset.card_insert_of_notMem h0H, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ neg_injective]
  omega

/-- Classical Fourier upper bound: `FitsConst p (2 * p - 2)` and `Fits p (2 * p - 1)` for all odd `p ≥ 3`. -/
theorem fitsConst_fourier {p : ℕ} (hp : Odd p) : FitsConst p (2 * p - 2) := by
  have hp1 : 1 ≤ p := by obtain ⟨n, rfl⟩ := hp; omega
  haveI : NeZero p := ⟨by omega⟩
  obtain ⟨uF, vF, wF, biasF, hF⟩ := fourier_subset_units hp (halfFreqs p) (Finset.Subset.refl _)
  have hcard : 4 * (halfFreqs p).card = 2 * p - 2 := by
    rw [card_halfFreqs hp]; obtain ⟨n, rfl⟩ := hp; omega
  have hpart := symm_set_partition hp Finset.univ (Finset.mem_univ 0) (fun _ _ => Finset.mem_univ _)
  have hH : Finset.univ ∩ halfFreqs p = halfFreqs p := Finset.univ_inter _
  rw [hH] at hpart
  obtain ⟨huniv, h0not, _, _⟩ := hpart
  let e : Fin (2 * p - 2) ≃ Fin (4 * (halfFreqs p).card) := finCongr hcard.symm
  let u : Fin ((2 * p - 2) + 1) → ZMod p → ℝ := Fin.cons (fun _ => 0) (fun j => uF (e j))
  let v : Fin ((2 * p - 2) + 1) → ZMod p → ℝ := Fin.cons (fun _ => 1) (fun j => vF (e j))
  let w : Fin ((2 * p - 2) + 1) → ZMod p → ℝ :=
    Fin.cons (fun z => (1 / (p : ℝ)) - biasF z) (fun j => wF (e j))
  refine ⟨u, v, w, fun _ _ => by simp [u, v], fun x y z => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [u, v, w, Fin.cons_zero, Fin.cons_succ, zero_add, one_pow, mul_one]
  rw [Equiv.sum_comp e (fun j => wF j z * (uF j x + vF j y) ^ 2), hF x y z]
  rw [indicator_eq_sum_re_ch, huniv, Finset.sum_insert h0not]
  simp only [zero_mul, AddChar.map_zero_eq_one, Complex.one_re]
  ring

theorem fits_fourier {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) : Fits p (2 * p - 1) := by
  have h := fits_of_fitsConst (fitsConst_fourier hp)
  rwa [show 2 * p - 2 + 1 = 2 * p - 1 by omega] at h

/-! ### Part 4: Subgroup pullback & coprime subgroup sharing -/

/-- Pulling back a `FitsConst d h` along a divisor `d ∣ p` (both odd) gives
`FitsConst p (h + 2 * p - 2 * d)` (width `h + 2 * p - 2 * d + 1`). -/
theorem fitsConst_of_dvd {p d h : ℕ} (hp : Odd p) (hd : d ∣ p) (hd1 : 1 ≤ d)
    (hfit : FitsConst d h) : FitsConst p (h + 2 * (p - d)) := by
  have hp1 : 1 ≤ p := by obtain ⟨n, rfl⟩ := hp; omega
  haveI : NeZero p := ⟨by omega⟩
  haveI : NeZero d := ⟨by omega⟩
  have hdp : d ≤ p := Nat.le_of_dvd (NeZero.pos p) hd
  rcases hfit with ⟨ud, vd, wd, hconst, hd_eq⟩
  let A := subFreqs p d
  have hA0 : (0 : ZMod p) ∈ A := zero_mem_subFreqs p d
  have hAneg : ∀ k ∈ A, -k ∈ A := fun k hk => neg_mem_subFreqs hd hk
  have hApart := symm_set_partition hp A hA0 hAneg
  let S := halfFreqs p \ (A ∩ halfFreqs p)
  have hSsub : S ⊆ halfFreqs p := Finset.sdiff_subset
  have hScard : 4 * S.card = 2 * (p - d) := by
    have h1 : (A ∩ halfFreqs p) ⊆ halfFreqs p := Finset.inter_subset_right
    have h2 : S.card = (halfFreqs p).card - (A ∩ halfFreqs p).card := Finset.card_sdiff_of_subset h1
    have hAcard : A.card = d := card_subFreqs hd
    have hA2 := hApart.2.2.2
    have hhalf := card_halfFreqs hp
    obtain ⟨np, rfl⟩ := hp
    have hdodd : Odd d := Odd.of_dvd_nat ⟨np, rfl⟩ hd
    obtain ⟨nd, rfl⟩ := hdodd
    omega
  obtain ⟨uF, vF, wF, biasF, hF⟩ := fourier_subset_units hp S hSsub
  -- Partition ZMod p into A and S ∪ (-S)
  have hdisjAS : Disjoint A (S ∪ S.image (fun t => -t)) := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro k hkA hkS
      exact (Finset.mem_sdiff.mp hkS).2 (Finset.mem_inter.mpr ⟨hkA, (Finset.mem_sdiff.mp hkS).1⟩)
    · rw [Finset.disjoint_left]
      intro k hkA hkS
      obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hkS
      have htA : t ∈ A := by simpa using hAneg (-t) hkA
      exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_inter.mpr ⟨htA, (Finset.mem_sdiff.mp htS).1⟩)
  have huniv : A ∪ (S ∪ S.image (fun t => -t)) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hkA : k ∈ A
    · exact Or.inl hkA
    · right
      have hk0 : k ≠ 0 := fun h0 => hkA (h0 ▸ hA0)
      rcases halfFreqs_cover hp k hk0 with h1 | h2
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨h1, fun hi => hkA (Finset.mem_inter.mp hi).1⟩)
      · refine Or.inr (Finset.mem_image.mpr ⟨-k, Finset.mem_sdiff.mpr ⟨h2, fun hi => ?_⟩, neg_neg k⟩)
        have : -(-k) ∈ A := hAneg (-k) (Finset.mem_inter.mp hi).1
        rw [neg_neg] at this
        exact hkA this
  -- Assemble 1 constant unit + h pulled-back units + 4*S.card Fourier units
  let π := ZMod.castHom hd (ZMod d)
  let eqvF : Fin (2 * (p - d)) ≃ Fin (4 * S.card) := finCongr hScard.symm
  let eqvRest : Fin h ⊕ Fin (2 * (p - d)) ≃ Fin (h + 2 * (p - d)) := finSumFinEquiv
  let uRest : Fin (h + 2 * (p - d)) → ZMod p → ℝ := fun j x =>
    match eqvRest.symm j with
    | Sum.inl i => ud i.succ (π x)
    | Sum.inr i => uF (eqvF i) x
  let vRest : Fin (h + 2 * (p - d)) → ZMod p → ℝ := fun j y =>
    match eqvRest.symm j with
    | Sum.inl i => vd i.succ (π y)
    | Sum.inr i => vF (eqvF i) y
  let wRest : Fin (h + 2 * (p - d)) → ZMod p → ℝ := fun j z =>
    match eqvRest.symm j with
    | Sum.inl i => ((d : ℝ) / (p : ℝ)) * wd i.succ (π z)
    | Sum.inr i => wF (eqvF i) z
  let u : Fin ((h + 2 * (p - d)) + 1) → ZMod p → ℝ := Fin.cons (fun _ => 0) uRest
  let v : Fin ((h + 2 * (p - d)) + 1) → ZMod p → ℝ := Fin.cons (fun _ => 1) vRest
  let w : Fin ((h + 2 * (p - d)) + 1) → ZMod p → ℝ :=
    Fin.cons (fun z => ((d : ℝ) / (p : ℝ)) * wd 0 (π z) - biasF z) wRest
  refine ⟨u, v, w, fun _ _ => by simp [u, v], fun x y z => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [u, v, w, Fin.cons_zero, Fin.cons_succ, zero_add, one_pow, mul_one]
  rw [← Equiv.sum_comp eqvRest]
  simp only [uRest, vRest, wRest, Equiv.symm_apply_apply, Fintype.sum_sum_type]
  rw [Equiv.sum_comp eqvF (fun j => wF j z * (uF j x + vF j y) ^ 2), hF x y z]
  -- Combine the d-fit part
  have hd_sum := hd_eq (π x) (π y) (π z)
  rw [Fin.sum_univ_succ, hconst (π x) (π y), mul_one] at hd_sum
  have hsub := subFreqs_sum_eq hd x y z
  rw [← hd_sum] at hsub
  have hmul : ∑ i : Fin h, ((d : ℝ) / (p : ℝ)) * wd i.succ (π z) *
      (ud i.succ (π x) + vd i.succ (π y)) ^ 2 =
      ((d : ℝ) / (p : ℝ)) * ∑ i : Fin h, wd i.succ (π z) * (ud i.succ (π x) + vd i.succ (π y)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hmul, indicator_eq_sum_re_ch, ← huniv, Finset.sum_union hdisjAS, mul_add]
  linear_combination hsub

/-- Every odd multiple `p` of `3` admits an exact fit of width `2 * p - 2`. -/
theorem fits_three_mul {p : ℕ} (hp : Odd p) (h3 : 3 ∣ p) : Fits p (2 * p - 2) := by
  have hp3 : 3 ≤ p := Nat.le_of_dvd (by obtain ⟨n, rfl⟩ := hp; omega) h3
  have h := fits_of_fitsConst (fitsConst_of_dvd hp h3 (by norm_num) fitsConst_three)
  rwa [show 3 + 2 * (p - 3) + 1 = 2 * p - 2 by omega] at h

/-- Upper half of the `p = 9` bracket: width 16 fits at `p = 9`. -/
theorem fits_nine_sixteen : Fits 9 16 :=
  fits_three_mul ⟨4, rfl⟩ ⟨3, rfl⟩

/-- Sharing the constant unit across TWO coprime odd divisors `d₁, d₂ ∣ p` saves
`(2d₁ - 2 - h₁) + (2d₂ - 2 - h₂)` units relative to the `2p - 1` Fourier bound. -/
theorem fitsConst_combine_coprime {p d₁ d₂ h₁ h₂ : ℕ} (hp : Odd p)
    (hd₁ : d₁ ∣ p) (hd₂ : d₂ ∣ p) (hcop : Nat.Coprime d₁ d₂)
    (hd₁_pos : 1 ≤ d₁) (hd₂_pos : 1 ≤ d₂)
    (hf₁ : FitsConst d₁ h₁) (hf₂ : FitsConst d₂ h₂) :
    FitsConst p (h₁ + h₂ + 2 * (p + 1 - d₁ - d₂)) := by
  have hp1 : 1 ≤ p := by obtain ⟨n, rfl⟩ := hp; omega
  haveI : NeZero p := ⟨by omega⟩
  haveI : NeZero d₁ := ⟨by omega⟩
  haveI : NeZero d₂ := ⟨by omega⟩
  have hd12 : d₁ * d₂ ∣ p := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hle_sum : d₁ + d₂ ≤ p + 1 := by
    have hmul_le : d₁ * d₂ ≤ p := Nat.le_of_dvd (NeZero.pos p) hd12
    nlinarith
  rcases hf₁ with ⟨u₁, v₁, w₁, hc₁, heq₁⟩
  rcases hf₂ with ⟨u₂, v₂, w₂, hc₂, heq₂⟩
  let A₁ := subFreqs p d₁
  let A₂ := subFreqs p d₂
  -- Show A₁ ∩ A₂ = {0} using coprimality of d₁ and d₂.
  have hinter : A₁ ∩ A₂ = {0} := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hk1, hk2⟩
      obtain ⟨m₁, -, rfl⟩ := Finset.mem_image.mp (show k ∈ subFreqs p d₁ from hk1)
      obtain ⟨m₂, -, hm2⟩ := Finset.mem_image.mp (show _ ∈ subFreqs p d₂ from hk2)
      have hord1 : (d₁ : ZMod p) * (((p / d₁) * m₁.val : ℕ) : ZMod p) = 0 := by
        have hpd : d₁ * (p / d₁) = p := Nat.mul_div_cancel' hd₁
        have : (d₁ : ZMod p) * (((p / d₁) * m₁.val : ℕ) : ZMod p) =
            ((d₁ * (p / d₁) : ℕ) : ZMod p) * (m₁.val : ZMod p) := by push_cast; ring
        rw [this, hpd, ZMod.natCast_self, zero_mul]
      have hord2 : (d₂ : ZMod p) * (((p / d₁) * m₁.val : ℕ) : ZMod p) = 0 := by
        rw [← hm2]
        have hpd : d₂ * (p / d₂) = p := Nat.mul_div_cancel' hd₂
        have : (d₂ : ZMod p) * (((p / d₂) * m₂.val : ℕ) : ZMod p) =
            ((d₂ * (p / d₂) : ℕ) : ZMod p) * (m₂.val : ZMod p) := by push_cast; ring
        rw [this, hpd, ZMod.natCast_self, zero_mul]
      have hbez : (Nat.gcdA d₁ d₂ : ZMod p) * (d₁ : ZMod p) +
          (Nat.gcdB d₁ d₂ : ZMod p) * (d₂ : ZMod p) = 1 := by
        have hg := Nat.gcd_eq_gcd_ab d₁ d₂
        rw [hcop.gcd_eq_one] at hg
        have hg' := congrArg (Int.cast (R := ZMod p)) hg
        push_cast at hg'
        linear_combination -hg'
      calc (((p / d₁) * m₁.val : ℕ) : ZMod p)
          = 1 * (((p / d₁) * m₁.val : ℕ) : ZMod p) := (one_mul _).symm
        _ = ((Nat.gcdA d₁ d₂ : ZMod p) * (d₁ : ZMod p) +
              (Nat.gcdB d₁ d₂ : ZMod p) * (d₂ : ZMod p)) * (((p / d₁) * m₁.val : ℕ) : ZMod p) := by
            rw [hbez]
        _ = (Nat.gcdA d₁ d₂ : ZMod p) * ((d₁ : ZMod p) * (((p / d₁) * m₁.val : ℕ) : ZMod p)) +
            (Nat.gcdB d₁ d₂ : ZMod p) * ((d₂ : ZMod p) * (((p / d₁) * m₁.val : ℕ) : ZMod p)) := by
            ring
        _ = 0 := by rw [hord1, hord2]; ring
    · rintro rfl
      exact ⟨zero_mem_subFreqs p d₁, zero_mem_subFreqs p d₂⟩
  let A := A₁ ∪ A₂
  have hA0 : (0 : ZMod p) ∈ A := Finset.mem_union_left _ (zero_mem_subFreqs p d₁)
  have hAneg : ∀ k ∈ A, -k ∈ A := fun k hk => by
    rcases Finset.mem_union.mp hk with h1 | h2
    · exact Finset.mem_union_left _ (neg_mem_subFreqs hd₁ h1)
    · exact Finset.mem_union_right _ (neg_mem_subFreqs hd₂ h2)
  have hAcard : A.card = d₁ + d₂ - 1 := by
    have hu := Finset.card_union_add_card_inter A₁ A₂
    have hc1 : A₁.card = d₁ := card_subFreqs hd₁
    have hc2 : A₂.card = d₂ := card_subFreqs hd₂
    have hci : (A₁ ∩ A₂).card = 1 := by rw [hinter, Finset.card_singleton]
    have hd1p : 1 ≤ d₁ := NeZero.pos d₁
    have hd2p : 1 ≤ d₂ := NeZero.pos d₂
    change A.card + (A₁ ∩ A₂).card = A₁.card + A₂.card at hu
    omega
  have hApart := symm_set_partition hp A hA0 hAneg
  let S := halfFreqs p \ (A ∩ halfFreqs p)
  have hSsub : S ⊆ halfFreqs p := Finset.sdiff_subset
  have hScard : 4 * S.card = 2 * (p + 1 - d₁ - d₂) := by
    have h1 : (A ∩ halfFreqs p) ⊆ halfFreqs p := Finset.inter_subset_right
    have h2 : S.card = (halfFreqs p).card - (A ∩ halfFreqs p).card := Finset.card_sdiff_of_subset h1
    have hA2 := hApart.2.2.2
    have hhalf := card_halfFreqs hp
    obtain ⟨np, rfl⟩ := hp
    have hd1odd : Odd d₁ := Odd.of_dvd_nat ⟨np, rfl⟩ hd₁
    have hd2odd : Odd d₂ := Odd.of_dvd_nat ⟨np, rfl⟩ hd₂
    obtain ⟨n1, rfl⟩ := hd1odd
    obtain ⟨n2, rfl⟩ := hd2odd
    omega
  obtain ⟨uF, vF, wF, biasF, hF⟩ := fourier_subset_units hp S hSsub
  have hdisjAS : Disjoint A (S ∪ S.image (fun t => -t)) := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro k hkA hkS
      exact (Finset.mem_sdiff.mp hkS).2 (Finset.mem_inter.mpr ⟨hkA, (Finset.mem_sdiff.mp hkS).1⟩)
    · rw [Finset.disjoint_left]
      intro k hkA hkS
      obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hkS
      have htA : t ∈ A := by simpa using hAneg (-t) hkA
      exact (Finset.mem_sdiff.mp htS).2 (Finset.mem_inter.mpr ⟨htA, (Finset.mem_sdiff.mp htS).1⟩)
  have huniv : A ∪ (S ∪ S.image (fun t => -t)) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hkA : k ∈ A
    · exact Or.inl hkA
    · right
      have hk0 : k ≠ 0 := fun h0 => hkA (h0 ▸ hA0)
      rcases halfFreqs_cover hp k hk0 with h1 | h2
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨h1, fun hi => hkA (Finset.mem_inter.mp hi).1⟩)
      · refine Or.inr (Finset.mem_image.mpr ⟨-k, Finset.mem_sdiff.mpr ⟨h2, fun hi => ?_⟩, neg_neg k⟩)
        have : -(-k) ∈ A := hAneg (-k) (Finset.mem_inter.mp hi).1
        rw [neg_neg] at this
        exact hkA this
  -- Inclusion-exclusion on A = A₁ ∪ A₂ with A₁ ∩ A₂ = {0}:
  -- ∑_{k ∈ A} f k = ∑_{k ∈ A₁} f k + ∑_{k ∈ A₂} f k - f 0
  let π₁ := ZMod.castHom hd₁ (ZMod d₁)
  let π₂ := ZMod.castHom hd₂ (ZMod d₂)
  let eqvF : Fin (2 * (p + 1 - d₁ - d₂)) ≃ Fin (4 * S.card) := finCongr hScard.symm
  let eqvRest : (Fin h₁ ⊕ Fin h₂) ⊕ Fin (2 * (p + 1 - d₁ - d₂)) ≃
      Fin (h₁ + h₂ + 2 * (p + 1 - d₁ - d₂)) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let uRest : Fin (h₁ + h₂ + 2 * (p + 1 - d₁ - d₂)) → ZMod p → ℝ := fun j x =>
    match eqvRest.symm j with
    | Sum.inl (Sum.inl i) => u₁ i.succ (π₁ x)
    | Sum.inl (Sum.inr i) => u₂ i.succ (π₂ x)
    | Sum.inr i => uF (eqvF i) x
  let vRest : Fin (h₁ + h₂ + 2 * (p + 1 - d₁ - d₂)) → ZMod p → ℝ := fun j y =>
    match eqvRest.symm j with
    | Sum.inl (Sum.inl i) => v₁ i.succ (π₁ y)
    | Sum.inl (Sum.inr i) => v₂ i.succ (π₂ y)
    | Sum.inr i => vF (eqvF i) y
  let wRest : Fin (h₁ + h₂ + 2 * (p + 1 - d₁ - d₂)) → ZMod p → ℝ := fun j z =>
    match eqvRest.symm j with
    | Sum.inl (Sum.inl i) => ((d₁ : ℝ) / (p : ℝ)) * w₁ i.succ (π₁ z)
    | Sum.inl (Sum.inr i) => ((d₂ : ℝ) / (p : ℝ)) * w₂ i.succ (π₂ z)
    | Sum.inr i => wF (eqvF i) z
  let u : Fin ((h₁ + h₂ + 2 * (p + 1 - d₁ - d₂)) + 1) → ZMod p → ℝ := Fin.cons (fun _ => 0) uRest
  let v : Fin ((h₁ + h₂ + 2 * (p + 1 - d₁ - d₂)) + 1) → ZMod p → ℝ := Fin.cons (fun _ => 1) vRest
  let w : Fin ((h₁ + h₂ + 2 * (p + 1 - d₁ - d₂)) + 1) → ZMod p → ℝ :=
    Fin.cons (fun z => ((d₁ : ℝ) / (p : ℝ)) * w₁ 0 (π₁ z) + ((d₂ : ℝ) / (p : ℝ)) * w₂ 0 (π₂ z) -
      (1 / (p : ℝ)) - biasF z) wRest
  refine ⟨u, v, w, fun _ _ => by simp [u, v], fun x y z => ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [u, v, w, Fin.cons_zero, Fin.cons_succ, zero_add, one_pow, mul_one]
  rw [← Equiv.sum_comp eqvRest]
  simp only [uRest, vRest, wRest, Equiv.symm_apply_apply, Fintype.sum_sum_type]
  rw [Equiv.sum_comp eqvF (fun j => wF j z * (uF j x + vF j y) ^ 2), hF x y z]
  have hd1_sum := heq₁ (π₁ x) (π₁ y) (π₁ z)
  rw [Fin.sum_univ_succ, hc₁ (π₁ x) (π₁ y), mul_one] at hd1_sum
  have hsub1 := subFreqs_sum_eq hd₁ x y z
  rw [← hd1_sum] at hsub1
  have hd2_sum := heq₂ (π₂ x) (π₂ y) (π₂ z)
  rw [Fin.sum_univ_succ, hc₂ (π₂ x) (π₂ y), mul_one] at hd2_sum
  have hsub2 := subFreqs_sum_eq hd₂ x y z
  rw [← hd2_sum] at hsub2
  have hmul1 : ∑ i : Fin h₁, ((d₁ : ℝ) / (p : ℝ)) * w₁ i.succ (π₁ z) *
      (u₁ i.succ (π₁ x) + v₁ i.succ (π₁ y)) ^ 2 =
      ((d₁ : ℝ) / (p : ℝ)) * ∑ i : Fin h₁, w₁ i.succ (π₁ z) *
        (u₁ i.succ (π₁ x) + v₁ i.succ (π₁ y)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hmul2 : ∑ i : Fin h₂, ((d₂ : ℝ) / (p : ℝ)) * w₂ i.succ (π₂ z) *
      (u₂ i.succ (π₂ x) + v₂ i.succ (π₂ y)) ^ 2 =
      ((d₂ : ℝ) / (p : ℝ)) * ∑ i : Fin h₂, w₂ i.succ (π₂ z) *
        (u₂ i.succ (π₂ x) + v₂ i.succ (π₂ y)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hinc : ∑ k ∈ A, (ZMod.stdAddChar (k * (x + y - z)) : ℂ).re =
      (∑ k ∈ A₁, (ZMod.stdAddChar (k * (x + y - z)) : ℂ).re) +
      (∑ k ∈ A₂, (ZMod.stdAddChar (k * (x + y - z)) : ℂ).re) - 1 := by
    have h := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂)
      (f := fun k : ZMod p => (ZMod.stdAddChar (k * (x + y - z)) : ℂ).re)
    rw [hinter, Finset.sum_singleton] at h
    simp only [zero_mul, AddChar.map_zero_eq_one, Complex.one_re] at h
    linarith
  rw [hmul1, hmul2, indicator_eq_sum_re_ch, ← huniv, Finset.sum_union hdisjAS, hinc]
  linear_combination hsub1 + hsub2

/-! ### Part 6: `FitsConst 5 7` from Owen's `ℚ(√5)` fit, `Fits 15 27`, and refutation of `2p - 2` -/

/-- Reindexing Owen's `ℚ(√5)` width-8 fit so its constant unit (index 5) sits at index 0. -/
theorem fitsConst_five : FitsConst 5 7 := by
  let r : ℝ := Real.sqrt 5
  have hr : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfit := MAIS.O62.Width8Sqrt5.fit_of_sq r hr
  let σ : Equiv.Perm (Fin 8) := Equiv.swap 0 5
  let x := MAIS.O62.Width8Sqrt5.lift MAIS.O62.Width8Sqrt5.Xa MAIS.O62.Width8Sqrt5.Xb r
  let y := MAIS.O62.Width8Sqrt5.lift MAIS.O62.Width8Sqrt5.Ya MAIS.O62.Width8Sqrt5.Yb r
  let V := MAIS.O62.Width8Sqrt5.lift MAIS.O62.Width8Sqrt5.Va MAIS.O62.Width8Sqrt5.Vb r
  refine ⟨fun j (a : ZMod 5) => x (σ j) ⟨a.val, a.val_lt⟩,
          fun j (b : ZMod 5) => y (σ j) ⟨b.val, b.val_lt⟩,
          fun j (c : ZMod 5) => V ⟨c.val, c.val_lt⟩ (σ j), ?_, ?_⟩
  · intro a b
    dsimp only
    have hσ0 : σ 0 = 5 := Equiv.swap_apply_left 0 5
    rw [hσ0]
    have h1 : ∀ a' b' : Fin 5, (x 5 a' + y 5 b') ^ 2 = 1 := by
      intro a' b'
      fin_cases a' <;> fin_cases b' <;>
        simp [x, y, MAIS.O62.Width8Sqrt5.lift, MAIS.O62.Width8Sqrt5.Xa,
          MAIS.O62.Width8Sqrt5.Xb, MAIS.O62.Width8Sqrt5.Ya,
          MAIS.O62.Width8Sqrt5.Yb] <;> norm_num
    exact h1 ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩
  · intro a b c
    dsimp only
    let a' : Fin 5 := ⟨a.val, a.val_lt⟩
    let b' : Fin 5 := ⟨b.val, b.val_lt⟩
    let c' : Fin 5 := ⟨c.val, c.val_lt⟩
    have hsum := Equiv.sum_comp σ (fun j => V c' j * (x j a' + y j b') ^ 2)
    change ∑ j, V c' (σ j) * (x (σ j) a' + y (σ j) b') ^ 2 = _
    rw [hsum, hfit a' b' c']
    have heq : (a' + b' = c') ↔ (a + b = c) := Iff.rfl
    simp only [heq]

/-- For every odd `p` divisible by `5`, `Fits p (2 * p - 2)`. -/
theorem fits_five_mul {p : ℕ} (hp : Odd p) (h5 : 5 ∣ p) : Fits p (2 * p - 2) := by
  have hp5 : 5 ≤ p := Nat.le_of_dvd (by obtain ⟨n, rfl⟩ := hp; omega) h5
  have h := fits_of_fitsConst (fitsConst_of_dvd hp h5 (by norm_num) fitsConst_five)
  have heq : 7 + 2 * (p - 5) + 1 = 2 * p - 2 := by omega
  rwa [heq] at h

/-- For every odd `p` divisible by `15`, sharing the single constant unit across the `ℤ/3` and
`ℤ/5` subgroups saves two units below the Fourier bound `2p - 1`, giving `Fits p (2 * p - 3)`. -/
theorem fits_fifteen_mul {p : ℕ} (hp : Odd p) (h15 : 15 ∣ p) : Fits p (2 * p - 3) := by
  have h3 : 3 ∣ p := dvd_trans (by norm_num) h15
  have h5 : 5 ∣ p := dvd_trans (by norm_num) h15
  have hp15 : 15 ≤ p := Nat.le_of_dvd (by obtain ⟨n, rfl⟩ := hp; omega) h15
  have h := fits_of_fitsConst (fitsConst_combine_coprime hp h3 h5 (by decide) (by norm_num)
    (by norm_num) fitsConst_three fitsConst_five)
  have heq : 3 + 7 + 2 * (p + 1 - 3 - 5) + 1 = 2 * p - 3 := by omega
  rwa [heq] at h

/-- **Refutation witness:** at `p = 15`, width `27 = 2·15 - 3` fits exactly (beating `2p - 2 = 28`). -/
theorem fits_fifteen_twentyseven : Fits 15 27 :=
  fits_fifteen_mul ⟨7, by norm_num⟩ (by norm_num)

/-- The conjectured universal formula `H_min(p) = 2p - 2` is **false** for odd composite moduli. -/
theorem not_exactWidth_two_p_minus_two :
    ¬ (∀ p : ℕ, 3 ≤ p → Odd p → Fits p (2 * p - 2) ∧ ∀ k < 2 * p - 2, ¬ Fits p k) := by
  intro h
  exact (h 15 (by norm_num) ⟨7, by norm_num⟩).2 27 (by norm_num) fits_fifteen_twentyseven

/-- Savings below the Fourier bound `2p - 1` add linearly across coprime odd factors:
if `d₁, d₂` are coprime odd divisors of `p` saving `s₁, s₂` units below `2dᵢ - 1` via
constant-unit fits, then `p` saves `s₁ + s₂` units (still with a constant unit). -/
theorem fitsConst_saving_add {p d₁ d₂ s₁ s₂ : ℕ} (hp : Odd p)
    (hd₁ : d₁ ∣ p) (hd₂ : d₂ ∣ p) (hcop : Nat.Coprime d₁ d₂)
    (hd1_ge : 1 ≤ d₁) (hd2_ge : 1 ≤ d₂) (hs1 : s₁ ≤ 2 * d₁ - 2) (hs2 : s₂ ≤ 2 * d₂ - 2)
    (hf₁ : FitsConst d₁ (2 * d₁ - 2 - s₁)) (hf₂ : FitsConst d₂ (2 * d₂ - 2 - s₂)) :
    FitsConst p (2 * p - 2 - (s₁ + s₂)) := by
  have h := fitsConst_combine_coprime hp hd₁ hd₂ hcop hd1_ge hd2_ge hf₁ hf₂
  have hp_pos : 0 < p := by obtain ⟨n, rfl⟩ := hp; omega
  have hd12 : d₁ * d₂ ≤ p := Nat.le_of_dvd hp_pos (hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂)
  have hsum_le : d₁ + d₂ ≤ p + 1 := by nlinarith
  have heq : (2 * d₁ - 2 - s₁) + (2 * d₂ - 2 - s₂) + 2 * (p + 1 - d₁ - d₂) =
      2 * p - 2 - (s₁ + s₂) := by omega
  rwa [heq] at h

/-- Combining `FitsConst 3 3`, `FitsConst 5 7`, and any `FitsConst 7 11` (such as Owen's width-12
fit at `p = 7`) yields `Fits p (2 * p - 4)` for every odd multiple of `105` (in particular
`Fits 105 206`). -/
theorem fits_105_of_fitsConst_seven (hf7 : FitsConst 7 11) {p : ℕ} (hp : Odd p) (h105 : 105 ∣ p) :
    Fits p (2 * p - 4) := by
  have h15 : 15 ∣ p := dvd_trans (by norm_num) h105
  have h7 : 7 ∣ p := dvd_trans (by norm_num) h105
  have hp105 : 105 ≤ p := Nat.le_of_dvd (by obtain ⟨n, rfl⟩ := hp; omega) h105
  have hf15 : FitsConst 15 (2 * 15 - 2 - 2) := by
    have := fitsConst_saving_add (p := 15) (d₁ := 3) (d₂ := 5) (s₁ := 1) (s₂ := 1)
      ⟨7, by norm_num⟩ (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) fitsConst_three fitsConst_five
    simpa using this
  have hf := fitsConst_saving_add (p := p) (d₁ := 15) (d₂ := 7) (s₁ := 2) (s₂ := 1)
    hp h15 h7 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf15 hf7
  have hfit := fits_of_fitsConst hf
  have heq : 2 * p - 2 - (2 + 1) + 1 = 2 * p - 4 := by omega
  rwa [heq] at hfit

end MAIS.O62Upper
