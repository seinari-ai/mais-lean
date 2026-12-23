/-
Adapted from Mitchell Owen's Lean 4 formalization of `H_min(5) = 8`, `H_min(7) = 12` and `H_min(p) ≥ (3p+1)/2`
(MAIS issue #2, attachment `mais-o62-followup-v2.zip`), module `Philos.MAIS.O62LowerBound`.
Changes (modified by Seinari): module and namespace renamed to `MAIS.O62.LowerBound`.
Owen's code is used under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), the licence of the MAIS
repository, from https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666.
References in the comments below to blueprint, hand-proof, spike or experiment files are to that project.
-/
import Mathlib
import MAIS.O62.CMulRank

/-!
# MAIS-O62: `H_min(p) ≥ (3p+1)/2` for odd `p ≥ 5`

For odd `p ≥ 5`, no quadratic network of width `H ≤ (3p−1)/2` computes addition mod `p`
exactly (`no_fit`, corollary `Hmin_ge`). Blueprint: `docs/working/plan-o62-lower-bound-lean.md`,
Module 2; hand proof: `experiments/mais-o62-exact-2026-10-12/spikes/C-p5-width7/NOTES.md` §3.
The rank lemma (`card_ge`, `pure_of_card_eq`) is imported from `MAIS.O62.CMulRank`.

Write `p = 2n+1`, `ψ = ch` (`ZMod.stdAddChar`), `X_j = F (x j)`, `Y_j = F (y j)`.

* Step 1 (F1): `fit_F1`. Step 2: `wv`, `fit_w_one`, `fit_w_data`, `fit_exists_j0`.
* Step 3: `zv`, `fit_z_data`. Bilinear data of the addition table is the predicate `DecData`.
* Step 4: `bridge` (any index type), `decData_card`, `fit_pure` (via `pure_of_card_eq` and the
  purity translation `pure_freq`).
* Step 5: `fit_sup`, `fit_supp_one`.
* Step 6: `line_of_kernel` (finrank argument), `fit_line`.
* Step 7: `fit_kernel` (drop one more index, contradict `card_ge`), `vdata`, `gam_sum`,
  `coeff20_unit` (via the convolution identity `conv_sq`), `coeff20_of_sum`, `fit_step7`.
* Step 8: `fit_swap`, `fit_P_real`. Step 9: `no_fit`.
-/

open Finset ComplexConjugate

namespace MAIS.O62.LowerBound
open MAIS.O62.CMulRank

/-- An exact fit of addition mod `p` by a width-`H` quadratic network. -/
def IsExactFitP (p H : ℕ) (x y : Fin H → ZMod p → ℝ) (V : ZMod p → Fin H → ℝ) : Prop :=
  ∀ a b c : ZMod p, ∑ j, V c j * (x j a + y j b) ^ 2 = if a + b = c then 1 else 0


section Fourier
variable {p : ℕ} [NeZero p]

/-- The standard additive character `k ↦ exp(2πik/p)` of `ZMod p`, as a plain function. -/
noncomputable def ch (k : ZMod p) : ℂ := ZMod.stdAddChar k

lemma ch_add (a b : ZMod p) : ch (a + b) = ch a * ch b := AddChar.map_add_eq_mul _ _ _

lemma ch_zero : ch (0 : ZMod p) = 1 := AddChar.map_zero_eq_one _

lemma ch_neg (a : ZMod p) : ch (-a) = conj (ch a) := AddChar.map_neg_eq_conj _ _

lemma ch_injective : Function.Injective (ch : ZMod p → ℂ) := ZMod.injective_stdAddChar

/-- Orthogonality. -/
lemma sum_ch_mul (k : ZMod p) : ∑ a : ZMod p, ch (k * a) = if k = 0 then (p : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) k
    (ZMod.isPrimitive_stdAddChar p)
  simp only [ZMod.card] at this
  simpa [ch, mul_comm] using this

lemma sum_ch_neg_mul (k : ZMod p) :
    ∑ a : ZMod p, ch (-(k * a)) = if k = 0 then (p : ℂ) else 0 := by
  simp_rw [← neg_mul]; rw [sum_ch_mul]; simp

/-- Fourier transform of a real function, `F f k = ∑ₐ f(a) e(-ka)`. -/
noncomputable def F (f : ZMod p → ℝ) (k : ZMod p) : ℂ := ∑ a, (f a : ℂ) * ch (-(k * a))

lemma F_neg (f : ZMod p → ℝ) (k : ZMod p) : F f (-k) = conj (F f k) := by
  simp only [F, map_sum, map_mul, Complex.conj_ofReal, ← ch_neg, neg_mul, neg_neg]

/-- Fourier coefficient `(k, l)` of one unit `(f a + g b)²`. -/
lemma unit_coeff (f g : ZMod p → ℝ) (k l : ZMod p) :
    ∑ a, ∑ b, (((f a + g b) ^ 2 : ℝ) : ℂ) * (ch (-(k * a)) * ch (-(l * b))) =
      (∑ a, (f a : ℂ) ^ 2 * ch (-(k * a))) * (∑ b, ch (-(l * b))) + 2 * (F f k * F g l) +
      (∑ a, ch (-(k * a))) * (∑ b, (g b : ℂ) ^ 2 * ch (-(l * b))) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, F, F, Finset.sum_mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast; ring

end Fourier


section Freq
variable {p : ℕ}

lemma natCast_ne_zero_of_lt {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 hm

/-- Block `b : Fin n` is the frequency `b + 1`. -/
def fr {n : ℕ} (b : Fin n) : ZMod p := (((b : ℕ) + 1 : ℕ) : ZMod p)

variable {n : ℕ} (hpn : p = 2 * n + 1)
include hpn

lemma fr_ne_zero (b : Fin n) : (fr b : ZMod p) ≠ 0 :=
  natCast_ne_zero_of_lt (by omega) (by have := b.2; omega)

lemma fr_inj {b b' : Fin n} (h : (fr b : ZMod p) = fr b') : b = b' := by
  unfold fr at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by have := b.2; omega),
    Nat.mod_eq_of_lt (by have := b'.2; omega)] at h
  exact Fin.ext (by omega)

lemma fr_add_ne_zero (b b' : Fin n) : (fr b : ZMod p) + fr b' ≠ 0 := by
  unfold fr
  rw [← Nat.cast_add]
  exact natCast_ne_zero_of_lt (by omega) (by have := b.2; have := b'.2; omega)

lemma fr_ne_neg (b b' : Fin n) : (fr b : ZMod p) ≠ -fr b' := by
  intro h
  exact fr_add_ne_zero hpn b b' (by rw [h, neg_add_cancel])

lemma exists_fr {k : ZMod p} (hk : k ≠ 0) : ∃ b : Fin n, k = fr b ∨ k = -fr b := by
  have : NeZero p := ⟨by omega⟩
  have hv : k.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hlt := ZMod.val_lt k
  rcases le_or_gt k.val n with h | h
  · refine ⟨⟨k.val - 1, by omega⟩, Or.inl ?_⟩
    simp only [fr]
    rw [show k.val - 1 + 1 = k.val by omega, ZMod.natCast_zmod_val]
  · refine ⟨⟨p - k.val - 1, by omega⟩, Or.inr ?_⟩
    simp only [fr]
    rw [show p - k.val - 1 + 1 = p - k.val by omega, Nat.cast_sub hlt.le, ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    ring

end Freq


section Bilin
variable {n : ℕ}

/-- The real functional `u ↦ Re ∑_b u_b c_b` on `ℂⁿ`. -/
noncomputable def reFun (c : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℝ] ℝ where
  toFun u := (∑ b, u b * c b).re
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, Complex.real_smul, mul_assoc, ← Finset.mul_sum, Complex.re_ofReal_mul,
      RingHom.id_apply, smul_eq_mul]

lemma reFun_apply (c u : Fin n → ℂ) : reFun c u = (∑ b, u b * c b).re := rfl

lemma reFun_complex (c u : Fin n → ℂ) :
    ((reFun c u : ℝ) : ℂ) = ((∑ b, u b * c b) + conj (∑ b, u b * c b)) / 2 :=
  Complex.re_eq_add_conj _

lemma sum_bilin {ι κ : Type*} [Fintype ι] [Fintype κ] (z : ι → ℂ) (u v : κ → ℂ)
    (A B : ι → κ → ℂ) :
    ∑ i, z i * ((∑ b, u b * A i b) * (∑ b', v b' * B i b')) =
      ∑ b, ∑ b', u b * v b' * ∑ i, z i * (A i b * B i b') := by
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Bilin

section Bridge
variable {p : ℕ} [NeZero p] {n : ℕ} {ι : Type*} [Fintype ι]

/-- The `z`-weighted units carry the bilinear data of the addition table: for nonzero
frequencies `k, l`, `∑ᵢ zᵢ(c) Xᵢ(k) Yᵢ(l) = (p/2) e(-kc) [k = l]`. -/
def DecData (X Y : ι → ZMod p → ℂ) (z : ι → ZMod p → ℝ) : Prop :=
  ∀ c k l : ZMod p, k ≠ 0 → l ≠ 0 →
    ∑ i, (z i c : ℂ) * (X i k * Y i l) = if k = l then (p : ℂ) / 2 * ch (-(k * c)) else 0

/-- Output vectors of the bridge decomposition. -/
noncomputable def wOut (z : ι → ZMod p → ℝ) (i : ι) (b : Fin n) : ℂ :=
  8 / (p : ℂ) ^ 2 * ∑ c, (z i c : ℂ) * ch (fr b * c)

/-- The bridge functionals. -/
noncomputable def bfun (X : ι → ZMod p → ℂ) (i : ι) : (Fin n → ℂ) →ₗ[ℝ] ℝ :=
  reFun (fun b => X i (fr b))

variable (hpn : p = 2 * n + 1)
include hpn

lemma bridge_S1 (X Y : ι → ZMod p → ℂ) (z : ι → ZMod p → ℝ) (hz : DecData X Y z)
    (u v : Fin n → ℂ) (c : ZMod p) :
    ∑ i, (z i c : ℂ) * ((∑ b, u b * X i (fr b)) * (∑ b', v b' * Y i (fr b'))) =
      (p : ℂ) / 2 * ∑ b, u b * v b * ch (-(fr b * c)) := by
  rw [sum_bilin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [hz c _ _ (fr_ne_zero hpn b) (fr_ne_zero hpn b), if_pos rfl]; ring
  · intro b' _ hb'
    rw [hz c _ _ (fr_ne_zero hpn b) (fr_ne_zero hpn b'), if_neg, mul_zero]
    exact fun h => hb' (fr_inj hpn h).symm
  · simp

lemma bridge_S2 (X Y : ι → ZMod p → ℂ) (hY : ∀ i k, Y i (-k) = conj (Y i k))
    (z : ι → ZMod p → ℝ) (hz : DecData X Y z) (u v : Fin n → ℂ) (c : ZMod p) :
    ∑ i, (z i c : ℂ) * ((∑ b, u b * X i (fr b)) * conj (∑ b', v b' * Y i (fr b'))) = 0 := by
  have : ∀ i, conj (∑ b', v b' * Y i (fr b')) = ∑ b', conj (v b') * Y i (-fr b') := by
    intro i; simp [map_sum, hY]
  simp_rw [this]
  rw [sum_bilin]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ?_
  rw [hz c _ _ (fr_ne_zero hpn b) (neg_ne_zero.mpr (fr_ne_zero hpn b')), if_neg (fr_ne_neg hpn b b'),
    mul_zero]

lemma bridge_K1 (X Y : ι → ZMod p → ℂ) (hY : ∀ i k, Y i (-k) = conj (Y i k))
    (z : ι → ZMod p → ℝ) (hz : DecData X Y z) (u v : Fin n → ℂ) (c : ZMod p) :
    ∑ i, (z i c : ℂ) * (((bfun X i u : ℝ) : ℂ) * ((bfun Y i v : ℝ) : ℂ)) =
      (p : ℂ) / 8 * ((∑ b, u b * v b * ch (-(fr b * c))) +
        conj (∑ b, u b * v b * ch (-(fr b * c)))) := by
  have S1 := bridge_S1 hpn X Y z hz u v c
  have S2 := bridge_S2 hpn X Y hY z hz u v c
  simp only [bfun, reFun_complex]
  set M := ∑ b, u b * v b * ch (-(fr b * c))
  have key : ∀ i, (z i c : ℂ) * (((∑ b, u b * X i (fr b)) + conj (∑ b, u b * X i (fr b))) / 2 *
      (((∑ b, v b * Y i (fr b)) + conj (∑ b, v b * Y i (fr b))) / 2)) =
      ((z i c : ℂ) * ((∑ b, u b * X i (fr b)) * (∑ b', v b' * Y i (fr b'))) +
       (z i c : ℂ) * ((∑ b, u b * X i (fr b)) * conj (∑ b', v b' * Y i (fr b'))) +
       (z i c : ℂ) * (conj (∑ b, u b * X i (fr b)) * (∑ b', v b' * Y i (fr b'))) +
       (z i c : ℂ) * (conj (∑ b, u b * X i (fr b)) * conj (∑ b', v b' * Y i (fr b')))) / 4 := by
    intro i; ring
  simp_rw [key]
  have T3 : ∑ i, (z i c : ℂ) * (conj (∑ b, u b * X i (fr b)) * (∑ b', v b' * Y i (fr b'))) =
      conj (∑ i, (z i c : ℂ) * ((∑ b, u b * X i (fr b)) * conj (∑ b', v b' * Y i (fr b')))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  have T4 : ∑ i, (z i c : ℂ) * (conj (∑ b, u b * X i (fr b)) * conj (∑ b', v b' * Y i (fr b'))) =
      conj (∑ i, (z i c : ℂ) * ((∑ b, u b * X i (fr b)) * (∑ b', v b' * Y i (fr b')))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, T3,
    T4, S1, S2]
  simp only [map_zero, map_mul, map_div₀, map_natCast, map_ofNat]
  ring

lemma bridge_E1 (u v : Fin n → ℂ) (b'' : Fin n) :
    ∑ c : ZMod p, ch (fr b'' * c) * ∑ b, u b * v b * ch (-(fr b * c)) = p * (u b'' * v b'') := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single b'']
  · have : ∀ c : ZMod p, ch (fr b'' * c) * (u b'' * v b'' * ch (-(fr b'' * c))) = u b'' * v b'' := by
      intro c; rw [mul_left_comm, ← ch_add, add_neg_cancel, ch_zero, mul_one]
    simp_rw [this]; simp
  · intro b _ hb
    have : ∀ c : ZMod p, ch (fr b'' * c) * (u b * v b * ch (-(fr b * c))) =
        u b * v b * ch ((fr b'' - fr b) * c) := by
      intro c; rw [mul_left_comm, ← ch_add]; ring_nf
    simp_rw [this]
    rw [← Finset.mul_sum, sum_ch_mul, if_neg, mul_zero]
    exact fun h => hb (fr_inj hpn (sub_eq_zero.mp h)).symm
  · simp

lemma bridge_E2 (u v : Fin n → ℂ) (b'' : Fin n) :
    ∑ c : ZMod p, ch (fr b'' * c) * conj (∑ b, u b * v b * ch (-(fr b * c))) = 0 := by
  simp only [map_sum, map_mul, ← ch_neg, neg_neg]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : ∀ c : ZMod p, ch (fr b'' * c) * (conj (u b) * conj (v b) * ch (fr b * c)) =
      conj (u b) * conj (v b) * ch ((fr b'' + fr b) * c) := by
    intro c; rw [mul_left_comm, ← ch_add]; ring_nf
  simp_rw [this]
  rw [← Finset.mul_sum, sum_ch_mul, if_neg (fr_add_ne_zero hpn b'' b), mul_zero]

/-- **Bridge to the rank lemma.** -/
theorem bridge (X Y : ι → ZMod p → ℂ) (hY : ∀ i k, Y i (-k) = conj (Y i k))
    (z : ι → ZMod p → ℝ) (hz : DecData X Y z) :
    IsDecomp (n := n) (bfun X) (bfun Y) (wOut z) := by
  intro u v
  funext b''
  simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, wOut]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have : ∀ i, (((bfun X i u * bfun Y i v : ℝ)) : ℂ) * (8 / (p : ℂ) ^ 2 * ∑ c, (z i c : ℂ) * ch (fr b'' * c)) =
      8 / (p : ℂ) ^ 2 * ∑ c, ch (fr b'' * c) * ((z i c : ℂ) * (((bfun X i u : ℝ) : ℂ) * ((bfun Y i v : ℝ) : ℂ))) := by
    intro i; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast; ring
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, bridge_K1 hpn X Y hY z hz u v]
  simp_rw [mul_left_comm _ ((p : ℂ) / 8), mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [bridge_E1 hpn, bridge_E2 hpn]
  field_simp
  ring

/-- Any decomposition of the addition table's bilinear data has at least `3n` units. -/
theorem decData_card (X Y : ι → ZMod p → ℂ) (hY : ∀ i k, Y i (-k) = conj (Y i k))
    (z : ι → ZMod p → ℝ) (hz : DecData X Y z) : 3 * n ≤ Fintype.card ι :=
  card_ge (bridge hpn X Y hY z hz)

end Bridge

section Subtype

lemma sum_subtype_of_zero {α M : Type*} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (f : α → M) (h : ∀ a, ¬ P a → f a = 0) :
    ∑ a : {a // P a}, f a = ∑ a, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype P f]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun a : {a // ¬ P a} => f a)
    (fun a _ => h a.1 a.2), add_zero]

lemma decData_restrict {p : ℕ} [NeZero p] {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] {X Y : α → ZMod p → ℂ} {z : α → ZMod p → ℝ} (hz : DecData X Y z)
    (h0 : ∀ j c, ¬ P j → z j c = 0) :
    DecData (ι := {j // P j}) (fun j => X j.1) (fun j => Y j.1) (fun j => z j.1) := by
  intro c k l hk hl
  rw [← hz c k l hk hl]
  exact sum_subtype_of_zero P (fun j => (z j c : ℂ) * (X j k * Y j l))
    (fun j hj => by rw [h0 j c hj, Complex.ofReal_zero, zero_mul])

lemma card_ne {H : ℕ} (j0 : Fin H) : Fintype.card {j : Fin H // j ≠ j0} = H - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

lemma card_ne_ne {H : ℕ} {j0 i1 : Fin H} (h : i1 ≠ j0) :
    Fintype.card {j : Fin H // j ≠ j0 ∧ j ≠ i1} = H - 2 := by
  rw [Fintype.card_subtype]
  have : Finset.univ.filter (fun j : Fin H => j ≠ j0 ∧ j ≠ i1) = (Finset.univ.erase j0).erase i1 := by
    ext j; simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simp [h]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

end Subtype

section PureFreq
variable {p : ℕ} {n : ℕ} (hpn : p = 2 * n + 1)
include hpn

/-- **Purity translation.** If `u ↦ Re ∑_b u_b G(b+1)` only sees block `b`, then `G` vanishes at
every nonzero frequency other than `±(b+1)`. -/
lemma pure_freq (G : ZMod p → ℂ) (hG : ∀ k, G (-k) = conj (G k)) (b : Fin n)
    (hP : Pure (reFun (fun b => G (fr b))) b) {k : ZMod p} (hk : k ≠ 0) (hGk : G k ≠ 0) :
    k = fr b ∨ k = -fr b := by
  obtain ⟨b', hb'⟩ := exists_fr hpn hk
  by_cases e : b' = b
  · subst e; exact hb'
  exfalso
  have h1 : G (fr b') = 0 := by
    have e1 := hP (Pi.single b' 1) (by simp [Ne.symm e])
    have e2 := hP (Pi.single b' Complex.I) (by simp [Ne.symm e])
    simp only [reFun_apply, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, one_mul] at e1 e2
    apply Complex.ext
    · simpa using e1
    · simpa using e2
  rcases hb' with rfl | rfl
  · exact hGk h1
  · rw [hG, h1, map_zero] at hGk; exact hGk rfl

end PureFreq

section Fit
variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}

/-- Fourier side of the addition table. -/
lemma table_coeff (c k l : ZMod p) :
    ∑ a : ZMod p, ∑ b : ZMod p, (((if a + b = c then 1 else 0 : ℝ)) : ℂ) *
      (ch (-(k * a)) * ch (-(l * b))) = if k = l then (p : ℂ) * ch (-(k * c)) else 0 := by
  have h1 : ∀ a : ZMod p, ∑ b : ZMod p, (((if a + b = c then 1 else 0 : ℝ)) : ℂ) *
      (ch (-(k * a)) * ch (-(l * b))) = ch (-(l * c)) * ch ((l - k) * a) := by
    intro a
    rw [Finset.sum_eq_single (c - a)]
    · rw [if_pos (by ring), Complex.ofReal_one, one_mul, ← ch_add, ← ch_add]; ring_nf
    · intro b _ hb
      rw [if_neg (fun h => hb (by rw [← h]; ring)), Complex.ofReal_zero, zero_mul]
    · simp
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_ch_mul]
  by_cases hkl : k = l
  · subst hkl; simp [mul_comm]
  · rw [if_neg (sub_ne_zero.mpr (Ne.symm hkl)), if_neg hkl, mul_zero]

/-- **(F1)** The bilinear Fourier data of an exact fit. -/
lemma fit_F1 (h : IsExactFitP p H x y V) (c : ZMod p) {k l : ZMod p} (hk : k ≠ 0) (hl : l ≠ 0) :
    ∑ j, (V c j : ℂ) * (F (x j) k * F (y j) l) =
      if k = l then (p : ℂ) / 2 * ch (-(k * c)) else 0 := by
  have key : ∑ a : ZMod p, ∑ b : ZMod p, ((∑ j, V c j * (x j a + y j b) ^ 2 : ℝ) : ℂ) *
      (ch (-(k * a)) * ch (-(l * b))) = if k = l then (p : ℂ) * ch (-(k * c)) else 0 := by
    simp_rw [h _ _ c]; exact table_coeff c k l
  have hs : ∀ a b : ZMod p, ((∑ j, V c j * (x j a + y j b) ^ 2 : ℝ) : ℂ) *
      (ch (-(k * a)) * ch (-(l * b))) =
      ∑ j, (V c j : ℂ) * ((((x j a + y j b) ^ 2 : ℝ)) : ℂ) * (ch (-(k * a)) * ch (-(l * b))) := by
    intro a b; push_cast; rw [Finset.sum_mul]
  simp_rw [hs] at key
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm] at key
  simp_rw [mul_assoc, ← Finset.mul_sum, unit_coeff, sum_ch_neg_mul, if_neg hk, if_neg hl,
    mul_zero, zero_mul, zero_add, add_zero] at key
  rw [show ∑ j, (V c j : ℂ) * (F (x j) k * F (y j) l) =
      (∑ j, (V c j : ℂ) * (2 * (F (x j) k * F (y j) l))) / 2 by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; ring, key]
  split_ifs <;> ring

/-- Column sums of the read-out: `w_j = ∑_c V c j`. -/
def wv (V : ZMod p → Fin H → ℝ) (j : Fin H) : ℝ := ∑ c, V c j

lemma fit_w_one (h : IsExactFitP p H x y V) (a b : ZMod p) :
    ∑ j, wv V j * (x j a + y j b) ^ 2 = 1 := by
  simp only [wv, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [h a b]
  simp

lemma fit_w_data (h : IsExactFitP p H x y V) {k l : ZMod p} (hk : k ≠ 0) (hl : l ≠ 0) :
    ∑ j, (wv V j : ℂ) * (F (x j) k * F (y j) l) = 0 := by
  simp only [wv, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [fit_F1 h _ hk hl]
  split_ifs
  · rw [← Finset.mul_sum, sum_ch_neg_mul, if_neg hk, mul_zero]
  · simp

lemma fit_exists_j0 (h : IsExactFitP p H x y V) : ∃ j0, wv V j0 ≠ 0 := by
  by_contra hc
  push Not at hc
  have := fit_w_one h 0 0
  simp [hc] at this

/-- The step-3 weights: `z_j(c) = V c j − (w_j / w_{j0}) V c j0`. -/
noncomputable def zv (V : ZMod p → Fin H → ℝ) (j0 j : Fin H) (c : ZMod p) : ℝ :=
  V c j - wv V j / wv V j0 * V c j0

lemma zv_self {j0 : Fin H} (hj0 : wv V j0 ≠ 0) (c : ZMod p) : zv V j0 j0 c = 0 := by
  simp [zv, div_self hj0]

lemma fit_z_data (h : IsExactFitP p H x y V) {j0 : Fin H} :
    DecData (fun j => F (x j)) (fun j => F (y j)) (zv V j0) := by
  intro c k l hk hl
  simp only [zv, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, sub_mul,
    Finset.sum_sub_distrib]
  rw [fit_F1 h c hk hl]
  have : ∑ j, (wv V j : ℂ) / (wv V j0) * (V c j0) * (F (x j) k * F (y j) l) =
      (V c j0 : ℂ) / (wv V j0) * ∑ j, (wv V j : ℂ) * (F (x j) k * F (y j) l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [this, fit_w_data h hk hl, mul_zero, sub_zero]

variable {n : ℕ} (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 1)
include hpn hH

/-- **Kernel lemma.** A real combination of the units with zero bilinear data and no `j0`
component is zero; otherwise one more unit could be dropped, contradicting `card_ge`. -/
lemma fit_kernel (h : IsExactFitP p H x y V) (hn : 1 ≤ n) {j0 : Fin H} (hj0 : wv V j0 ≠ 0)
    (d : Fin H → ℝ) (hd0 : d j0 = 0)
    (hd : ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → ∑ j, (d j : ℂ) * (F (x j) k * F (y j) l) = 0) :
    ∀ j, d j = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨i1, hi1⟩ := hc
  have hne : i1 ≠ j0 := fun e => hi1 (e ▸ hd0)
  have hz' : DecData (fun j => F (x j)) (fun j => F (y j))
      (fun j c => zv V j0 j c - zv V j0 i1 c / d i1 * d j) := by
    intro c k l hk hl
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, sub_mul,
      Finset.sum_sub_distrib]
    rw [fit_z_data h c k l hk hl]
    have : ∑ j, (zv V j0 i1 c : ℂ) / (d i1) * (d j) * (F (x j) k * F (y j) l) =
        (zv V j0 i1 c : ℂ) / (d i1) * ∑ j, (d j : ℂ) * (F (x j) k * F (y j) l) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this, hd k l hk hl, mul_zero, sub_zero]
  have h0 : ∀ j c, ¬ (j ≠ j0 ∧ j ≠ i1) →
      (fun j c => zv V j0 j c - zv V j0 i1 c / d i1 * d j) j c = 0 := by
    intro j c hj
    by_cases e : j = j0
    · subst e; simp [zv_self hj0, hd0]
    · have e' : j = i1 := by tauto
      subst e'; simp [hi1]
  have hr := decData_restrict (fun j => j ≠ j0 ∧ j ≠ i1) hz' h0
  have := decData_card hpn (fun j : {j : Fin H // j ≠ j0 ∧ j ≠ i1} => F (x j.1))
    (fun j => F (y j.1)) (fun j k => F_neg _ _) _ hr
  rw [card_ne_ne hne] at this
  clear hr hz' h0 hd h hd0
  omega

/-- **Purity (step 4).** The units other than `j0` form a minimal decomposition, so each is pure
in one block, three per block. In Fourier terms: a nonzero coefficient sits at `±(blk + 1)`. -/
lemma fit_pure (h : IsExactFitP p H x y V) {j0 : Fin H} (hj0 : wv V j0 ≠ 0) :
    ∃ blk : {j : Fin H // j ≠ j0} → Fin n,
      (∀ i k, k ≠ 0 → F (x i.1) k ≠ 0 → k = fr (blk i) ∨ k = -fr (blk i)) ∧
      (∀ i k, k ≠ 0 → F (y i.1) k ≠ 0 → k = fr (blk i) ∨ k = -fr (blk i)) ∧
      ∀ b, (Finset.univ.filter (fun i => blk i = b)).card = 3 := by
  have h0 : ∀ j c, ¬ (j ≠ j0) → zv V j0 j c = 0 := by
    intro j c hj
    rw [not_not] at hj
    subst hj
    exact zv_self hj0 c
  have hd := decData_restrict (fun j => j ≠ j0) (fit_z_data (j0 := j0) h) h0
  have hB := bridge hpn (fun j : {j : Fin H // j ≠ j0} => F (x j.1)) (fun j => F (y j.1)) (fun j k => F_neg _ _) _ hd
  have hcard : Fintype.card {j : Fin H // j ≠ j0} = 3 * n := by
    have := card_ge hB
    rw [card_ne] at this ⊢
    clear hB hd h
    omega
  obtain ⟨blk, hblk, h3⟩ := pure_of_card_eq hB hcard
  exact ⟨blk, fun i k hk hX => pure_freq hpn _ (fun k => F_neg _ _) _ (hblk i).2.2.1 hk hX,
    fun i k hk hY => pure_freq hpn _ (fun k => F_neg _ _) _ (hblk i).2.2.2 hk hY, h3⟩

end Fit

section Small
variable {p : ℕ} (hp5 : 5 ≤ p)
include hp5

lemma two_ne_zero' : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt (p := p) (m := 2) (by norm_num) (by omega)

lemma three_ne_zero' : (3 : ZMod p) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt (p := p) (m := 3) (by norm_num) (by omega)

lemma four_ne_zero' : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt (p := p) (m := 4) (by norm_num) (by omega)

lemma one_ne_zero' : (1 : ZMod p) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt (p := p) (m := 1) (by norm_num) (by omega)

lemma one_ne_neg_one' : (1 : ZMod p) ≠ -1 := by
  intro h; apply two_ne_zero' hp5; linear_combination h

/-- `2 ∉ {0, ±1}` and `3 ∉ {0, ±1}` in `ZMod p`, `p ≥ 5`. -/
lemma two_three_facts :
    (2 : ZMod p) ≠ 1 ∧ (2 : ZMod p) ≠ -1 ∧ (3 : ZMod p) ≠ 1 ∧ (3 : ZMod p) ≠ -1 := by
  refine ⟨fun h => one_ne_zero' hp5 (by linear_combination h),
    fun h => three_ne_zero' hp5 (by linear_combination h),
    fun h => two_ne_zero' hp5 (by linear_combination h),
    fun h => four_ne_zero' hp5 (by linear_combination h)⟩

end Small

section Conv
variable {p : ℕ} [NeZero p]

/-- Convolution identity: `p ∑ₐ f(a)² e(−ma) = ∑ₖ F f k · F f (m − k)`. -/
lemma conv_sq (f : ZMod p → ℝ) (m : ZMod p) :
    (p : ℂ) * ∑ a, (f a : ℂ) ^ 2 * ch (-(m * a)) = ∑ k, F f k * F f (m - k) := by
  simp only [F, Finset.sum_mul_sum]
  have : ∀ k a b : ZMod p, (f a : ℂ) * ch (-(k * a)) * ((f b : ℂ) * ch (-((m - k) * b))) =
      (f a : ℂ) * (f b) * ch (-(m * b)) * ch ((b - a) * k) := by
    intro k a b
    have e : -(k * a) + -((m - k) * b) = -(m * b) + (b - a) * k := by ring
    calc (f a : ℂ) * ch (-(k * a)) * ((f b : ℂ) * ch (-((m - k) * b)))
        = (f a : ℂ) * (f b) * (ch (-(k * a)) * ch (-((m - k) * b))) := by ring
      _ = (f a : ℂ) * (f b) * (ch (-(m * b)) * ch ((b - a) * k)) := by rw [← ch_add, ← ch_add, e]
      _ = _ := by ring
  simp_rw [this]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single a]
  · rw [← Finset.mul_sum, sum_ch_mul, if_pos (sub_self a)]; ring
  · intro b _ hb
    rw [← Finset.mul_sum, sum_ch_mul, if_neg (sub_ne_zero.mpr hb), mul_zero]
  · simp

end Conv

section Support
variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}
variable {n : ℕ} (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 1)
include hpn hH

/-- **Step 5.** Every unit is pure or dead: `X_j(k) Y_j(l) = 0` unless `k = ±l`. -/
lemma fit_sup (h : IsExactFitP p H x y V) (j : Fin H) {k l : ZMod p} (hk : k ≠ 0) (hl : l ≠ 0)
    (hne : F (x j) k * F (y j) l ≠ 0) : k = l ∨ k = -l := by
  obtain ⟨j0, hj0⟩ := fit_exists_j0 h
  obtain ⟨blk, hX, hY, -⟩ := fit_pure hpn hH h hj0
  have hother : ∀ j, j ≠ j0 → ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 →
      F (x j) k * F (y j) l ≠ 0 → k = l ∨ k = -l := by
    intro j hj k l hk hl hne
    have hx := hX ⟨j, hj⟩ k hk (left_ne_zero_of_mul hne)
    have hy := hY ⟨j, hj⟩ l hl (right_ne_zero_of_mul hne)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hx.trans hy.symm)
    · exact Or.inr (by rw [hx, hy, neg_neg])
    · exact Or.inr (by rw [hx, hy])
    · exact Or.inl (hx.trans hy.symm)
  by_cases hj : j = j0
  · subst hj
    by_contra hc
    have hsum := fit_w_data h hk hl
    rw [Finset.sum_eq_single j] at hsum
    · exact hne ((mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hj0))
    · intro i _ hi
      by_contra hz
      exact hc (hother i hi k l hk hl (right_ne_zero_of_mul hz))
    · simp
  · exact hother j hj k l hk hl hne

/-- A unit with `P_j = X_j(1) Y_j(1) ≠ 0` has both spectra inside `{0, ±1}`. -/
lemma fit_supp_one (hp5 : 5 ≤ p) (h : IsExactFitP p H x y V) (j : Fin H)
    (hP : F (x j) 1 * F (y j) 1 ≠ 0) :
    (∀ k, F (x j) k ≠ 0 → k = 0 ∨ k = 1 ∨ k = -1) ∧
    (∀ l, F (y j) l ≠ 0 → l = 0 ∨ l = 1 ∨ l = -1) := by
  have h1 := one_ne_zero' hp5
  constructor
  · intro k hk
    by_cases k0 : k = 0
    · exact Or.inl k0
    right
    exact fit_sup hpn hH h j k0 h1 (mul_ne_zero hk (right_ne_zero_of_mul hP))
  · intro l hl
    by_cases l0 : l = 0
    · exact Or.inl l0
    right
    rcases fit_sup hpn hH h j h1 l0 (mul_ne_zero (left_ne_zero_of_mul hP) hl) with e | e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, neg_neg])

/-- **(2,0) coefficient of a unit supported on frequencies `{0, ±1}`.** Only `x(a)²` reaches
frequency 2 in `a`, and its coefficient is `X(1)²`; here `p ∤ 2, 3, 4` is used. -/
lemma coeff20_unit (hp5 : 5 ≤ p) (h : IsExactFitP p H x y V) (j : Fin H)
    (hP : F (x j) 1 * F (y j) 1 ≠ 0) :
    ∑ a, ∑ b, (((x j a + y j b) ^ 2 : ℝ) : ℂ) * (ch (-(2 * a)) * ch (-(0 * b))) =
      F (x j) 1 ^ 2 := by
  obtain ⟨hX, -⟩ := fit_supp_one hpn hH hp5 h j hP
  obtain ⟨t1, t2, t3, t4⟩ := two_three_facts hp5
  have h2 := two_ne_zero' hp5
  have hX2 : F (x j) 2 = 0 := by
    by_contra hc
    rcases hX 2 hc with e | e | e
    exacts [h2 e, t1 e, t2 e]
  rw [unit_coeff, sum_ch_neg_mul, sum_ch_neg_mul, if_pos rfl, if_neg h2, hX2, zero_mul,
    mul_zero, zero_mul, add_zero, add_zero, mul_comm, conv_sq]
  rw [Finset.sum_eq_single 1]
  · rw [show (2 : ZMod p) - 1 = 1 by ring, sq]
  · intro k _ hk1
    by_contra hz
    rcases hX k (left_ne_zero_of_mul hz) with e | e | e
    · rcases hX (2 - k) (right_ne_zero_of_mul hz) with f | f | f <;>
        rw [e, sub_zero] at f
      exacts [h2 f, t1 f, t2 f]
    · exact hk1 e
    · rcases hX (2 - k) (right_ne_zero_of_mul hz) with f | f | f <;>
        rw [e, sub_neg_eq_add, show (2 : ZMod p) + 1 = 3 by norm_num] at f
      exacts [three_ne_zero' hp5 f, t3 f, t4 f]
  · simp

end Support

section Gamma
variable {p : ℕ} [NeZero p]

/-- The read-out combination `γ_c = (4/p²) Re(π e(c))` whose bilinear data is `π` at `(1,1)`. -/
noncomputable def gam (π : ℂ) (c : ZMod p) : ℝ := 4 / (p : ℝ) ^ 2 * (π * ch c).re

lemma gam_sum (π : ℂ) (k : ZMod p) :
    ∑ c, ((gam π c : ℝ) : ℂ) * ((p : ℂ) / 2 * ch (-(k * c))) =
      (if k = 1 then π else 0) + (if k = -1 then conj π else 0) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have e : ∀ c : ZMod p, ((gam π c : ℝ) : ℂ) * ((p : ℂ) / 2 * ch (-(k * c))) =
      1 / (p : ℂ) * (π * ch ((1 - k) * c) + conj π * ch ((-1 - k) * c)) := by
    intro c
    rw [show ch ((1 - k) * c) = ch c * ch (-(k * c)) by rw [← ch_add]; congr 1; ring,
      show ch ((-1 - k) * c) = ch (-c) * ch (-(k * c)) by rw [← ch_add]; congr 1; ring]
    simp only [gam]
    push_cast
    rw [Complex.re_eq_add_conj, map_mul, ← ch_neg]
    field_simp
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_ch_mul,
    sum_ch_mul]
  have e1 : (1 - k = 0) ↔ k = 1 := by rw [sub_eq_zero, eq_comm]
  have e2 : (-1 - k = 0) ↔ k = -1 := by rw [sub_eq_zero, eq_comm]
  simp only [e1, e2]
  split_ifs <;> field_simp <;> ring

/-- The (2,0) coefficient of any function of `a + b` vanishes (`2 ≠ 0`). -/
lemma coeff20_of_sum (hp5 : 5 ≤ p) (g : ZMod p → ℝ) :
    ∑ a : ZMod p, ∑ b : ZMod p, ((g (a + b) : ℝ) : ℂ) * (ch (-(2 * a)) * ch (-(0 * b))) = 0 := by
  simp only [zero_mul, neg_zero, ch_zero, mul_one]
  have : ∀ a : ZMod p, ∑ b : ZMod p, ((g (a + b) : ℝ) : ℂ) * ch (-(2 * a)) =
      (∑ c, (g c : ℂ)) * ch (-(2 * a)) := by
    intro a
    rw [← Finset.sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  simp_rw [this]
  rw [← Finset.mul_sum, sum_ch_neg_mul, if_neg (two_ne_zero' hp5), mul_zero]

end Gamma

section Step7
variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}
variable {n : ℕ} (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 1)
include hpn hH

/-- Bilinear data of `v = r e_j − s e_{j*}`: supported at `(±1, ±1)`, with `π` at `(1,1)`. -/
lemma vdata (hp5 : 5 ≤ p) (h : IsExactFitP p H x y V) {j js : Fin H} (r s : ℝ)
    (hPj : F (x j) 1 * F (y j) 1 ≠ 0) (hPs : F (x js) 1 * F (y js) 1 ≠ 0)
    (hN : (r : ℂ) * (F (x j) 1 * F (y j) (-1)) = s * (F (x js) 1 * F (y js) (-1)))
    {k l : ZMod p} (hk : k ≠ 0) (hl : l ≠ 0) :
    (r : ℂ) * (F (x j) k * F (y j) l) - s * (F (x js) k * F (y js) l) =
      if k = l then
        (if k = 1 then (r : ℂ) * (F (x j) 1 * F (y j) 1) - s * (F (x js) 1 * F (y js) 1) else 0) +
        (if k = -1 then conj ((r : ℂ) * (F (x j) 1 * F (y j) 1) - s * (F (x js) 1 * F (y js) 1))
          else 0)
      else 0 := by
  obtain ⟨hXj, hYj⟩ := fit_supp_one hpn hH hp5 h j hPj
  obtain ⟨hXs, hYs⟩ := fit_supp_one hpn hH hp5 h js hPs
  have hm := one_ne_neg_one' hp5
  have hcj : ∀ f : ZMod p → ℝ, F f 1 = conj (F f (-1)) := fun f => by
    rw [← F_neg, neg_neg]
  rcases (show k = 1 ∨ k = -1 ∨ (k ≠ 1 ∧ k ≠ -1) by tauto) with rfl | rfl | ⟨hk1, hkm⟩
  · rcases (show l = 1 ∨ l = -1 ∨ (l ≠ 1 ∧ l ≠ -1) by tauto) with rfl | rfl | ⟨hl1, hlm⟩
    · simp [hm]
    · rw [hN, sub_self, if_neg hm]
    · have e1 : F (y j) l = 0 := by
        by_contra hc; rcases hYj l hc with e | e | e
        exacts [hl e, hl1 e, hlm e]
      have e2 : F (y js) l = 0 := by
        by_contra hc; rcases hYs l hc with e | e | e
        exacts [hl e, hl1 e, hlm e]
      rw [e1, e2, if_neg (Ne.symm hl1)]; ring
  · rcases (show l = 1 ∨ l = -1 ∨ (l ≠ 1 ∧ l ≠ -1) by tauto) with rfl | rfl | ⟨hl1, hlm⟩
    · rw [if_neg (Ne.symm hm), F_neg, F_neg, hcj (y j), hcj (y js)]
      have := congrArg conj hN
      simp only [map_mul, Complex.conj_ofReal] at this
      rw [mul_comm (conj (F (x j) 1)), mul_comm (conj (F (x js) 1))]
      linear_combination this
    · rw [if_pos rfl, if_neg (Ne.symm hm), if_pos rfl, F_neg, F_neg, F_neg, F_neg]
      simp
    · have e1 : F (y j) l = 0 := by
        by_contra hc; rcases hYj l hc with e | e | e
        exacts [hl e, hl1 e, hlm e]
      have e2 : F (y js) l = 0 := by
        by_contra hc; rcases hYs l hc with e | e | e
        exacts [hl e, hl1 e, hlm e]
      rw [e1, e2, if_neg (Ne.symm hlm)]; ring
  · have e1 : F (x j) k = 0 := by
      by_contra hc; rcases hXj k hc with e | e | e
      exacts [hk e, hk1 e, hkm e]
    have e2 : F (x js) k = 0 := by
      by_contra hc; rcases hXs k hc with e | e | e
      exacts [hk e, hk1 e, hkm e]
    rw [e1, e2, if_neg hk1, if_neg hkm]; simp

/-- **Step 7 (kernel step).** If `r N_j = s N_{j*}` for two units with `P ≠ 0`, then
`r X_j(1)² = s X_{j*}(1)²`. -/
lemma fit_step7 (hp5 : 5 ≤ p) (hn : 1 ≤ n) (h : IsExactFitP p H x y V) {j js : Fin H} (r s : ℝ)
    (hPj : F (x j) 1 * F (y j) 1 ≠ 0) (hPs : F (x js) 1 * F (y js) 1 ≠ 0)
    (hN : (r : ℂ) * (F (x j) 1 * F (y j) (-1)) = s * (F (x js) 1 * F (y js) (-1))) :
    (r : ℂ) * F (x j) 1 ^ 2 = s * F (x js) 1 ^ 2 := by
  obtain ⟨j0, hj0⟩ := fit_exists_j0 h
  set π : ℂ := (r : ℂ) * (F (x j) 1 * F (y j) 1) - s * (F (x js) 1 * F (y js) 1) with hπ
  set v : Fin H → ℝ := fun i => (if i = j then r else 0) - (if i = js then s else 0) with hv
  set g : Fin H → ℝ := fun i => ∑ c, gam π c * V c i with hg
  set lam : ℝ := (v j0 - g j0) / wv V j0 with hlam
  set d : Fin H → ℝ := fun i => v i - g i - lam * wv V i with hd
  have hd0 : d j0 = 0 := by
    simp only [hd, hlam]; field_simp; ring
  have hvsum : ∀ G : Fin H → ℂ, ∑ i, (v i : ℂ) * G i = r * G j - s * G js := by
    intro G
    simp only [hv, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    simp [apply_ite (fun t : ℝ => (t : ℂ)), ite_mul]
  have hgsum : ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → ∑ i, (g i : ℂ) * (F (x i) k * F (y i) l) =
      if k = l then (if k = 1 then π else 0) + (if k = -1 then conj π else 0) else 0 := by
    intro k l hk hl
    simp only [hg, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, fit_F1 h _ hk hl]
    by_cases hkl : k = l
    · simp only [if_pos hkl]
      exact gam_sum π k
    · simp only [if_neg hkl, mul_zero, Finset.sum_const_zero]
  have hdata : ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → ∑ i, (d i : ℂ) * (F (x i) k * F (y i) l) = 0 := by
    intro k l hk hl
    have e : ∀ i, (d i : ℂ) * (F (x i) k * F (y i) l) =
        (v i : ℂ) * (F (x i) k * F (y i) l) - (g i : ℂ) * (F (x i) k * F (y i) l) -
          (lam : ℂ) * ((wv V i : ℂ) * (F (x i) k * F (y i) l)) := by
      intro i; simp only [hd]; push_cast; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hvsum (fun i => F (x i) k * F (y i) l),
      hgsum k l hk hl, ← Finset.mul_sum, fit_w_data h hk hl, mul_zero, sub_zero,
      vdata hpn hH hp5 h r s hPj hPs hN hk hl, hπ, sub_self]
  have hker := fit_kernel hpn hH h hn hj0 d hd0 hdata
  have hq : ∀ a b, r * (x j a + y j b) ^ 2 - s * (x js a + y js b) ^ 2 = gam π (a + b) + lam := by
    intro a b
    have e1 : ∑ i, v i * (x i a + y i b) ^ 2 =
        r * (x j a + y j b) ^ 2 - s * (x js a + y js b) ^ 2 := by
      simp only [hv, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    have e2 : ∀ i, v i = g i + lam * wv V i := fun i => by
      have := hker i; simp only [hd] at this; linarith
    rw [← e1]
    simp_rw [e2]
    have e3 : ∑ i, (g i + lam * wv V i) * (x i a + y i b) ^ 2 =
        ∑ c, gam π c * (∑ i, V c i * (x i a + y i b) ^ 2) +
          lam * ∑ i, wv V i * (x i a + y i b) ^ 2 := by
      simp only [hg, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_; ring
      · refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [e3, fit_w_one h a b]
    simp_rw [h a b]
    simp [mul_ite, Finset.sum_ite_eq]
  have hc := coeff20_of_sum hp5 (fun t => gam π t + lam)
  simp only [← hq] at hc
  have e4 : ∑ a, ∑ b, (((r * (x j a + y j b) ^ 2 - s * (x js a + y js b) ^ 2 : ℝ)) : ℂ) *
      (ch (-(2 * a)) * ch (-(0 * b))) =
      r * ∑ a, ∑ b, (((x j a + y j b) ^ 2 : ℝ) : ℂ) * (ch (-(2 * a)) * ch (-(0 * b))) -
      s * ∑ a, ∑ b, (((x js a + y js b) ^ 2 : ℝ) : ℂ) * (ch (-(2 * a)) * ch (-(0 * b))) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  rw [e4, coeff20_unit hpn hH hp5 h j hPj, coeff20_unit hpn hH hp5 h js hPs] at hc
  linear_combination hc

end Step7

section Line

/-- **Real-line lemma.** A real-linear map `ℝ³ → ℂ` that kills two independent vectors has
image in a real line. -/
lemma line_of_kernel {T : Type*} [Fintype T] (hT : Fintype.card T = 3) (N : T → ℂ)
    (A B : T → ℝ) (hA : ∑ t, (A t : ℂ) * N t = 0) (hB : ∑ t, (B t : ℂ) * N t = 0)
    (hind : ∀ s u : ℝ, s • A + u • B = 0 → s = 0 ∧ u = 0) :
    ∃ ε : ℂ, ∀ γ : T → ℝ, ∃ c : ℝ, ∑ t, (γ t : ℂ) * N t = c * ε := by
  classical
  let Ψ : (T → ℝ) →ₗ[ℝ] ℂ := ∑ t, (LinearMap.proj t : (T → ℝ) →ₗ[ℝ] ℝ).smulRight (N t)
  have hΨ : ∀ γ, Ψ γ = ∑ t, (γ t : ℂ) * N t := by
    intro γ
    simp [Ψ, LinearMap.sum_apply, LinearMap.smulRight_apply, Complex.real_smul]
  have hli : LinearIndependent ℝ ![A, B] := LinearIndependent.pair_iff.mpr hind
  have hle : Submodule.span ℝ (Set.range ![A, B]) ≤ LinearMap.ker Ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp [hΨ, hA]
    · simp [hΨ, hB]
  have h2 := finrank_span_eq_card hli
  have hmono := Submodule.finrank_mono hle
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_fintype_fun_eq_card, hT] at hrk
  simp only [Fintype.card_fin] at h2
  have h1 : Module.finrank ℝ (LinearMap.range Ψ) ≤ 1 := by omega
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h1
  refine ⟨(v : ℂ), fun γ => ?_⟩
  obtain ⟨c, hc⟩ := hv ⟨Ψ γ, LinearMap.mem_range_self Ψ γ⟩
  refine ⟨c, ?_⟩
  rw [← hΨ]
  have := congrArg Subtype.val hc
  simp only [Submodule.coe_smul, Complex.real_smul] at this
  exact this.symm

end Line

lemma im_ch_neg_one_ne_zero {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) : (ch (-1 : ZMod p)).im ≠ 0 := by
  intro h0
  have h1 := Complex.conj_eq_iff_im.mpr h0
  rw [← ch_neg, neg_neg] at h1
  exact one_ne_neg_one' hp5 (ch_injective h1)

section Step6
variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}
variable {n : ℕ} (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 1)
include hpn hH

/-- **Step 6.** The off-parts `N_j = X_j(1) Y_j(−1)` of all units lie on one real line. -/
lemma fit_line (hp5 : 5 ≤ p) (h : IsExactFitP p H x y V) :
    ∃ ε : ℂ, ∀ j, ∃ c : ℝ, F (x j) 1 * F (y j) (-1) = c * ε := by
  obtain ⟨j0, hj0⟩ := fit_exists_j0 h
  obtain ⟨blk, hX, -, h3⟩ := fit_pure hpn hH h hj0
  have h1 := one_ne_zero' hp5
  have hm1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr h1
  have hm := one_ne_neg_one' hp5
  let b0 : Fin n := ⟨0, by omega⟩
  have hfr0 : (fr b0 : ZMod p) = 1 := by simp [fr, b0]
  have hX1 : ∀ i : {j : Fin H // j ≠ j0}, blk i ≠ b0 → F (x i.1) 1 = 0 := by
    intro i hi
    by_contra hc
    rcases hX i 1 h1 hc with e | e
    · exact hi (fr_inj hpn (hfr0.trans e)).symm
    · exact fr_ne_neg hpn b0 (blk i) (hfr0.trans e)
  have transfer : ∀ f : Fin H → ℂ, f j0 = 0 →
      (∀ i : {j : Fin H // j ≠ j0}, blk i ≠ b0 → f i.1 = 0) →
      ∑ t : {i : {j : Fin H // j ≠ j0} // blk i = b0}, f t.1.1 = ∑ j, f j := by
    intro f hf0 hf
    rw [sum_subtype_of_zero (fun i : {j : Fin H // j ≠ j0} => blk i = b0) (fun i => f i.1) hf]
    exact sum_subtype_of_zero (fun j => j ≠ j0) f
      (fun j hj => by rw [not_not] at hj; rw [hj, hf0])
  have hT : Fintype.card {i : {j : Fin H // j ≠ j0} // blk i = b0} = 3 := by
    rw [Fintype.card_subtype]; exact h3 b0
  -- the two kernel vectors `z(0)`, `z(1)` restricted to block 0
  have hzN : ∀ c, ∑ t : {i : {j : Fin H // j ≠ j0} // blk i = b0},
      (zv V j0 t.1.1 c : ℂ) * (F (x t.1.1) 1 * F (y t.1.1) (-1)) = 0 := by
    intro c
    rw [transfer (fun j => (zv V j0 j c : ℂ) * (F (x j) 1 * F (y j) (-1)))
      (by simp [zv_self hj0]) (fun i hi => by simp [hX1 i hi]),
      fit_z_data h c 1 (-1) h1 hm1, if_neg hm]
  have hzP : ∀ c, ∑ t : {i : {j : Fin H // j ≠ j0} // blk i = b0},
      (zv V j0 t.1.1 c : ℂ) * (F (x t.1.1) 1 * F (y t.1.1) 1) = (p : ℂ) / 2 * ch (-(1 * c)) := by
    intro c
    rw [transfer (fun j => (zv V j0 j c : ℂ) * (F (x j) 1 * F (y j) 1))
      (by simp [zv_self hj0]) (fun i hi => by simp [hX1 i hi]),
      fit_z_data h c 1 1 h1 h1, if_pos rfl]
  have hind : ∀ s u : ℝ, s • (fun t : {i : {j : Fin H // j ≠ j0} // blk i = b0} =>
      zv V j0 t.1.1 0) + u • (fun t => zv V j0 t.1.1 1) = 0 → s = 0 ∧ u = 0 := by
    intro s u hsu
    have e : ∑ t : {i : {j : Fin H // j ≠ j0} // blk i = b0},
        ((s * zv V j0 t.1.1 0 + u * zv V j0 t.1.1 1 : ℝ) : ℂ) *
          (F (x t.1.1) 1 * F (y t.1.1) 1) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have := congrFun hsu t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [this, Complex.ofReal_zero, zero_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, hzP] at e
    simp only [mul_zero, neg_zero, ch_zero, mul_one] at e
    have him := congrArg Complex.im e
    simp [Complex.mul_im] at him
    have hu : u = 0 := by
      rcases him with h | h | h
      · exact h
      · exact absurd h (NeZero.ne p)
      · exact absurd h (im_ch_neg_one_ne_zero hp5)
    subst hu
    refine ⟨?_, rfl⟩
    have hre := congrArg Complex.re e
    simp at hre
    rcases hre with h | h
    · exact h
    · exact absurd h (NeZero.ne p)
  obtain ⟨ε, hε⟩ := line_of_kernel hT (fun t => F (x t.1.1) 1 * F (y t.1.1) (-1)) _ _
    (hzN 0) (hzN 1) hind
  refine ⟨ε, fun j => ?_⟩
  by_cases hj : j = j0
  · subst hj
    obtain ⟨c, hc⟩ := hε (fun t => -(wv V t.1.1 / wv V j))
    refine ⟨c, ?_⟩
    rw [← hc]
    have hw := fit_w_data h h1 hm1
    have e := transfer (fun i => if i = j then 0 else (wv V i : ℂ) * (F (x i) 1 * F (y i) (-1)))
      (if_pos rfl) (fun i hi => by simp [i.2, hX1 i hi])
    have e2 : ∑ i, (if i = j then 0 else (wv V i : ℂ) * (F (x i) 1 * F (y i) (-1))) =
        -((wv V j : ℂ) * (F (x j) 1 * F (y j) (-1))) := by
      have : ∀ i, (if i = j then 0 else (wv V i : ℂ) * (F (x i) 1 * F (y i) (-1))) =
          (wv V i : ℂ) * (F (x i) 1 * F (y i) (-1)) -
            (if i = j then (wv V j : ℂ) * (F (x j) 1 * F (y j) (-1)) else 0) := by
        intro i; split_ifs with hi
        · subst hi; ring
        · ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, hw, Finset.sum_ite_eq']
      simp
    have e3 : ∑ t : {i : {j' : Fin H // j' ≠ j} // blk i = b0},
        (if t.1.1 = j then 0 else (wv V t.1.1 : ℂ) * (F (x t.1.1) 1 * F (y t.1.1) (-1))) =
        ∑ t : {i : {j' : Fin H // j' ≠ j} // blk i = b0},
          (wv V t.1.1 : ℂ) * (F (x t.1.1) 1 * F (y t.1.1) (-1)) :=
      Finset.sum_congr rfl fun t _ => if_neg t.1.2
    rw [e3, e2] at e
    have hw0 : (wv V j : ℂ) ≠ 0 := by exact_mod_cast hj0
    simp only [Complex.ofReal_neg, Complex.ofReal_div, neg_mul, Finset.sum_neg_distrib, div_mul_eq_mul_div,
      ← Finset.sum_div, e]
    field_simp
  · by_cases hb : blk ⟨j, hj⟩ = b0
    · obtain ⟨c, hc⟩ := hε (Pi.single ⟨⟨j, hj⟩, hb⟩ 1)
      refine ⟨c, ?_⟩
      rw [← hc, Finset.sum_eq_single ⟨⟨j, hj⟩, hb⟩]
      · simp
      · intro t _ ht; simp [ht]
      · simp
    · refine ⟨0, ?_⟩
      rw [hX1 ⟨j, hj⟩ hb]; simp

end Step6

section Main

lemma fit_swap {p H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}
    (h : IsExactFitP p H x y V) : IsExactFitP p H y x V := by
  intro a b c
  have := h b a c
  rw [add_comm b a] at this
  simpa [add_comm] using this

/-- **Steps 7–8.** Any two units with `P ≠ 0` have real-proportional `P`. -/
lemma fit_P_real {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ}
    {V : ZMod p → Fin H → ℝ} {n : ℕ} (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 1) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (h : IsExactFitP p H x y V) {j js : Fin H}
    (hPj : F (x j) 1 * F (y j) 1 ≠ 0) (hPs : F (x js) 1 * F (y js) 1 ≠ 0) :
    ∃ t : ℝ, F (x j) 1 * F (y j) 1 = t * (F (x js) 1 * F (y js) 1) := by
  obtain ⟨ε, hε⟩ := fit_line hpn hH hp5 h
  obtain ⟨a, ha⟩ := hε j
  obtain ⟨b, hb⟩ := hε js
  have hconj : ∀ f : ZMod p → ℝ, F f (-1) ≠ 0 ↔ F f 1 ≠ 0 := by
    intro f; rw [F_neg]; simp
  have hNs : F (x js) 1 * F (y js) (-1) ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul hPs) ((hconj _).mpr (right_ne_zero_of_mul hPs))
  have hb0 : (b : ℂ) ≠ 0 := by
    intro hb0; rw [hb0, zero_mul] at hb; exact hNs hb
  have hN : (b : ℂ) * (F (x j) 1 * F (y j) (-1)) = a * (F (x js) 1 * F (y js) (-1)) := by
    rw [ha, hb]; ring
  have h7 := fit_step7 hpn hH hp5 hn h b a hPj hPs hN
  have hN' : (b : ℂ) * (F (y j) 1 * F (x j) (-1)) = a * (F (y js) 1 * F (x js) (-1)) := by
    have := congrArg conj hN
    simp only [map_mul, Complex.conj_ofReal, ← F_neg, neg_neg] at this
    linear_combination this
  have h8 := fit_step7 hpn hH hp5 hn (fit_swap h) b a (by rwa [mul_comm]) (by rwa [mul_comm]) hN'
  have hsq : ((b : ℂ) * (F (x j) 1 * F (y j) 1)) ^ 2 =
      ((a : ℂ) * (F (x js) 1 * F (y js) 1)) ^ 2 := by
    linear_combination ((b : ℂ) * F (x j) 1 ^ 2) * h8 + ((a : ℂ) * F (y js) 1 ^ 2) * h7
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
  · refine ⟨a / b, ?_⟩
    push_cast
    field_simp
    linear_combination e
  · refine ⟨-a / b, ?_⟩
    push_cast
    field_simp
    linear_combination e

/-- **Main theorem.** For odd `p ≥ 5`, no quadratic network of width `H ≤ (3p − 1)/2` computes
addition mod `p` exactly. -/
theorem no_fit (p : ℕ) (hp : 5 ≤ p) (hodd : Odd p) (H : ℕ) (hH : 2 * H + 1 ≤ 3 * p)
    (x y : Fin H → ZMod p → ℝ) (V : ZMod p → Fin H → ℝ) : ¬ IsExactFitP p H x y V := by
  intro h
  obtain ⟨n, hpn⟩ := hodd
  have : NeZero p := ⟨by omega⟩
  have hH' : H ≤ 3 * n + 1 := by omega
  have hn : 1 ≤ n := by omega
  have h1 := one_ne_zero' hp
  -- step 9: the (1,1) coefficient
  have F11 : ∀ c : ZMod p, ∑ j, (V c j : ℂ) * (F (x j) 1 * F (y j) 1) =
      (p : ℂ) / 2 * ch (-(1 * c)) := fun c => by
    rw [fit_F1 h c h1 h1, if_pos rfl]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  obtain ⟨js, hjs⟩ : ∃ js, F (x js) 1 * F (y js) 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    have := F11 0
    simp [hc, ch_zero] at this
    exact hp0 (by linear_combination (-2 : ℂ) * this)
  have ht : ∀ j, ∃ t : ℝ, F (x j) 1 * F (y j) 1 = t * (F (x js) 1 * F (y js) 1) := by
    intro j
    by_cases hj : F (x j) 1 * F (y j) 1 = 0
    · exact ⟨0, by rw [hj]; simp⟩
    · exact fit_P_real hpn hH' hp hn h hj hjs
  choose t ht using ht
  have hT : ∀ c : ZMod p, (p : ℂ) / 2 * ch (-(1 * c)) =
      ((∑ j, V c j * t j : ℝ) : ℂ) * (F (x js) 1 * F (y js) 1) := by
    intro c
    rw [← F11, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ht j]; push_cast; ring
  have e0 := hT 0
  have e1 := hT 1
  simp only [mul_zero, neg_zero, ch_zero, mul_one] at e0 e1
  set T0 := ∑ j, V 0 j * t j
  set T1 := ∑ j, V 1 j * t j
  set P := F (x js) 1 * F (y js) 1
  have him0 := congrArg Complex.im e0
  have hre0 := congrArg Complex.re e0
  simp [Complex.mul_im, Complex.mul_re] at him0 hre0
  have hPim : P.im = 0 := by
    rcases him0 with h | h
    · rw [h] at hre0; simp at hre0; exact absurd hre0 (NeZero.ne p)
    · exact h
  have him1 := congrArg Complex.im e1
  simp [Complex.mul_im, hPim] at him1
  rcases him1 with h | h
  · exact NeZero.ne p h
  · exact im_ch_neg_one_ne_zero hp h

/-- **Corollary.** An exact fit needs width `H ≥ (3p + 1)/2`. -/
theorem Hmin_ge (p : ℕ) (hp : 5 ≤ p) (hodd : Odd p) (H : ℕ) (x y : Fin H → ZMod p → ℝ)
    (V : ZMod p → Fin H → ℝ) (h : IsExactFitP p H x y V) : 3 * p + 1 ≤ 2 * H := by
  by_contra hc
  obtain ⟨m, hm⟩ := id hodd
  exact no_fit p hp hodd H (by omega) x y V h

end Main

end MAIS.O62.LowerBound
