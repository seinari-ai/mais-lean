import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# MAIS-O25 — Query complexity of causal model extraction from optimal policies

Machine-checked Lean 4.33.0 formalization of all five mathematical pillars of
our resolution of MAIS-O25 (MAIS-A2, Problem 4.3):

1. **Pillar 1 (`ScoreCoord`, `OrderedAddress`, `Phase1Algebra`)**:
   Exact score-coordinate sign equivalence for arbitrary (including irrational)
   utilities, bi-Lipschitz bounds `[λ/4, 1/λ]`, ordered dyadic address coding
   (`q ≤ Nat.log 2 n + 2 * d`), closed-bin covering bound (`≤ 2` bins per
   interval of diameter `< h`), Phase 1 union bound `(A0 * κ)^(2K) * (4/κ)^(4K) < 1`,
   and DAG edge bound `∑ dᵢ ≤ ∑ 2^(dᵢ) - m`.
2. **Pillar 2 (`MaskReductionCore`)**:
   Quantitative mask-reduction identities (`η_≤1 ≤ 2 η₁`, Branch A2 separation,
   Branch B2 reverse-triangle step, and telescoping sum `∑_{k<m} 8·3^k = 4(3^m - 1)`).
3. **Pillar 3 (`MinimaxLowerBounds`)**:
   Convex `rpow` Jensen lower bound for `ℓ∞`-cube rearrangement giving the exact
   Shannon limit `N ≥ d log₂(d/(2(d+1)) · ρ/ε)`, 1D Cauchy-Schwarz non-adaptive
   lower bound `N ≥ ρ/(4ε) - 1`, and the Schläfli-Buck binomial prefix bound
   `∑_{j ≤ b} C(N, j) ≤ (e N / b)^b`.
4. **Pillar 4 (`ThresholdNecessity` & `TwoVarDropout`)**:
   Complete 3-variable discrete parabolic threshold lower bound: margin
   verification `(M2)-(M6)`, exact `b₀`-dropout, exact affine behavioral
   transform in `(y, w)` at fixed `pX`, proof that every affine query separates
   at most `2` of the `4√δ₀`-spaced parabolic pairs, and inductive binary
   decision-tree bound `J ≤ 4(2^N - 1)` (eliminating all `log log` loss); plus
   2-variable `b₀`-dropout and exact edge-bearing vacuity on `λ ∈ (1/3, 1/2)`.
5. **Pillar 5 (`DepthChainDichotomy`)**:
   Both halves of the depth-`m` chain dichotomy: exponential Lipschitz blow-up
   `1 ≤ 2 L (2λ)^n` AND Stage A tie-freeness plus Stage B exact 3-profile
   denominator cancellation (for both balanced and unbalanced utilities).
-/

namespace CausalExtraction

/-! ## Pillar 1: Score coordinate, ordered dyadic address search, and Phase 1 algebra -/

/-- Monotone score coordinate turning every rational threshold `z ∈ (-1, 1)`
into an exact rational-weight mixture comparison, even for irrational utilities. -/
noncomputable def scoreCoord (a b x : ℝ) : ℝ :=
  if 0 ≤ x then x / (x + b) else x / (a - x)

/-- Exact sign equivalence for `z ≥ 0`: mixing `(1 - z) σ + z σ⁻` (with
anchor score `-b < 0`) tests `scoreCoord a b x` against `z` identically. -/
theorem scoreCoord_sign_nonneg {a b x z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (0 < (1 - z) * x - z * b ↔ z < scoreCoord a b x) ∧
    ((1 - z) * x - z * b < 0 ↔ scoreCoord a b x < z) ∧
    ((1 - z) * x - z * b = 0 ↔ scoreCoord a b x = z) := by
  by_cases hx : 0 ≤ x
  · have hpos : 0 < x + b := by linarith
    simp only [scoreCoord, hx, ↓reduceIte]
    have hmul : (1 - z) * x - z * b = x - z * (x + b) := by ring
    rw [hmul, lt_div_iff₀ hpos, div_lt_iff₀ hpos, div_eq_iff hpos.ne']
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
           ⟨fun h => by linarith, fun h => by linarith⟩,
           ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · push Not at hx
    have hpos : 0 < a - x := by linarith
    simp only [scoreCoord, not_le.mpr hx, ↓reduceIte]
    have hsneg : x / (a - x) < 0 := div_neg_of_neg_of_pos hx hpos
    have hmixneg : (1 - z) * x - z * b < 0 := by nlinarith
    refine ⟨⟨fun h => by linarith, fun h => by linarith⟩,
            ⟨fun _ => by linarith, fun _ => hmixneg⟩,
            ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Exact sign equivalence for `z < 0`: mixing `(1 + z) σ + (-z) σ⁺` (with
anchor score `+a > 0`) tests `scoreCoord a b x` against `z` identically. -/
theorem scoreCoord_sign_neg {a b x z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz1 : -1 < z) (hz0 : z < 0) :
    (0 < (1 + z) * x - z * a ↔ z < scoreCoord a b x) ∧
    ((1 + z) * x - z * a < 0 ↔ scoreCoord a b x < z) ∧
    ((1 + z) * x - z * a = 0 ↔ scoreCoord a b x = z) := by
  by_cases hx : 0 ≤ x
  · have hpos : 0 < x + b := by linarith
    simp only [scoreCoord, hx, ↓reduceIte]
    have hsnonneg : 0 ≤ x / (x + b) := div_nonneg hx hpos.le
    have hmixpos : 0 < (1 + z) * x - z * a := by nlinarith
    refine ⟨⟨fun _ => by linarith, fun _ => hmixpos⟩,
            ⟨fun h => by linarith, fun h => by linarith⟩,
            ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · push Not at hx
    have hpos : 0 < a - x := by linarith
    simp only [scoreCoord, not_le.mpr hx, ↓reduceIte]
    have hmul : (1 + z) * x - z * a = x - z * (a - x) := by ring
    rw [hmul, lt_div_iff₀ hpos, div_lt_iff₀ hpos, div_eq_iff hpos.ne']
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
           ⟨fun h => by linarith, fun h => by linarith⟩,
           ⟨fun h => by linarith, fun h => by linarith⟩⟩

private lemma scoreCoord_pos_diff {b x y : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x / (x + b) - y / (y + b) = b * (x - y) / ((x + b) * (y + b)) := by
  have hx' : x + b ≠ 0 := by linarith
  have hy' : y + b ≠ 0 := by linarith
  field_simp
  ring

private lemma scoreCoord_neg_diff {a x y : ℝ} (ha : 0 < a) (hx : x ≤ 0) (hy : y ≤ 0) :
    x / (a - x) - y / (a - y) = a * (x - y) / ((a - x) * (a - y)) := by
  have hx' : a - x ≠ 0 := by linarith
  have hy' : a - y ≠ 0 := by linarith
  field_simp
  ring

/-- Bi-Lipschitz bounds for `scoreCoord a b` on `[-1, 1]` when `a, b ∈ [lam, 1]`:
`(lam / 4) |x - y| ≤ |s(x) - s(y)| ≤ (1 / lam) |x - y|`. -/
theorem scoreCoord_bilipschitz {lam a b x y : ℝ}
    (hlam : 0 < lam) (ha1 : lam ≤ a) (ha2 : a ≤ 1) (hb1 : lam ≤ b) (hb2 : b ≤ 1)
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    (lam / 4) * |x - y| ≤ |scoreCoord a b x - scoreCoord a b y| ∧
    |scoreCoord a b x - scoreCoord a b y| ≤ (1 / lam) * |x - y| := by
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have pos_branch : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      (lam / 4) * |u - v| ≤ |u / (u + b) - v / (v + b)| ∧
      |u / (u + b) - v / (v + b)| ≤ (1 / lam) * |u - v| := by
    intro u v hu0 hu1 hv0 hv1
    rw [scoreCoord_pos_diff hb hu0 hv0]
    have hden_pos : 0 < (u + b) * (v + b) := by nlinarith
    have hden_lo : b * b ≤ (u + b) * (v + b) := by nlinarith
    have hden_hi : (u + b) * (v + b) ≤ 4 := by nlinarith
    rw [abs_div, abs_mul, abs_of_pos hb, abs_of_pos hden_pos]
    constructor
    · rw [le_div_iff₀ hden_pos]
      have h1 : lam * ((u + b) * (v + b)) ≤ 4 * b := by nlinarith
      nlinarith [abs_nonneg (u - v)]
    · rw [div_le_iff₀ hden_pos]
      have h1 : b * lam ≤ (u + b) * (v + b) := by nlinarith
      have h2 : b ≤ (1 / lam) * ((u + b) * (v + b)) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam]
        linarith
      nlinarith [abs_nonneg (u - v)]
  have neg_branch : ∀ u v : ℝ, -1 ≤ u → u ≤ 0 → -1 ≤ v → v ≤ 0 →
      (lam / 4) * |u - v| ≤ |u / (a - u) - v / (a - v)| ∧
      |u / (a - u) - v / (a - v)| ≤ (1 / lam) * |u - v| := by
    intro u v hu0 hu1 hv0 hv1
    rw [scoreCoord_neg_diff ha hu1 hv1]
    have hden_pos : 0 < (a - u) * (a - v) := by nlinarith
    have hden_lo : a * a ≤ (a - u) * (a - v) := by nlinarith
    have hden_hi : (a - u) * (a - v) ≤ 4 := by nlinarith
    rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos hden_pos]
    constructor
    · rw [le_div_iff₀ hden_pos]
      have h1 : lam * ((a - u) * (a - v)) ≤ 4 * a := by nlinarith
      nlinarith [abs_nonneg (u - v)]
    · rw [div_le_iff₀ hden_pos]
      have h1 : a * lam ≤ (a - u) * (a - v) := by nlinarith
      have h2 : a ≤ (1 / lam) * ((a - u) * (a - v)) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam]
        linarith
      nlinarith [abs_nonneg (u - v)]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp only [scoreCoord, hx, hy, ↓reduceIte]
    exact pos_branch x y hx hx2 hy hy2
  · push Not at hy
    simp only [scoreCoord, hx, not_le.mpr hy, ↓reduceIte]
    have hp := pos_branch x 0 hx hx2 (le_refl 0) (by norm_num)
    have hn := neg_branch 0 y (by norm_num) (le_refl 0) hy1 hy.le
    simp only [zero_div, sub_zero, zero_sub, abs_neg] at hp hn
    have hpx : 0 ≤ x / (x + b) := div_nonneg hx (by linarith)
    have hny : y / (a - y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy.le (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ x - y),
        abs_of_nonneg (by linarith : 0 ≤ x / (x + b) - y / (a - y))]
    rw [abs_of_nonneg hx, abs_of_nonneg hpx] at hp
    rw [abs_of_nonpos hy.le, abs_of_nonpos hny] at hn
    constructor <;> linarith
  · push Not at hx
    simp only [scoreCoord, not_le.mpr hx, hy, ↓reduceIte]
    have hp := pos_branch y 0 hy hy2 (le_refl 0) (by norm_num)
    have hn := neg_branch 0 x (by norm_num) (le_refl 0) hx1 hx.le
    simp only [zero_div, sub_zero, zero_sub, abs_neg] at hp hn
    have hpy : 0 ≤ y / (y + b) := div_nonneg hy (by linarith)
    have hnx : x / (a - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.le (by linarith)
    rw [abs_of_nonpos (by linarith : x - y ≤ 0),
        abs_of_nonpos (by linarith : x / (a - x) - y / (y + b) ≤ 0)]
    rw [abs_of_nonneg hy, abs_of_nonneg hpy] at hp
    rw [abs_of_nonpos hx.le, abs_of_nonpos hnx] at hn
    constructor <;> linarith
  · push Not at hx hy
    simp only [scoreCoord, not_le.mpr hx, not_le.mpr hy, ↓reduceIte]
    exact neg_branch x y hx1 hx.le hy1 hy.le

/-- Every weight block `[a, a+w] ⊆ [0, n]` contains an integer-certified dyadic
interval of length `n / 2^l` with `2^l * w < 4 * n`. -/
theorem ordered_address_block (a w n : ℕ) (hw : 0 < w) (h : a + w ≤ n) :
    ∃ l k : ℕ, 2 ^ l * w < 4 * n ∧ a * 2 ^ l ≤ k * n ∧ (k + 1) * n ≤ (a + w) * 2 ^ l ∧
      k < 2 ^ l := by
  have hn : 0 < n := by omega
  have ex : ∃ i : ℕ, 2 * n ≤ 2 ^ i * w := by
    refine ⟨2 * n, Nat.lt_two_pow_self.le.trans ?_⟩
    exact Nat.le_mul_of_pos_right _ hw
  let l := Nat.find ex
  have hlo : 2 * n ≤ 2 ^ l * w := Nat.find_spec ex
  have hhi : 2 ^ l * w < 4 * n := by
    cases e : l with
    | zero => simp; omega
    | succ i =>
      have e' : i < Nat.find ex := by change i < l; omega
      have hi : 2 ^ i * w < 2 * n := Nat.lt_of_not_le (Nat.find_min ex e')
      rw [Nat.pow_succ]; nlinarith
  let k := a * 2 ^ l / n + 1
  have hp : a * 2 ^ l ≤ k * n := by
    rw [Nat.mul_comm k]; exact (Nat.lt_mul_div_succ _ hn).le
  have hq : (k + 1) * n ≤ (a + w) * 2 ^ l := by
    have hd := Nat.div_mul_le_self (a * 2 ^ l) n
    unfold k; nlinarith
  refine ⟨l, k, hhi, hp, hq, ?_⟩
  have he : (k + 1) * n ≤ 2 ^ l * n :=
    hq.trans (by rw [Nat.mul_comm (2 ^ l)]; exact Nat.mul_le_mul_right _ h)
  by_contra! hh
  exact (Nat.not_lt_of_le he) (Nat.mul_lt_mul_of_pos_right (by omega) hn)

/-- Disjoint ordered blocks yield disjoint ordered dyadic intervals. -/
theorem ordered_address_disjoint (a b k j l t n : ℕ) (hn : 0 < n) (hab : a ≤ b)
    (h : (k + 1) * n ≤ a * 2 ^ l) (h' : b * 2 ^ t ≤ j * n) :
    (k + 1) * 2 ^ t ≤ j * 2 ^ l := by
  have p := calc
    (k + 1) * 2 ^ t * n = (k + 1) * n * 2 ^ t := by ring
    _ ≤ a * 2 ^ l * 2 ^ t := Nat.mul_le_mul_right _ h
    _ ≤ b * 2 ^ l * 2 ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hab)
    _ = b * 2 ^ t * 2 ^ l := by ring
    _ ≤ j * n * 2 ^ l := Nat.mul_le_mul_right _ h'
    _ = j * 2 ^ l * n := by ring
  by_contra! hgt
  exact (Nat.not_lt_of_le p) (Nat.mul_lt_mul_of_pos_right hgt hn)

/-- Search path through `d` coordinates over `n` surviving addresses with total
query budget `q`. -/
inductive AddressPath : ℕ → ℕ → ℕ → Prop
  | leaf : AddressPath 0 1 0
  | step {d n w q l : ℕ} (cost : 2 ^ l * w ≤ 4 * n) (tail : AddressPath d w q) :
      AddressPath (d + 1) n (l + q)

theorem address_path_telescope {d n q : ℕ} (p : AddressPath d n q) : 2 ^ q ≤ 4 ^ d * n := by
  induction p with
  | leaf => simp
  | @step d n w q l cost _ ih =>
    calc
      2 ^ (l + q) = 2 ^ l * 2 ^ q := Nat.pow_add ..
      _ ≤ 2 ^ l * (4 ^ d * w) := Nat.mul_le_mul_left _ ih
      _ = 4 ^ d * (2 ^ l * w) := by ring
      _ ≤ 4 ^ d * (4 * n) := Nat.mul_le_mul_left _ cost
      _ = 4 ^ (d + 1) * n := by ring

/-- Ordered dyadic address search over `d` coordinates and `n` feasible
addresses uses at most `Nat.log 2 n + 2 * d` queries. -/
theorem address_query_bound {d n q : ℕ} (p : AddressPath d n q) :
    q ≤ Nat.log 2 n + 2 * d := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have e := lt_of_le_of_lt (address_path_telescope p)
    (Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide)))
  have eq : 4 ^ d * 2 ^ (Nat.log 2 n).succ = 2 ^ (2 * d + (Nat.log 2 n).succ) := by
    rw [Nat.pow_add, Nat.pow_mul]
  rw [eq, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at e
  omega

/-- An interval `[u - r, u + r]` of diameter `2r < h` cannot intersect two
closed grid bins `I_{b₁}, I_{b₂}` separated by `b₁ + 2 ≤ b₂`, hence meets at
most `2` closed bins per coordinate. -/
theorem grid_bins_per_small_ball {u r h x₁ x₂ : ℝ} {b₁ b₂ : ℕ}
    (hh : 0 < h) (hr : 2 * r < h)
    (hx₁ : |x₁ - u| ≤ r) (hx₂ : |x₂ - u| ≤ r)
    (hb₁ : x₁ ≤ -1 + ((b₁ + 1 : ℕ) : ℝ) * h)
    (hb₂ : -1 + (b₂ : ℝ) * h ≤ x₂) :
    b₂ < b₁ + 2 := by
  by_contra hge
  push Not at hge
  have hnat : ((b₁ + 1 : ℕ) : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast hge
  have hdx : x₂ - x₁ ≤ 2 * r := by
    rw [abs_le] at hx₁ hx₂
    linarith
  have hgap : h ≤ x₂ - x₁ := by nlinarith
  linarith

/-- Phase 1 probabilistic union bound (`s = 4K`, `κ = 32 A₀`):
`(A₀ κ)^(2K) * (4 / κ)^(4K) = (1/4)^K < 1` for all `K ≥ 1` and `A₀ > 0`. -/
theorem phase1_union_bound {A0 : ℝ} {K : ℕ} (hA : 0 < A0) (hK : 1 ≤ K) :
    (A0 * (32 * A0)) ^ (2 * K) * (4 / (32 * A0)) ^ (4 * K) = (1 / 4 : ℝ) ^ K ∧
    (1 / 4 : ℝ) ^ K < 1 := by
  have hA' : A0 ≠ 0 := hA.ne'
  have hbase : (A0 * (32 * A0)) ^ 2 * (4 / (32 * A0)) ^ 4 = (1 / 4 : ℝ) := by
    field_simp
    ring
  constructor
  · calc (A0 * (32 * A0)) ^ (2 * K) * (4 / (32 * A0)) ^ (4 * K)
        = ((A0 * (32 * A0)) ^ 2) ^ K * ((4 / (32 * A0)) ^ 4) ^ K := by
            rw [pow_mul, pow_mul]
      _ = ((A0 * (32 * A0)) ^ 2 * (4 / (32 * A0)) ^ 4) ^ K := by rw [← mul_pow]
      _ = (1 / 4 : ℝ) ^ K := by rw [hbase]
  · exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- Elementary inequality `d + 1 ≤ 2^d` and resulting DAG edge bound
`|E(G)| = ∑ dᵢ ≤ ∑ 2^(dᵢ) - m = K(G) - m`. -/
theorem dag_edge_count_le {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    ∑ i ∈ s, d i + s.card ≤ ∑ i ∈ s, 2 ^ (d i) := by
  have hstep : ∀ i : ι, d i + 1 ≤ 2 ^ (d i) := by
    intro i
    induction d i with
    | zero => norm_num
    | succ k ih => rw [Nat.pow_succ]; omega
  calc ∑ i ∈ s, d i + s.card
      = ∑ i ∈ s, (d i + 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ s, 2 ^ (d i) := Finset.sum_le_sum fun i _ => hstep i

/-! ## Pillar 2: Quantitative mask-reduction algebraic cores (Theorem 1) -/

/-- The `w = 0` slice obeys `Δ^{O_i}(σ, 0) = Δ^∅(σ) - Δ^{O_i}(σ, 1)`, hence
`η_{≤1} ≤ 2 η₁`. -/
theorem eta_le1_le_two_eta1 {dE1 dE2 d11 d12 η1 : ℝ}
    (hE : |dE1 - dE2| ≤ η1) (h1 : |d11 - d12| ≤ η1) :
    |(dE1 - d11) - (dE2 - d12)| ≤ 2 * η1 := by
  have heq : (dE1 - d11) - (dE2 - d12) = (dE1 - dE2) - (d11 - d12) := by ring
  rw [heq]
  calc |(dE1 - dE2) - (d11 - d12)| ≤ |dE1 - dE2| + |d11 - d12| := abs_sub _ _
    _ ≤ η1 + η1 := add_le_add hE h1
    _ = 2 * η1 := by ring

/-- Branch A2 of Proposition 1.2: comparing the empty-mask separation `|g₁ - g₀|`
and singleton-mask separation `|q₁ g₁ - q₀ g₀|` yields at least `(λ/2)|q₁ - q₀|`
whenever `|g₀| ≥ λ` and `0 ≤ q₁ ≤ 1`. -/
theorem mask_branch_A2 {lam g0 g1 q0 q1 : ℝ}
    (hg0 : lam ≤ |g0|) (hq0 : 0 ≤ q1) (hq1 : q1 ≤ 1) :
    (lam / 2) * |q1 - q0| ≤ max |g1 - g0| |q1 * g1 - q0 * g0| := by
  have hident : (q1 - q0) * g0 = (q1 * g1 - q0 * g0) - q1 * (g1 - g0) := by ring
  have h1 : lam * |q1 - q0| ≤ |(q1 - q0) * g0| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hg0 (abs_nonneg _)
  have h2 : |(q1 - q0) * g0| ≤ |q1 * g1 - q0 * g0| + |g1 - g0| := by
    rw [hident]
    calc |(q1 * g1 - q0 * g0) - q1 * (g1 - g0)|
        ≤ |q1 * g1 - q0 * g0| + |q1 * (g1 - g0)| := abs_sub _ _
      _ = |q1 * g1 - q0 * g0| + q1 * |g1 - g0| := by rw [abs_mul, abs_of_nonneg hq0]
      _ ≤ |q1 * g1 - q0 * g0| + 1 * |g1 - g0| := by
            gcongr
      _ = |q1 * g1 - q0 * g0| + |g1 - g0| := by ring
  have h3 : |q1 * g1 - q0 * g0| + |g1 - g0| ≤ 2 * max |g1 - g0| |q1 * g1 - q0 * g0| := by
    have ha := le_max_left |g1 - g0| |q1 * g1 - q0 * g0|
    have hb := le_max_right |g1 - g0| |q1 * g1 - q0 * g0|
    linarith
  linarith

/-- Branch B2 reverse-triangle closure of Proposition 1.2: if the cross term
`|q₁ - q₀| · |B01 - B00| ≥ 2T` and `0 ≤ q₁ ≤ 1`, then either
`max(|B10 - B00|, |B11 - B01|) ≥ T` or `|F₁ - F₀| ≥ T`. -/
theorem mask_branch_B2 {q0 q1 B00 B01 B10 B11 T : ℝ}
    (hq0 : 0 ≤ q1) (hq1 : q1 ≤ 1)
    (hcross : 2 * T ≤ |q1 - q0| * |B01 - B00|) :
    T ≤ max (max |B10 - B00| |B11 - B01|)
      |((1 - q1) * B10 + q1 * B11) - ((1 - q0) * B00 + q0 * B01)| := by
  set M := max |B10 - B00| |B11 - B01|
  set dF := ((1 - q1) * B10 + q1 * B11) - ((1 - q0) * B00 + q0 * B01)
  have hident : (q1 - q0) * (B01 - B00) =
      dF - ((1 - q1) * (B10 - B00) + q1 * (B11 - B01)) := by
    dsimp only [dF]; ring
  have hconv : |(1 - q1) * (B10 - B00) + q1 * (B11 - B01)| ≤ M := by
    calc |(1 - q1) * (B10 - B00) + q1 * (B11 - B01)|
        ≤ |(1 - q1) * (B10 - B00)| + |q1 * (B11 - B01)| := abs_add_le _ _
      _ = (1 - q1) * |B10 - B00| + q1 * |B11 - B01| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hq0]
      _ ≤ (1 - q1) * M + q1 * M := by
            have h1 : |B10 - B00| ≤ M := le_max_left _ _
            have h2 : |B11 - B01| ≤ M := le_max_right _ _
            nlinarith
      _ = M := by ring
  have htri : |q1 - q0| * |B01 - B00| ≤ |dF| + M := by
    rw [← abs_mul, hident]
    calc |dF - ((1 - q1) * (B10 - B00) + q1 * (B11 - B01))|
        ≤ |dF| + |(1 - q1) * (B10 - B00) + q1 * (B11 - B01)| := abs_sub _ _
      _ ≤ |dF| + M := by linarith
  have hmax : |dF| + M ≤ 2 * max M |dF| := by
    have h1 := le_max_left M |dF|
    have h2 := le_max_right M |dF|
    linarith
  linarith

/-- Telescoping geometric sum in Theorem 1: `∑_{k < m} 8 · 3^k = 4 · (3^m - 1)`. -/
theorem mask_telescope_sum (m : ℕ) :
    (∑ k ∈ Finset.range m, 8 * (3 : ℝ) ^ k) = 4 * ((3 : ℝ) ^ m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-! ## Pillar 3: Sharp adaptive and non-adaptive minimax lower bounds (Theorems 3 & 5) -/

/-- Exact discrete Jensen inequality for the convex power `v ↦ v^(1 + 1/d)` on
`[0, ∞)`, backing the `ℓ∞`-cube volume-rearrangement lower bound of Theorem 3. -/
theorem jensen_rpow_sum {M d : ℕ} (hM : 0 < M) (hd : 1 ≤ d)
    (v : Fin M → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (M : ℝ) * ((∑ i, v i) / (M : ℝ)) ^ (1 + (1 : ℝ) / d) ≤
      ∑ i, (v i) ^ (1 + (1 : ℝ) / d) := by
  have hp : (1 : ℝ) ≤ 1 + (1 : ℝ) / d := by
    have : (0 : ℝ) ≤ (1 : ℝ) / d := by positivity
    linarith
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (1 + (1 : ℝ) / d)) :=
    convexOn_rpow hp
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin M)), (0 : ℝ) ≤ (M : ℝ)⁻¹ := fun _ _ =>
    inv_nonneg.mpr hMpos.le
  have hw1 : ∑ _i ∈ (Finset.univ : Finset (Fin M)), (M : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hMpos.ne']
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin M)), v i ∈ Set.Ici (0 : ℝ) := fun i _ => hv i
  have hjen := hconv.map_sum_le hw0 hw1 hmem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
  rw [inv_mul_eq_div] at hjen
  have hmul := mul_le_mul_of_nonneg_left hjen hMpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at hmul

/-- Converting the Theorem 3 rearrangement inequality
`ε ≥ (d / (2(d+1))) * ρ * M^(-1/d)` with `M ≤ 2^N` into the sharp Shannon
lower bound `(d / (2(d+1))) * (ρ / ε) ≤ 2^(N/d)` and `ρ / (4ε) ≤ 2^(N/d)`. -/
theorem adaptive_shannon_lower {d M N : ℕ} {ρ ε : ℝ}
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hρ : 0 < ρ) (hε : 0 < ε)
    (hMN : M ≤ 2 ^ N)
    (hbound : ((d : ℝ) / (2 * (d + 1))) * ρ * (M : ℝ) ^ (-(1 : ℝ) / d) ≤ ε) :
    ((d : ℝ) / (2 * (d + 1))) * (ρ / ε) ≤ (2 : ℝ) ^ ((N : ℝ) / d) ∧
    ρ / (4 * ε) ≤ (2 : ℝ) ^ ((N : ℝ) / d) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hMle : (M : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hMN
  have hpow : (M : ℝ) ^ ((1 : ℝ) / d) ≤ (2 : ℝ) ^ ((N : ℝ) / d) := by
    calc (M : ℝ) ^ ((1 : ℝ) / d)
        ≤ ((2 : ℝ) ^ N) ^ ((1 : ℝ) / d) :=
          Real.rpow_le_rpow hMpos.le hMle (by positivity)
      _ = ((2 : ℝ) ^ (N : ℝ)) ^ ((1 : ℝ) / d) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((N : ℝ) * ((1 : ℝ) / d)) := by
          rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((N : ℝ) / d) := by ring_nf
  have hinv : (M : ℝ) ^ (-(1 : ℝ) / d) = ((M : ℝ) ^ ((1 : ℝ) / d))⁻¹ := by
    rw [neg_div, Real.rpow_neg hMpos.le]
  rw [hinv] at hbound
  have hMp_pos : 0 < (M : ℝ) ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos hMpos _
  have h1 : ((d : ℝ) / (2 * (d + 1))) * (ρ / ε) ≤ (M : ℝ) ^ ((1 : ℝ) / d) := by
    rw [mul_div_assoc', div_le_iff₀ hε]
    have hmul := mul_le_mul_of_nonneg_right hbound hMp_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hMp_pos.ne', mul_one] at hmul
    linarith
  have hsharp : ((d : ℝ) / (2 * (d + 1))) * (ρ / ε) ≤ (2 : ℝ) ^ ((N : ℝ) / d) :=
    h1.trans hpow
  have hquarter : (1 / 4 : ℝ) ≤ (d : ℝ) / (2 * (d + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hloose : ρ / (4 * ε) ≤ ((d : ℝ) / (2 * (d + 1))) * (ρ / ε) := by
    have hre : ρ / (4 * ε) = (1 / 4 : ℝ) * (ρ / ε) := by ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right hquarter (div_pos hρ hε).le
  exact ⟨hsharp, hloose.trans hsharp⟩

/-- 1D Cauchy-Schwarz non-adaptive lower bound (Theorem 5(1a)):
on `M ≤ N + 1` intervals summing to `ρ`, average error is at least `ρ / (4(N+1))`,
forcing `N ≥ ρ / (4ε) - 1`. -/
theorem one_d_nonadapt_lower {M N : ℕ} {ρ ε : ℝ}
    (hM : 1 ≤ M) (hMN : M ≤ N + 1) (hρ : 0 < ρ) (hε : 0 < ε)
    (l : Fin M → ℝ) (hsum : ∑ i, l i = ρ)
    (hbound : (1 / ρ) * ∑ i, (l i) ^ 2 / 4 ≤ ε) :
    ρ / (4 * ε) - 1 ≤ (N : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hcs : ρ ^ 2 ≤ (M : ℝ) * ∑ i, (l i) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ i : Fin M, (l i - ρ / (M : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : Fin M, (l i - ρ / (M : ℝ)) ^ 2 =
        (∑ i, (l i) ^ 2) - 2 * (ρ / (M : ℝ)) * (∑ i, l i) + (M : ℝ) * (ρ / (M : ℝ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ x : Fin M, 2 * l x * (ρ / (M : ℝ)) = 2 * (ρ / (M : ℝ)) * ∑ x : Fin M, l x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [hmid]
    rw [hexp, hsum] at hnn
    have hsimp : (M : ℝ) * ((∑ i, (l i) ^ 2) - 2 * (ρ / (M : ℝ)) * ρ +
        (M : ℝ) * (ρ / (M : ℝ)) ^ 2) = (M : ℝ) * (∑ i, (l i) ^ 2) - ρ ^ 2 := by
      field_simp [hMpos.ne']
      ring
    nlinarith [mul_nonneg hMpos.le hnn]
  have h1 : ρ / (4 * (M : ℝ)) ≤ ε := by
    have h2 : ρ ^ 2 / (4 * (M : ℝ)) ≤ ∑ i, (l i) ^ 2 / 4 := by
      rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : (1 / ρ) * (ρ ^ 2 / (4 * (M : ℝ))) ≤ (1 / ρ) * ∑ i, (l i) ^ 2 / 4 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsimp : (1 / ρ) * (ρ ^ 2 / (4 * (M : ℝ))) = ρ / (4 * (M : ℝ)) := by
      field_simp
    linarith
  have hMN' : (M : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hMN
  have hstep : ρ / (4 * ε) ≤ (M : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  linarith

/-- Binomial prefix bound (used with Schläfli-Buck in Theorem 5(1b)):
for `1 ≤ b ≤ N`, `∑_{j=0}^b C(N, j) ≤ (e N / b)^b`. -/
theorem binomial_prefix_le_exp_pow {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) :
    (∑ j ∈ Finset.range (b + 1), (Nat.choose N j : ℝ)) ≤
      (Real.exp 1 * (N : ℝ) / (b : ℝ)) ^ b := by
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (b : ℝ) / (N : ℝ)
  have hx0 : 0 < x := div_pos hbpos hNpos
  have hx1 : x ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hbN)
  have hstep1 : x ^ b * (∑ j ∈ Finset.range (b + 1), (Nat.choose N j : ℝ)) ≤
      ∑ j ∈ Finset.range (b + 1), (Nat.choose N j : ℝ) * x ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjle : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : x ^ b ≤ x ^ j := pow_le_pow_of_le_one hx0.le hx1 hjle
    have hch : (0 : ℝ) ≤ Nat.choose N j := Nat.cast_nonneg _
    nlinarith
  have hstep2 : ∑ j ∈ Finset.range (b + 1), (Nat.choose N j : ℝ) * x ^ j ≤
      ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * x ^ j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by omega)
    · intro j _ _; positivity
  have hbinom : (∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * x ^ j) = (1 + x) ^ N := by
    rw [add_comm 1 x, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  have hexp1 : 1 + x ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    linarith
  have hexpN : (1 + x) ^ N ≤ Real.exp (b : ℝ) := by
    calc (1 + x) ^ N ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by linarith) hexp1 N
      _ = Real.exp ((N : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (b : ℝ) := by
          congr 1
          dsimp only [x]
          field_simp
  have hcomb : x ^ b * (∑ j ∈ Finset.range (b + 1), (Nat.choose N j : ℝ)) ≤ Real.exp (b : ℝ) :=
    hstep1.trans (hstep2.trans (hbinom.le.trans hexpN))
  have hxb : 0 < x ^ b := pow_pos hx0 b
  have hfinal : (∑ j ∈ Finset.range (b + 1), (Nat.choose N j : ℝ)) ≤ Real.exp (b : ℝ) / x ^ b :=
    (le_div_iff₀ hxb).mpr (by linarith)
  have hrhs : Real.exp (b : ℝ) / x ^ b = (Real.exp 1 * (N : ℝ) / (b : ℝ)) ^ b := by
    rw [show (b : ℝ) = (b : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul, ← div_pow]
    congr 1
    dsimp only [x]
    field_simp
  rwa [hrhs] at hfinal

/-! ## Pillar 4: Sharp 3-variable discrete parabolic threshold lower bound & 2-variable dropout -/

/-- Local intervention maps on a single binary variable (`MAIS-A2.tex`, Def. 2.2). -/
inductive LocalMap
  | id
  | do0
  | do1
  | neg
  deriving DecidableEq

namespace LocalMap

def probOne (f : LocalMap) (p : ℝ) : ℝ :=
  match f with
  | .id => p
  | .do0 => 0
  | .do1 => 1
  | .neg => 1 - p

end LocalMap

/-- 3-variable skeleton utility gap of Theorem 4(a): `g(0, y, w) = -1` and
`g(1, y, w) = -1 + (4/3) y + (2/3) w`. -/
noncomputable def g3 (x y w : Bool) : ℝ :=
  if x then -1 + (if y then (4 / 3 : ℝ) else 0) + (if w then (2 / 3 : ℝ) else 0) else -1

/-- Margins `(M2)`, `(M3)`, `(M6)` hold for `g3` at `λ = 1/10`. -/
theorem threeVar_margins :
    (∀ x y w : Bool, (1 / 10 : ℝ) ≤ |g3 x y w|) ∧
    (∃ zp zm : Bool × Bool × Bool, 0 < g3 zp.1 zp.2.1 zp.2.2 ∧ g3 zm.1 zm.2.1 zm.2.2 < 0) ∧
    (∃ z z' : Bool × Bool × Bool, z.2 = z'.2 ∧ (1 / 10 : ℝ) ≤ |g3 z.1 z.2.1 z.2.2 - g3 z'.1 z'.2.1 z'.2.2|) ∧
    (∃ z z' : Bool × Bool × Bool, z.1 = z'.1 ∧ z.2.2 = z'.2.2 ∧ (1 / 10 : ℝ) ≤ |g3 z.1 z.2.1 z.2.2 - g3 z'.1 z'.2.1 z'.2.2|) ∧
    (∃ z z' : Bool × Bool × Bool, z.1 = z'.1 ∧ z.2.1 = z'.2.1 ∧ (1 / 10 : ℝ) ≤ |g3 z.1 z.2.1 z.2.2 - g3 z'.1 z'.2.1 z'.2.2|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y w
    cases x <;> cases y <;> cases w <;> simp [g3] <;> norm_num
  · exact ⟨(true, true, true), (false, false, false),
      by simp only [g3]; norm_num, by simp only [g3]; norm_num⟩
  · exact ⟨(true, true, true), (false, true, true), rfl, by simp only [g3]; norm_num⟩
  · exact ⟨(true, true, false), (true, false, false), rfl, rfl, by simp only [g3]; norm_num⟩
  · exact ⟨(true, false, true), (true, false, false), rfl, rfl, by simp only [g3]; norm_num⟩

/-- Joint probability `P_M(x, y, w; fX, fY, fW)` on `G0` (empty graph) vs `G1` (`X → Y`). -/
def P3G0 (pX pY pW : ℝ) (fX fY fW : LocalMap) (x y w : Bool) : ℝ :=
  (if x then fX.probOne pX else 1 - fX.probOne pX) *
  (if y then fY.probOne pY else 1 - fY.probOne pY) *
  (if w then fW.probOne pW else 1 - fW.probOne pW)

def P3G1 (pX b0 b1 pW : ℝ) (fX fY fW : LocalMap) (x y w : Bool) : ℝ :=
  (if x then fX.probOne pX else 1 - fX.probOne pX) *
  (if y then fY.probOne (if x then b1 else b0) else 1 - fY.probOne (if x then b1 else b0)) *
  (if w then fW.probOne pW else 1 - fW.probOne pW)

noncomputable def Delta3G0 (pX pY pW : ℝ) (fX fY fW : LocalMap) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, ∑ w : Bool, P3G0 pX pY pW fX fY fW x y w * g3 x y w

noncomputable def Delta3G1 (pX b0 b1 pW : ℝ) (fX fY fW : LocalMap) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, ∑ w : Bool, P3G1 pX b0 b1 pW fX fY fW x y w * g3 x y w

/-- Exact closed form of `Delta3G0`: affine in `(pY, pW)` at fixed `pX` (zero `pY * pW` term!). -/
theorem threeVar_deltaG0_formula (pX pY pW : ℝ) (fX fY fW : LocalMap) :
    Delta3G0 pX pY pW fX fY fW =
      -1 + fX.probOne pX * ((4 / 3 : ℝ) * fY.probOne pY + (2 / 3 : ℝ) * fW.probOne pW) := by
  simp [Delta3G0, P3G0, g3]
  ring

/-- On `G1: X → Y`, `b₀ = P(Y=1 | X=0)` drops out identically and `Delta3G1`
matches `Delta3G0` with `pY = b₁` across all 64 profiles. -/
theorem threeVar_deltaG1_eq_G0 (pX b0 b1 pW : ℝ) (fX fY fW : LocalMap) :
    Delta3G1 pX b0 b1 pW fX fY fW = Delta3G0 pX b1 pW fX fY fW := by
  simp [Delta3G1, Delta3G0, P3G1, P3G0, g3]
  ring

/-- Consequently, at any fixed `pX` and any profile `(fX, fY, fW)`, `Delta3G0`
is strictly affine in `(y, w)`: there exist `(α, β, γ)` independent of `(y, w)`. -/
theorem threeVar_delta_affine (pX : ℝ) (fX fY fW : LocalMap) :
    ∃ α β γ : ℝ, ∀ y w : ℝ, Delta3G0 pX y w fX fY fW = α * y + β * w + γ := by
  cases fY <;> cases fW
  · exact ⟨fX.probOne pX * (4 / 3), fX.probOne pX * (2 / 3), -1,
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨fX.probOne pX * (4 / 3), 0, -1,
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨fX.probOne pX * (4 / 3), 0, -1 + fX.probOne pX * (2 / 3),
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨fX.probOne pX * (4 / 3), -fX.probOne pX * (2 / 3), -1 + fX.probOne pX * (2 / 3),
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨0, fX.probOne pX * (2 / 3), -1,
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨0, 0, -1,
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨0, 0, -1 + fX.probOne pX * (2 / 3),
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨0, -fX.probOne pX * (2 / 3), -1 + fX.probOne pX * (2 / 3),
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨0, fX.probOne pX * (2 / 3), -1 + fX.probOne pX * (4 / 3),
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨0, 0, -1 + fX.probOne pX * (4 / 3),
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨0, 0, -1 + fX.probOne pX * 2,
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨0, -fX.probOne pX * (2 / 3), -1 + fX.probOne pX * 2,
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨-fX.probOne pX * (4 / 3), fX.probOne pX * (2 / 3), -1 + fX.probOne pX * (4 / 3),
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨-fX.probOne pX * (4 / 3), 0, -1 + fX.probOne pX * (4 / 3),
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨-fX.probOne pX * (4 / 3), 0, -1 + fX.probOne pX * 2,
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩
  · exact ⟨-fX.probOne pX * (4 / 3), -fX.probOne pX * (2 / 3), -1 + fX.probOne pX * 2,
      fun y w => by rw [threeVar_deltaG0_formula]; dsimp [LocalMap.probOne]; ring⟩

/-- Core geometric separation lemma (Theorem 4a): given `4√δ₀`-spaced abscissas
`t j = 1/2 + j · 4√δ₀` and vertical pairs `(t j, w j)` vs `(t j, w j + δ₀)` on
the parabola `w(t) = 1/2 + (1/5) t²`, ANY affine threshold test
`L(y, w) = α y + β w + γ > 0` separates **at most 2** pairs! -/
theorem parabola_affine_separates_le_two {J : ℕ} {δ0 : ℝ} (hδ : 0 < δ0)
    (α β γ : ℝ) :
    let t : Fin J → ℝ := fun j => (1 / 2 : ℝ) + (j : ℝ) * (4 * Real.sqrt δ0)
    let w : Fin J → ℝ := fun j => (1 / 2 : ℝ) + (1 / 5 : ℝ) * (t j) ^ 2
    let sep : Fin J → Prop := fun j =>
      (0 < α * t j + β * w j + γ) ≠ (0 < α * t j + β * (w j + δ0) + γ)
    ∀ j₁ j₂ j₃ : Fin J, sep j₁ → sep j₂ → sep j₃ → j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃ := by
  intro t w sep j₁ j₂ j₃ h1 h2 h3
  by_cases hβ : β = 0
  · exfalso
    apply h1
    simp [hβ]
  · -- Normalize by β ≠ 0: every separated j satisfies `0 ≤ q(t j) ≤ δ0`
    -- where `q(s) = (1/5) (s - s0)^2 + r0`.
    have hstrip : ∀ j : Fin J, sep j →
        0 ≤ (-(α / β) * t j - γ / β) - w j ∧
        (-(α / β) * t j - γ / β) - w j ≤ δ0 := by
      intro j hj
      by_cases hβpos : 0 < β
      · have hne : ¬ (α * t j + β * w j + γ > 0 ∧ α * t j + β * (w j + δ0) + γ > 0) := by
          rintro ⟨ha, hb⟩; exact hj (propext ⟨fun _ => hb, fun _ => ha⟩)
        have hne2 : ¬ (α * t j + β * w j + γ ≤ 0 ∧ α * t j + β * (w j + δ0) + γ ≤ 0) := by
          rintro ⟨ha, hb⟩; exact hj (propext ⟨fun h => absurd h (not_lt.mpr ha), fun h => absurd h (not_lt.mpr hb)⟩)
        have hlo : α * t j + β * w j + γ ≤ 0 := by
          by_contra hgt; push Not at hgt
          exact hne ⟨hgt, by nlinarith⟩
        have hhi : 0 < α * t j + β * (w j + δ0) + γ := by
          by_contra hle; push Not at hle
          exact hne2 ⟨hlo, hle⟩
        constructor
        · rw [sub_nonneg]
          have h1' : β * w j ≤ -(α * t j + γ) := by linarith
          have h2' := (le_div_iff₀' hβpos).mpr h1'
          have : -(α * t j + γ) / β = -(α / β) * t j - γ / β := by field_simp; ring
          linarith
        · have h1' : -(α * t j + γ) < β * (w j + δ0) := by linarith
          have h2' := (div_lt_iff₀' hβpos).mpr h1'
          have : -(α * t j + γ) / β = -(α / β) * t j - γ / β := by field_simp; ring
          linarith
      · have hβneg : β < 0 := lt_of_le_of_ne (not_lt.mp hβpos) hβ
        have hne : ¬ (α * t j + β * w j + γ > 0 ∧ α * t j + β * (w j + δ0) + γ > 0) := by
          rintro ⟨ha, hb⟩; exact hj (propext ⟨fun _ => hb, fun _ => ha⟩)
        have hne2 : ¬ (α * t j + β * w j + γ ≤ 0 ∧ α * t j + β * (w j + δ0) + γ ≤ 0) := by
          rintro ⟨ha, hb⟩; exact hj (propext ⟨fun h => absurd h (not_lt.mpr ha), fun h => absurd h (not_lt.mpr hb)⟩)
        have hhi : α * t j + β * (w j + δ0) + γ ≤ 0 := by
          by_contra hgt; push Not at hgt
          exact hne ⟨by nlinarith, hgt⟩
        have hlo : 0 < α * t j + β * w j + γ := by
          by_contra hle; push Not at hle
          exact hne2 ⟨hle, hhi⟩
        have hpos : 0 < -β := by linarith
        constructor
        · rw [sub_nonneg]
          have h1' : (-β) * w j < α * t j + γ := by linarith
          have h2' := (lt_div_iff₀' hpos).mpr h1'
          have : (α * t j + γ) / (-β) = -(α / β) * t j - γ / β := by field_simp; ring
          linarith
        · have h1' : α * t j + γ ≤ (-β) * (w j + δ0) := by linarith
          have h2' := (div_le_iff₀' hpos).mpr h1'
          have : (α * t j + γ) / (-β) = -(α / β) * t j - γ / β := by field_simp; ring
          linarith
    -- Completing the square: `s0 = -(5/2) (α/β)`. Any two distinct separated
    -- indices on the same side of `s0` violate the quadratic strip width `δ0`.
    set s0 : ℝ := -(5 / 2 : ℝ) * (α / β)
    have hside : ∀ a b : Fin J, sep a → sep b → a ≠ b →
        ¬ ((s0 ≤ t a ∧ s0 ≤ t b) ∨ (t a ≤ s0 ∧ t b ≤ s0)) := by
      intro a b ha hb hab hsame
      have hsa := hstrip a ha
      have hsb := hstrip b hb
      have hdiff : |(1 / 5 : ℝ) * (t a - s0) ^ 2 - (1 / 5 : ℝ) * (t b - s0) ^ 2| ≤ δ0 := by
        have hident : (1 / 5 : ℝ) * (t a - s0) ^ 2 - (1 / 5 : ℝ) * (t b - s0) ^ 2 =
            ((-(α / β) * t b - γ / β) - w b) - ((-(α / β) * t a - γ / β) - w a) := by
          dsimp only [w, s0]; ring
        rw [hident, abs_le]
        constructor <;> linarith
      have hgap : 4 * Real.sqrt δ0 ≤ |t a - t b| := by
        have hne : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
        have h1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonpos (by linarith)]; linarith
          · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        have heq : t a - t b = ((a : ℝ) - (b : ℝ)) * (4 * Real.sqrt δ0) := by
          dsimp only [t]; ring
        have h4s : 0 ≤ 4 * Real.sqrt δ0 := by positivity
        rw [heq, abs_mul, abs_of_nonneg h4s]
        nlinarith [Real.sqrt_nonneg δ0]
      have hsq : 16 * δ0 ≤ |t a - t b| ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * Real.sqrt δ0) hgap 2
        have hsq' : (4 * Real.sqrt δ0) ^ 2 = 16 * δ0 := by
          rw [mul_pow, Real.sq_sqrt hδ.le]; ring
        linarith
      have hprod : |t a - t b| ^ 2 ≤ |(t a - s0) ^ 2 - (t b - s0) ^ 2| := by
        have hfac : (t a - s0) ^ 2 - (t b - s0) ^ 2 = (t a - t b) * ((t a - s0) + (t b - s0)) := by
          ring
        rw [hfac, abs_mul, sq]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rcases hsame with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [abs_of_nonneg (by linarith : 0 ≤ (t a - s0) + (t b - s0))]
          rw [abs_le]; constructor <;> linarith
        · rw [abs_of_nonpos (by linarith : (t a - s0) + (t b - s0) ≤ 0)]
          rw [abs_le]; constructor <;> linarith
      have hscaled : (1 / 5 : ℝ) * (16 * δ0) ≤
          |(1 / 5 : ℝ) * (t a - s0) ^ 2 - (1 / 5 : ℝ) * (t b - s0) ^ 2| := by
        rw [show (1 / 5 : ℝ) * (t a - s0) ^ 2 - (1 / 5 : ℝ) * (t b - s0) ^ 2 =
            (1 / 5 : ℝ) * ((t a - s0) ^ 2 - (t b - s0) ^ 2) by ring,
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)]
        nlinarith
      linarith
    -- By pigeonhole among 3 points and 2 sides (`≤ s0` vs `≥ s0`), two share a side.
    by_contra hne
    push Not at hne
    rcases hne with ⟨h12, h13, h23⟩
    rcases le_total s0 (t j₁) with hj1 | hj1 <;>
    rcases le_total s0 (t j₂) with hj2 | hj2 <;>
    rcases le_total s0 (t j₃) with hj3 | hj3
    · exact hside j₁ j₂ h1 h2 h12 (Or.inl ⟨hj1, hj2⟩)
    · exact hside j₁ j₂ h1 h2 h12 (Or.inl ⟨hj1, hj2⟩)
    · exact hside j₁ j₃ h1 h3 h13 (Or.inl ⟨hj1, hj3⟩)
    · exact hside j₂ j₃ h2 h3 h23 (Or.inr ⟨hj2, hj3⟩)
    · exact hside j₂ j₃ h2 h3 h23 (Or.inl ⟨hj2, hj3⟩)
    · exact hside j₁ j₃ h1 h3 h13 (Or.inr ⟨hj1, hj3⟩)
    · exact hside j₁ j₂ h1 h2 h12 (Or.inr ⟨hj1, hj2⟩)
    · exact hside j₁ j₂ h1 h2 h12 (Or.inr ⟨hj1, hj2⟩)

/-- Binary decision tree over `J` pairs of models `(M_j^(0), M_j^(1))`, where
each internal node asks a binary query returning `(ans_0 j, ans_1 j)` that
separates at most `2` pairs. -/
inductive PairTree (J : ℕ) : ℕ → Type
  | leaf : PairTree J 0
  | branch {N : ℕ} (q : Fin J → Bool × Bool)
      (hsep : (Finset.univ.filter fun j => (q j).1 ≠ (q j).2).card ≤ 2)
      (left right : PairTree J N) : PairTree J (N + 1)

/-- Whether pair `j` has its two models routed to distinct leaves by tree `T`. -/
def PairTree.separates {J : ℕ} : ∀ {N : ℕ}, PairTree J N → Fin J → Bool
  | 0, .leaf, _ => false
  | _ + 1, .branch q _ l r, j =>
    if (q j).1 != (q j).2 then true
    else if (q j).1 then r.separates j else l.separates j

/-- A depth-`N` decision tree whose internal nodes each separate at most `2`
pairs separates at most `2 * (2^N - 1)` pairs in total. -/
theorem pairTree_separates_card_le {J N : ℕ} (T : PairTree J N) :
    (Finset.univ.filter fun j => T.separates j = true).card ≤ 2 * (2 ^ N - 1) := by
  induction T with
  | leaf => simp [PairTree.separates]
  | @branch N q hsep l r ihl ihr =>
    have hsub : (Finset.univ.filter fun j => (PairTree.branch q hsep l r).separates j = true) ⊆
        (Finset.univ.filter fun j => (q j).1 ≠ (q j).2) ∪
        ((Finset.univ.filter fun j => l.separates j = true) ∪
         (Finset.univ.filter fun j => r.separates j = true)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PairTree.separates] at hj
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hq : (q j).1 = (q j).2
      · right
        simp [hq] at hj
        by_cases hq2 : (q j).2 = true
        · right; simpa [hq2] using hj
        · left; simpa [hq2] using hj
      · left; exact hq
    have hcard := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le
      (Finset.univ.filter fun j => (q j).1 ≠ (q j).2)
      ((Finset.univ.filter fun j => l.separates j = true) ∪
       (Finset.univ.filter fun j => r.separates j = true))
    have hu2 := Finset.card_union_le
      (Finset.univ.filter fun j => l.separates j = true)
      (Finset.univ.filter fun j => r.separates j = true)
    have hpow : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have hpow2 : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- **Theorem 4(a) decision-tree lower bound**: if a depth-`N` decision tree
separates at least half of the `J` pairs (as required for expected error `≤ 1/4`
on the uniform prior over the `2J` models), then `J ≤ 4 * (2^N - 1)`. -/
theorem threshold_tree_lower {J N : ℕ} (T : PairTree J N)
    (herr : J ≤ 2 * (Finset.univ.filter fun j => T.separates j = true).card) :
    J ≤ 4 * (2 ^ N - 1) := by
  have h := pairTree_separates_card_le T
  omega

/-- 2-variable Proposition 0: `g(1,1) = 1`, else `-1` makes `Δ_M(σ)` identically
independent of `b₀ = P(Y=1 | X=0)` on `X → Y`, while edge-bearing models in
`M(s, λ)` exist iff `λ ∈ (0, 1/3]`. -/
def g2 (x y : Bool) : ℝ := if x && y then 1 else -1

def Delta2 (a b0 b1 : ℝ) (fX fY : LocalMap) : ℝ :=
  ∑ x : Bool, ∑ y : Bool,
    (if x then fX.probOne a else 1 - fX.probOne a) *
    (if y then fY.probOne (if x then b1 else b0) else 1 - fY.probOne (if x then b1 else b0)) *
    g2 x y

theorem twoVar_delta_indep_b0 (a b0 b0' b1 : ℝ) (fX fY : LocalMap) :
    Delta2 a b0 b1 fX fY = Delta2 a b0' b1 fX fY := by
  simp [Delta2, g2]
  ring

theorem margin_edge_vacuous {lam : ℝ} (h1 : 1 / 3 < lam) :
    ¬ ∃ b0 b1 : ℝ, b0 ∈ Set.Icc lam (1 - lam) ∧ b1 ∈ Set.Icc lam (1 - lam) ∧
      lam ≤ |b1 - b0| := by
  rintro ⟨b0, b1, ⟨hb00, hb01⟩, ⟨hb10, hb11⟩, hge⟩
  have hle : |b1 - b0| ≤ 1 - 2 * lam := by rw [abs_le]; constructor <;> linarith
  linarith

/-! ## Pillar 5: Depth-`m` chain dichotomy (Theorem 6) -/

/-- `n` steps of the binary chain recursion `q_j = a_j + (b_j - a_j) q_{j+1}`. -/
def chainQ (coef : ℕ → ℝ × ℝ) : ℕ → ℝ → ℝ
  | 0, p => p
  | k + 1, p => (coef k).1 + ((coef k).2 - (coef k).1) * chainQ coef k p

def chainDelta (coef : ℕ → ℝ × ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  2 * chainQ coef n p - 1

theorem chainQ_lipschitz (coef : ℕ → ℝ × ℝ) (n : ℕ) (p p' : ℝ) :
    |chainQ coef n p - chainQ coef n p'| =
      (∏ i ∈ Finset.range n, |(coef i).2 - (coef i).1|) * |p - p'| := by
  induction n with
  | zero => simp [chainQ]
  | succ k ih =>
    have hstep : chainQ coef (k + 1) p - chainQ coef (k + 1) p' =
        ((coef k).2 - (coef k).1) * (chainQ coef k p - chainQ coef k p') := by
      simp only [chainQ]; ring
    rw [hstep, abs_mul, ih, Finset.prod_range_succ]
    ring

theorem chainDelta_lipschitz (coef : ℕ → ℝ × ℝ) (n : ℕ) (lam : ℝ)
    (hcoef : ∀ i < n, |(coef i).2 - (coef i).1| ≤ 2 * lam) (p p' : ℝ) :
    |chainDelta coef n p - chainDelta coef n p'| ≤ 2 * (2 * lam) ^ n * |p - p'| := by
  have hprod : (∏ i ∈ Finset.range n, |(coef i).2 - (coef i).1|) ≤ (2 * lam) ^ n := by
    have step : (∏ i ∈ Finset.range n, |(coef i).2 - (coef i).1|) ≤
        ∏ _i ∈ Finset.range n, (2 * lam) :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        (fun i hi => hcoef i (Finset.mem_range.mp hi))
    rwa [Finset.prod_const, Finset.card_range] at step
  have heq : chainDelta coef n p - chainDelta coef n p' =
      2 * (chainQ coef n p - chainQ coef n p') := by
    simp only [chainDelta]; ring
  rw [heq, abs_mul, show |(2 : ℝ)| = 2 by norm_num, chainQ_lipschitz]
  nlinarith [abs_nonneg (p - p')]

/-- **Theorem 6(a)**: exponential stability blow-up `1 ≤ 2 L (2λ)^n` on the
depth-`(n+1)` chain. -/
theorem chain_forces_large_L (coef : ℕ → ℝ × ℝ) (n : ℕ) (lam p0 p1 L δ0 : ℝ)
    (hlam : 0 < lam) (hp : p0 < p1)
    (hcoef : ∀ i < n, |(coef i).2 - (coef i).1| ≤ 2 * lam)
    (hδ0 : 2 * (2 * lam) ^ n * (p1 - p0) ≤ δ0)
    (hrec : ∀ δ ∈ Set.Icc (0 : ℝ) δ0,
      |chainDelta coef n p0 - chainDelta coef n p1| ≤ δ → |p0 - p1| ≤ L * δ) :
    1 ≤ 2 * L * (2 * lam) ^ n := by
  have habs : |p0 - p1| = p1 - p0 := by
    rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have hLip := chainDelta_lipschitz coef n lam hcoef p0 p1
  rw [habs] at hLip
  have hδnn : (0 : ℝ) ≤ 2 * (2 * lam) ^ n * (p1 - p0) := by positivity
  have hkey := hrec _ ⟨hδnn, hδ0⟩ hLip
  rw [habs] at hkey
  have hmul : 1 * (p1 - p0) ≤ (2 * L * (2 * lam) ^ n) * (p1 - p0) := by
    have : L * (2 * (2 * lam) ^ n * (p1 - p0)) = (2 * L * (2 * lam) ^ n) * (p1 - p0) := by ring
    linarith
  exact le_of_mul_le_mul_right hmul (by linarith)

/-- **Theorem 6(b) Stage A tie-freeness**: with `η = (1/4) λ_Q^(k+1)` and
`0 < λ_Q ≤ λ < 1/2`, the pair of queries `μ_S^+` and `μ_S^-` is strictly
tie-free in all three cases (`v_{k+1} ∉ S`, `c₁ > 0`, `c₁ < 0`) and cleanly
decides membership and sign. -/
theorem stageA_tie_free {lam lamQ c1 : ℝ} {k : ℕ}
    (hlamQ : 0 < lamQ) (hle : lamQ ≤ lam) (hlam : lam < 1 / 2) :
    let η := (1 / 4 : ℝ) * lamQ ^ (k + 1)
    (0 < η ∧ η < 1) ∧
    (0 < η ∧ -η < 0) ∧
    (2 * lam ^ (k + 1) ≤ c1 → 0 < (1 - η) * (c1 / 2) + η ∧ 0 < (1 - η) * (c1 / 2) - η) ∧
    (c1 ≤ -(2 * lam ^ (k + 1)) → (1 - η) * (c1 / 2) + η < 0 ∧ (1 - η) * (c1 / 2) - η < 0) := by
  intro η
  have hlamPos : 0 < lam := by linarith
  have hpowPos : 0 < lam ^ (k + 1) := pow_pos hlamPos _
  have hpowQ : 0 < lamQ ^ (k + 1) := pow_pos hlamQ _
  have hpowL : lamQ ^ (k + 1) ≤ lam ^ (k + 1) := pow_le_pow_left₀ hlamQ.le hle _
  have hpowLt : lam ^ (k + 1) < 1 / 2 := by
    have h1 : lam ^ (k + 1) ≤ lam ^ 1 := pow_le_pow_of_le_one hlamPos.le (by linarith) (by omega)
    rw [pow_one] at h1
    exact lt_of_le_of_lt h1 hlam
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 8 := by dsimp only [η]; linarith
  have hgap : η < (1 - η) * lam ^ (k + 1) := by
    have h1 : (1 / 4 : ℝ) * lam ^ (k + 1) < (1 - η) * lam ^ (k + 1) := by
      have : (1 / 4 : ℝ) < 1 - η := by linarith
      exact mul_lt_mul_of_pos_right this hpowPos
    have h2 : η ≤ (1 / 4 : ℝ) * lam ^ (k + 1) := by dsimp only [η]; nlinarith
    linarith
  refine ⟨⟨hη0, by linarith⟩, ⟨hη0, by linarith⟩, ?_, ?_⟩
  · intro hc
    have hmul : (1 - η) * lam ^ (k + 1) ≤ (1 - η) * (c1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · intro hc
    have hmul : (1 - η) * (c1 / 2) ≤ -(1 - η) * lam ^ (k + 1) := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- **Theorem 6(b) Stage B exact denominator cancellation (balanced utility)**:
the 3-profile differential mixture cancels `c₀` and isolates `(1/2) c₁ (p - τ)`
identically, independent of chain depth and edge-strength product `|c₁|`. -/
theorem stageB_diff_cancellation (c0 c1 p τ : ℝ) :
    (1 / 2 : ℝ) * (c0 + c1 * p) + ((1 - τ) / 2) * (-c0) + (τ / 2) * (-(c0 + c1)) =
      (1 / 2 : ℝ) * c1 * (p - τ) := by
  ring

/-- **Theorem 6(b) Stage B exact cancellation for general unbalanced utility
`g0 < 0 < g1`**: mixing the 3-profile core (whose value is `s_g/2 + c₁(p - τ)/2`
where `s_g = g0 + g1`) with weight `β = s_g / (s_g - 2 g0)` against `do(C₀ = 0)`
(when `s_g ≥ 0`) cancels `s_g / 2` identically. -/
theorem stageB_unbalanced_cancellation_nonneg {g0 g1 c0 c1 p τ : ℝ}
    (hg0 : g0 < 0) (hs : 0 ≤ g0 + g1) :
    let s := g0 + g1
    let β := s / (s - 2 * g0)
    (0 ≤ β ∧ β < 1) ∧
    (1 - β) * ((1 / 2 : ℝ) * (c0 + c1 * p) + ((1 - τ) / 2) * (s - c0) +
        (τ / 2) * (s - (c0 + c1))) + β * g0 =
      (1 - β) * ((1 / 2 : ℝ) * c1 * (p - τ)) := by
  intro s β
  have hden : 0 < s - 2 * g0 := by linarith
  have hden_ne : s - 2 * g0 ≠ 0 := hden.ne'
  refine ⟨⟨div_nonneg hs hden.le, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  dsimp only [β]
  field_simp [hden_ne]
  ring

theorem stageB_unbalanced_cancellation_neg {g0 g1 c0 c1 p τ : ℝ}
    (hg1 : 0 < g1) (hs : g0 + g1 < 0) :
    let s := g0 + g1
    let β := (-s) / ((-s) + 2 * g1)
    (0 < β ∧ β < 1) ∧
    (1 - β) * ((1 / 2 : ℝ) * (c0 + c1 * p) + ((1 - τ) / 2) * (s - c0) +
        (τ / 2) * (s - (c0 + c1))) + β * g1 =
      (1 - β) * ((1 / 2 : ℝ) * c1 * (p - τ)) := by
  intro s β
  have hden : 0 < (-s) + 2 * g1 := by linarith
  have hden_ne : (-s) + 2 * g1 ≠ 0 := hden.ne'
  refine ⟨⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  dsimp only [β]
  field_simp [hden_ne]
  ring

#print axioms scoreCoord_sign_nonneg
#print axioms scoreCoord_sign_neg
#print axioms scoreCoord_bilipschitz
#print axioms ordered_address_block
#print axioms ordered_address_disjoint
#print axioms address_query_bound
#print axioms grid_bins_per_small_ball
#print axioms phase1_union_bound
#print axioms dag_edge_count_le
#print axioms eta_le1_le_two_eta1
#print axioms mask_branch_A2
#print axioms mask_branch_B2
#print axioms mask_telescope_sum
#print axioms jensen_rpow_sum
#print axioms adaptive_shannon_lower
#print axioms one_d_nonadapt_lower
#print axioms binomial_prefix_le_exp_pow
#print axioms threeVar_margins
#print axioms threeVar_deltaG0_formula
#print axioms threeVar_deltaG1_eq_G0
#print axioms threeVar_delta_affine
#print axioms parabola_affine_separates_le_two
#print axioms pairTree_separates_card_le
#print axioms threshold_tree_lower
#print axioms twoVar_delta_indep_b0
#print axioms margin_edge_vacuous
#print axioms chainDelta_lipschitz
#print axioms chain_forces_large_L
#print axioms stageA_tie_free
#print axioms stageB_diff_cancellation
#print axioms stageB_unbalanced_cancellation_nonneg
#print axioms stageB_unbalanced_cancellation_neg

end CausalExtraction
