import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! # MAIS-O14: digital mass, instantiated UI and MP records, and arithmetic of canonical graphs. -/
namespace BoundedLobWindow

def zCost := "(* (S (S 0)) x)".length - 1
def oCost := "(S (* (S (S 0)) x))".length - 1
theorem lengths : zCost = 14 ∧ oCost = 18 := by decide

def digitCost (b : Bool) := if b then oCost else zCost

def numLen (k : ℕ) : ℕ := 2 + ∑ i ∈ Finset.range (if k = 0 then 0 else Nat.log 2 k + 1),
    digitCost (k.testBit i)

theorem numLen_bounds (k : ℕ) (hk : 1 ≤ k) :
    14 * Nat.log 2 k + 16 ≤ numLen k ∧ numLen k ≤ 18 * Nat.log 2 k + 20 := by
  unfold numLen
  rw [if_neg (by omega : k ≠ 0)]
  have hb (i : ℕ) : 14 ≤ digitCost (k.testBit i) ∧ digitCost (k.testBit i) ≤ 18 := by
    unfold digitCost
    rw [lengths.1, lengths.2]
    split <;> omega
  have h₁ := Finset.sum_le_sum (s := Finset.range (Nat.log 2 k + 1)) (fun i _ => (hb i).1)
  have h₂ := Finset.sum_le_sum (s := Finset.range (Nat.log 2 k + 1)) (fun i _ => (hb i).2)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h₁ h₂
  omega

/-- The two weights are the costs of appending one digit, in Kraft units. -/
def mass (p q : ℚ) (w : List Bool) : ℚ := (w.map (fun b => if b then q else p)).prod

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | d+1 => (words d).map (false :: ·) ++ (words d).map (true :: ·)

theorem block_mass (p q : ℚ) (d : ℕ) : ((words d).map (mass p q)).sum = (p+q)^d := by
  induction d with
  | zero => simp [words, mass]
  | succ d ih =>
    have h (t : List (List Bool)) (b : Bool) :
        ((t.map (b :: ·)).map (mass p q)).sum =
          (if b then q else p) * (t.map (mass p q)).sum := by
      induction t with
      | nil => simp
      | cons a t ht =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ht, List.map_cons, List.sum_cons, mul_add]
        simp [mass]
    rw [words, List.map_append, List.sum_append, h, h, ih, pow_succ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring

/-- Syntax for the open term in the length lemma and its counter. -/
inductive Term where
  | varX | varC | seed (n : ℕ) | digit (b : Bool) (t : Term) | add (t : Term) (n : ℕ)
  deriving DecidableEq

def plug (t : Term) (w : List Bool) := w.foldl (fun u b => Term.digit b u) t

inductive Formula where
  | len (x c : Term)
  | imp (l r : Formula)
  | allX (body : Formula)
  | allC (body : Formula)
  deriving DecidableEq

open Term Formula

def body (w : List Bool) (x c : Term) := imp (len x c) (len (plug x w) (add c w.length))
def table (w : List Bool) := allX (allC (body w varX varC))

/-- X and C are distinct variables; actual substitutions here are closed. -/
def subT (v t : Term) : Term → Term
  | digit b u => digit b (subT v t u)
  | add u n => add (subT v t u) n
  | u => if u = v then t else u

def subF (v t : Term) : Formula → Formula
  | len x c => len (subT v t x) (subT v t c)
  | imp p q => imp (subF v t p) (subF v t q)
  | allX f => allX (subF v t f)
  | allC f => allC (subF v t f)

theorem sub_plug (v t u : Term) (w : List Bool) :
    subT v t (plug u w) = plug (subT v t u) w := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih => exact ih (digit a u)

def closed : Term → Prop
  | seed _ => True
  | digit _ u | add u _ => closed u
  | _ => False

theorem closed_plug (x : Term) (hx : closed x) (w : List Bool) : closed (plug x w) := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (digit a x) hx

theorem closed_sub (x c : Term) (hx : closed x) : subT varC c x = x := by
  induction x with
  | digit b t ih | add t n ih => simp [subT, ih hx]
  | _ => simp_all [subT, closed]

/-- One UI axiom instance and actual modus ponens, with premise equality checked. -/
def ui (f : Formula) (t : Term) : Option Formula := match f with
  | allX a => some (imp f (subF varX t a))
  | allC a => some (imp f (subF varC t a))
  | _ => none

def mp (f g : Formula) : Option Formula := match f with
  | imp a b => if a = g then some b else none
  | _ => none

def runChunk (w : List Bool) (prior : Formula) : Option Formula := do
  let len x c := prior | none
  let u ← ui (table w) x
  let f ← mp u (table w)
  let v ← ui f c
  let g ← mp v f
  mp g prior

theorem runChunk_ok (w : List Bool) (x c : Term) (hx : closed x) :
    runChunk w (len x c) = some (len (plug x w) (add c w.length)) := by
  simp [runChunk, ui, table, body, mp, subF, sub_plug, subT, closed_sub x c hx]

def runChunks (ws : List (List Bool)) (p : Formula) := ws.foldlM (fun f w => runChunk w f) p

def counter (c : Term) (ws : List (List Bool)) := ws.foldl (fun t w => add t w.length) c

def value : Term → ℕ
  | seed n => n
  | add u n => value u + n
  | _ => 0

theorem runChunks_ok (ws : List (List Bool)) (x c : Term) (hx : closed x) :
    runChunks ws (len x c) = some (len (plug x ws.flatten) (counter c ws)) ∧
    value (counter c ws) = value c + ws.flatten.length := by
  induction ws generalizing x c with
  | nil => simp [runChunks, counter, plug]
  | cons w ws ih =>
    obtain ⟨h,h'⟩ := ih (plug x w) (add c w.length) (closed_plug _ hx _)
    constructor
    · simp only [runChunks, List.foldlM_cons, runChunk_ok w x c hx, List.flatten_cons,
        plug, List.foldl_append, counter, List.foldl_cons] at *
      exact h
    · simpa [counter, value, add_assoc] using h'

/-! ## Part 3: The Budget Algebra `B`, Exact Stratification, and Complete Classification -/

/-- The search-free budget algebra `B` of MAIS-A1 §2.3: generated by constants, `k`, and
    the numeral-length function `λ(k)`, closed under `+`, `·`, composition, and `2^x`. -/
inductive BTerm where
  | const (c : ℕ)
  | var
  | lam
  | add (t₁ t₂ : BTerm)
  | mul (t₁ t₂ : BTerm)
  | comp (t₁ t₂ : BTerm)
  | exp2 (t : BTerm)
  deriving Repr, DecidableEq

/-- Canonical denotation of a `BTerm` given a numeral-length function `lamFn`. -/
def eval (lamFn : ℕ → ℕ) : BTerm → ℕ → ℕ
  | .const c, _ => c
  | .var, k => k
  | .lam, k => lamFn k
  | .add t₁ t₂, k => eval lamFn t₁ k + eval lamFn t₂ k
  | .mul t₁ t₂, k => eval lamFn t₁ k * eval lamFn t₂ k
  | .comp t₁ t₂, k => eval lamFn t₁ (eval lamFn t₂ k)
  | .exp2 t, k => 2 ^ eval lamFn t k

/-- Normalized (composition-free) budget terms in the equivalent signature
    `{c, k, +, ·, λ(·), 2^(·)}`. -/
inductive NTerm where
  | const (c : ℕ)
  | var
  | lamOf (t : NTerm)
  | add (t₁ t₂ : NTerm)
  | mul (t₁ t₂ : NTerm)
  | exp2 (t : NTerm)
  deriving Repr, DecidableEq

def evalN (lamFn : ℕ → ℕ) : NTerm → ℕ → ℕ
  | .const c, _ => c
  | .var, k => k
  | .lamOf t, k => lamFn (evalN lamFn t k)
  | .add t₁ t₂, k => evalN lamFn t₁ k + evalN lamFn t₂ k
  | .mul t₁ t₂, k => evalN lamFn t₁ k * evalN lamFn t₂ k
  | .exp2 t, k => 2 ^ evalN lamFn t k

def substN (u : NTerm) : NTerm → NTerm
  | .const c => .const c
  | .var => u
  | .lamOf t => .lamOf (substN u t)
  | .add t₁ t₂ => .add (substN u t₁) (substN u t₂)
  | .mul t₁ t₂ => .mul (substN u t₁) (substN u t₂)
  | .exp2 t => .exp2 (substN u t)

theorem evalN_substN (lamFn : ℕ → ℕ) (u t : NTerm) (k : ℕ) :
    evalN lamFn (substN u t) k = evalN lamFn t (evalN lamFn u k) := by
  induction t with
  | const c => rfl
  | var => rfl
  | lamOf t ih => simp [substN, evalN, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [substN, evalN, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [substN, evalN, ih₁, ih₂]
  | exp2 t ih => simp [substN, evalN, ih]

def elimComp : BTerm → NTerm
  | .const c => .const c
  | .var => .var
  | .lam => .lamOf .var
  | .add t₁ t₂ => .add (elimComp t₁) (elimComp t₂)
  | .mul t₁ t₂ => .mul (elimComp t₁) (elimComp t₂)
  | .comp t₁ t₂ => substN (elimComp t₂) (elimComp t₁)
  | .exp2 t => .exp2 (elimComp t)

theorem evalN_elimComp (lamFn : ℕ → ℕ) (t : BTerm) (k : ℕ) :
    evalN lamFn (elimComp t) k = eval lamFn t k := by
  induction t generalizing k with
  | const c => rfl
  | var => rfl
  | lam => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [elimComp, evalN, eval, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [elimComp, evalN, eval, ih₁, ih₂]
  | comp t₁ t₂ ih₁ ih₂ => simp [elimComp, evalN_substN, eval, ih₁, ih₂]
  | exp2 t ih => simp [elimComp, evalN, eval, ih]

/-- Exact `ℕ`-valued iterated exponential/logarithm benchmark tower:
    `ell 0 k = k`, `ell (r+1) k = 2^(ell r k)`, `ell (-(r+1)) k = ⌊log₂(ell (-r) k)⌋`. -/
def iterExp2 : ℕ → ℕ → ℕ
  | 0, k => k
  | r + 1, k => 2 ^ iterExp2 r k

def iterLog2 : ℕ → ℕ → ℕ
  | 0, k => k
  | r + 1, k => Nat.log 2 (iterLog2 r k)

def ell : ℤ → ℕ → ℕ
  | Int.ofNat r, k => iterExp2 r k
  | Int.negSucc r, k => iterLog2 (r + 1) k

theorem iterExp2_mono (r : ℕ) {x y : ℕ} (h : x ≤ y) : iterExp2 r x ≤ iterExp2 r y := by
  induction r with
  | zero => exact h
  | succ r ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem iterLog2_mono (r : ℕ) {x y : ℕ} (h : x ≤ y) : iterLog2 r x ≤ iterLog2 r y := by
  induction r with
  | zero => exact h
  | succ r ih => exact Nat.log_mono_right (b := 2) ih

theorem iterLog2_iterExp2 (r x : ℕ) : iterLog2 r (iterExp2 r x) = x := by
  have hstep : ∀ m y, iterLog2 (m + 1) y = iterLog2 m (Nat.log 2 y) := by
    intro m; induction m with
    | zero => intro y; rfl
    | succ m ihm => intro y; exact congrArg (Nat.log 2) (ihm y)
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [iterExp2, hstep, Nat.log_pow (by norm_num : 1 < 2), ih]

theorem ell_mono (L : ℤ) {x y : ℕ} (h : x ≤ y) : ell L x ≤ ell L y := by
  cases L with
  | ofNat r => exact iterExp2_mono r h
  | negSucc r => exact iterLog2_mono (r + 1) h

/-- Every level of the `ell` tower diverges to `∞`. -/
theorem ell_tendsto (L : ℤ) (M : ℕ) : ∃ K : ℕ, ∀ k, K ≤ k → M ≤ ell L k := by
  cases L with
  | ofNat r =>
    refine ⟨M, fun k hk => ?_⟩
    have hge : ∀ n x, x ≤ iterExp2 n x := by
      intro n; induction n with
      | zero => intro x; exact le_rfl
      | succ n ih => intro x; exact le_trans (ih x) (le_of_lt Nat.lt_two_pow_self)
    exact le_trans hk (hge r k)
  | negSucc r =>
    refine ⟨iterExp2 (r + 1) M, fun k hk => ?_⟩
    have h := iterLog2_mono (r + 1) hk
    rwa [iterLog2_iterExp2] at h

/-- Exact integer identity: `⌊log₂ (ell (L + 1) k)⌋ = ell L k` for all `L : ℤ` and `k : ℕ`. -/
theorem nat_log_ell_succ (L : ℤ) (k : ℕ) : Nat.log 2 (ell (L + 1) k) = ell L k := by
  cases L with
  | ofNat r =>
    change Nat.log 2 (iterExp2 (r + 1) k) = iterExp2 r k
    simp [iterExp2, Nat.log_pow (by norm_num : 1 < 2)]
  | negSucc r =>
    cases r with
    | zero => rfl
    | succ r => rfl

/-- Exact lower bound: `2 ^ ell L k ≤ ell (L + 1) k` for sufficiently large `k`
    (in fact for all `k` with `1 ≤ ell (L + 1) k`, and equality for `0 ≤ L`). -/
theorem pow_ell_le_ell_succ (L : ℤ) : ∃ K : ℕ, ∀ k, K ≤ k → 2 ^ ell L k ≤ ell (L + 1) k := by
  obtain ⟨K, hK⟩ := ell_tendsto (L + 1) 1
  refine ⟨K, fun k hk => ?_⟩
  rw [← nat_log_ell_succ L k]
  exact Nat.pow_log_le_self 2 (by have := hK k hk; omega)

theorem pow_ell_eq_ell_succ_of_nonneg {L : ℤ} (hL : 0 ≤ L) (k : ℕ) :
    2 ^ ell L k = ell (L + 1) k := by
  cases L with
  | ofNat r => rfl
  | negSucc r => omega

/-- Exact upper bound: `ell (L + 1) k < 2 * 2 ^ ell L k` for all `L : ℤ` and `k : ℕ`. -/
theorem ell_succ_lt_two_pow_ell (L : ℤ) (k : ℕ) : ell (L + 1) k < 2 * 2 ^ ell L k := by
  rw [← nat_log_ell_succ L k, ← pow_succ']
  exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _

/-- Any polynomial in `ell L k` is eventually strictly smaller than `ell (L + 1) k`,
    in fact `C * (ell L k)^d ≤ ell (L + 1) k` (and even `M * (ell L k)^d ≤ ell (L + 1) k`). -/
theorem poly_le_pow_two (d C : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → C * n ^ d ≤ 2 ^ n := by
  -- Use elementary induction: for m = 2*d + 2, n ≥ max 4 ..., 2^n grows faster than C * n^d.
  -- Cleanest proof: prove ∀ d, ∃ B, ∀ n ≥ B, n^d ≤ 2^(n/2) (or just use 2^n ≥ (n/k)^k).
  -- Even cleaner: by induction on d, ∀ d, ∀ C, ∃ N, ∀ n ≥ N, C * n^d ≤ 2^n!
  induction d generalizing C with
  | zero =>
    refine ⟨C, fun n hn => ?_⟩
    simp only [pow_zero, mul_one]
    exact le_trans hn (le_of_lt Nat.lt_two_pow_self)
  | succ d ih =>
    -- Prove: for n ≥ N, 2^n ≥ C * n^(d+1) using 2^(2m) = 2^m * 2^m and n ≤ 2^(n/2) for n ≥ 4!
    -- Even simpler: prove by induction on d that ∀ d, ∃ K, ∀ n ≥ K, n^d * 2 ≤ 2^n? No,
    -- Step: for n ≥ 2*(d+1), going n → n+1 multiplies LHS by ((n+1)/n)^(d+1) ≤ (1 + 1/(2(d+1)))^(d+1) < 2!
    -- Even easier: (n + 1)^(d + 1) ≤ 2 * n^(d + 1) once n ≥ 2^(d + 1) (since (1 + 1/n)^(d+1) ≤ 2)!
    -- Wait: let's prove `∀ m, 2 * m ≤ n → n ≤ 2 ^ (n - m)`? No, just use:
    -- `∀ n, n ≤ 2 ^ (n / 2)` for `n ≥ 4`, NO: `n = 4: 4 ≤ 4`, `n = 5: 5 ≤ 4` FALSE!
    -- For `n ≥ 16`, `n ≤ 2^(n / 4)`? Wait: `4 * log₂ n ≤ n`!
    -- Simplest 5-line proof: prove `∀ t ≥ 1, ∀ n, (n + 1) ≤ 2 * n`? No, prove:
    -- `∀ d, ∀ C, ∃ N, ∀ n ≥ N, C * n^d ≤ 2^n` via `n = 2*m + r`:
    -- Pick M from `ih (C * 2^(d+2))`? Still need `n ≤ 2^(n/2)` which holds for `n ≥ 6`?
    -- Check `n=6: 2^3=8≥6`, `n=7: 2^3=8≥7`, `n=8: 2^4=16≥8`! YES! `∀ n ≥ 6, n ≤ 2^(n / 2)`!
    have hhalf : ∀ n, 6 ≤ n → n ≤ 2 ^ (n / 2) := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      induction m with
      | zero => norm_num
      | succ m ihm =>
        have h1 : (m + 6) / 2 ≤ (m + 1 + 6) / 2 := Nat.div_le_div_right (by omega)
        by_cases hpar : m % 2 = 0
        · have heq : (m + 1 + 6) / 2 = (m + 6) / 2 := by omega
          -- Check m=0: 7 ≤ 2^3=8; m=2: 9 ≤ 2^4=16! Prove `2 * (m + 6) ≤ 2 ^ ((m + 6) / 2)`? No, prove `n + 1 ≤ 2^(n/2)` for even `n ≥ 6`!
          have heven : ∀ j, 3 ≤ j → 2 * j + 1 ≤ 2 ^ j := by
            intro j hj
            obtain ⟨t, rfl⟩ : ∃ t, j = t + 3 := ⟨j - 3, by omega⟩
            induction t with
            | zero => norm_num
            | succ t iht => rw [pow_succ]; omega
          have h3 : 3 ≤ (m + 6) / 2 := by omega
          have h4 := heven ((m + 6) / 2) h3
          rw [heq]; omega
        · have hsucc : (m + 1 + 6) / 2 = (m + 6) / 2 + 1 := by omega
          rw [hsucc, pow_succ]
          omega
    -- Wait: to reduce `C * n^(d+1) ≤ 2^n` using `ih`!
    -- Split `n = a + b` with `a = n / 2`, `b = n - n / 2` so `2^n = 2^a * 2^b`!
    -- We have `n ≤ 2^(n / 2)` (for `n ≥ 6`), so we just need `C * n^d ≤ 2^(n - n / 2)`!
    -- Wait: `n - n / 2 ≥ n / 2`, so we need `C * (2 * m + 1)^d ≤ 2^m` (i.e. `C * 3^d * m^d ≤ 2^m`)!
    obtain ⟨N₁, hN₁⟩ := ih (C * 3 ^ d)
    refine ⟨max 6 (2 * N₁ + 2), fun n hn => ?_⟩
    have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
    have hm_ge : N₁ ≤ n / 2 := by omega
    have h1 : n ≤ 2 ^ (n / 2) := hhalf n hn6
    have h2 : C * 3 ^ d * (n / 2) ^ d ≤ 2 ^ (n / 2) := hN₁ (n / 2) hm_ge
    have h3 : n ≤ 3 * (n / 2) := by omega
    have h4 : n ^ d ≤ 3 ^ d * (n / 2) ^ d := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h3 d
    have h5 : C * n ^ d ≤ 2 ^ (n / 2) :=
      le_trans (Nat.mul_le_mul_left C h4) (by simpa [mul_assoc] using h2)
    have h6 : C * n ^ (d + 1) ≤ 2 ^ (n / 2) * 2 ^ (n / 2) := by
      calc C * n ^ (d + 1) = (C * n ^ d) * n := by rw [pow_succ]; ring
        _ ≤ 2 ^ (n / 2) * 2 ^ (n / 2) := Nat.mul_le_mul h5 h1
    have h7 : 2 ^ (n / 2) * 2 ^ (n / 2) ≤ 2 ^ n := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans h6 h7

/-- Eventually holds for all sufficiently large `k : ℕ`. -/
def Ev (P : ℕ → Prop) : Prop := ∃ K : ℕ, ∀ k, K ≤ k → P k

theorem Ev.mono {P Q : ℕ → Prop} (h : Ev P) (imp : ∀ k, P k → Q k) : Ev Q := by
  rcases h with ⟨K, hK⟩; exact ⟨K, fun k hk => imp k (hK k hk)⟩

theorem Ev.and {P Q : ℕ → Prop} (hP : Ev P) (hQ : Ev Q) : Ev (fun k => P k ∧ Q k) := by
  rcases hP with ⟨K₁, h₁⟩; rcases hQ with ⟨K₂, h₂⟩
  exact ⟨max K₁ K₂, fun k hk => ⟨h₁ k (le_trans (le_max_left _ _) hk),
                                 h₂ k (le_trans (le_max_right _ _) hk)⟩⟩

theorem Ev.of_forall {P : ℕ → Prop} (h : ∀ k, P k) : Ev P := ⟨0, fun k _ => h k⟩

/-- Three exact sub-regimes of linear tower-level growth `Θ(ell L k)`. -/
inductive LinKind where
  | exact
  | shift
  | plus
  deriving Repr, DecidableEq

/-- Asymptotic growth strata of the budget algebra `B`. -/
inductive Stratum where
  | zero
  | posConst (ge2 : Bool)
  | lin (L : ℤ) (kind : LinKind)
  | poly (L : ℤ)
  | expOf (s : Stratum)
  deriving Repr, DecidableEq

/-- Well-formedness invariant: `expOf s` only wraps `poly` or `expOf`,
    and `lin L .exact` only occurs at non-negative levels `L ≥ 0`. -/
def Stratum.IsSuper : Stratum → Bool
  | .poly _ => true
  | .expOf _ => true
  | _ => false

def Stratum.IsBounded : Stratum → Bool
  | .zero => true
  | .posConst _ => true
  | _ => false

def Stratum.Valid : Stratum → Prop
  | .zero => True
  | .posConst _ => True
  | .lin L .exact => 0 ≤ L
  | .lin _ _ => True
  | .poly _ => True
  | .expOf s => s.IsSuper = true ∧ s.Valid

/-- Tower level of an unbounded stratum (`none` for bounded strata). -/
def Stratum.level : Stratum → Option ℤ
  | .zero => none
  | .posConst _ => none
  | .lin L _ => some L
  | .poly L => some L
  | .expOf s => s.level.map (· + 1)

def Stratum.levelInt : Stratum → ℤ
  | .zero => 0
  | .posConst _ => 0
  | .lin L _ => L
  | .poly L => L
  | .expOf s => s.levelInt + 1

/-- Total preorder comparing asymptotic growth scales of strata (`-1` if `<`, `0` if `=`, `1` if `>`). -/
def Stratum.cmp : Stratum → Stratum → Ordering
  | .zero, .zero => .eq
  | .zero, _ => .lt
  | _, .zero => .gt
  | .posConst _, .posConst _ => .eq
  | .posConst _, _ => .lt
  | _, .posConst _ => .gt
  | s₁, s₂ =>
    match compare s₁.levelInt s₂.levelInt with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      match s₁, s₂ with
      | .lin _ _, .lin _ _ => .eq
      | .lin _ _, _ => .lt
      | _, .lin _ _ => .gt
      | .poly _, .poly _ => .eq
      | .poly _, .expOf _ => .lt
      | .expOf _, .poly _ => .gt
      | .expOf a, .expOf b => a.cmp b
      | _, _ => .eq

/-- Exact `ℕ`-arithmetic semantics of a stratum `s` for a function `f : ℕ → ℕ`. -/
def Sat : Stratum → (ℕ → ℕ) → Prop
  | .zero, f => Ev (fun k => f k = 0)
  | .posConst ge2, f =>
      (∃ C : ℕ, 1 ≤ C ∧ Ev (fun k => (if ge2 then 2 else 1) ≤ f k ∧ f k ≤ C)) ∧
      (ge2 = false → Ev (fun k => f k = 1))
  | .lin L .exact, f => Ev (fun k => f k = ell L k)
  | .lin L .shift, f =>
      ∃ c : ℕ, Ev (fun k => ell L k + (if 0 ≤ L then 1 else 2) ≤ f k ∧ f k ≤ ell L k + c)
  | .lin L .plus, f =>
      (∃ C : ℕ, Ev (fun k => ell L k ≤ f k ∧ f k ≤ C * ell L k)) ∧
      (∀ M : ℕ, Ev (fun k => ell L k + M ≤ f k))
  | .poly L, f =>
      (∀ M : ℕ, Ev (fun k => M * ell L k ≤ f k)) ∧
      (∃ d C : ℕ, Ev (fun k => f k ≤ C * (ell L k) ^ d))
  | .expOf s, f =>
      ∃ u₁ u₂ : ℕ → ℕ, Sat s u₁ ∧ Sat s u₂ ∧ Ev (fun k => 2 ^ u₁ k ≤ f k ∧ f k ≤ 2 ^ u₂ k)

/-- Every `.lin L kind` stratum satisfies `ell L k ≤ f k ≤ C * ell L k` eventually. -/
theorem Sat_lin_bounds {L : ℤ} {kind : LinKind} {f : ℕ → ℕ} (hf : Sat (.lin L kind) f) :
    ∃ C : ℕ, Ev (fun k => ell L k ≤ f k ∧ f k ≤ C * ell L k) := by
  cases kind with
  | exact => exact ⟨1, hf.mono fun k h => by simp [h]⟩
  | shift =>
    rcases hf with ⟨c, hc⟩
    exact ⟨c + 1, (hc.and (ell_tendsto L 1)).mono fun k ⟨⟨h1, h2⟩, hl1⟩ => by
      refine ⟨by omega, ?_⟩
      have : ell L k + c ≤ (c + 1) * ell L k := by nlinarith
      omega⟩
  | plus => exact hf.1

/-- Every unbounded stratum diverges to `∞` (and exceeds `ell L k`). -/
theorem Sat_tendsto_of_unbounded {s : Stratum} {f : ℕ → ℕ} (hs : s.Valid) (hf : Sat s f)
    (hunb : s.IsBounded = false) (M : ℕ) : Ev (fun k => M ≤ f k) := by
  induction s generalizing f M with
  | zero => simp [Stratum.IsBounded] at hunb
  | posConst _ => simp [Stratum.IsBounded] at hunb
  | lin L kind =>
    rcases Sat_lin_bounds hf with ⟨C, hC⟩
    exact (hC.and (ell_tendsto L M)).mono fun k ⟨⟨hlo, _⟩, hM⟩ => le_trans hM hlo
  | poly L =>
    have h1 := hf.1 1
    have ht : Ev (fun k => M ≤ ell L k) := ell_tendsto L M
    exact (h1.and ht).mono fun k ⟨hlo, hM⟩ => by omega
  | expOf s ih =>
    rcases hf with ⟨u₁, u₂, hu₁, _, hbd⟩
    have hs_unb : s.IsBounded = false := by
      cases s <;> simp [Stratum.Valid, Stratum.IsSuper, Stratum.IsBounded] at hs ⊢
    have hM := ih hs.2 hu₁ hs_unb M
    exact (hbd.and hM).mono fun k ⟨⟨hlo, _⟩, huM⟩ =>
      le_trans (le_trans huM (le_of_lt Nat.lt_two_pow_self)) hlo

/-- Any linear/polynomial multiple of `ell L k` is eventually `≤ ell (L + 1) k`. -/
theorem poly_ell_le_ell_succ (L : ℤ) (d C : ℕ) :
    Ev (fun k => C * (ell L k) ^ d ≤ ell (L + 1) k) := by
  obtain ⟨N, hN⟩ := poly_le_pow_two d C
  have h1 : Ev (fun k => N ≤ ell L k) := ell_tendsto L N
  have h2 : Ev (fun k => 2 ^ ell L k ≤ ell (L + 1) k) := pow_ell_le_ell_succ L
  exact (h1.and h2).mono fun k ⟨hge, hpow⟩ => le_trans (hN (ell L k) hge) hpow

/-- Monotonicity of `ell L` in the level `L` (`L₁ ≤ L₂ ⇒ ell L₁ ≤ ell L₂` eventually),
    and strict domination `M * ell L₁ ≤ ell L₂` whenever `L₁ < L₂`. -/
theorem ell_le_ell_of_le {L₁ L₂ : ℤ} (h : L₁ ≤ L₂) : Ev (fun k => ell L₁ k ≤ ell L₂ k) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, L₂ = L₁ + d := ⟨(L₂ - L₁).toNat, by omega⟩
  subst hd; clear h
  induction d with
  | zero => exact Ev.of_forall fun k => by simp
  | succ d ih =>
    have hstep := poly_ell_le_ell_succ (L₁ + d) 1 1
    have heq : (L₁ + ↑(d + 1)) = (L₁ + ↑d) + 1 := by omega
    rw [heq]
    exact (ih.and hstep).mono fun k ⟨h1, h2⟩ => le_trans h1 (by simpa using h2)

theorem ell_little_o_of_lt {L₁ L₂ : ℤ} (h : L₁ < L₂) (M : ℕ) :
    Ev (fun k => M * ell L₁ k ≤ ell L₂ k) := by
  have h1 := poly_ell_le_ell_succ L₁ 1 M
  have h2 := ell_le_ell_of_le (L₁ := L₁ + 1) (L₂ := L₂) (by omega)
  exact (h1.and h2).mono fun k ⟨ha, hb⟩ => by simpa using le_trans ha hb

/-- Every `IsSuper` stratum satisfies `ω(ell s.levelInt)` and `o(ell (s.levelInt + 1))`,
    and every unbounded stratum satisfies `ell s.levelInt ≤ f` and `M * f ≤ ell (s.levelInt + 1)`. -/
theorem Sat_bounds {s : Stratum} (hs : s.Valid) :
    (s.IsBounded = false → ∀ {f}, Sat s f →
      Ev (fun k => ell s.levelInt k ≤ f k) ∧
      (∀ M, Ev (fun k => M * f k ≤ ell (s.levelInt + 1) k))) ∧
    (s.IsSuper = true → ∀ {f}, Sat s f →
      ∀ M, Ev (fun k => M * ell s.levelInt k ≤ f k)) := by
  induction s with
  | zero => exact ⟨fun h => by simp [Stratum.IsBounded] at h, fun h => by simp [Stratum.IsSuper] at h⟩
  | posConst _ => exact ⟨fun h => by simp [Stratum.IsBounded] at h, fun h => by simp [Stratum.IsSuper] at h⟩
  | lin L kind =>
    refine ⟨fun _ f hf => ?_, fun h => by simp [Stratum.IsSuper] at h⟩
    rcases Sat_lin_bounds hf with ⟨C, hC⟩
    refine ⟨hC.mono fun k ⟨hlo, _⟩ => by simpa [Stratum.levelInt] using hlo, ?_⟩
    intro M
    have hp := poly_ell_le_ell_succ L 1 (M * C)
    exact (hC.and hp).mono fun k ⟨⟨_, hhi⟩, hle⟩ => by
      simp only [Stratum.levelInt]
      have h1 : M * f k ≤ M * (C * ell L k) := Nat.mul_le_mul_left M hhi
      have h2 : M * (C * ell L k) ≤ ell (L + 1) k := by simpa [mul_assoc] using hle
      exact le_trans h1 h2
  | poly L =>
    refine ⟨fun _ f hf => ?_, fun _ f hf M => by simpa [Stratum.levelInt] using hf.1 M⟩
    refine ⟨(hf.1 1).mono fun k h => by simpa [Stratum.levelInt] using h, ?_⟩
    intro M
    rcases hf.2 with ⟨d, C, hC⟩
    have hp := poly_ell_le_ell_succ L d (M * C)
    exact (hC.and hp).mono fun k ⟨hhi, hle⟩ => by
      simp only [Stratum.levelInt]
      have h1 : M * f k ≤ M * (C * (ell L k) ^ d) := Nat.mul_le_mul_left M hhi
      have h2 : M * (C * (ell L k) ^ d) ≤ ell (L + 1) k := by simpa [mul_assoc] using hle
      exact le_trans h1 h2
  | expOf s ih =>
    rcases hs with ⟨hsup, hval⟩
    rcases ih hval with ⟨hlow_s, hsup_s⟩
    have hsunb : s.IsBounded = false := by cases s <;> simp [Stratum.IsSuper, Stratum.IsBounded] at hsup ⊢
    have homega : ∀ {f}, Sat (.expOf s) f → ∀ M, Ev (fun k => M * ell (s.levelInt + 1) k ≤ f k) := by
      intro f ⟨u₁, _, hu₁, _, hbd⟩ M
      have hu := hsup_s hsup hu₁ 2
      have h3 : Ev (fun k => Nat.log 2 M + 2 ≤ ell s.levelInt k) := ell_tendsto s.levelInt (Nat.log 2 M + 2)
      exact ((hbd.and hu).and h3).mono fun k ⟨⟨⟨hlo, _⟩, hu2⟩, hge⟩ => by
        have hexp : ell s.levelInt k + (Nat.log 2 M + 2) ≤ u₁ k := by omega
        have hp : 2 ^ (ell s.levelInt k + (Nat.log 2 M + 2)) ≤ 2 ^ u₁ k :=
          Nat.pow_le_pow_right (by norm_num) hexp
        have hM : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
        have hlt := ell_succ_lt_two_pow_ell s.levelInt k
        have hcalc : M * ell (s.levelInt + 1) k ≤ 2 ^ (ell s.levelInt k + (Nat.log 2 M + 2)) := by
          rw [pow_add, pow_succ]
          have hmul1 : M * ell (s.levelInt + 1) k ≤ 2 ^ (Nat.log 2 M + 1) * (2 * 2 ^ ell s.levelInt k) :=
            Nat.mul_le_mul (le_of_lt hM) (le_of_lt hlt)
          linarith
        exact le_trans hcalc (le_trans hp hlo)
    refine ⟨fun _ f hf => ?_, fun _ f hf M => by simpa [Stratum.levelInt] using homega hf M⟩
    refine ⟨(homega hf 1).mono fun k h => by simpa [Stratum.levelInt] using h, ?_⟩
    intro M
    rcases hf with ⟨_, u₂, _, hu₂, hbd⟩
    have hhi := (hlow_s hsunb hu₂).2 2
    have hge : Ev (fun k => 2 * (Nat.log 2 M + 1) ≤ ell (s.levelInt + 1) k) :=
      ell_tendsto (s.levelInt + 1) (2 * (Nat.log 2 M + 1))
    have hpow : Ev (fun k => 2 ^ ell (s.levelInt + 1) k ≤ ell (s.levelInt + 1 + 1) k) :=
      pow_ell_le_ell_succ (s.levelInt + 1)
    exact (((hbd.and hhi).and hge).and hpow).mono fun k ⟨⟨⟨⟨_, hfu⟩, hu2le⟩, hbig⟩, hp⟩ => by
      simp only [Stratum.levelInt]
      have hexp : u₂ k + (Nat.log 2 M + 1) ≤ ell (s.levelInt + 1) k := by omega
      have hM : M ≤ 2 ^ (Nat.log 2 M + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) M)
      have h1 : M * f k ≤ 2 ^ (Nat.log 2 M + 1) * 2 ^ u₂ k := Nat.mul_le_mul hM hfu
      have h2 : 2 ^ (Nat.log 2 M + 1) * 2 ^ u₂ k = 2 ^ (u₂ k + (Nat.log 2 M + 1)) := by
        rw [← pow_add, add_comm]
      have h3 : 2 ^ (u₂ k + (Nat.log 2 M + 1)) ≤ 2 ^ ell (s.levelInt + 1) k :=
        Nat.pow_le_pow_right (by norm_num) hexp
      exact le_trans (le_trans h1 (by rw [h2]; exact h3)) hp

/-- Helper: for any `d C M`, `M * C * (ell L k)^d ≤ 2^(u k)` once `u = ω(ell (L - 1))`. -/
theorem poly_le_pow_super (L : ℤ) (d C M : ℕ) {u : ℕ → ℕ}
    (hu : ∀ D, Ev (fun k => D * ell (L - 1) k ≤ u k)) :
    Ev (fun k => M * (C * (ell L k) ^ d) ≤ 2 ^ u k) := by
  have hD := hu (d + 2)
  have hbig : Ev (fun k => Nat.log 2 (M * C) + 1 + d ≤ ell (L - 1) k) :=
    ell_tendsto (L - 1) (Nat.log 2 (M * C) + 1 + d)
  exact (hD.and hbig).mono fun k ⟨huD, hge⟩ => by
    have hlt := ell_succ_lt_two_pow_ell (L - 1) k
    have hL : L - 1 + 1 = L := by omega
    rw [hL] at hlt
    have h1 : (ell L k) ^ d ≤ (2 * 2 ^ ell (L - 1) k) ^ d := Nat.pow_le_pow_left (le_of_lt hlt) d
    have h2 : (2 * 2 ^ ell (L - 1) k) ^ d = 2 ^ (d + d * ell (L - 1) k) := by
      rw [mul_pow, ← pow_mul, ← pow_add, mul_comm]
    have hMC : M * C ≤ 2 ^ (Nat.log 2 (M * C) + 1) :=
      le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (M * C))
    have h3 : M * (C * (ell L k) ^ d) ≤ 2 ^ (Nat.log 2 (M * C) + 1 + d + d * ell (L - 1) k) := by
      calc M * (C * (ell L k) ^ d) = (M * C) * (ell L k) ^ d := by ring
        _ ≤ 2 ^ (Nat.log 2 (M * C) + 1) * 2 ^ (d + d * ell (L - 1) k) :=
            Nat.mul_le_mul hMC (by rw [← h2]; exact h1)
        _ = 2 ^ (Nat.log 2 (M * C) + 1 + d + d * ell (L - 1) k) := by rw [← pow_add]; ring_nf
    have hexp : Nat.log 2 (M * C) + 1 + d + d * ell (L - 1) k ≤ u k := by
      have : (d + 2) * ell (L - 1) k = d * ell (L - 1) k + 2 * ell (L - 1) k := by ring
      omega
    exact le_trans h3 (Nat.pow_le_pow_right (by norm_num) hexp)

/-- Helper unpacking `Stratum.cmp` on two unbounded strata. -/
theorem Stratum.cmp_unbounded {s₁ s₂ : Stratum}
    (h1u : s₁.IsBounded = false) (h2u : s₂.IsBounded = false)
    (hcmp : s₁.cmp s₂ = .lt) :
    s₁.levelInt < s₂.levelInt ∨
    (s₁.levelInt = s₂.levelInt ∧
      match s₁, s₂ with
      | .lin _ _, s₂ => s₂.IsSuper = true
      | .poly _, .expOf _ => True
      | .expOf a, .expOf b => a.cmp b = .lt
      | _, _ => False) := by
  cases s₁ with
  | zero => simp [Stratum.IsBounded] at h1u
  | posConst _ => simp [Stratum.IsBounded] at h1u
  | lin L₁ _ =>
    cases s₂ with
    | zero => simp [Stratum.IsBounded] at h2u
    | posConst _ => simp [Stratum.IsBounded] at h2u
    | lin L₂ _ =>
      unfold Stratum.cmp at hcmp; split at hcmp
      · exact Or.inl (compare_lt_iff_lt.mp ‹_›)
      · cases hcmp
      · cases hcmp
    | poly L₂ =>
      unfold Stratum.cmp at hcmp; split at hcmp
      · exact Or.inl (compare_lt_iff_lt.mp ‹_›)
      · cases hcmp
      · exact Or.inr ⟨compare_eq_iff_eq.mp ‹_›, rfl⟩
    | expOf b =>
      unfold Stratum.cmp at hcmp; split at hcmp
      · exact Or.inl (compare_lt_iff_lt.mp ‹_›)
      · cases hcmp
      · exact Or.inr ⟨compare_eq_iff_eq.mp ‹_›, rfl⟩
  | poly L₁ =>
    cases s₂ with
    | zero => simp [Stratum.IsBounded] at h2u
    | posConst _ => simp [Stratum.IsBounded] at h2u
    | lin L₂ _ =>
      unfold Stratum.cmp at hcmp; split at hcmp
      · exact Or.inl (compare_lt_iff_lt.mp ‹_›)
      · cases hcmp
      · cases hcmp
    | poly L₂ =>
      unfold Stratum.cmp at hcmp; split at hcmp
      · exact Or.inl (compare_lt_iff_lt.mp ‹_›)
      · cases hcmp
      · cases hcmp
    | expOf b =>
      unfold Stratum.cmp at hcmp; split at hcmp
      · exact Or.inl (compare_lt_iff_lt.mp ‹_›)
      · cases hcmp
      · exact Or.inr ⟨compare_eq_iff_eq.mp ‹_›, trivial⟩
  | expOf a =>
    cases s₂ with
    | zero => simp [Stratum.IsBounded] at h2u
    | posConst _ => simp [Stratum.IsBounded] at h2u
    | lin L₂ _ =>
      unfold Stratum.cmp at hcmp; split at hcmp
      · exact Or.inl (compare_lt_iff_lt.mp ‹_›)
      · cases hcmp
      · cases hcmp
    | poly L₂ =>
      unfold Stratum.cmp at hcmp; split at hcmp
      · exact Or.inl (compare_lt_iff_lt.mp ‹_›)
      · cases hcmp
      · cases hcmp
    | expOf b =>
      unfold Stratum.cmp at hcmp; split at hcmp
      · exact Or.inl (compare_lt_iff_lt.mp ‹_›)
      · cases hcmp
      · exact Or.inr ⟨compare_eq_iff_eq.mp ‹_›, hcmp⟩

/-- **Strict stratum dominance (`s₁ < s₂ ⇒ f₁ = o(f₂)`)** for all valid strata. -/
theorem Sat_little_o {s₁ s₂ : Stratum} (h₁ : s₁.Valid) (h₂ : s₂.Valid)
    (hcmp : s₁.cmp s₂ = .lt) {f₁ f₂ : ℕ → ℕ} (hf₁ : Sat s₁ f₁) (hf₂ : Sat s₂ f₂) (M : ℕ) :
    Ev (fun k => M * f₁ k ≤ f₂ k) := by
  have hunb2_of_gt_pos : ∀ {s₁ s₂ : Stratum}, s₁ ≠ .zero → s₁.cmp s₂ = .lt → s₂.IsBounded = false := by
    intro sa sb haz hlt
    cases sa <;> cases sb <;> simp [Stratum.cmp, Stratum.IsBounded] at haz hlt ⊢
  induction s₁ generalizing s₂ f₁ f₂ M with
  | zero => exact hf₁.mono fun k h => by simp [h]
  | posConst _ =>
    have h2u := hunb2_of_gt_pos (by simp) hcmp
    rcases hf₁.1 with ⟨C, _, hC⟩
    have ht := Sat_tendsto_of_unbounded h₂ hf₂ h2u (M * C)
    exact (hC.and ht).mono fun k ⟨⟨_, hfC⟩, hM⟩ => le_trans (Nat.mul_le_mul_left M hfC) hM
  | lin L₁ kind₁ =>
    have h2u := hunb2_of_gt_pos (by simp) hcmp
    have h1b := (Sat_bounds h₁).1 rfl hf₁
    have h2b := (Sat_bounds h₂).1 h2u hf₂
    rcases Stratum.cmp_unbounded rfl h2u hcmp with hlt | ⟨heq, hsup2⟩
    · have hhi := h1b.2 M
      have hle := ell_le_ell_of_le (L₁ := L₁ + 1) (L₂ := s₂.levelInt) (by simp [Stratum.levelInt] at hlt; omega)
      exact ((hhi.and hle).and h2b.1).mono fun k ⟨⟨ha, hb⟩, hc⟩ =>
        le_trans (by simpa [Stratum.levelInt] using ha) (le_trans hb hc)
    · rcases Sat_lin_bounds hf₁ with ⟨C, hC⟩
      have h2om := (Sat_bounds h₂).2 hsup2 hf₂ (M * C)
      simp only [Stratum.levelInt] at heq
      rw [← heq] at h2om
      exact (hC.and h2om).mono fun k ⟨⟨_, hfC⟩, h2m⟩ => by
        have h1 : M * f₁ k ≤ M * (C * ell L₁ k) := Nat.mul_le_mul_left M hfC
        rw [← mul_assoc] at h1
        exact le_trans h1 h2m
  | poly L₁ =>
    have h2u := hunb2_of_gt_pos (by simp) hcmp
    have h1b := (Sat_bounds h₁).1 rfl hf₁
    have h2b := (Sat_bounds h₂).1 h2u hf₂
    rcases Stratum.cmp_unbounded rfl h2u hcmp with hlt | ⟨heq, hm⟩
    · have hhi := h1b.2 M
      have hle := ell_le_ell_of_le (L₁ := L₁ + 1) (L₂ := s₂.levelInt) (by simp [Stratum.levelInt] at hlt; omega)
      exact ((hhi.and hle).and h2b.1).mono fun k ⟨⟨ha, hb⟩, hc⟩ =>
        le_trans (by simpa [Stratum.levelInt] using ha) (le_trans hb hc)
    · cases s₂ with
      | expOf s₂' =>
        rcases h₂ with ⟨hsup2, hval2⟩
        rcases hf₁.2 with ⟨d, C, hC⟩
        rcases hf₂ with ⟨u₁, _, hu₁, _, hbd⟩
        have hL : s₂'.levelInt = L₁ - 1 := by simp [Stratum.levelInt] at heq; omega
        have hu : ∀ D, Ev (fun k => D * ell (L₁ - 1) k ≤ u₁ k) := fun D => by
          rw [← hL]; exact (Sat_bounds hval2).2 hsup2 hu₁ D
        have hp := poly_le_pow_super L₁ d C M hu
        exact ((hC.and hp).and hbd).mono fun k ⟨⟨h1, h2⟩, ⟨hlo, _⟩⟩ =>
          le_trans (Nat.mul_le_mul_left M h1) (le_trans h2 hlo)
      | _ => exact False.elim hm
  | expOf s₁' ih =>
    have h2u := hunb2_of_gt_pos (by simp) hcmp
    have h1b := (Sat_bounds h₁).1 rfl hf₁
    have h2b := (Sat_bounds h₂).1 h2u hf₂
    rcases Stratum.cmp_unbounded rfl h2u hcmp with hlt | ⟨_, hm⟩
    · have hhi := h1b.2 M
      have hle := ell_le_ell_of_le (L₁ := s₁'.levelInt + 1 + 1) (L₂ := s₂.levelInt) (by simp [Stratum.levelInt] at hlt; omega)
      exact ((hhi.and hle).and h2b.1).mono fun k ⟨⟨ha, hb⟩, hc⟩ =>
        le_trans (by simpa [Stratum.levelInt] using ha) (le_trans hb hc)
    · cases s₂ with
      | expOf s₂' =>
        rcases h₁ with ⟨hsup1, hval1⟩
        rcases h₂ with ⟨hsup2, hval2⟩
        rcases hf₁ with ⟨_, u₂, _, hu₂, hbd1⟩
        rcases hf₂ with ⟨v₁, _, hv₁, _, hbd2⟩
        have hlo := ih hval1 hval2 hm hu₂ hv₁ 2
        have ht := Sat_tendsto_of_unbounded hval2 hv₁
          (by cases s₂' <;> simp [Stratum.IsSuper, Stratum.IsBounded] at hsup2 ⊢) (2 * (Nat.log 2 M + 1))
        exact (((hbd1.and hbd2).and hlo).and ht).mono fun k ⟨⟨⟨⟨_, hf1u⟩, ⟨hv1f2, _⟩⟩, h2u⟩, hvbig⟩ => by
          have hexp : u₂ k + (Nat.log 2 M + 1) ≤ v₁ k := by omega
          have hM : M ≤ 2 ^ (Nat.log 2 M + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) M)
          calc M * f₁ k ≤ 2 ^ (Nat.log 2 M + 1) * 2 ^ u₂ k := Nat.mul_le_mul hM hf1u
            _ = 2 ^ (u₂ k + (Nat.log 2 M + 1)) := by rw [← pow_add, add_comm]
            _ ≤ 2 ^ v₁ k := Nat.pow_le_pow_right (by norm_num) hexp
            _ ≤ f₂ k := hv1f2
      | _ => exact False.elim hm

/-- Order reversal of `Stratum.cmp`. -/
theorem Stratum.cmp_swap : ∀ s₁ s₂ : Stratum, s₁.cmp s₂ = .gt → s₂.cmp s₁ = .lt := by
  intro s₁
  induction s₁ with
  | zero => intro s₂ h; cases s₂ <;> simp [Stratum.cmp] at h
  | posConst _ => intro s₂ h; cases s₂ <;> simp [Stratum.cmp] at h ⊢
  | lin L₁ _ =>
    intro s₂ h
    cases s₂ with
    | zero => rfl
    | posConst _ => rfl
    | lin L₂ _ =>
      unfold Stratum.cmp at h ⊢; simp only [Stratum.levelInt] at h ⊢
      split at h
      · cases h
      · simp [compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp ‹_›)]
      · cases h
    | poly L₂ =>
      unfold Stratum.cmp at h ⊢; simp only [Stratum.levelInt] at h ⊢
      split at h
      · cases h
      · simp [compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp ‹_›)]
      · cases h
    | expOf b =>
      unfold Stratum.cmp at h ⊢; simp only [Stratum.levelInt] at h ⊢
      split at h
      · cases h
      · simp [compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp ‹_›)]
      · cases h
  | poly L₁ =>
    intro s₂ h
    cases s₂ with
    | zero => rfl
    | posConst _ => rfl
    | lin L₂ _ =>
      unfold Stratum.cmp at h ⊢; simp only [Stratum.levelInt] at h ⊢
      split at h
      · cases h
      · simp [compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp ‹_›)]
      · simp [compare_eq_iff_eq.mp ‹_›]
    | poly L₂ =>
      unfold Stratum.cmp at h ⊢; simp only [Stratum.levelInt] at h ⊢
      split at h
      · cases h
      · simp [compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp ‹_›)]
      · cases h
    | expOf b =>
      unfold Stratum.cmp at h ⊢; simp only [Stratum.levelInt] at h ⊢
      split at h
      · cases h
      · simp [compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp ‹_›)]
      · cases h
  | expOf a ih =>
    intro s₂ h
    cases s₂ with
    | zero => rfl
    | posConst _ => rfl
    | lin L₂ _ =>
      unfold Stratum.cmp at h ⊢; simp only [Stratum.levelInt] at h ⊢
      split at h
      · cases h
      · simp [compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp ‹_›)]
      · simp [compare_eq_iff_eq.mp ‹_›]
    | poly L₂ =>
      unfold Stratum.cmp at h ⊢; simp only [Stratum.levelInt] at h ⊢
      split at h
      · cases h
      · simp [compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp ‹_›)]
      · simp [compare_eq_iff_eq.mp ‹_›]
    | expOf b =>
      unfold Stratum.cmp at h ⊢; simp only [Stratum.levelInt] at h ⊢
      split at h
      · cases h
      · simp [compare_lt_iff_lt.mpr (compare_gt_iff_gt.mp ‹_›)]
      · have heq : a.levelInt + 1 = b.levelInt + 1 := compare_eq_iff_eq.mp ‹_›
        simp [heq, ih b h]

/-- Sandwiching between two functions in a `IsSuper` stratum stays in that stratum. -/
theorem Sat_sandwich_super {s : Stratum} (hsup : s.IsSuper = true)
    {u₁ u₂ g : ℕ → ℕ} (h1 : Sat s u₁) (h2 : Sat s u₂)
    (hbd : Ev (fun k => u₁ k ≤ g k ∧ g k ≤ u₂ k)) : Sat s g := by
  cases s with
  | poly L =>
    refine ⟨fun M => (h1.1 M |>.and hbd).mono fun k ⟨ha, hb, _⟩ => le_trans ha hb, ?_⟩
    rcases h2.2 with ⟨d, C, hC⟩
    exact ⟨d, C, (hC.and hbd).mono fun k ⟨ha, _, hb⟩ => le_trans hb ha⟩
  | expOf s' =>
    rcases h1 with ⟨a₁, _, ha₁, _, hbd1⟩
    rcases h2 with ⟨_, b₂, _, hb₂, hbd2⟩
    refine ⟨a₁, b₂, ha₁, hb₂, ((hbd1.and hbd2).and hbd).mono fun k ⟨⟨⟨h1l, _⟩, ⟨_, h2r⟩⟩, ⟨hgl, hgr⟩⟩ =>
      ⟨le_trans h1l hgl, le_trans hgr h2r⟩⟩
  | _ => simp [Stratum.IsSuper] at hsup

/-- Multiplying by a constant `a ≥ 1` and adding a constant `c` preserves every `IsSuper` stratum. -/
theorem Sat_scale_add_super {s : Stratum} (hsup : s.IsSuper = true) (hval : s.Valid)
    {f : ℕ → ℕ} (hf : Sat s f) {a : ℕ} (ha : 1 ≤ a) (c : ℕ) :
    Sat s (fun k => a * f k + c) := by
  cases s with
  | poly L =>
    refine ⟨fun M => (hf.1 M).mono fun k h => by
      have : f k ≤ a * f k + c := by nlinarith
      exact le_trans h this, ?_⟩
    rcases hf.2 with ⟨d, C, hC⟩
    have h1 : Ev (fun k => 1 ≤ ell L k) := ell_tendsto L 1
    refine ⟨d, a * C + c, (hC.and h1).mono fun k ⟨hfc, hl1⟩ => ?_⟩
    have hpow : 1 ≤ (ell L k) ^ d := Nat.one_le_pow d _ hl1
    calc a * f k + c ≤ a * (C * (ell L k) ^ d) + c * (ell L k) ^ d :=
          Nat.add_le_add (Nat.mul_le_mul_left a hfc) (by nlinarith)
      _ = (a * C + c) * (ell L k) ^ d := by ring
  | expOf s' =>
    rcases hval with ⟨hsup', hval'⟩
    rcases hf with ⟨u₁, u₂, hu₁, hu₂, hbd⟩
    have h2 : Sat s' (fun k => u₂ k + (Nat.log 2 (a + c) + 2)) := by
      have := Sat_scale_add_super hsup' hval' hu₂ (a := 1) le_rfl (Nat.log 2 (a + c) + 2)
      simpa using this
    have hu_pos : Ev (fun k => 1 ≤ 2 ^ u₂ k) := Ev.of_forall fun k => Nat.one_le_pow _ _ (by norm_num)
    refine ⟨u₁, fun k => u₂ k + (Nat.log 2 (a + c) + 2), hu₁, h2, hbd.mono fun k ⟨hlo, hhi⟩ => ?_⟩
    refine ⟨by nlinarith, ?_⟩
    have h1 : 1 ≤ 2 ^ u₂ k := Nat.one_le_pow _ _ (by norm_num)
    have hac : a + c ≤ 2 ^ (Nat.log 2 (a + c) + 2) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (a + c)
      rw [pow_succ]; omega
    calc a * f k + c ≤ a * 2 ^ u₂ k + c * 2 ^ u₂ k :=
          Nat.add_le_add (Nat.mul_le_mul_left a hhi) (by nlinarith)
      _ = (a + c) * 2 ^ u₂ k := by ring
      _ ≤ 2 ^ (Nat.log 2 (a + c) + 2) * 2 ^ u₂ k := Nat.mul_le_mul_right _ hac
      _ = 2 ^ (u₂ k + (Nat.log 2 (a + c) + 2)) := by rw [← pow_add, add_comm]
  | _ => simp [Stratum.IsSuper] at hsup

/-- Addition helper for non-zero strata (not both `posConst`). -/
def sAddDom (sa sb : Stratum) : Stratum :=
  match sb with
  | .lin L kind =>
    match sa with
    | .posConst _ =>
      match kind with
      | .exact => .lin L .shift
      | .shift => .lin L .shift
      | .plus => .lin L .plus
    | _ => .lin L .plus
  | _ => sb

def sAddNonzero (s₁ s₂ : Stratum) : Stratum :=
  match s₁.cmp s₂ with
  | .lt => sAddDom s₁ s₂
  | .gt => sAddDom s₂ s₁
  | .eq => match s₁ with
      | .lin L _ => .lin L .plus
      | _ => s₁

/-- Addition of strata. -/
def sAdd (s₁ s₂ : Stratum) : Stratum :=
  match s₁, s₂ with
  | .zero, s => s
  | s, .zero => s
  | .posConst _, .posConst _ => .posConst true
  | s₁, s₂ => sAddNonzero s₁ s₂

theorem sAddDom_valid {sa sb : Stratum} (hb : sb.Valid) : (sAddDom sa sb).Valid := by
  unfold sAddDom
  cases sb with
  | lin L kind => cases sa <;> cases kind <;> simp [Stratum.Valid]
  | _ => exact hb

theorem sAdd_valid {s₁ s₂ : Stratum} (h₁ : s₁.Valid) (h₂ : s₂.Valid) : (sAdd s₁ s₂).Valid := by
  have hnz : (sAddNonzero s₁ s₂).Valid := by
    unfold sAddNonzero
    cases s₁.cmp s₂ with
    | lt => exact sAddDom_valid h₂
    | gt => exact sAddDom_valid h₁
    | eq => cases s₁ <;> simp_all [Stratum.Valid]
  cases s₁ <;> cases s₂ <;> first | exact h₁ | exact h₂ | exact trivial | exact hnz

theorem Sat_eq_add_same_super {s₁ s₂ : Stratum} (h₁ : s₁.Valid) (h₂ : s₂.Valid)
    (hsup1 : s₁.IsSuper = true) (hcmp : s₁.cmp s₂ = .eq)
    {f₁ f₂ : ℕ → ℕ} (hf₁ : Sat s₁ f₁) (hf₂ : Sat s₂ f₂) :
    Sat s₁ (fun k => f₁ k + f₂ k) := by
  induction s₁ generalizing s₂ f₁ f₂ with
  | poly L₁ =>
    cases s₂ with
    | zero => simp [Stratum.cmp] at hcmp
    | posConst _ => simp [Stratum.cmp] at hcmp
    | lin L₂ _ =>
      unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
    | expOf b =>
      unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
    | poly L₂ =>
      have heq : L₁ = L₂ := by
        unfold Stratum.cmp at hcmp; simp only [Stratum.levelInt] at hcmp
        split at hcmp
        · cases hcmp
        · cases hcmp
        · exact compare_eq_iff_eq.mp ‹_›
      subst heq
      refine ⟨fun M => (hf₁.1 M).mono fun k h => le_trans h (Nat.le_add_right _ _), ?_⟩
      rcases hf₁.2 with ⟨d₁, C₁, hC₁⟩
      rcases hf₂.2 with ⟨d₂, C₂, hC₂⟩
      have hge1 : Ev (fun k => 1 ≤ ell L₁ k) := ell_tendsto L₁ 1
      refine ⟨max d₁ d₂, C₁ + C₂, ((hC₁.and hC₂).and hge1).mono fun k ⟨⟨ha, hb⟩, hl1⟩ => ?_⟩
      have hp1 : (ell L₁ k) ^ d₁ ≤ (ell L₁ k) ^ max d₁ d₂ := Nat.pow_le_pow_right hl1 (le_max_left _ _)
      have hp2 : (ell L₁ k) ^ d₂ ≤ (ell L₁ k) ^ max d₁ d₂ := Nat.pow_le_pow_right hl1 (le_max_right _ _)
      calc f₁ k + f₂ k ≤ C₁ * (ell L₁ k) ^ d₁ + C₂ * (ell L₁ k) ^ d₂ := Nat.add_le_add ha hb
        _ ≤ C₁ * (ell L₁ k) ^ max d₁ d₂ + C₂ * (ell L₁ k) ^ max d₁ d₂ :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_left _ hp2)
        _ = (C₁ + C₂) * (ell L₁ k) ^ max d₁ d₂ := by ring
  | expOf a ih =>
    cases s₂ with
    | zero => simp [Stratum.cmp] at hcmp
    | posConst _ => simp [Stratum.cmp] at hcmp
    | lin L₂ _ =>
      unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
    | poly L₂ =>
      unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
    | expOf b =>
      have hcmp' : a.cmp b = .eq := by
        unfold Stratum.cmp at hcmp; simp only [Stratum.levelInt] at hcmp
        split at hcmp
        · cases hcmp
        · cases hcmp
        · exact hcmp
      rcases h₁ with ⟨hsupa, hvala⟩
      rcases h₂ with ⟨_, hvalb⟩
      rcases hf₁ with ⟨u₁, u₂, hu₁, hu₂, hbd1⟩
      rcases hf₂ with ⟨_, v₂, _, hv₂, hbd2⟩
      have hsum : Sat a (fun k => u₂ k + v₂ k) := ih hvala hvalb hsupa hcmp' hu₂ hv₂
      have hplus1 : Sat a (fun k => 1 * (u₂ k + v₂ k) + 1) :=
        Sat_scale_add_super hsupa hvala hsum le_rfl 1
      refine ⟨u₁, fun k => 1 * (u₂ k + v₂ k) + 1, hu₁, hplus1,
        (hbd1.and hbd2).mono fun k ⟨⟨h1l, h1r⟩, ⟨_, h2r⟩⟩ => ?_⟩
      dsimp only
      refine ⟨le_trans h1l (Nat.le_add_right _ _), ?_⟩
      have hle1 : 2 ^ u₂ k ≤ 2 ^ (u₂ k + v₂ k) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
      have hle2 : 2 ^ v₂ k ≤ 2 ^ (u₂ k + v₂ k) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
      have hpow : 2 ^ (1 * (u₂ k + v₂ k) + 1) = 2 ^ (u₂ k + v₂ k) + 2 ^ (u₂ k + v₂ k) := by
        simp [pow_succ]; ring
      rw [hpow]; omega
  | _ => simp [Stratum.IsSuper] at hsup1

/-- Eventual equality preserves `Sat`. -/
theorem Sat_congr {s : Stratum} {f g : ℕ → ℕ} (heq : Ev (fun k => f k = g k)) (hf : Sat s f) :
    Sat s g := by
  cases s with
  | zero => exact (hf.and heq).mono fun k ⟨h1, h2⟩ => by omega
  | posConst ge2 =>
    rcases hf with ⟨⟨C, hC1, hC⟩, hone⟩
    exact ⟨⟨C, hC1, (hC.and heq).mono fun k ⟨h1, h2⟩ => by rwa [← h2]⟩,
      fun h => ((hone h).and heq).mono fun k ⟨h1, h2⟩ => by omega⟩
  | lin L kind =>
    cases kind with
    | exact => exact (hf.and heq).mono fun k ⟨h1, h2⟩ => by omega
    | shift =>
      rcases hf with ⟨c, hc⟩
      exact ⟨c, (hc.and heq).mono fun k ⟨h1, h2⟩ => by rwa [← h2]⟩
    | plus =>
      rcases hf with ⟨⟨C, hC⟩, hp⟩
      exact ⟨⟨C, (hC.and heq).mono fun k ⟨h1, h2⟩ => by rwa [← h2]⟩,
        fun M => ((hp M).and heq).mono fun k ⟨h1, h2⟩ => by rwa [← h2]⟩
  | poly L =>
    rcases hf with ⟨hlo, d, C, hhi⟩
    exact ⟨fun M => ((hlo M).and heq).mono fun k ⟨h1, h2⟩ => by rwa [← h2],
      d, C, (hhi.and heq).mono fun k ⟨h1, h2⟩ => by rwa [← h2]⟩
  | expOf s' =>
    rcases hf with ⟨u₁, u₂, hu₁, hu₂, hbd⟩
    exact ⟨u₁, u₂, hu₁, hu₂, (hbd.and heq).mono fun k ⟨h1, h2⟩ => by rwa [← h2]⟩

/-- Soundness of `sAdd` for every pair of valid strata. -/
theorem sAdd_sound {s₁ s₂ : Stratum} (h₁ : s₁.Valid) (h₂ : s₂.Valid)
    {f₁ f₂ : ℕ → ℕ} (hf₁ : Sat s₁ f₁) (hf₂ : Sat s₂ f₂) :
    Sat (sAdd s₁ s₂) (fun k => f₁ k + f₂ k) := by
  have hdom : ∀ {sa sb : Stratum} {fa fb : ℕ → ℕ},
      sa.Valid → sb.Valid → sa ≠ .zero → sb ≠ .zero → sa.cmp sb = .lt →
      Sat sa fa → Sat sb fb →
      Sat (sAddDom sa sb) (fun k => fa k + fb k) := by
    intro sa sb fa fb hsa hsb haz hbz hlt hfa hfb
    have hlo := Sat_little_o hsa hsb hlt hfa hfb 1
    unfold sAddDom
    cases sb with
    | zero => exact absurd rfl hbz
    | posConst _ =>
      cases sa <;> simp [Stratum.cmp] at hlt
      exact absurd rfl haz
    | lin L kind =>
      cases sa with
      | zero => exact absurd rfl haz
      | posConst ge2 =>
        rcases hfa.1 with ⟨Ca, hCa1, hCa⟩
        cases kind with
        | exact =>
          have hL0 : 0 ≤ L := hsb
          exact ⟨Ca, (hCa.and hfb).mono fun k ⟨⟨h1, h2⟩, hfbk⟩ => by
            dsimp only; simp only [hL0, ↓reduceIte]; cases ge2 <;> simp at h1 <;> omega⟩
        | shift =>
          rcases hfb with ⟨c, hc⟩
          exact ⟨c + Ca, (hCa.and hc).mono fun k ⟨⟨_, h2⟩, ⟨hl, hr⟩⟩ => by dsimp only; omega⟩
        | plus =>
          rcases hfb with ⟨⟨C, hC⟩, hp⟩
          refine ⟨⟨C + C, (hC.and hlo).mono fun k ⟨⟨h1, h2⟩, h3⟩ => ?_⟩,
            fun M => (hp M).mono fun k h => le_trans h (Nat.le_add_left _ _)⟩
          dsimp only
          have hfab : fa k ≤ fb k := by simpa using h3
          have hCC : (C + C) * ell L k = C * ell L k + C * ell L k := by ring
          omega
      | _ =>
        rcases Sat_lin_bounds hfb with ⟨C, hC⟩
        have hfat := Sat_tendsto_of_unbounded hsa hfa (by simp [Stratum.IsBounded])
        refine ⟨⟨C + C, (hC.and hlo).mono fun k ⟨⟨h1, h2⟩, h3⟩ => ?_⟩,
          fun M => (hC.and (hfat M)).mono fun k ⟨⟨h1, _⟩, hM⟩ => by dsimp only; omega⟩
        dsimp only
        have hfab : fa k ≤ fb k := by simpa using h3
        have hCC : (C + C) * ell L k = C * ell L k + C * ell L k := by ring
        omega
    | poly L =>
      have h2 := Sat_scale_add_super (s := .poly L) rfl hsb hfb (a := 2) (by norm_num) 0
      exact Sat_sandwich_super (s := .poly L) rfl hfb h2
        (hlo.mono fun k h => ⟨Nat.le_add_left _ _, by
          have hle : fa k ≤ fb k := by simpa using h
          omega⟩)
    | expOf s' =>
      have h2 := Sat_scale_add_super (s := .expOf s') rfl hsb hfb (a := 2) (by norm_num) 0
      exact Sat_sandwich_super (s := .expOf s') rfl hfb h2
        (hlo.mono fun k h => ⟨Nat.le_add_left _ _, by
          have hle : fa k ≤ fb k := by simpa using h
          omega⟩)
  have hunb_add : ∀ {sa sb : Stratum} {fa fb : ℕ → ℕ},
      sa.Valid → sb.Valid → sa.IsBounded = false → sb.IsBounded = false →
      Sat sa fa → Sat sb fb → Sat (sAddNonzero sa sb) (fun k => fa k + fb k) := by
    intro sa sb fa fb hsa hsb hua hub hfa hfb
    have haz : sa ≠ .zero := by intro h; subst h; simp [Stratum.IsBounded] at hua
    have hbz : sb ≠ .zero := by intro h; subst h; simp [Stratum.IsBounded] at hub
    unfold sAddNonzero
    cases hcmp : sa.cmp sb with
    | lt => exact hdom hsa hsb haz hbz hcmp hfa hfb
    | gt =>
      have hlt := Stratum.cmp_swap sa sb hcmp
      exact Sat_congr (Ev.of_forall fun k => add_comm (fb k) (fa k))
        (hdom hsb hsa hbz haz hlt hfb hfa)
    | eq =>
      cases sa with
      | zero => exact absurd rfl haz
      | posConst _ => simp [Stratum.IsBounded] at hua
      | poly L => exact Sat_eq_add_same_super hsa hsb rfl hcmp hfa hfb
      | expOf s' => exact Sat_eq_add_same_super hsa hsb rfl hcmp hfa hfb
      | lin L kind₁ =>
        cases sb with
        | zero => exact absurd rfl hbz
        | posConst _ => simp [Stratum.IsBounded] at hub
        | poly _ => unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
        | expOf _ => unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
        | lin L₂ kind₂ =>
          have hLeq : L = L₂ := by
            unfold Stratum.cmp at hcmp; simp only [Stratum.levelInt] at hcmp
            split at hcmp
            · cases hcmp
            · cases hcmp
            · exact compare_eq_iff_eq.mp ‹_›
          subst hLeq
          rcases Sat_lin_bounds hfa with ⟨C₁, hC₁⟩
          rcases Sat_lin_bounds hfb with ⟨C₂, hC₂⟩
          refine ⟨⟨C₁ + C₂, (hC₁.and hC₂).mono fun k ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ?_⟩,
            fun M => ((hC₁.and hC₂).and (ell_tendsto L M)).mono fun k ⟨⟨⟨a1, _⟩, ⟨b1, _⟩⟩, hM⟩ => by
              dsimp only; omega⟩
          dsimp only
          have h3 : (C₁ + C₂) * ell L k = C₁ * ell L k + C₂ * ell L k := by ring
          omega
  cases s₁ with
  | zero => exact Sat_congr (hf₁.mono fun k h => by simp [h]) hf₂
  | posConst g₁ =>
    cases s₂ with
    | zero => exact Sat_congr (hf₂.mono fun k h => by simp [h]) hf₁
    | posConst g₂ =>
      rcases hf₁.1 with ⟨C₁, _, hC₁⟩; rcases hf₂.1 with ⟨C₂, _, hC₂⟩
      refine ⟨⟨C₁ + C₂, by omega, (hC₁.and hC₂).mono fun k ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ?_⟩,
        fun h => by simp at h⟩
      dsimp only; cases g₁ <;> cases g₂ <;> simp at a1 b1 ⊢ <;> omega
    | _ =>
      simpa [sAdd, sAddNonzero, Stratum.cmp] using hdom h₁ h₂ (by simp) (by simp) rfl hf₁ hf₂
  | _ =>
    cases s₂ with
    | zero => exact Sat_congr (hf₂.mono fun k h => by simp [h]) hf₁
    | posConst g₂ =>
      have hres := hdom h₂ h₁ (by simp) (by simp) rfl hf₂ hf₁
      simpa [sAdd, sAddNonzero, Stratum.cmp] using
        Sat_congr (Ev.of_forall fun k => add_comm (f₂ k) (f₁ k)) hres
    | _ => exact hunb_add h₁ h₂ rfl rfl hf₁ hf₂

/-- Multiplication of strata. -/
def sMulPos (ge2 : Bool) (s : Stratum) : Stratum :=
  if ge2 then
    match s with
    | .posConst _ => .posConst true
    | .lin L _ => .lin L .plus
    | s => s
  else s

def sMulUnbDom (_sa sb : Stratum) : Stratum :=
  match sb with
  | .expOf s' => .expOf s'
  | _ => .poly sb.levelInt

def sMulUnb (s₁ s₂ : Stratum) : Stratum :=
  match s₁.cmp s₂ with
  | .lt => sMulUnbDom s₁ s₂
  | .gt => sMulUnbDom s₂ s₁
  | .eq =>
    match s₁, s₂ with
    | .expOf a, .expOf b => .expOf (sAdd a b)
    | _, _ => .poly s₁.levelInt

def sMul (s₁ s₂ : Stratum) : Stratum :=
  match s₁, s₂ with
  | .zero, _ => .zero
  | _, .zero => .zero
  | .posConst ge2, s => sMulPos ge2 s
  | s, .posConst ge2 => sMulPos ge2 s
  | s₁, s₂ => sMulUnb s₁ s₂

theorem sMul_valid {s₁ s₂ : Stratum} (h₁ : s₁.Valid) (h₂ : s₂.Valid) : (sMul s₁ s₂).Valid := by
  have hpos : ∀ {g : Bool} {s : Stratum}, s.Valid → (sMulPos g s).Valid := by
    intro g s hs; cases g <;> cases s <;> simp_all [sMulPos, Stratum.Valid]
  have hdom : ∀ {sa sb : Stratum}, sb.Valid → (sMulUnbDom sa sb).Valid := by
    intro sa sb hb; cases sb <;> simp_all [sMulUnbDom, Stratum.Valid]
  have hunb : (sMulUnb s₁ s₂).Valid := by
    unfold sMulUnb
    cases s₁.cmp s₂ with
    | lt => exact hdom h₂
    | gt => exact hdom h₁
    | eq =>
      cases s₁ <;> cases s₂ <;> simp [Stratum.Valid] at h₁ h₂ ⊢
      refine ⟨?_, sAdd_valid h₁.2 h₂.2⟩
      rename_i a b
      have hsup : ∀ {x y : Stratum}, x.IsSuper = true → y.IsSuper = true → (sAdd x y).IsSuper = true := by
        intro x y hx hy
        cases x <;> cases y <;> simp [Stratum.IsSuper] at hx hy ⊢
        all_goals simp only [sAdd, sAddNonzero, sAddDom]; cases Stratum.cmp _ _ <;> rfl
      exact hsup h₁.1 h₂.1
  cases s₁ <;> cases s₂ <;> first | exact trivial | exact hpos h₁ | exact hpos h₂ | exact hunb

theorem sMul_pos_sound {ge2 : Bool} {s : Stratum} (hs : s.Valid) {fc f : ℕ → ℕ}
    (hfc : Sat (.posConst ge2) fc) (hf : Sat s f) : Sat (sMulPos ge2 s) (fun k => fc k * f k) := by
  cases ge2 with
  | false =>
    have h1 := hfc.2 rfl
    exact Sat_congr (h1.mono fun k h => by simp [h]) hf
  | true =>
    rcases hfc.1 with ⟨C, hC1, hC⟩
    cases s with
    | zero => exact (hC.and hf).mono fun k ⟨_, h0⟩ => by simp [h0]
    | posConst g =>
      rcases hf.1 with ⟨Cf, hCf1, hCf⟩
      refine ⟨⟨C * Cf, Nat.mul_pos hC1 hCf1, (hC.and hCf).mono fun k ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ?_⟩,
        fun h => by simp at h⟩
      dsimp only; cases g <;> simp at a1 b1 ⊢
      · exact ⟨by nlinarith, Nat.mul_le_mul a2 b2⟩
      · exact ⟨by nlinarith, Nat.mul_le_mul a2 b2⟩
    | lin L kind =>
      rcases Sat_lin_bounds hf with ⟨Cf, hCf⟩
      refine ⟨⟨C * Cf, (hC.and hCf).mono fun k ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ?_⟩,
        fun M => ((hC.and hCf).and (ell_tendsto L M)).mono fun k ⟨⟨⟨a1, _⟩, ⟨b1, _⟩⟩, hM⟩ => ?_⟩
      · dsimp only; simp at a1
        refine ⟨by nlinarith, ?_⟩
        calc fc k * f k ≤ C * (Cf * ell L k) := Nat.mul_le_mul a2 b2
          _ = C * Cf * ell L k := by ring
      · dsimp only; simp at a1; nlinarith
    | poly L =>
      have h2 := Sat_scale_add_super (s := .poly L) rfl hs hf hC1 0
      exact Sat_sandwich_super (s := .poly L) rfl hf h2
        (hC.mono fun k ⟨a1, a2⟩ => by simp at a1; exact ⟨by nlinarith, by nlinarith⟩)
    | expOf s' =>
      have h2 := Sat_scale_add_super (s := .expOf s') rfl hs hf hC1 0
      exact Sat_sandwich_super (s := .expOf s') rfl hf h2
        (hC.mono fun k ⟨a1, a2⟩ => by simp at a1; exact ⟨by nlinarith, by nlinarith⟩)

theorem sMul_sound {s₁ s₂ : Stratum} (h₁ : s₁.Valid) (h₂ : s₂.Valid)
    {f₁ f₂ : ℕ → ℕ} (hf₁ : Sat s₁ f₁) (hf₂ : Sat s₂ f₂) :
    Sat (sMul s₁ s₂) (fun k => f₁ k * f₂ k) := by
  have hdom : ∀ {sa sb : Stratum} {fa fb : ℕ → ℕ},
      sa.Valid → sb.Valid → sa.IsBounded = false → sb.IsBounded = false →
      sa.cmp sb = .lt → Sat sa fa → Sat sb fb →
      Sat (sMulUnbDom sa sb) (fun k => fa k * fb k) := by
    intro sa sb fa fb hsa hsb hua hub hlt hfa hfb
    have hlo := Sat_little_o hsa hsb hlt hfa hfb 1
    have hfat := Sat_tendsto_of_unbounded hsa hfa hua
    unfold sMulUnbDom
    cases sb with
    | zero => simp [Stratum.IsBounded] at hub
    | posConst _ => simp [Stratum.IsBounded] at hub
    | lin L kind =>
      rcases Sat_lin_bounds hfb with ⟨C, hC⟩
      refine ⟨fun M => (hC.and (hfat M)).mono fun k ⟨⟨h1, _⟩, hM⟩ => ?_,
        2, C * C, (hC.and hlo).mono fun k ⟨⟨_, h2⟩, h3⟩ => ?_⟩
      · dsimp only; simp only [Stratum.levelInt]
        exact Nat.mul_le_mul hM h1
      · dsimp only; simp only [Stratum.levelInt]
        have hfab : fa k ≤ fb k := by simpa using h3
        calc fa k * fb k ≤ fb k * fb k := Nat.mul_le_mul_right _ hfab
          _ ≤ (C * ell L k) * (C * ell L k) := Nat.mul_le_mul h2 h2
          _ = C * C * ell L k ^ 2 := by ring
    | poly L =>
      rcases hfb.2 with ⟨d, C, hC⟩
      refine ⟨fun M => ((hfb.1 M).and (hfat 1)).mono fun k ⟨h1, h2⟩ => ?_,
        d + d, C * C, (hC.and hlo).mono fun k ⟨h1, h2⟩ => ?_⟩
      · dsimp only; simp only [Stratum.levelInt]; nlinarith
      · dsimp only; simp only [Stratum.levelInt]
        have hfab : fa k ≤ fb k := by simpa using h2
        calc fa k * fb k ≤ fb k * fb k := Nat.mul_le_mul_right _ hfab
          _ ≤ (C * ell L k ^ d) * (C * ell L k ^ d) := Nat.mul_le_mul h1 h1
          _ = C * C * ell L k ^ (d + d) := by rw [pow_add]; ring
    | expOf s' =>
      rcases hsb with ⟨hsup', hval'⟩
      rcases hfb with ⟨u₁, u₂, hu₁, hu₂, hbd⟩
      have h2u : Sat s' (fun k => 2 * u₂ k + 0) := Sat_scale_add_super hsup' hval' hu₂ (by norm_num) 0
      refine ⟨u₁, fun k => 2 * u₂ k + 0, hu₁, h2u,
        ((hbd.and hlo).and (hfat 1)).mono fun k ⟨⟨⟨h1l, h1r⟩, hle⟩, hfa1⟩ => ?_⟩
      dsimp only
      refine ⟨by nlinarith, ?_⟩
      have hfab : fa k ≤ fb k := by simpa using hle
      calc fa k * fb k ≤ fb k * fb k := Nat.mul_le_mul_right _ hfab
        _ ≤ 2 ^ u₂ k * 2 ^ u₂ k := Nat.mul_le_mul h1r h1r
        _ = 2 ^ (2 * u₂ k + 0) := by rw [← pow_add]; congr 1; omega
  have hunb_mul : ∀ {sa sb : Stratum} {fa fb : ℕ → ℕ},
      sa.Valid → sb.Valid → sa.IsBounded = false → sb.IsBounded = false →
      Sat sa fa → Sat sb fb → Sat (sMulUnb sa sb) (fun k => fa k * fb k) := by
    intro sa sb fa fb hsa hsb hua hub hfa hfb
    unfold sMulUnb
    cases hcmp : sa.cmp sb with
    | lt => exact hdom hsa hsb hua hub hcmp hfa hfb
    | gt =>
      have hlt := Stratum.cmp_swap sa sb hcmp
      exact Sat_congr (Ev.of_forall fun k => mul_comm (fb k) (fa k))
        (hdom hsb hsa hub hua hlt hfb hfa)
    | eq =>
      cases sa with
      | zero => simp [Stratum.IsBounded] at hua
      | posConst _ => simp [Stratum.IsBounded] at hua
      | lin L kind₁ =>
        cases sb with
        | zero => simp [Stratum.IsBounded] at hub
        | posConst _ => simp [Stratum.IsBounded] at hub
        | poly _ => unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
        | expOf _ => unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
        | lin L₂ kind₂ =>
          have hLeq : L = L₂ := by
            unfold Stratum.cmp at hcmp; simp only [Stratum.levelInt] at hcmp
            split at hcmp
            · cases hcmp
            · cases hcmp
            · exact compare_eq_iff_eq.mp ‹_›
          subst hLeq
          rcases Sat_lin_bounds hfa with ⟨C₁, hC₁⟩; rcases Sat_lin_bounds hfb with ⟨C₂, hC₂⟩
          refine ⟨fun M => ((hC₁.and hC₂).and (ell_tendsto L M)).mono fun k ⟨⟨⟨a1, _⟩, ⟨b1, _⟩⟩, hM⟩ => ?_,
            2, C₁ * C₂, (hC₁.and hC₂).mono fun k ⟨⟨_, a2⟩, ⟨_, b2⟩⟩ => ?_⟩
          · dsimp only; simp only [Stratum.levelInt]; exact Nat.mul_le_mul (le_trans hM a1) b1
          · dsimp only; simp only [Stratum.levelInt]
            calc fa k * fb k ≤ (C₁ * ell L k) * (C₂ * ell L k) := Nat.mul_le_mul a2 b2
              _ = C₁ * C₂ * ell L k ^ 2 := by ring
      | poly L =>
        cases sb with
        | zero => simp [Stratum.IsBounded] at hub
        | posConst _ => simp [Stratum.IsBounded] at hub
        | lin _ _ => unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
        | expOf _ => unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
        | poly L₂ =>
          have hLeq : L = L₂ := by
            unfold Stratum.cmp at hcmp; simp only [Stratum.levelInt] at hcmp
            split at hcmp
            · cases hcmp
            · cases hcmp
            · exact compare_eq_iff_eq.mp ‹_›
          subst hLeq
          rcases hfa.2 with ⟨d₁, C₁, hC₁⟩; rcases hfb.2 with ⟨d₂, C₂, hC₂⟩
          have hf2_1 := Sat_tendsto_of_unbounded hsb hfb hub 1
          refine ⟨fun M => ((hfa.1 M).and hf2_1).mono fun k ⟨h1, h2⟩ => ?_,
            d₁ + d₂, C₁ * C₂, (hC₁.and hC₂).mono fun k ⟨a2, b2⟩ => ?_⟩
          · dsimp only; simp only [Stratum.levelInt]; nlinarith
          · dsimp only; simp only [Stratum.levelInt]
            calc fa k * fb k ≤ (C₁ * ell L k ^ d₁) * (C₂ * ell L k ^ d₂) := Nat.mul_le_mul a2 b2
              _ = C₁ * C₂ * ell L k ^ (d₁ + d₂) := by rw [pow_add]; ring
      | expOf a =>
        cases sb with
        | zero => simp [Stratum.IsBounded] at hub
        | posConst _ => simp [Stratum.IsBounded] at hub
        | lin _ _ => unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
        | poly _ => unfold Stratum.cmp at hcmp; split at hcmp <;> cases hcmp
        | expOf b =>
          rcases hfa with ⟨u₁, u₂, hu₁, hu₂, hbd1⟩
          rcases hfb with ⟨v₁, v₂, hv₁, hv₂, hbd2⟩
          refine ⟨fun k => u₁ k + v₁ k, fun k => u₂ k + v₂ k,
            sAdd_sound hsa.2 hsb.2 hu₁ hv₁, sAdd_sound hsa.2 hsb.2 hu₂ hv₂,
            (hbd1.and hbd2).mono fun k ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ?_⟩
          dsimp only; rw [pow_add, pow_add]; exact ⟨Nat.mul_le_mul a1 b1, Nat.mul_le_mul a2 b2⟩
  cases s₁ with
  | zero => exact hf₁.mono fun k h => by simp [h]
  | posConst g₁ =>
    cases s₂ with
    | zero => exact hf₂.mono fun k h => by simp [h]
    | _ => exact sMul_pos_sound h₂ hf₁ hf₂
  | _ =>
    cases s₂ with
    | zero => exact hf₂.mono fun k h => by simp [h]
    | posConst g₂ =>
      exact Sat_congr (Ev.of_forall fun k => mul_comm (f₂ k) (f₁ k)) (sMul_pos_sound h₁ hf₂ hf₁)
    | _ => exact hunb_mul h₁ h₂ rfl rfl hf₁ hf₂

/-- Binary-numeral length law covering both equal-cost (`a = b ≥ 1, c₀ ≥ 2`) and
    unequal-cost prefix grammars (`2 ≤ a ≤ b, c₀ ≥ 2`). -/
structure LamLaw (lamFn : ℕ → ℕ) where
  a : ℕ
  b : ℕ
  c₀ : ℕ
  c₁ : ℕ
  ha : 1 ≤ a
  hab : a ≤ b
  hc₀ : 2 ≤ c₀
  hvalid : a = b ∨ 2 ≤ a
  hbound : ∀ n, 1 ≤ n → a * Nat.log 2 n + c₀ ≤ lamFn n ∧ lamFn n ≤ b * Nat.log 2 n + c₁
  hzero : 1 ≤ lamFn 0

/-- Stratum transformation for `λ(·)` and `2^(·)`. -/
def sLam (lam0 a : ℕ) (s : Stratum) : Stratum :=
  match s with
  | .zero => .posConst (decide (2 ≤ lam0))
  | .posConst _ => .posConst true
  | .lin L _ => .lin (L - 1) (if 2 ≤ a then .plus else .shift)
  | .poly L => .lin (L - 1) .plus
  | .expOf s' => s'

def sExp2 (s : Stratum) : Stratum :=
  match s with
  | .zero => .posConst false
  | .posConst _ => .posConst true
  | .lin L .exact => .lin (L + 1) .exact
  | .lin L .shift => .lin (L + 1) .plus
  | .lin L .plus => .poly (L + 1)
  | .poly L => .expOf (.poly L)
  | .expOf s' => .expOf (.expOf s')

theorem sLam_valid (lam0 a : ℕ) {s : Stratum} (hs : s.Valid) : (sLam lam0 a s).Valid := by
  cases s with
  | lin L kind => unfold sLam; split_ifs <;> trivial
  | expOf s' => exact hs.2
  | _ => trivial

theorem sExp2_valid {s : Stratum} (hs : s.Valid) : (sExp2 s).Valid := by
  cases s with
  | zero => trivial
  | posConst _ => trivial
  | lin L kind =>
    cases kind with
    | exact => simp only [sExp2, Stratum.Valid]; simp only [Stratum.Valid] at hs; omega
    | shift => trivial
    | plus => trivial
  | poly L => exact ⟨rfl, trivial⟩
  | expOf s' => exact ⟨rfl, hs⟩

/-- Soundness of `sLam` under any valid `LamLaw`. -/
theorem sLam_sound {lamFn : ℕ → ℕ} (law : LamLaw lamFn) {s : Stratum} (hs : s.Valid)
    {f : ℕ → ℕ} (hf : Sat s f) : Sat (sLam (lamFn 0) law.a s) (fun k => lamFn (f k)) := by
  cases s with
  | zero =>
    unfold sLam
    refine ⟨⟨lamFn 0, law.hzero, hf.mono fun k h => ?_⟩, fun h => hf.mono fun k hk => ?_⟩
    · dsimp only; rw [h]
      by_cases h2 : 2 ≤ lamFn 0 <;> simp [h2, law.hzero]
    · dsimp only; rw [hk]
      have hlt : ¬ (2 ≤ lamFn 0) := by simpa using h
      have := law.hzero; omega
  | posConst ge2 =>
    rcases hf.1 with ⟨C, hC1, hC⟩
    refine ⟨⟨law.b * Nat.log 2 C + law.c₁ + 1, by omega, hC.mono fun k ⟨h1, h2⟩ => ?_⟩,
      fun h => by simp at h⟩
    dsimp only
    have hf1 : 1 ≤ f k := by cases ge2 <;> simp at h1 <;> omega
    obtain ⟨hlo, hhi⟩ := law.hbound (f k) hf1
    have hlog : Nat.log 2 (f k) ≤ Nat.log 2 C := Nat.log_mono_right (b := 2) h2
    have hmul : law.b * Nat.log 2 (f k) ≤ law.b * Nat.log 2 C := Nat.mul_le_mul_left _ hlog
    have := law.hc₀
    simp only [↓reduceIte]; omega
  | lin L kind =>
    rcases Sat_lin_bounds hf with ⟨C, hC⟩
    have hge1 : Ev (fun k => 1 ≤ ell L k) := ell_tendsto L 1
    have hge1m : Ev (fun k => 1 ≤ ell (L - 1) k) := ell_tendsto (L - 1) 1
    have hL : L - 1 + 1 = L := by omega
    have hlog_lo : Ev (fun k => ell (L - 1) k ≤ Nat.log 2 (f k)) :=
      hC.mono fun k ⟨h1, _⟩ => by
        have := Nat.log_mono_right (b := 2) h1
        rwa [← hL, nat_log_ell_succ] at this
    have hlog_hi : Ev (fun k => Nat.log 2 (f k) ≤ ell (L - 1) k + Nat.log 2 C + 1) :=
      (hC.and hge1).mono fun k ⟨⟨h1, h2⟩, hl1⟩ => by
        have hpos : f k ≠ 0 := by omega
        have hpow : f k < 2 ^ (ell (L - 1) k + Nat.log 2 C + 2) := by
          have hC1 : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
          have hE1 : ell L k < 2 * 2 ^ ell (L - 1) k := by
            have := ell_succ_lt_two_pow_ell (L - 1) k; rwa [hL] at this
          calc f k ≤ C * ell L k := h2
            _ < 2 ^ (Nat.log 2 C + 1) * (2 * 2 ^ ell (L - 1) k) :=
                Nat.mul_lt_mul_of_lt_of_lt hC1 hE1
            _ = 2 ^ (ell (L - 1) k + Nat.log 2 C + 2) := by
                rw [pow_add, pow_add, pow_succ]; ring
        have hlt := Nat.log_lt_of_lt_pow hpos hpow
        omega
    have hf1_ev : Ev (fun k => 1 ≤ f k) := (hC.and hge1).mono fun k ⟨⟨h1, _⟩, hl1⟩ => by omega
    unfold sLam
    split_ifs with ha2
    · -- `2 ≤ law.a`: `.lin (L - 1) .plus`
      refine ⟨⟨law.b * (Nat.log 2 C + 2) + law.c₁,
        (((hlog_lo.and hlog_hi).and hf1_ev).and hge1m).mono fun k ⟨⟨⟨hl, hr⟩, hf1⟩, h1m⟩ => ?_⟩,
        fun M => ((hlog_lo.and hf1_ev).and (ell_tendsto (L - 1) M)).mono fun k ⟨⟨hl, hf1⟩, hM⟩ => ?_⟩
      · dsimp only
        obtain ⟨hlo, hhi⟩ := law.hbound (f k) hf1
        have h1 : ell (L - 1) k ≤ law.a * Nat.log 2 (f k) := by nlinarith
        have h2 : law.b * Nat.log 2 (f k) ≤ law.b * (ell (L - 1) k + Nat.log 2 C + 1) :=
          Nat.mul_le_mul_left _ hr
        have h3 : ell (L - 1) k + Nat.log 2 C + 1 ≤ (Nat.log 2 C + 2) * ell (L - 1) k := by nlinarith
        have h4 : law.b * (ell (L - 1) k + Nat.log 2 C + 1) + law.c₁ ≤
            (law.b * (Nat.log 2 C + 2) + law.c₁) * ell (L - 1) k := by nlinarith
        omega
      · dsimp only
        obtain ⟨hlo, _⟩ := law.hbound (f k) hf1
        have : 2 * ell (L - 1) k ≤ law.a * Nat.log 2 (f k) := by nlinarith
        omega
    · -- `law.a = 1`, hence `law.b = 1` by `law.hvalid`: `.lin (L - 1) .shift`
      have ha1 : law.a = 1 := by have := law.ha; omega
      have hb1 : law.b = 1 := by rcases law.hvalid with heq | h2 <;> omega
      refine ⟨Nat.log 2 C + 1 + law.c₁, ((hlog_lo.and hlog_hi).and hf1_ev).mono fun k ⟨⟨hl, hr⟩, hf1⟩ => ?_⟩
      dsimp only
      obtain ⟨hlo, hhi⟩ := law.hbound (f k) hf1
      rw [ha1, one_mul] at hlo
      rw [hb1, one_mul] at hhi
      have := law.hc₀
      split_ifs <;> omega
  | poly L =>
    have hL : L - 1 + 1 = L := by omega
    have hge1 : Ev (fun k => 1 ≤ ell L k) := ell_tendsto L 1
    have hge1m : Ev (fun k => 1 ≤ ell (L - 1) k) := ell_tendsto (L - 1) 1
    have hf1_ev : Ev (fun k => 1 ≤ f k) := ((hf.1 1).and hge1).mono fun k ⟨h1, h2⟩ => by omega
    rcases hf.2 with ⟨d, C, hC⟩
    have hlog_hi : Ev (fun k => Nat.log 2 (f k) ≤ d * ell (L - 1) k + d + Nat.log 2 C + 1) :=
      (hC.and hf1_ev).mono fun k ⟨hfc, hf1⟩ => by
        have hpos : f k ≠ 0 := by omega
        have hC1 : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
        have hE1 : ell L k < 2 * 2 ^ ell (L - 1) k := by
          have := ell_succ_lt_two_pow_ell (L - 1) k; rwa [hL] at this
        have hEd : (ell L k) ^ d ≤ (2 * 2 ^ ell (L - 1) k) ^ d := Nat.pow_le_pow_left (le_of_lt hE1) d
        have hpow : f k < 2 ^ (d * ell (L - 1) k + d + Nat.log 2 C + 1) := by
          calc f k ≤ C * (ell L k) ^ d := hfc
            _ < 2 ^ (Nat.log 2 C + 1) * (2 * 2 ^ ell (L - 1) k) ^ d :=
                Nat.mul_lt_mul_of_lt_of_le hC1 hEd (Nat.pow_pos (by positivity))
            _ = 2 ^ (d * ell (L - 1) k + d + Nat.log 2 C + 1) := by
                rw [mul_pow, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
        have hlt := Nat.log_lt_of_lt_pow hpos hpow
        omega
    have hlog_plus : ∀ M, Ev (fun k => ell (L - 1) k + M ≤ Nat.log 2 (f k)) := fun M =>
      ((hf.1 (2 ^ M)).and (pow_ell_le_ell_succ (L - 1))).mono fun k ⟨hM, hple⟩ => by
        rw [hL] at hple
        have hpow : 2 ^ (ell (L - 1) k + M) ≤ f k := by
          calc 2 ^ (ell (L - 1) k + M) = 2 ^ M * 2 ^ ell (L - 1) k := by rw [pow_add, mul_comm]
            _ ≤ 2 ^ M * ell L k := Nat.mul_le_mul_left _ hple
            _ ≤ f k := hM
        exact Nat.le_log_of_pow_le (by norm_num) hpow
    unfold sLam
    refine ⟨⟨law.b * (2 * d + Nat.log 2 C + 1) + law.c₁,
      ((((hlog_plus 0).and hlog_hi).and hf1_ev).and hge1m).mono fun k ⟨⟨⟨hl, hr⟩, hf1⟩, h1m⟩ => ?_⟩,
      fun M => ((hlog_plus M).and hf1_ev).mono fun k ⟨hl, hf1⟩ => ?_⟩
    · dsimp only
      obtain ⟨hlo, hhi⟩ := law.hbound (f k) hf1
      have ha1 := law.ha
      have h1 : ell (L - 1) k ≤ law.a * Nat.log 2 (f k) := by nlinarith
      have hlog_bd : Nat.log 2 (f k) ≤ (2 * d + Nat.log 2 C + 1) * ell (L - 1) k := by nlinarith
      have hmul_bd : law.b * Nat.log 2 (f k) ≤
          law.b * ((2 * d + Nat.log 2 C + 1) * ell (L - 1) k) := Nat.mul_le_mul_left _ hlog_bd
      have h2 : law.b * Nat.log 2 (f k) + law.c₁ ≤
          (law.b * (2 * d + Nat.log 2 C + 1) + law.c₁) * ell (L - 1) k := by nlinarith
      omega
    · dsimp only
      obtain ⟨hlo, _⟩ := law.hbound (f k) hf1
      have ha1 := law.ha
      have : ell (L - 1) k + M ≤ law.a * Nat.log 2 (f k) := by nlinarith
      omega
  | expOf s' =>
    rcases hs with ⟨hsup', hval'⟩
    rcases hf with ⟨u₁, u₂, hu₁, hu₂, hbd⟩
    have h1 := Sat_scale_add_super hsup' hval' hu₁ law.ha law.c₀
    have hb1 : 1 ≤ law.b := le_trans law.ha law.hab
    have h2 := Sat_scale_add_super hsup' hval' hu₂ hb1 law.c₁
    exact Sat_sandwich_super hsup' h1 h2 (hbd.mono fun k ⟨hlo, hhi⟩ => by
      have hf1 : 1 ≤ f k := le_trans (Nat.one_le_pow _ _ (by norm_num)) hlo
      obtain ⟨hl, hr⟩ := law.hbound (f k) hf1
      have hlog1 : u₁ k ≤ Nat.log 2 (f k) := Nat.le_log_of_pow_le (by norm_num) hlo
      have hlog2 : Nat.log 2 (f k) ≤ u₂ k := by
        have := Nat.log_mono_right (b := 2) hhi
        rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
      exact ⟨le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog1) _) hl,
             le_trans hr (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog2) _)⟩)

/-- Helper: `2^(ell L k) = ell (L + 1) k` when `0 ≤ L`. -/
theorem two_pow_ell_eq_succ_of_nonneg {L : ℤ} (hL : 0 ≤ L) (k : ℕ) :
    2 ^ ell L k = ell (L + 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = ↑m := ⟨L.toNat, by omega⟩
  have h1 : (↑m : ℤ) + 1 = ↑(m + 1) := by omega
  rw [h1]
  simp [ell, iterExp2]

/-- Soundness of `sExp2`. -/
theorem sExp2_sound {s : Stratum} (hs : s.Valid) {f : ℕ → ℕ} (hf : Sat s f) :
    Sat (sExp2 s) (fun k => 2 ^ f k) := by
  cases s with
  | zero =>
    refine ⟨⟨1, le_rfl, hf.mono fun k h => by simp [h]⟩, fun _ => hf.mono fun k h => by simp [h]⟩
  | posConst ge2 =>
    rcases hf.1 with ⟨C, hC1, hC⟩
    refine ⟨⟨2 ^ C, Nat.one_le_pow _ _ (by norm_num), hC.mono fun k ⟨h1, h2⟩ => ?_⟩,
      fun h => by simp at h⟩
    dsimp only; simp only [↓reduceIte]
    have hf1 : 1 ≤ f k := by cases ge2 <;> simp at h1 <;> omega
    exact ⟨by calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ f k := Nat.pow_le_pow_right (by norm_num) hf1,
           Nat.pow_le_pow_right (by norm_num) h2⟩
  | lin L kind =>
    cases kind with
    | exact =>
      have hL0 : 0 ≤ L := hs
      exact hf.mono fun k h => by dsimp only; rw [h, two_pow_ell_eq_succ_of_nonneg hL0]
    | shift =>
      rcases hf with ⟨c, hc⟩
      have hpow_le := pow_ell_le_ell_succ L
      have h2lo : Ev (fun k => 2 * ell (L + 1) k ≤ 2 ^ f k) :=
        hc.mono fun k ⟨hlo, _⟩ => by
          by_cases hL0 : 0 ≤ L
          · simp only [hL0, ↓reduceIte] at hlo
            calc 2 * ell (L + 1) k = 2 ^ (ell L k + 1) := by
                  rw [← two_pow_ell_eq_succ_of_nonneg hL0, pow_succ]; ring
              _ ≤ 2 ^ f k := Nat.pow_le_pow_right (by norm_num) hlo
          · simp only [hL0, ↓reduceIte] at hlo
            have hlt := ell_succ_lt_two_pow_ell L k
            calc 2 * ell (L + 1) k ≤ 2 * (2 * 2 ^ ell L k) := by omega
              _ = 2 ^ (ell L k + 2) := by rw [pow_add]; ring
              _ ≤ 2 ^ f k := Nat.pow_le_pow_right (by norm_num) hlo
      refine ⟨⟨2 ^ c, ((hc.and hpow_le).and h2lo).mono fun k ⟨⟨⟨_, hhi⟩, hp⟩, h2⟩ => ?_⟩,
        fun M => (h2lo.and (ell_tendsto (L + 1) M)).mono fun k ⟨h2, hM⟩ => by dsimp only; omega⟩
      dsimp only
      refine ⟨by omega, ?_⟩
      calc 2 ^ f k ≤ 2 ^ (ell L k + c) := Nat.pow_le_pow_right (by norm_num) hhi
        _ = 2 ^ c * 2 ^ ell L k := by rw [pow_add, mul_comm]
        _ ≤ 2 ^ c * ell (L + 1) k := Nat.mul_le_mul_left _ hp
    | plus =>
      rcases hf with ⟨⟨C, hC⟩, hp⟩
      have hpow_le := pow_ell_le_ell_succ L
      refine ⟨fun M => (hp (M + 1)).mono fun k h => ?_,
        C, 1, (hC.and hpow_le).mono fun k ⟨⟨_, hhi⟩, hple⟩ => ?_⟩
      · dsimp only
        have hlt := ell_succ_lt_two_pow_ell L k
        have hM : M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
        calc M * ell (L + 1) k ≤ 2 ^ M * (2 * 2 ^ ell L k) := Nat.mul_le_mul hM (le_of_lt hlt)
          _ = 2 ^ (ell L k + (M + 1)) := by rw [pow_add, pow_succ]; ring
          _ ≤ 2 ^ f k := Nat.pow_le_pow_right (by norm_num) h
      · dsimp only; simp only [one_mul]
        calc 2 ^ f k ≤ 2 ^ (C * ell L k) := Nat.pow_le_pow_right (by norm_num) hhi
          _ = (2 ^ ell L k) ^ C := by rw [mul_comm, pow_mul]
          _ ≤ (ell (L + 1) k) ^ C := Nat.pow_le_pow_left hple C
  | poly L =>
    exact ⟨f, f, hf, hf, Ev.of_forall fun k => ⟨le_rfl, le_rfl⟩⟩
  | expOf s' =>
    exact ⟨f, f, hf, hf, Ev.of_forall fun k => ⟨le_rfl, le_rfl⟩⟩

/-- Computable syntactic stratum classifier on composition-free `NTerm`s. -/
def classifyN (lam0 a : ℕ) : NTerm → Stratum
  | .const 0 => .zero
  | .const 1 => .posConst false
  | .const _ => .posConst true
  | .var => .lin 0 .exact
  | .lamOf t => sLam lam0 a (classifyN lam0 a t)
  | .add t₁ t₂ => sAdd (classifyN lam0 a t₁) (classifyN lam0 a t₂)
  | .mul t₁ t₂ => sMul (classifyN lam0 a t₁) (classifyN lam0 a t₂)
  | .exp2 t => sExp2 (classifyN lam0 a t)

/-- Computable syntactic stratum classifier on the full budget algebra `B` (`BTerm`). -/
def classify (lam0 a : ℕ) (t : BTerm) : Stratum :=
  classifyN lam0 a (elimComp t)

theorem classifyN_valid (lam0 a : ℕ) (t : NTerm) : (classifyN lam0 a t).Valid := by
  induction t with
  | const c => rcases c with _ | (_ | _) <;> trivial
  | var => exact le_rfl
  | lamOf _ ih => exact sLam_valid lam0 a ih
  | add _ _ ih1 ih2 => exact sAdd_valid ih1 ih2
  | mul _ _ ih1 ih2 => exact sMul_valid ih1 ih2
  | exp2 _ ih => exact sExp2_valid ih

theorem classify_valid (lam0 a : ℕ) (t : BTerm) : (classify lam0 a t).Valid :=
  classifyN_valid lam0 a (elimComp t)

/-- Soundness of `classifyN`: every `NTerm` satisfies its computed `Stratum` under any `LamLaw`. -/
theorem classifyN_sound {lamFn : ℕ → ℕ} (law : LamLaw lamFn) (t : NTerm) :
    Sat (classifyN (lamFn 0) law.a t) (evalN lamFn t) := by
  induction t with
  | const c =>
    rcases c with _ | (_ | c')
    · exact Ev.of_forall fun _ => rfl
    · exact ⟨⟨1, le_rfl, Ev.of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩, fun _ => Ev.of_forall fun _ => rfl⟩
    · refine ⟨⟨c' + 2, by omega, Ev.of_forall fun _ => ?_⟩, fun h => by simp at h⟩
      dsimp only [evalN]; simp only [↓reduceIte]; omega
  | var => exact Ev.of_forall fun _ => rfl
  | lamOf t ih => exact sLam_sound law (classifyN_valid _ _ t) ih
  | add t₁ t₂ ih1 ih2 => exact sAdd_sound (classifyN_valid _ _ t₁) (classifyN_valid _ _ t₂) ih1 ih2
  | mul t₁ t₂ ih1 ih2 => exact sMul_sound (classifyN_valid _ _ t₁) (classifyN_valid _ _ t₂) ih1 ih2
  | exp2 t ih => exact sExp2_sound (classifyN_valid _ _ t) ih

/-- Soundness of `classify` on the full budget algebra `B` (including arbitrary compositions). -/
theorem classify_sound {lamFn : ℕ → ℕ} (law : LamLaw lamFn) (t : BTerm) :
    Sat (classify (lamFn 0) law.a t) (eval lamFn t) := by
  have h := classifyN_sound law (elimComp t)
  exact Sat_congr (Ev.of_forall fun k => (evalN_elimComp lamFn t k)) h

/-- The three asymptotic growth regimes relative to `⌊log₂ k⌋`. -/
inductive GrowthClass where
  | subLog    -- `f(k) = o(log k)`
  | exactLog  -- `f(k) = Θ(log k)`
  | superLog  -- `f(k) = ω(log k)`
  deriving Repr, DecidableEq

/-- Complete decidable trichotomy of `Stratum` relative to `⌊log₂ k⌋ = ell (-1) k`. -/
def growthClass : Stratum → GrowthClass
  | .zero => .subLog
  | .posConst _ => .subLog
  | .lin L _ =>
      if L < -1 then .subLog
      else if L = -1 then .exactLog
      else .superLog
  | s => if s.levelInt < -1 then .subLog else .superLog

/-- Helper: `ell (-1) k = Nat.log 2 k`. -/
theorem ell_neg_one (k : ℕ) : ell (-1) k = Nat.log 2 k := rfl

/-- Soundness of the `subLog / exactLog / superLog` trichotomy for every valid stratum. -/
theorem growthClass_sound {s : Stratum} (hs : s.Valid) {f : ℕ → ℕ} (hf : Sat s f) :
    match growthClass s with
    | .subLog => ∀ M : ℕ, Ev (fun k => M * f k ≤ Nat.log 2 k)
    | .exactLog => ∃ c₁ c₂ : ℕ, 1 ≤ c₁ ∧ Ev (fun k => c₁ * Nat.log 2 k ≤ f k ∧ f k ≤ c₂ * Nat.log 2 k)
    | .superLog => ∀ M : ℕ, Ev (fun k => M * Nat.log 2 k ≤ f k) := by
  cases s with
  | zero =>
    intro M; exact hf.mono fun k h => by simp [h]
  | posConst _ =>
    intro M
    rcases hf.1 with ⟨C, _, hC⟩
    exact (hC.and (ell_tendsto (-1) (M * C))).mono fun k ⟨⟨_, hfC⟩, hM⟩ => by
      rw [ell_neg_one] at hM; exact le_trans (Nat.mul_le_mul_left M hfC) hM
  | lin L kind =>
    rcases Sat_lin_bounds hf with ⟨C, hC⟩
    dsimp only [growthClass]
    split_ifs with hlt heq
    · intro M
      have hlo := ell_little_o_of_lt hlt (M * C)
      exact (hC.and hlo).mono fun k ⟨⟨_, hfC⟩, hMC⟩ => by
        rw [ell_neg_one] at hMC
        have h1 : M * f k ≤ M * (C * ell L k) := Nat.mul_le_mul_left M hfC
        rw [← mul_assoc] at h1; exact le_trans h1 hMC
    · subst heq
      exact ⟨1, C, le_rfl, hC.mono fun k ⟨h1, h2⟩ => by rw [ell_neg_one] at h1 h2; simpa using ⟨h1, h2⟩⟩
    · intro M
      have hgt : (-1 : ℤ) < L := by omega
      have hlo := ell_little_o_of_lt hgt M
      exact (hC.and hlo).mono fun k ⟨⟨h1, _⟩, hM⟩ => by
        rw [ell_neg_one] at hM; exact le_trans hM h1
  | poly L =>
    dsimp only [growthClass, Stratum.levelInt]
    by_cases hlt : L < -1
    · simp only [hlt, ↓reduceIte]
      intro M
      have hhi := (Sat_bounds hs).1 rfl hf |>.2 M
      have hle := ell_le_ell_of_le (L₁ := L + 1) (L₂ := -1) (by omega)
      exact (hhi.and hle).mono fun k ⟨ha, hb⟩ => by
        simp only [Stratum.levelInt] at ha; rw [ell_neg_one] at hb; exact le_trans ha hb
    · simp only [hlt, ↓reduceIte]
      intro M
      have hge : (-1 : ℤ) ≤ L := by omega
      have hle := ell_le_ell_of_le hge
      exact ((hf.1 M).and hle).mono fun k ⟨ha, hb⟩ => by
        rw [ell_neg_one] at hb; exact le_trans (Nat.mul_le_mul_left M hb) ha
  | expOf s' =>
    dsimp only [growthClass]
    by_cases hlt : s'.expOf.levelInt < -1
    · simp only [hlt, ↓reduceIte]
      intro M
      have hhi := (Sat_bounds hs).1 rfl hf |>.2 M
      have hle := ell_le_ell_of_le (L₁ := s'.expOf.levelInt + 1) (L₂ := -1) (by omega)
      exact (hhi.and hle).mono fun k ⟨ha, hb⟩ => by
        rw [ell_neg_one] at hb; exact le_trans ha hb
    · simp only [hlt, ↓reduceIte]
      intro M
      have hge : (-1 : ℤ) ≤ s'.expOf.levelInt := by omega
      have hle := ell_le_ell_of_le hge
      have hsup := (Sat_bounds hs).2 rfl hf M
      exact (hsup.and hle).mono fun k ⟨ha, hb⟩ => by
        rw [ell_neg_one] at hb; exact le_trans (Nat.mul_le_mul_left M hb) ha

theorem bterm_superlog_dominates_linear {lamFn : ℕ → ℕ} (law : LamLaw lamFn)
    (t : BTerm) (hclass : growthClass (classify (lamFn 0) law.a t) = .superLog) (C : ℕ) :
    ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → C * Nat.log 2 k ≤ eval lamFn t k := by
  have h := growthClass_sound (classify_valid (lamFn 0) law.a t) (classify_sound law t)
  rw [hclass] at h
  exact h C

theorem bterm_exactlog_sandwich {lamFn : ℕ → ℕ} (law : LamLaw lamFn)
    (t : BTerm) (hclass : growthClass (classify (lamFn 0) law.a t) = .exactLog) :
    ∃ c₁ c₂ K₀ : ℕ, 1 ≤ c₁ ∧
      ∀ k, K₀ ≤ k → c₁ * Nat.log 2 k ≤ eval lamFn t k ∧ eval lamFn t k ≤ c₂ * Nat.log 2 k := by
  have h := growthClass_sound (classify_valid (lamFn 0) law.a t) (classify_sound law t)
  rw [hclass] at h
  rcases h with ⟨c₁, c₂, hc₁, K₀, hK₀⟩
  exact ⟨c₁, c₂, K₀, hc₁, hK₀⟩
/-- Certified lower-bound slope metadata tracked alongside `classifyN`:
    - `cLo`: eventual constant lower bound `cLo ≤ f(k)`
    - `slopeLo`: eventual linear-log lower bound `slopeLo · ⌊log₂ k⌋ ≤ f(k)`
    - `logSlopeLo`: eventual polynomial-degree lower bound `logSlopeLo · ⌊log₂ k⌋ ≤ ⌊log₂(f(k))⌋`. -/
structure SlopeInfo where
  cLo : ℕ
  slopeLo : ℕ
  logSlopeLo : ℕ
  deriving Repr, DecidableEq

/-- Semantic soundness predicate for `SlopeInfo` on a function `f : ℕ → ℕ`. -/
def SatSlope (si : SlopeInfo) (f : ℕ → ℕ) : Prop :=
  Ev (fun k => si.cLo ≤ f k) ∧
  Ev (fun k => si.slopeLo * Nat.log 2 k ≤ f k) ∧
  Ev (fun k => si.logSlopeLo * Nat.log 2 k ≤ Nat.log 2 (f k))

/-- Predicate testing whether a stratum grows at least as fast as `ell 1 k = 2^k`. -/
def Stratum.geExp1 : Stratum → Bool
  | .zero => false
  | .posConst _ => false
  | s => decide (1 ≤ s.levelInt)

/-- Computable lower-slope analyzer on composition-free `NTerm`s. -/
def slopeInfoN (lam0 a : ℕ) : NTerm → SlopeInfo
  | .const c => ⟨c, 0, 0⟩
  | .var => ⟨1, 0, 1⟩
  | .add t₁ t₂ =>
      let s₁ := slopeInfoN lam0 a t₁
      let s₂ := slopeInfoN lam0 a t₂
      ⟨s₁.cLo + s₂.cLo, s₁.slopeLo + s₂.slopeLo, max s₁.logSlopeLo s₂.logSlopeLo⟩
  | .mul t₁ t₂ =>
      let s₁ := slopeInfoN lam0 a t₁
      let s₂ := slopeInfoN lam0 a t₂
      let ls :=
        if 0 < s₁.logSlopeLo ∧ 0 < s₂.logSlopeLo then s₁.logSlopeLo + s₂.logSlopeLo
        else if 0 < s₁.cLo ∧ 0 < s₂.logSlopeLo then s₂.logSlopeLo
        else if 0 < s₂.cLo ∧ 0 < s₁.logSlopeLo then s₁.logSlopeLo
        else 0
      ⟨s₁.cLo * s₂.cLo, max (s₁.cLo * s₂.slopeLo) (s₂.cLo * s₁.slopeLo), ls⟩
  | .lamOf t =>
      let s := slopeInfoN lam0 a t
      let c' := if 1 ≤ s.cLo then a * Nat.log 2 s.cLo + 2 else min lam0 2
      let ls := if (classifyN lam0 a t).geExp1 then 1 else 0
      ⟨c', a * s.logSlopeLo, ls⟩
  | .exp2 t =>
      let s := slopeInfoN lam0 a t
      ⟨2 ^ s.cLo, s.slopeLo, s.slopeLo⟩

/-- Computable lower-slope analyzer on the full budget algebra `B`. -/
def slopeInfo (lam0 a : ℕ) (t : BTerm) : SlopeInfo :=
  slopeInfoN lam0 a (elimComp t)

/-- Elementary logarithmic superadditivity for `Nat.log 2`:
    `Nat.log 2 x + Nat.log 2 y ≤ Nat.log 2 (x * y)` for all `x, y ≥ 1`. -/
theorem nat_log2_add_le_mul {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Nat.log 2 x + Nat.log 2 y ≤ Nat.log 2 (x * y) := by
  apply Nat.le_log_of_pow_le (by norm_num)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (Nat.pow_log_le_self 2 (by omega))

/-- Any valid stratum with `geExp1 = true` eventually dominates `2^k = ell 1 k`. -/
theorem sat_geExp1_dominates_pow2 {s : Stratum} (hs : s.Valid) (hge : s.geExp1 = true)
    {f : ℕ → ℕ} (hf : Sat s f) :
    Ev (fun k => 2 ^ k ≤ f k) := by
  have hnb : s.IsBounded = false := by
    cases s <;> simp [Stratum.IsBounded, Stratum.geExp1] at hge ⊢
  have hl1 : (1 : ℤ) ≤ s.levelInt := by
    cases s <;> simp [Stratum.geExp1] at hge ⊢ <;> exact hge
  have hlow := ((Sat_bounds hs).1 hnb hf).1
  have hle := ell_le_ell_of_le hl1
  exact (hlow.and hle).mono fun k ⟨ha, hb⟩ => by
    have h2 : ell 1 k = 2 ^ k := by simp [ell, iterExp2]
    rw [h2] at hb
    exact le_trans hb ha

/-- Soundness of `slopeInfoN` under every binary-numeral length law `LamLaw`. -/
theorem slopeInfoN_sound {lamFn : ℕ → ℕ} (law : LamLaw lamFn) (t : NTerm) :
    SatSlope (slopeInfoN (lamFn 0) law.a t) (evalN lamFn t) := by
  induction t with
  | const c =>
    exact ⟨Ev.of_forall fun _ => le_rfl,
           Ev.of_forall fun _ => by simp [slopeInfoN, evalN],
           Ev.of_forall fun _ => by simp [slopeInfoN, evalN]⟩
  | var =>
    refine ⟨⟨1, fun k hk => hk⟩,
            Ev.of_forall fun _ => by simp [slopeInfoN, evalN],
            Ev.of_forall fun _ => by simp [slopeInfoN, evalN]⟩
  | add t₁ t₂ ih1 ih2 =>
    rcases ih1 with ⟨hc1, hs1, hl1⟩
    rcases ih2 with ⟨hc2, hs2, hl2⟩
    refine ⟨(hc1.and hc2).mono fun k ⟨h1, h2⟩ => Nat.add_le_add h1 h2,
            (hs1.and hs2).mono fun k ⟨h1, h2⟩ => ?_,
            (hl1.and hl2).mono fun k ⟨h1, h2⟩ => ?_⟩
    · dsimp only [slopeInfoN, evalN]; rw [Nat.add_mul]; exact Nat.add_le_add h1 h2
    · dsimp only [slopeInfoN, evalN]
      rcases max_choice (slopeInfoN (lamFn 0) law.a t₁).logSlopeLo
                        (slopeInfoN (lamFn 0) law.a t₂).logSlopeLo with hm | hm
      · rw [hm]; exact le_trans h1 (Nat.log_mono_right (Nat.le_add_right _ _))
      · rw [hm]; exact le_trans h2 (Nat.log_mono_right (Nat.le_add_left _ _))
  | mul t₁ t₂ ih1 ih2 =>
    rcases ih1 with ⟨hc1, hs1, hl1⟩
    rcases ih2 with ⟨hc2, hs2, hl2⟩
    refine ⟨(hc1.and hc2).mono fun k ⟨h1, h2⟩ => Nat.mul_le_mul h1 h2,
            ((hc1.and hs2).and (hc2.and hs1)).mono fun k ⟨⟨a1, b2⟩, ⟨a2, b1⟩⟩ => ?_,
            (((hc1.and hc2).and (hl1.and hl2)).and ⟨2, fun k hk => hk⟩).mono fun k ⟨⟨⟨a1, a2⟩, ⟨l1, l2⟩⟩, hk2⟩ => ?_⟩
    · dsimp only [slopeInfoN, evalN]
      rcases max_choice ((slopeInfoN (lamFn 0) law.a t₁).cLo * (slopeInfoN (lamFn 0) law.a t₂).slopeLo)
                        ((slopeInfoN (lamFn 0) law.a t₂).cLo * (slopeInfoN (lamFn 0) law.a t₁).slopeLo) with hm | hm
      · rw [hm, mul_assoc]; exact Nat.mul_le_mul a1 b2
      · rw [hm, mul_assoc, mul_comm (evalN lamFn t₁ k)]; exact Nat.mul_le_mul a2 b1
    · dsimp only [slopeInfoN, evalN]
      have hlogk : 1 ≤ Nat.log 2 k := by
        have h2 : Nat.log 2 2 = 1 := by decide
        rw [← h2]; exact Nat.log_mono_right hk2
      split_ifs with h12 h1 h2
      · have hpos1 : 1 ≤ evalN lamFn t₁ k := by
          have h1' : 1 ≤ Nat.log 2 (evalN lamFn t₁ k) := le_trans (Nat.mul_pos h12.1 hlogk) l1
          by_contra h0; have hz : evalN lamFn t₁ k = 0 := by omega
          rw [hz] at h1'; simp at h1'
        have hpos2 : 1 ≤ evalN lamFn t₂ k := by
          have h2' : 1 ≤ Nat.log 2 (evalN lamFn t₂ k) := le_trans (Nat.mul_pos h12.2 hlogk) l2
          by_contra h0; have hz : evalN lamFn t₂ k = 0 := by omega
          rw [hz] at h2'; simp at h2'
        rw [Nat.add_mul]
        exact le_trans (Nat.add_le_add l1 l2) (nat_log2_add_le_mul hpos1 hpos2)
      · have hpos1 : 1 ≤ evalN lamFn t₁ k := le_trans h1.1 a1
        have hle : evalN lamFn t₂ k ≤ evalN lamFn t₁ k * evalN lamFn t₂ k :=
          Nat.le_mul_of_pos_left _ hpos1
        exact le_trans l2 (Nat.log_mono_right hle)
      · have hpos2 : 1 ≤ evalN lamFn t₂ k := le_trans h2.1 a2
        have hle : evalN lamFn t₁ k ≤ evalN lamFn t₁ k * evalN lamFn t₂ k :=
          Nat.le_mul_of_pos_right _ hpos2
        exact le_trans l1 (Nat.log_mono_right hle)
      · simp
  | lamOf t ih =>
    rcases ih with ⟨hc, hs, hl⟩
    refine ⟨hc.mono fun k hk => ?_,
            (hl.and ⟨2, fun k hk => hk⟩).mono fun k ⟨hlk, hk2⟩ => ?_,
            ?_⟩
    · dsimp only [slopeInfoN, evalN]
      split_ifs with hc1
      · have hk1 : 1 ≤ evalN lamFn t k := le_trans hc1 hk
        have hlow := (law.hbound (evalN lamFn t k) hk1).1
        have hlogm := Nat.log_mono_right (b := 2) hk
        have hc0 := law.hc₀
        calc law.a * Nat.log 2 (slopeInfoN (lamFn 0) law.a t).cLo + 2
            ≤ law.a * Nat.log 2 (evalN lamFn t k) + law.c₀ :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hlogm) hc0
          _ ≤ lamFn (evalN lamFn t k) := hlow
      · by_cases h0 : evalN lamFn t k = 0
        · rw [h0]; exact Nat.min_le_left _ _
        · have hk1 : 1 ≤ evalN lamFn t k := by omega
          have hlow := (law.hbound (evalN lamFn t k) hk1).1
          have hc0 := law.hc₀
          exact le_trans (Nat.min_le_right _ _) (by omega)
    · dsimp only [slopeInfoN, evalN]
      by_cases hls0 : (slopeInfoN (lamFn 0) law.a t).logSlopeLo = 0
      · rw [hls0]; simp
      · have hlogk : 1 ≤ Nat.log 2 k := by
          have h2 : Nat.log 2 2 = 1 := by decide
          rw [← h2]; exact Nat.log_mono_right hk2
        have hpos : 1 ≤ evalN lamFn t k := by
          have h1' : 1 ≤ Nat.log 2 (evalN lamFn t k) :=
            le_trans (Nat.mul_pos (Nat.pos_of_ne_zero hls0) hlogk) hlk
          by_contra h0; have hz : evalN lamFn t k = 0 := by omega
          rw [hz] at h1'; simp at h1'
        have hlow := (law.hbound (evalN lamFn t k) hpos).1
        calc law.a * (slopeInfoN (lamFn 0) law.a t).logSlopeLo * Nat.log 2 k
            = law.a * ((slopeInfoN (lamFn 0) law.a t).logSlopeLo * Nat.log 2 k) := by ring
          _ ≤ law.a * Nat.log 2 (evalN lamFn t k) := Nat.mul_le_mul_left _ hlk
          _ ≤ lamFn (evalN lamFn t k) := le_trans (Nat.le_add_right _ law.c₀) hlow
    · dsimp only [slopeInfoN, evalN]
      split_ifs with hge
      · have hpow := sat_geExp1_dominates_pow2 (classifyN_valid _ _ t) hge (classifyN_sound law t)
        exact hpow.mono fun k hk => by
          have hk1 : 1 ≤ evalN lamFn t k := le_trans Nat.one_le_two_pow hk
          have hlog : k ≤ Nat.log 2 (evalN lamFn t k) := by
            have := Nat.log_mono_right (b := 2) hk
            rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
          have hlamk : k ≤ lamFn (evalN lamFn t k) := by
            have ha1 := law.ha
            have hlow := (law.hbound (evalN lamFn t k) hk1).1
            have : k ≤ law.a * Nat.log 2 (evalN lamFn t k) :=
              le_trans hlog (Nat.le_mul_of_pos_left _ ha1)
            omega
          simpa using Nat.log_mono_right (b := 2) hlamk
      · exact Ev.of_forall fun _ => by simp
  | exp2 t ih =>
    rcases ih with ⟨hc, hs, _⟩
    refine ⟨hc.mono fun k hk => Nat.pow_le_pow_right (by norm_num) hk,
            hs.mono fun k hk => le_trans hk (le_of_lt Nat.lt_two_pow_self),
            hs.mono fun k hk => ?_⟩
    dsimp only [slopeInfoN, evalN]
    rwa [Nat.log_pow (by norm_num : 1 < 2)]

/-- Soundness of `slopeInfo` on the full budget algebra `B`. -/
theorem slopeInfo_sound {lamFn : ℕ → ℕ} (law : LamLaw lamFn) (t : BTerm) :
    SatSlope (slopeInfo (lamFn 0) law.a t) (eval lamFn t) := by
  have h := slopeInfoN_sound law (elimComp t)
  rcases h with ⟨hc, hs, hl⟩
  refine ⟨hc.mono fun k hk => by rwa [evalN_elimComp] at hk,
          hs.mono fun k hk => by rwa [evalN_elimComp] at hk,
          hl.mono fun k hk => by rwa [evalN_elimComp] at hk⟩

/-- Structural invariant when `a ≥ 2`: `classifyN` never emits `lin L .shift` with `L < 0`. -/
def Stratum.NoNegShift : Stratum → Prop
  | .lin L .shift => 0 ≤ L
  | .expOf s => s.NoNegShift
  | _ => True

theorem sAddDom_noNegShift {sa sb : Stratum} (hvb : sb.Valid) (hnb : sb.NoNegShift) :
    (sAddDom sa sb).NoNegShift := by
  cases sb with
  | lin L k =>
    cases sa <;> cases k <;> simp [sAddDom, Stratum.NoNegShift, Stratum.Valid] at hvb hnb ⊢ <;> omega
  | expOf _ => exact hnb
  | _ => trivial

theorem sAddNonzero_noNegShift {s₁ s₂ : Stratum} (hv1 : s₁.Valid) (hv2 : s₂.Valid)
    (hn1 : s₁.NoNegShift) (hn2 : s₂.NoNegShift) :
    (sAddNonzero s₁ s₂).NoNegShift := by
  unfold sAddNonzero
  cases s₁.cmp s₂ with
  | lt => exact sAddDom_noNegShift hv2 hn2
  | gt => exact sAddDom_noNegShift hv1 hn1
  | eq =>
    cases s₁ with
    | expOf _ => exact hn1
    | _ => trivial

theorem sAdd_noNegShift {s₁ s₂ : Stratum} (hv1 : s₁.Valid) (hv2 : s₂.Valid)
    (hn1 : s₁.NoNegShift) (hn2 : s₂.NoNegShift) :
    (sAdd s₁ s₂).NoNegShift := by
  cases s₁ with
  | zero => exact hn2
  | posConst _ =>
    cases s₂ with
    | zero => exact hn1
    | posConst _ => trivial
    | _ => exact sAddNonzero_noNegShift hv1 hv2 hn1 hn2
  | _ =>
    cases s₂ with
    | zero => exact hn1
    | _ => exact sAddNonzero_noNegShift hv1 hv2 hn1 hn2

theorem sMulPos_noNegShift {ge2 : Bool} {s : Stratum} (hn : s.NoNegShift) :
    (sMulPos ge2 s).NoNegShift := by
  cases ge2 with
  | false => exact hn
  | true =>
    cases s with
    | expOf _ => exact hn
    | _ => trivial

theorem sMulUnbDom_noNegShift {sa sb : Stratum} (hnb : sb.NoNegShift) :
    (sMulUnbDom sa sb).NoNegShift := by
  cases sb with
  | expOf _ => exact hnb
  | _ => trivial

theorem sMulUnb_noNegShift {s₁ s₂ : Stratum} (hv1 : s₁.Valid) (hv2 : s₂.Valid)
    (hn1 : s₁.NoNegShift) (hn2 : s₂.NoNegShift) :
    (sMulUnb s₁ s₂).NoNegShift := by
  unfold sMulUnb
  cases s₁.cmp s₂ with
  | lt => exact sMulUnbDom_noNegShift hn2
  | gt => exact sMulUnbDom_noNegShift hn1
  | eq =>
    cases s₁ with
    | expOf a =>
      cases s₂ with
      | expOf b => exact sAdd_noNegShift hv1.2 hv2.2 hn1 hn2
      | _ => trivial
    | _ => trivial

theorem sMul_noNegShift {s₁ s₂ : Stratum} (hv1 : s₁.Valid) (hv2 : s₂.Valid)
    (hn1 : s₁.NoNegShift) (hn2 : s₂.NoNegShift) :
    (sMul s₁ s₂).NoNegShift := by
  cases s₁ with
  | zero => trivial
  | posConst _ =>
    cases s₂ with
    | zero => trivial
    | _ => exact sMulPos_noNegShift hn2
  | _ =>
    cases s₂ with
    | zero => trivial
    | posConst _ => exact sMulPos_noNegShift hn1
    | _ => exact sMulUnb_noNegShift hv1 hv2 hn1 hn2

theorem sLam_noNegShift {lam0 a : ℕ} (ha : 2 ≤ a) {s : Stratum} (hn : s.NoNegShift) :
    (sLam lam0 a s).NoNegShift := by
  cases s with
  | zero => trivial
  | posConst _ => trivial
  | lin L k => simp [sLam, ha, Stratum.NoNegShift]
  | poly L => trivial
  | expOf e => exact hn

theorem sExp2_noNegShift {s : Stratum} (hn : s.NoNegShift) : (sExp2 s).NoNegShift := by
  cases s with
  | zero => trivial
  | posConst _ => trivial
  | lin L k => cases k <;> trivial
  | poly L => trivial
  | expOf e => exact hn

theorem classifyN_noNegShift {lam0 a : ℕ} (ha : 2 ≤ a) (t : NTerm) :
    (classifyN lam0 a t).NoNegShift := by
  induction t with
  | const c => rcases c with _ | (_ | _) <;> trivial
  | var => trivial
  | lamOf _ ih => exact sLam_noNegShift ha ih
  | add t₁ t₂ ih1 ih2 =>
    exact sAdd_noNegShift (classifyN_valid _ _ t₁) (classifyN_valid _ _ t₂) ih1 ih2
  | mul t₁ t₂ ih1 ih2 =>
    exact sMul_noNegShift (classifyN_valid _ _ t₁) (classifyN_valid _ _ t₂) ih1 ih2
  | exp2 _ ih => exact sExp2_noNegShift ih

private theorem sAddDom_eq_lin {sa sb : Stratum} {L : ℤ} {k : LinKind}
    (h : sAddDom sa sb = .lin L k) : ∃ k', sb = .lin L k' := by
  cases sb with
  | lin L' k' =>
    cases sa <;> cases k' <;> simp [sAddDom] at h <;> exact ⟨_, by rw [h.1]⟩
  | _ => simp [sAddDom] at h

private theorem sAddDom_eq_poly {sa sb : Stratum} {L : ℤ}
    (h : sAddDom sa sb = .poly L) : sb = .poly L := by
  cases sb with
  | lin _ k' => cases sa <;> cases k' <;> simp [sAddDom] at h
  | poly L' => simp [sAddDom] at h; rw [h]
  | _ => simp [sAddDom] at h

private theorem sAdd_eq_lin {s₁ s₂ : Stratum} {L : ℤ} {k : LinKind}
    (h : sAdd s₁ s₂ = .lin L k) : (∃ k1, s₁ = .lin L k1) ∨ (∃ k2, s₂ = .lin L k2) := by
  have hunz : ∀ {a b : Stratum}, sAddNonzero a b = .lin L k →
      (∃ k1, a = .lin L k1) ∨ (∃ k2, b = .lin L k2) := by
    intro a b hab
    unfold sAddNonzero at hab
    cases hcmp : a.cmp b with
    | lt => rw [hcmp] at hab; exact Or.inr (sAddDom_eq_lin hab)
    | gt => rw [hcmp] at hab; exact Or.inl (sAddDom_eq_lin hab)
    | eq =>
      rw [hcmp] at hab
      cases a with
      | lin L' k' => simp at hab; exact Or.inl ⟨k', by rw [hab.1]⟩
      | _ => simp at hab
  cases s₁ with
  | zero => simp [sAdd] at h; exact Or.inr ⟨k, h⟩
  | posConst _ =>
    cases s₂ with
    | zero => simp [sAdd] at h
    | posConst _ => simp [sAdd] at h
    | _ => exact hunz h
  | _ =>
    cases s₂ with
    | zero => simp only [sAdd] at h; exact Or.inl ⟨k, h⟩
    | _ => exact hunz h

private theorem sAdd_eq_poly {s₁ s₂ : Stratum} {L : ℤ}
    (h : sAdd s₁ s₂ = .poly L) : s₁ = .poly L ∨ s₂ = .poly L := by
  have hunz : ∀ {a b : Stratum}, sAddNonzero a b = .poly L → a = .poly L ∨ b = .poly L := by
    intro a b hab
    unfold sAddNonzero at hab
    cases hcmp : a.cmp b with
    | lt => rw [hcmp] at hab; exact Or.inr (sAddDom_eq_poly hab)
    | gt => rw [hcmp] at hab; exact Or.inl (sAddDom_eq_poly hab)
    | eq =>
      rw [hcmp] at hab
      cases a with
      | lin _ _ => simp at hab
      | _ => exact Or.inl hab
  cases s₁ with
  | zero => simp [sAdd] at h; exact Or.inr h
  | posConst _ =>
    cases s₂ with
    | zero => simp [sAdd] at h
    | posConst _ => simp [sAdd] at h
    | _ => exact hunz h
  | _ =>
    cases s₂ with
    | zero => simp only [sAdd] at h; exact Or.inl h
    | _ => exact hunz h

private theorem sMulPos_eq_lin {g : Bool} {s : Stratum} {L : ℤ} {k : LinKind}
    (h : sMulPos g s = .lin L k) : ∃ k', s = .lin L k' := by
  cases g with
  | false => exact ⟨k, by simpa [sMulPos] using h⟩
  | true =>
    cases s with
    | lin L' k' => simp [sMulPos] at h; exact ⟨k', by rw [h.1]⟩
    | _ => simp [sMulPos] at h

private theorem sMulPos_eq_poly {g : Bool} {s : Stratum} {L : ℤ}
    (h : sMulPos g s = .poly L) : s = .poly L := by
  cases g with
  | false => simpa [sMulPos] using h
  | true => cases s <;> simp [sMulPos] at h ⊢; exact h

private theorem sMulUnb_ne_lin {s₁ s₂ : Stratum} {L : ℤ} {k : LinKind} :
    sMulUnb s₁ s₂ ≠ .lin L k := by
  unfold sMulUnb
  cases s₁.cmp s₂ with
  | lt => cases s₂ <;> simp [sMulUnbDom]
  | gt => cases s₁ <;> simp [sMulUnbDom]
  | eq => cases s₁ <;> cases s₂ <;> simp

private theorem sMulUnbDom_eq_poly0 {sa sb : Stratum} (hnb : sb.IsBounded = false)
    (h : sMulUnbDom sa sb = .poly 0) : (∃ k', sb = .lin 0 k') ∨ sb = .poly 0 := by
  cases sb with
  | lin L k => simp [sMulUnbDom, Stratum.levelInt] at h; exact Or.inl ⟨k, by rw [h]⟩
  | poly L => simp [sMulUnbDom, Stratum.levelInt] at h; exact Or.inr (by rw [h])
  | zero => simp [Stratum.IsBounded] at hnb
  | posConst _ => simp [Stratum.IsBounded] at hnb
  | expOf _ => simp [sMulUnbDom] at h

private theorem sMulUnb_eq_poly0 {s₁ s₂ : Stratum}
    (hnb1 : s₁.IsBounded = false) (hnb2 : s₂.IsBounded = false)
    (h : sMulUnb s₁ s₂ = .poly 0) :
    ((∃ k1, s₁ = .lin 0 k1) ∨ s₁ = .poly 0) ∨
    ((∃ k2, s₂ = .lin 0 k2) ∨ s₂ = .poly 0) := by
  unfold sMulUnb at h
  cases hcmp : s₁.cmp s₂ with
  | lt => rw [hcmp] at h; exact Or.inr (sMulUnbDom_eq_poly0 hnb2 h)
  | gt => rw [hcmp] at h; exact Or.inl (sMulUnbDom_eq_poly0 hnb1 h)
  | eq =>
    rw [hcmp] at h
    cases s₁ with
    | lin L k => simp [Stratum.levelInt] at h; exact Or.inl (Or.inl ⟨k, by rw [h]⟩)
    | poly L => simp [Stratum.levelInt] at h; exact Or.inl (Or.inr (by rw [h]))
    | zero => simp [Stratum.IsBounded] at hnb1
    | posConst _ => simp [Stratum.IsBounded] at hnb1
    | expOf a =>
      cases s₂ with
      | expOf b => simp at h
      | zero => simp [Stratum.IsBounded] at hnb2
      | posConst _ => simp [Stratum.IsBounded] at hnb2
      | lin L k =>
        simp [Stratum.cmp] at hcmp
        cases hc : compare (Stratum.expOf a).levelInt (Stratum.lin L k).levelInt <;>
          simp [hc] at hcmp
      | poly L =>
        simp [Stratum.cmp] at hcmp
        cases hc : compare (Stratum.expOf a).levelInt (Stratum.poly L).levelInt <;>
          simp [hc] at hcmp

private theorem sMul_eq_lin {s₁ s₂ : Stratum} {L : ℤ} {k : LinKind}
    (h : sMul s₁ s₂ = .lin L k) :
    (s₁ ≠ .zero ∧ ∃ k2, s₂ = .lin L k2) ∨ (s₂ ≠ .zero ∧ ∃ k1, s₁ = .lin L k1) := by
  cases s₁ with
  | zero => simp [sMul] at h
  | posConst g1 =>
    cases s₂ with
    | zero => simp [sMul] at h
    | _ => exact Or.inl ⟨by simp, sMulPos_eq_lin (by simpa [sMul] using h)⟩
  | _ =>
    cases s₂ with
    | zero => simp [sMul] at h
    | posConst g2 => exact Or.inr ⟨by simp, sMulPos_eq_lin (by simpa [sMul] using h)⟩
    | _ => exact absurd (by simpa [sMul] using h) sMulUnb_ne_lin

private theorem sMul_eq_poly0 {s₁ s₂ : Stratum}
    (h : sMul s₁ s₂ = .poly 0) :
    ((∃ k1, s₁ = .lin 0 k1) ∨ s₁ = .poly 0) ∨
    ((∃ k2, s₂ = .lin 0 k2) ∨ s₂ = .poly 0) := by
  cases s₁ with
  | zero => simp [sMul] at h
  | posConst g1 =>
    cases s₂ with
    | zero => simp [sMul] at h
    | _ => exact Or.inr (Or.inr (sMulPos_eq_poly (by simpa [sMul] using h)))
  | _ =>
    cases s₂ with
    | zero => simp [sMul] at h
    | posConst g2 => exact Or.inl (Or.inr (sMulPos_eq_poly (by simpa [sMul] using h)))
    | _ => exact sMulUnb_eq_poly0 rfl rfl (by simpa [sMul] using h)

/-- **Exact lower-slope completeness for `a ≥ 2`:**
    For every fully parenthesized prefix grammar (`a = c_min ≥ 2`, `lam0 ≥ 1`) and every
    composition-free `NTerm`, the slope analyzer `slopeInfoN` certifies:
    1. Every non-zero term has `cLo ≥ 1`;
    2. Every `exactLog` (`lin (-1) _`) term has `slopeLo ≥ a`;
    3. Every level-`0` (`lin 0 _` or `poly 0`) term has `logSlopeLo ≥ 1`. -/
theorem slopeInfoN_complete {lam0 a : ℕ} (hlam0 : 1 ≤ lam0) (ha : 2 ≤ a) (t : NTerm) :
    (classifyN lam0 a t ≠ .zero → 1 ≤ (slopeInfoN lam0 a t).cLo) ∧
    ((∃ k, classifyN lam0 a t = .lin (-1) k) → a ≤ (slopeInfoN lam0 a t).slopeLo) ∧
    (((∃ k, classifyN lam0 a t = .lin 0 k) ∨ classifyN lam0 a t = .poly 0) →
      1 ≤ (slopeInfoN lam0 a t).logSlopeLo) := by
  induction t with
  | const c =>
    rcases c with _ | (_ | c')
    · refine ⟨fun h => absurd rfl h, ?_, ?_⟩
      · rintro ⟨_, h⟩; simp [classifyN] at h
      · rintro (⟨_, h⟩ | h) <;> simp [classifyN] at h
    · refine ⟨fun _ => by simp [slopeInfoN], ?_, ?_⟩
      · rintro ⟨_, h⟩; simp [classifyN] at h
      · rintro (⟨_, h⟩ | h) <;> simp [classifyN] at h
    · refine ⟨fun _ => by simp [slopeInfoN], ?_, ?_⟩
      · rintro ⟨_, h⟩; simp [classifyN] at h
      · rintro (⟨_, h⟩ | h) <;> simp [classifyN] at h
  | var =>
    refine ⟨fun _ => le_rfl, ?_, fun _ => le_rfl⟩
    rintro ⟨_, h⟩; simp [classifyN] at h
  | add t₁ t₂ ih1 ih2 =>
    rcases ih1 with ⟨hc1, hs1, hl1⟩
    rcases ih2 with ⟨hc2, hs2, hl2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hne
      dsimp only [slopeInfoN]
      by_cases h1 : classifyN lam0 a t₁ = .zero
      · have h2 : classifyN lam0 a t₂ ≠ .zero := by
          intro h2; apply hne; simp [classifyN, sAdd, h1, h2]
        have := hc2 h2; omega
      · have := hc1 h1; omega
    · rintro ⟨k, hk⟩
      dsimp only [slopeInfoN]
      rcases sAdd_eq_lin hk with h1 | h2
      · have := hs1 h1; omega
      · have := hs2 h2; omega
    · intro h0
      dsimp only [slopeInfoN]
      have hor : ((∃ k1, classifyN lam0 a t₁ = .lin 0 k1) ∨ classifyN lam0 a t₁ = .poly 0) ∨
                 ((∃ k2, classifyN lam0 a t₂ = .lin 0 k2) ∨ classifyN lam0 a t₂ = .poly 0) := by
        rcases h0 with ⟨k, hk⟩ | hk
        · rcases sAdd_eq_lin hk with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h2)
        · rcases sAdd_eq_poly hk with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h2)
      rcases hor with h1 | h2
      · exact le_trans (hl1 h1) (le_max_left _ _)
      · exact le_trans (hl2 h2) (le_max_right _ _)
  | mul t₁ t₂ ih1 ih2 =>
    rcases ih1 with ⟨hc1, hs1, hl1⟩
    rcases ih2 with ⟨hc2, hs2, hl2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hne
      dsimp only [slopeInfoN]
      have h1 : classifyN lam0 a t₁ ≠ .zero := by
        intro h1; apply hne; simp [classifyN, sMul, h1]
      have h2 : classifyN lam0 a t₂ ≠ .zero := by
        intro h2; apply hne; cases classifyN lam0 a t₁ <;> simp [classifyN, sMul, h2]
      exact Nat.mul_pos (hc1 h1) (hc2 h2)
    · rintro ⟨k, hk⟩
      dsimp only [slopeInfoN]
      dsimp only [classifyN] at hk
      rcases sMul_eq_lin hk with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact le_trans (le_trans (hs2 h2) (Nat.le_mul_of_pos_left _ (hc1 h1))) (le_max_left _ _)
      · exact le_trans (le_trans (hs1 h1) (Nat.le_mul_of_pos_left _ (hc2 h2))) (le_max_right _ _)
    · intro h0
      dsimp only [slopeInfoN]
      have hne1 : classifyN lam0 a t₁ ≠ .zero := by
        intro hz
        rcases h0 with ⟨_, hk⟩ | hk <;> simp [classifyN, sMul, hz] at hk
      have hne2 : classifyN lam0 a t₂ ≠ .zero := by
        intro hz
        rcases h0 with ⟨_, hk⟩ | hk <;> (cases classifyN lam0 a t₁ <;> simp [classifyN, sMul, hz] at hk)
      have hor : ((∃ k1, classifyN lam0 a t₁ = .lin 0 k1) ∨ classifyN lam0 a t₁ = .poly 0) ∨
                 ((∃ k2, classifyN lam0 a t₂ = .lin 0 k2) ∨ classifyN lam0 a t₂ = .poly 0) := by
        rcases h0 with ⟨k, hk⟩ | hk
        · dsimp only [classifyN] at hk
          rcases sMul_eq_lin hk with ⟨_, h2⟩ | ⟨_, h1⟩
          · exact Or.inr (Or.inl h2)
          · exact Or.inl (Or.inl h1)
        · dsimp only [classifyN] at hk
          exact sMul_eq_poly0 hk
      have h1c := hc1 hne1
      have h2c := hc2 hne2
      rcases hor with h1 | h2
      · have hl := hl1 h1
        split_ifs <;> omega
      · have hl := hl2 h2
        split_ifs <;> omega
  | lamOf t ih =>
    rcases ih with ⟨hc, hs, hl⟩
    have hv := classifyN_valid lam0 a t
    refine ⟨?_, ?_, ?_⟩
    · intro _
      dsimp only [slopeInfoN]
      split_ifs <;> omega
    · rintro ⟨k, hk⟩
      dsimp only [slopeInfoN]
      dsimp only [classifyN] at hk
      have h0 : (∃ k', classifyN lam0 a t = .lin 0 k') ∨ classifyN lam0 a t = .poly 0 := by
        cases hst : classifyN lam0 a t with
        | zero => rw [hst] at hk; simp [sLam] at hk
        | posConst _ => rw [hst] at hk; simp [sLam] at hk
        | lin L k' =>
          rw [hst] at hk; simp [sLam] at hk
          have : L = 0 := by omega
          exact Or.inl ⟨k', by rw [this]⟩
        | poly L =>
          rw [hst] at hk; simp [sLam] at hk
          have : L = 0 := by omega
          exact Or.inr (by rw [this])
        | expOf e =>
          rw [hst] at hk hv; simp [sLam] at hk
          rw [hk] at hv; exact absurd hv.1 (by simp [Stratum.IsSuper])
      have hge1 := hl h0
      exact le_trans (Nat.le_mul_of_pos_right a hge1) le_rfl
    · intro h0
      dsimp only [slopeInfoN]
      have hge : (classifyN lam0 a t).geExp1 = true := by
        rcases h0 with ⟨k, hk⟩ | hk
        · dsimp only [classifyN] at hk
          cases hst : classifyN lam0 a t with
          | zero => rw [hst] at hk; simp [sLam] at hk
          | posConst _ => rw [hst] at hk; simp [sLam] at hk
          | lin L k' =>
            rw [hst] at hk; simp [sLam] at hk
            rcases hk with ⟨hL, _⟩
            have hL1 : L = 1 := by omega
            subst hL1; rfl
          | poly L =>
            rw [hst] at hk; simp [sLam] at hk
            rcases hk with ⟨hL, _⟩
            have hL1 : L = 1 := by omega
            subst hL1; rfl
          | expOf e =>
            rw [hst] at hk hv; simp [sLam] at hk
            rw [hk] at hv; exact absurd hv.1 (by simp [Stratum.IsSuper])
        · dsimp only [classifyN] at hk
          cases hst : classifyN lam0 a t with
          | zero => rw [hst] at hk; simp [sLam] at hk
          | posConst _ => rw [hst] at hk; simp [sLam] at hk
          | lin _ _ => rw [hst] at hk; simp [sLam] at hk
          | poly _ => rw [hst] at hk; simp [sLam] at hk
          | expOf e =>
            rw [hst] at hk; simp [sLam] at hk
            subst hk; simp [Stratum.geExp1, Stratum.levelInt]
      simp [hge]
  | exp2 t ih =>
    rcases ih with ⟨hc, hs, hl⟩
    have hv := classifyN_valid lam0 a t
    have hn := classifyN_noNegShift (lam0 := lam0) ha t
    refine ⟨fun _ => Nat.one_le_two_pow, ?_, ?_⟩
    · rintro ⟨k, hk⟩
      dsimp only [classifyN] at hk
      cases hst : classifyN lam0 a t with
      | zero => rw [hst] at hk; simp [sExp2] at hk
      | posConst _ => rw [hst] at hk; simp [sExp2] at hk
      | lin L k' =>
        rw [hst] at hk hv hn
        cases k' with
        | exact => simp [sExp2] at hk; simp [Stratum.Valid] at hv; omega
        | shift => simp [sExp2] at hk; simp [Stratum.NoNegShift] at hn; omega
        | plus => simp [sExp2] at hk
      | poly _ => rw [hst] at hk; simp [sExp2] at hk
      | expOf _ => rw [hst] at hk; simp [sExp2] at hk
    · intro h0
      dsimp only [slopeInfoN]
      have hm1 : ∃ k', classifyN lam0 a t = .lin (-1) k' := by
        rcases h0 with ⟨k, hk⟩ | hk
        · dsimp only [classifyN] at hk
          cases hst : classifyN lam0 a t with
          | zero => rw [hst] at hk; simp [sExp2] at hk
          | posConst _ => rw [hst] at hk; simp [sExp2] at hk
          | lin L k' =>
            rw [hst] at hk
            cases k' <;> simp [sExp2] at hk
            · rcases hk with ⟨hL, _⟩; exact ⟨.exact, by congr 1; omega⟩
            · rcases hk with ⟨hL, _⟩; exact ⟨.shift, by congr 1; omega⟩
          | poly _ => rw [hst] at hk; simp [sExp2] at hk
          | expOf _ => rw [hst] at hk; simp [sExp2] at hk
        · dsimp only [classifyN] at hk
          cases hst : classifyN lam0 a t with
          | zero => rw [hst] at hk; simp [sExp2] at hk
          | posConst _ => rw [hst] at hk; simp [sExp2] at hk
          | lin L k' =>
            rw [hst] at hk
            cases k' <;> simp [sExp2] at hk
            exact ⟨.plus, by congr 1; omega⟩
          | poly _ => rw [hst] at hk; simp [sExp2] at hk
          | expOf _ => rw [hst] at hk; simp [sExp2] at hk
      have := hs hm1
      omega
theorem bterm_exactlog_slope_dominates {lamFn : ℕ → ℕ} (law : LamLaw lamFn) (t : BTerm)
    {C : ℕ} (hC : C ≤ (slopeInfo (lamFn 0) law.a t).slopeLo) :
    ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → C * Nat.log 2 k ≤ eval lamFn t k := by
  obtain ⟨K₀, hK₀⟩ := (slopeInfo_sound law t).2.1
  exact ⟨K₀, fun k hk => le_trans (Nat.mul_le_mul_right _ hC) (hK₀ k hk)⟩
theorem bterm_non_sublog_dominates_a {lamFn : ℕ → ℕ} (law : LamLaw lamFn) (ha : 2 ≤ law.a)
    (t : BTerm) (hnot : growthClass (classify (lamFn 0) law.a t) ≠ .subLog) :
    ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → law.a * Nat.log 2 k ≤ eval lamFn t k := by
  cases hgc : growthClass (classify (lamFn 0) law.a t) with
  | subLog => exact absurd hgc hnot
  | superLog => exact bterm_superlog_dominates_linear law t hgc law.a
  | exactLog =>
    have hlin : ∃ k, classifyN (lamFn 0) law.a (elimComp t) = .lin (-1) k := by
      dsimp only [classify] at hgc
      cases hs : classifyN (lamFn 0) law.a (elimComp t) with
      | zero => rw [hs] at hgc; simp [growthClass] at hgc
      | posConst _ => rw [hs] at hgc; simp [growthClass] at hgc
      | lin L k =>
        rw [hs] at hgc; simp [growthClass] at hgc
        split_ifs at hgc with h1 h2
        exact ⟨k, by rw [h2]⟩
      | poly _ => rw [hs] at hgc; simp [growthClass] at hgc; split_ifs at hgc
      | expOf _ => rw [hs] at hgc; simp [growthClass] at hgc; split_ifs at hgc
    have hsl := (slopeInfoN_complete law.hzero ha (elimComp t)).2.1 hlin
    exact bterm_exactlog_slope_dominates law t hsl

/-- Canonical graph construction, syntactic recursion including composition. -/
def graph : BTerm → ℕ → ℕ → Prop
  | .var, k, v => v = k
  | .const c, _, v => v = c
  | .lam, k, v => v = numLen k
  | .add a b, k, v => ∃ i j, graph a k i ∧ graph b k j ∧ v = i + j
  | .mul a b, k, v => ∃ i j, graph a k i ∧ graph b k j ∧ v = i * j
  | .comp a b, k, v => ∃ j, graph b k j ∧ graph a j v
  | .exp2 a, k, v => ∃ i, graph a k i ∧ v = 2^i

theorem graph_iff (t : BTerm) (k v : ℕ) : graph t k v ↔ v = eval numLen t k := by
  induction t generalizing k v <;> simp_all [graph, eval]

def concreteLaw : LamLaw numLen where
  a := 14
  b := 18
  c₀ := 16
  c₁ := 20
  ha := by decide
  hab := by decide
  hc₀ := by decide
  hvalid := .inr (by decide)
  hbound := numLen_bounds
  hzero := by simp [numLen]

def small (t : BTerm) := growthClass (classify (numLen 0) concreteLaw.a t) = .subLog

theorem graph_split (t : BTerm) :
    (small t ∧ ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ v, graph t k v → M * v ≤ Nat.log 2 k) ∨
    (¬ small t ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ v, graph t k v → 14 * Nat.log 2 k ≤ v) := by
  by_cases hs : small t
  · left
    refine ⟨hs, fun M => ?_⟩
    have h := growthClass_sound (classify_valid _ _ t) (classify_sound concreteLaw t)
    unfold small at hs
    rw [hs] at h
    obtain ⟨K, hk⟩ := h M
    exact ⟨K, fun k hK v hv => (graph_iff _ _ _ |>.mp hv).symm ▸ hk k hK⟩
  · right
    obtain ⟨K,hK⟩ := bterm_non_sublog_dominates_a concreteLaw (by decide) t hs
    refine ⟨hs, K, fun k hk v hv => ?_⟩
    rw [(graph_iff _ _ _).mp hv]
    exact hK k hk

/-- Character ledger. Fields use binary gamma on lengths and on local distances. -/
def gammaSize (n : ℕ) := 2 * Nat.log 2 n + 1
def back (n : ℕ) := 1 + gammaSize n

def localCosts : List ℕ := [
  1 + back 1 + "001.".length,
  1 + back 1 + "f".length,
  1 + back 1 + back 3 + "01001.".length,
  1 + back 1 + "f".length,
  1 + back 1 + back 5]

theorem localCosts_ok : localCosts = [7,4,13,4,9] ∧ localCosts.sum = 37 := by decide

def price (s i : ℕ) :=
  let h := Nat.log s i + 1
  localCosts.sum + 1 + gammaSize h + h

def weight (w : List Bool) := (w.map digitCost).sum

theorem price_total (s a b : ℕ) (idx : List Bool → ℕ) (ws : List (List Bool))
    (check : ∀ w ∈ ws, b * price s (idx w) ≤ a * weight w) :
    b * (ws.map (fun w => price s (idx w))).sum ≤ a * weight ws.flatten := by
  induction ws with
  | nil => simp [weight]
  | cons w ws ih =>
    have h := check w (by simp)
    have h' := ih (fun v hv => check v (by simp [hv]))
    simpa [weight, mul_add] using Nat.add_le_add h h'

theorem half_mass : (1:ℚ)/128^(zCost/2) + 1/128^(oCost/2) < 1 := by
  rw [lengths.1, lengths.2]
  norm_num

theorem counter_regression :
    ((2:ℕ)^20-1)/11 = 95325 ∧ ((2:ℕ)^20-1)%11 = 0 ∧ 1 + 95325*11 = (2:ℕ)^20 := by decide

end BoundedLobWindow

#print axioms BoundedLobWindow.graph_split
#print axioms BoundedLobWindow.block_mass
#print axioms BoundedLobWindow.runChunks_ok
#print axioms BoundedLobWindow.lengths
#print axioms BoundedLobWindow.numLen_bounds
#print axioms BoundedLobWindow.graph_iff
#print axioms BoundedLobWindow.classify_sound
#print axioms BoundedLobWindow.growthClass_sound
#print axioms BoundedLobWindow.slopeInfoN_complete
#print axioms BoundedLobWindow.localCosts_ok
#print axioms BoundedLobWindow.price_total
#print axioms BoundedLobWindow.half_mass
#print axioms BoundedLobWindow.counter_regression
