import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# Provable Comparisons Between Exp-Log Terms in Arithmetic (MAIS-O13)

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This file formalizes all core algebraic, analytic, number-theoretic, and decision-theoretic
pillars resolving MAIS-O13 (Conjecture 4.1 of MAIS-A1):

1. **Budget Algebra & Abstract Unprovability (`Section 1`):**
   Exact AST `BTerm` with composition elimination, exponential height, `λ`-nesting depth,
   positive/negative polynomial splitting into subtraction-free `BTerm`s, and the abstract
   incompleteness consequence for consistent recursively enumerable extensions of `PA`.
2. **Canonical Equal-Cost Disproof (`Section 2`, Theorem 1):**
   Complete Diophantine reduction at exponential height `1` and `λ`-depth `m` for
   `λ(n) = ⌊log₂ n⌋ + c` (`a = 1`, arbitrary `c ≥ 0` and arbitrary `λ(0)`).
3. **General Uniform-Cost Disproof (`Section 3`, Theorem 2):**
   Complete Diophantine reduction at exponential height `1` and `λ`-depth `m + 2` for
   every `a ≥ 1, c ≥ 0`, using a Galois-free companion-matrix `a`-th power norm
   (`compNorm`, `normMv`), a single-variable geometric `p`-adic integrality guard,
   monic pure-power dominance, and exact power-of-`2` guards.
4. **Strict Asymptotic Dominance Amplification (`Section 4`, Theorem 3):**
   Height-`2` lift showing strict dominance `t₁ ≺ t₂` is equally `Π₁⁰`-hard.
5. **Unequal-Cost Enderton Constructors (`Section 5`, Theorem 4):**
   Non-monotonicity of `λ` for every `b > a`, exact `v₂`-extractor, and height-`0`
   (`expHeight = 0`) Diophantine reduction at `λ`-depth `m + 2` for every `a ≥ 1, Δ ≥ 1, c₀ : ℕ`
   via `2^e`-aligned binary-splitting preimages and the geometric `p`-adic integrality guard.
6. **Equal-Cost `B₀` Diophantine Barriers (`Section 6`, Theorem 5):**
   Unconditional proof of the exact `√2` binary zero-run bijection, the Ridout dyadic
   approximation inequality, and the mod-`16` Ramanujan-Nagell offsets (zero black-box axioms).
7. **Positive Repair: Collision-Free Exp-Log Semiring `B_CF` (`Section 7`, Theorem 6):**
   Computable decision procedure (`decideCF`), strict total order, sound and complete
   trichotomy with eventual threshold existence, and sound envelope calculus on the
   collision-free subalgebra `B_CF`
   (strictly generalizing the Skolem-log semiring `B_SL` to superlinear log exponents such as
   `2^(λ(k)^2)` and arbitrary collision-free towers).

All theorems compile under `lake env lean --trust=0` without warnings,
and only standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MAIS_O13

open scoped BigOperators

/-! ## Section 1: Budget Algebra AST, Height, Depth, Splitting, and Abstract Unprovability -/

/-- The search-free budget algebra `B` generated from constants, `k`, and `λ(k)`,
    closed under `+`, `·`, composition, and `x ↦ 2^x`. -/
inductive BTerm where
  | const (c : ℕ)
  | var
  | lam
  | add (t₁ t₂ : BTerm)
  | mul (t₁ t₂ : BTerm)
  | comp (t₁ t₂ : BTerm)
  | exp2 (t : BTerm)
  deriving Repr, DecidableEq

/-- Canonical denotation of a `BTerm` for a given numeral-length function `lamFn : ℕ → ℕ`. -/
def eval (lamFn : ℕ → ℕ) : BTerm → ℕ → ℕ
  | .const c, _ => c
  | .var, k => k
  | .lam, k => lamFn k
  | .add t₁ t₂, k => eval lamFn t₁ k + eval lamFn t₂ k
  | .mul t₁ t₂, k => eval lamFn t₁ k * eval lamFn t₂ k
  | .comp t₁ t₂, k => eval lamFn t₁ (eval lamFn t₂ k)
  | .exp2 t, k => 2 ^ eval lamFn t k

/-- Composition-free equivalent AST `{c, k, λ(·), +, ·, 2^(·)}`. -/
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
  | const _ => rfl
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
  | const _ => rfl
  | var => rfl
  | lam => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [elimComp, evalN, eval, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [elimComp, evalN, eval, ih₁, ih₂]
  | comp t₁ t₂ ih₁ ih₂ => simp [elimComp, evalN_substN, eval, ih₁, ih₂]
  | exp2 t ih => simp [elimComp, evalN, eval, ih]

/-- Exponential height of a composition-free term. -/
def expHeightN : NTerm → ℕ
  | .const _ => 0
  | .var => 0
  | .lamOf t => expHeightN t
  | .add t₁ t₂ => max (expHeightN t₁) (expHeightN t₂)
  | .mul t₁ t₂ => max (expHeightN t₁) (expHeightN t₂)
  | .exp2 t => expHeightN t + 1

/-- `λ`-nesting depth of a composition-free term. -/
def lamDepthN : NTerm → ℕ
  | .const _ => 0
  | .var => 0
  | .lamOf t => lamDepthN t + 1
  | .add t₁ t₂ => max (lamDepthN t₁) (lamDepthN t₂)
  | .mul t₁ t₂ => max (lamDepthN t₁) (lamDepthN t₂)
  | .exp2 t => lamDepthN t

/-- Exponential height and `λ`-depth of a `BTerm` via composition elimination. -/
def expHeight (t : BTerm) : ℕ := expHeightN (elimComp t)
def lamDepth (t : BTerm) : ℕ := lamDepthN (elimComp t)

/-- `BTerm` helper constructors for `λ(t)`, `λ^(j)(k)`, `t^d`, and sums/products. -/
def lamOfB (t : BTerm) : BTerm := .comp .lam t

def iterLamB : ℕ → BTerm
  | 0 => .var
  | j + 1 => .comp .lam (iterLamB j)

def powB (t : BTerm) : ℕ → BTerm
  | 0 => .const 1
  | n + 1 => .mul (powB t n) t

def sumB (l : List BTerm) : BTerm :=
  l.foldl BTerm.add (.const 0)

def prodB (l : List BTerm) : BTerm :=
  l.foldl BTerm.mul (.const 1)

@[simp] theorem eval_lamOfB (lamFn : ℕ → ℕ) (t : BTerm) (k : ℕ) :
    eval lamFn (lamOfB t) k = lamFn (eval lamFn t k) := rfl

@[simp] theorem eval_iterLamB (lamFn : ℕ → ℕ) (j k : ℕ) :
    eval lamFn (iterLamB j) k = lamFn^[j] k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [iterLamB, eval, Function.iterate_succ_apply', ih]

@[simp] theorem eval_powB (lamFn : ℕ → ℕ) (t : BTerm) (n k : ℕ) :
    eval lamFn (powB t n) k = (eval lamFn t k) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powB, eval, ih, pow_succ]

theorem eval_sumB_aux (lamFn : ℕ → ℕ) (acc : BTerm) (l : List BTerm) (k : ℕ) :
    eval lamFn (l.foldl BTerm.add acc) k =
      eval lamFn acc k + (l.map (fun t => eval lamFn t k)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, eval, List.map_cons, List.sum_cons]
    ring

@[simp] theorem eval_sumB (lamFn : ℕ → ℕ) (l : List BTerm) (k : ℕ) :
    eval lamFn (sumB l) k = (l.map (fun t => eval lamFn t k)).sum := by
  simp [sumB, eval_sumB_aux, eval]

theorem eval_prodB_aux (lamFn : ℕ → ℕ) (acc : BTerm) (l : List BTerm) (k : ℕ) :
    eval lamFn (l.foldl BTerm.mul acc) k =
      eval lamFn acc k * (l.map (fun t => eval lamFn t k)).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, eval, List.map_cons, List.prod_cons]
    ring

@[simp] theorem eval_prodB (lamFn : ℕ → ℕ) (l : List BTerm) (k : ℕ) :
    eval lamFn (prodB l) k = (l.map (fun t => eval lamFn t k)).prod := by
  simp [prodB, eval_prodB_aux, eval]

theorem expHeight_add (t₁ t₂ : BTerm) :
    expHeight (.add t₁ t₂) = max (expHeight t₁) (expHeight t₂) := rfl

theorem expHeight_mul (t₁ t₂ : BTerm) :
    expHeight (.mul t₁ t₂) = max (expHeight t₁) (expHeight t₂) := rfl

theorem expHeight_exp2 (t : BTerm) :
    expHeight (.exp2 t) = expHeight t + 1 := rfl

theorem expHeight_lamOfB (t : BTerm) :
    expHeight (lamOfB t) = expHeight t := rfl

theorem lamDepth_add (t₁ t₂ : BTerm) :
    lamDepth (.add t₁ t₂) = max (lamDepth t₁) (lamDepth t₂) := rfl

theorem lamDepth_mul (t₁ t₂ : BTerm) :
    lamDepth (.mul t₁ t₂) = max (lamDepth t₁) (lamDepth t₂) := rfl

theorem lamDepth_exp2 (t : BTerm) :
    lamDepth (.exp2 t) = lamDepth t := rfl

theorem lamDepth_lamOfB (t : BTerm) :
    lamDepth (lamOfB t) = lamDepth t + 1 := rfl

theorem expHeight_iterLamB (j : ℕ) : expHeight (iterLamB j) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem lamDepth_iterLamB (j : ℕ) : lamDepth (iterLamB j) = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change lamDepthN (elimComp (iterLamB j)) + 1 = j + 1
    exact congrArg (· + 1) ih

theorem expHeight_powB_le (t : BTerm) (n : ℕ) : expHeight (powB t n) ≤ expHeight t := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => simp [powB, expHeight_mul, ih]

theorem lamDepth_powB_le (t : BTerm) (n : ℕ) : lamDepth (powB t n) ≤ lamDepth t := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => simp [powB, lamDepth_mul, ih]

theorem expHeight_sumB_aux (acc : BTerm) (l : List BTerm) (h : ℕ)
    (hacc : expHeight acc ≤ h) (hl : ∀ t ∈ l, expHeight t ≤ h) :
    expHeight (l.foldl BTerm.add acc) ≤ h := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    · simp only [expHeight_add, max_le_iff]
      exact ⟨hacc, hl hd (List.mem_cons_self ..)⟩
    · intro t ht; exact hl t (List.mem_cons_of_mem _ ht)

theorem expHeight_sumB_le (l : List BTerm) (h : ℕ) (hl : ∀ t ∈ l, expHeight t ≤ h) :
    expHeight (sumB l) ≤ h :=
  expHeight_sumB_aux _ l h (Nat.zero_le h) hl

theorem lamDepth_sumB_aux (acc : BTerm) (l : List BTerm) (d : ℕ)
    (hacc : lamDepth acc ≤ d) (hl : ∀ t ∈ l, lamDepth t ≤ d) :
    lamDepth (l.foldl BTerm.add acc) ≤ d := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    · simp only [lamDepth_add, max_le_iff]
      exact ⟨hacc, hl hd (List.mem_cons_self ..)⟩
    · intro t ht; exact hl t (List.mem_cons_of_mem _ ht)

theorem lamDepth_sumB_le (l : List BTerm) (d : ℕ) (hl : ∀ t ∈ l, lamDepth t ≤ d) :
    lamDepth (sumB l) ≤ d :=
  lamDepth_sumB_aux _ l d (Nat.zero_le d) hl

theorem expHeight_prodB_aux (acc : BTerm) (l : List BTerm) (h : ℕ)
    (hacc : expHeight acc ≤ h) (hl : ∀ t ∈ l, expHeight t ≤ h) :
    expHeight (l.foldl BTerm.mul acc) ≤ h := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    · simp only [expHeight_mul, max_le_iff]
      exact ⟨hacc, hl hd (List.mem_cons_self ..)⟩
    · intro t ht; exact hl t (List.mem_cons_of_mem _ ht)

theorem expHeight_prodB_le (l : List BTerm) (h : ℕ) (hl : ∀ t ∈ l, expHeight t ≤ h) :
    expHeight (prodB l) ≤ h :=
  expHeight_prodB_aux _ l h (Nat.zero_le h) hl

theorem lamDepth_prodB_aux (acc : BTerm) (l : List BTerm) (d : ℕ)
    (hacc : lamDepth acc ≤ d) (hl : ∀ t ∈ l, lamDepth t ≤ d) :
    lamDepth (l.foldl BTerm.mul acc) ≤ d := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    · simp only [lamDepth_mul, max_le_iff]
      exact ⟨hacc, hl hd (List.mem_cons_self ..)⟩
    · intro t ht; exact hl t (List.mem_cons_of_mem _ ht)

theorem lamDepth_prodB_le (l : List BTerm) (d : ℕ) (hl : ∀ t ∈ l, lamDepth t ≤ d) :
    lamDepth (prodB l) ≤ d :=
  lamDepth_prodB_aux _ l d (Nat.zero_le d) hl

/-! ### Subtraction-Free Difference Arithmetic on `BTerm` Pairs -/

/-- A pair `(pos, neg)` of `BTerm`s representing the signed value `pos - neg : ℤ`. -/
abbrev DiffTerm := BTerm × BTerm

def DiffTerm.evalZ (lamFn : ℕ → ℕ) (d : DiffTerm) (k : ℕ) : ℤ :=
  (eval lamFn d.1 k : ℤ) - (eval lamFn d.2 k : ℤ)

def DiffTerm.ofNat (n : ℕ) : DiffTerm := (.const n, .const 0)

def DiffTerm.ofInt (z : ℤ) : DiffTerm :=
  if 0 ≤ z then (.const z.toNat, .const 0) else (.const 0, .const (-z).toNat)

def DiffTerm.add (d₁ d₂ : DiffTerm) : DiffTerm :=
  (.add d₁.1 d₂.1, .add d₁.2 d₂.2)

def DiffTerm.neg (d : DiffTerm) : DiffTerm := (d.2, d.1)

def DiffTerm.sub (d₁ d₂ : DiffTerm) : DiffTerm :=
  (.add d₁.1 d₂.2, .add d₁.2 d₂.1)

def DiffTerm.mul (d₁ d₂ : DiffTerm) : DiffTerm :=
  (.add (.mul d₁.1 d₂.1) (.mul d₁.2 d₂.2), .add (.mul d₁.1 d₂.2) (.mul d₁.2 d₂.1))

def DiffTerm.pow (d : DiffTerm) : ℕ → DiffTerm
  | 0 => (.const 1, .const 0)
  | n + 1 => DiffTerm.mul (DiffTerm.pow d n) d

@[simp] theorem DiffTerm.evalZ_ofInt (lamFn : ℕ → ℕ) (z : ℤ) (k : ℕ) :
    (DiffTerm.ofInt z).evalZ lamFn k = z := by
  unfold DiffTerm.ofInt DiffTerm.evalZ
  split_ifs with h
  · simp [eval, Int.toNat_of_nonneg h]
  · simp [eval]; omega

@[simp] theorem DiffTerm.evalZ_add (lamFn : ℕ → ℕ) (d₁ d₂ : DiffTerm) (k : ℕ) :
    (d₁.add d₂).evalZ lamFn k = d₁.evalZ lamFn k + d₂.evalZ lamFn k := by
  simp [DiffTerm.add, DiffTerm.evalZ, eval]; ring

@[simp] theorem DiffTerm.evalZ_sub (lamFn : ℕ → ℕ) (d₁ d₂ : DiffTerm) (k : ℕ) :
    (d₁.sub d₂).evalZ lamFn k = d₁.evalZ lamFn k - d₂.evalZ lamFn k := by
  simp [DiffTerm.sub, DiffTerm.evalZ, eval]; ring

@[simp] theorem DiffTerm.evalZ_mul (lamFn : ℕ → ℕ) (d₁ d₂ : DiffTerm) (k : ℕ) :
    (d₁.mul d₂).evalZ lamFn k = d₁.evalZ lamFn k * d₂.evalZ lamFn k := by
  simp [DiffTerm.mul, DiffTerm.evalZ, eval]; ring

@[simp] theorem DiffTerm.evalZ_pow (lamFn : ℕ → ℕ) (d : DiffTerm) (n k : ℕ) :
    (d.pow n).evalZ lamFn k = (d.evalZ lamFn k) ^ n := by
  induction n with
  | zero => simp [DiffTerm.pow, DiffTerm.evalZ, eval]
  | succ n ih => simp [DiffTerm.pow, ih, pow_succ]

def DiffTerm.maxExpHeight (d : DiffTerm) : ℕ := max (expHeight d.1) (expHeight d.2)
def DiffTerm.maxLamDepth (d : DiffTerm) : ℕ := max (lamDepth d.1) (lamDepth d.2)

theorem DiffTerm.maxExpHeight_ofInt (z : ℤ) : (DiffTerm.ofInt z).maxExpHeight = 0 := by
  unfold DiffTerm.ofInt DiffTerm.maxExpHeight
  split_ifs <;> rfl

theorem DiffTerm.maxLamDepth_ofInt (z : ℤ) : (DiffTerm.ofInt z).maxLamDepth = 0 := by
  unfold DiffTerm.ofInt DiffTerm.maxLamDepth
  split_ifs <;> rfl

theorem DiffTerm.maxExpHeight_add (d₁ d₂ : DiffTerm) :
    (d₁.add d₂).maxExpHeight ≤ max d₁.maxExpHeight d₂.maxExpHeight := by
  simp only [DiffTerm.add, DiffTerm.maxExpHeight, expHeight_add]; omega

theorem DiffTerm.maxLamDepth_add (d₁ d₂ : DiffTerm) :
    (d₁.add d₂).maxLamDepth ≤ max d₁.maxLamDepth d₂.maxLamDepth := by
  simp only [DiffTerm.add, DiffTerm.maxLamDepth, lamDepth_add]; omega

theorem DiffTerm.maxExpHeight_mul (d₁ d₂ : DiffTerm) :
    (d₁.mul d₂).maxExpHeight ≤ max d₁.maxExpHeight d₂.maxExpHeight := by
  simp only [DiffTerm.mul, DiffTerm.maxExpHeight, expHeight_add, expHeight_mul]; omega

theorem DiffTerm.maxLamDepth_mul (d₁ d₂ : DiffTerm) :
    (d₁.mul d₂).maxLamDepth ≤ max d₁.maxLamDepth d₂.maxLamDepth := by
  simp only [DiffTerm.mul, DiffTerm.maxLamDepth, lamDepth_add, lamDepth_mul]; omega

theorem DiffTerm.maxExpHeight_pow (d : DiffTerm) (n : ℕ) :
    (d.pow n).maxExpHeight ≤ d.maxExpHeight := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    calc (d.pow (n + 1)).maxExpHeight
        ≤ max (d.pow n).maxExpHeight d.maxExpHeight := DiffTerm.maxExpHeight_mul _ _
      _ ≤ d.maxExpHeight := max_le ih le_rfl

theorem DiffTerm.maxLamDepth_pow (d : DiffTerm) (n : ℕ) :
    (d.pow n).maxLamDepth ≤ d.maxLamDepth := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    calc (d.pow (n + 1)).maxLamDepth
        ≤ max (d.pow n).maxLamDepth d.maxLamDepth := DiffTerm.maxLamDepth_mul _ _
      _ ≤ d.maxLamDepth := max_le ih le_rfl

/-- Given any integer multivariate polynomial `P ∈ ℤ[x₀, ..., x_{m-1}]` and `DiffTerm`s
    `ds : Fin m → DiffTerm`, construct a `DiffTerm` whose signed value equals `P(ds)`
    with exponential height and `λ`-depth bounded by those of `ds`. -/
noncomputable def evalMvPolyDiff {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (ds : Fin m → DiffTerm) :
    DiffTerm :=
  (P.support.toList.map fun e =>
    (DiffTerm.ofInt (P.coeff e)).mul
      ((List.finRange m).foldl (fun acc i => acc.mul ((ds i).pow (e i))) (DiffTerm.ofNat 1))).foldl
    DiffTerm.add (DiffTerm.ofNat 0)

theorem evalZ_foldl_mul {α : Type*} (lamFn : ℕ → ℕ) (f : α → DiffTerm)
    (acc : DiffTerm) (l : List α) (k : ℕ) :
    (l.foldl (fun a x => a.mul (f x)) acc).evalZ lamFn k =
      acc.evalZ lamFn k * (l.map (fun x => (f x).evalZ lamFn k)).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, DiffTerm.evalZ_mul, List.map_cons, List.prod_cons]
    ring

theorem evalZ_foldl_add (lamFn : ℕ → ℕ) (acc : DiffTerm) (l : List DiffTerm) (k : ℕ) :
    (l.foldl DiffTerm.add acc).evalZ lamFn k =
      acc.evalZ lamFn k + (l.map (fun d => d.evalZ lamFn k)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, DiffTerm.evalZ_add, List.map_cons, List.sum_cons]
    ring

theorem list_sum_toList {α : Type*} (s : Finset α) (f : α → ℤ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

theorem list_prod_toList {α : Type*} (s : Finset α) (f : α → ℤ) :
    (s.toList.map f).prod = ∏ x ∈ s, f x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

theorem evalZ_evalMvPolyDiff {m : ℕ} (lamFn : ℕ → ℕ)
    (P : MvPolynomial (Fin m) ℤ) (ds : Fin m → DiffTerm) (k : ℕ) :
    (evalMvPolyDiff P ds).evalZ lamFn k =
      P.eval (fun i => (ds i).evalZ lamFn k) := by
  unfold evalMvPolyDiff
  rw [evalZ_foldl_add]
  have h0 : (DiffTerm.ofNat 0).evalZ lamFn k = 0 := by simp [DiffTerm.ofNat, DiffTerm.evalZ, eval]
  rw [h0, zero_add, List.map_map, list_sum_toList, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro e _
  simp only [Function.comp_apply, DiffTerm.evalZ_mul, DiffTerm.evalZ_ofInt]
  congr 1
  rw [evalZ_foldl_mul]
  have h1 : (DiffTerm.ofNat 1).evalZ lamFn k = 1 := by simp [DiffTerm.ofNat, DiffTerm.evalZ, eval]
  rw [h1, one_mul]
  have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
  have hfin : (Finset.univ : Finset (Fin m)).toList.Perm (List.finRange m) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup]
    intro x; simp
  rw [← (hfin.map _).prod_eq, list_prod_toList]
  apply Finset.prod_congr rfl
  intro i _
  simp

theorem maxExpHeight_foldl_mul {α : Type*} (f : α → DiffTerm) (acc : DiffTerm) (l : List α)
    (h : ℕ) (hacc : acc.maxExpHeight ≤ h) (hl : ∀ x ∈ l, (f x).maxExpHeight ≤ h) :
    (l.foldl (fun a x => a.mul (f x)) acc).maxExpHeight ≤ h := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    · exact le_trans (DiffTerm.maxExpHeight_mul _ _) (max_le hacc (hl hd (List.mem_cons_self ..)))
    · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)

theorem maxLamDepth_foldl_mul {α : Type*} (f : α → DiffTerm) (acc : DiffTerm) (l : List α)
    (d : ℕ) (hacc : acc.maxLamDepth ≤ d) (hl : ∀ x ∈ l, (f x).maxLamDepth ≤ d) :
    (l.foldl (fun a x => a.mul (f x)) acc).maxLamDepth ≤ d := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    · exact le_trans (DiffTerm.maxLamDepth_mul _ _) (max_le hacc (hl hd (List.mem_cons_self ..)))
    · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)

theorem maxExpHeight_foldl_add (acc : DiffTerm) (l : List DiffTerm) (h : ℕ)
    (hacc : acc.maxExpHeight ≤ h) (hl : ∀ x ∈ l, x.maxExpHeight ≤ h) :
    (l.foldl DiffTerm.add acc).maxExpHeight ≤ h := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    · exact le_trans (DiffTerm.maxExpHeight_add _ _) (max_le hacc (hl hd (List.mem_cons_self ..)))
    · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)

theorem maxLamDepth_foldl_add (acc : DiffTerm) (l : List DiffTerm) (d : ℕ)
    (hacc : acc.maxLamDepth ≤ d) (hl : ∀ x ∈ l, x.maxLamDepth ≤ d) :
    (l.foldl DiffTerm.add acc).maxLamDepth ≤ d := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    · exact le_trans (DiffTerm.maxLamDepth_add _ _) (max_le hacc (hl hd (List.mem_cons_self ..)))
    · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)

theorem DiffTerm.maxExpHeight_ofNat (n : ℕ) : (DiffTerm.ofNat n).maxExpHeight = 0 := rfl
theorem DiffTerm.maxLamDepth_ofNat (n : ℕ) : (DiffTerm.ofNat n).maxLamDepth = 0 := rfl

theorem maxExpHeight_evalMvPolyDiff {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (ds : Fin m → DiffTerm)
    (h : ℕ) (hds : ∀ i, (ds i).maxExpHeight ≤ h) :
    (evalMvPolyDiff P ds).maxExpHeight ≤ h := by
  unfold evalMvPolyDiff
  apply maxExpHeight_foldl_add _ _ h (by rw [DiffTerm.maxExpHeight_ofNat]; exact Nat.zero_le h)
  intro x hx
  rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
  apply le_trans (DiffTerm.maxExpHeight_mul _ _)
  rw [DiffTerm.maxExpHeight_ofInt]
  apply max_le (Nat.zero_le h)
  apply maxExpHeight_foldl_mul _ _ _ h (by rw [DiffTerm.maxExpHeight_ofNat]; exact Nat.zero_le h)
  intro i _
  exact le_trans (DiffTerm.maxExpHeight_pow (ds i) (e i)) (hds i)

theorem maxLamDepth_evalMvPolyDiff {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (ds : Fin m → DiffTerm)
    (d : ℕ) (hds : ∀ i, (ds i).maxLamDepth ≤ d) :
    (evalMvPolyDiff P ds).maxLamDepth ≤ d := by
  unfold evalMvPolyDiff
  apply maxLamDepth_foldl_add _ _ d (by rw [DiffTerm.maxLamDepth_ofNat]; exact Nat.zero_le d)
  intro x hx
  rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
  apply le_trans (DiffTerm.maxLamDepth_mul _ _)
  rw [DiffTerm.maxLamDepth_ofInt]
  apply max_le (Nat.zero_le d)
  apply maxLamDepth_foldl_mul _ _ _ d (by rw [DiffTerm.maxLamDepth_ofNat]; exact Nat.zero_le d)
  intro i _
  exact le_trans (DiffTerm.maxLamDepth_pow (ds i) (e i)) (hds i)

/-- Turn a nonnegative-valued `DiffTerm` `S = (P, Q)` (with `P - Q ≥ 0`) into the comparison
    pair `(Q + 1, P)` so that `Q + 1 ≤ P ↔ P - Q ≥ 1 ↔ S.evalZ ≠ 0`. -/
def diffToComparison (S : DiffTerm) : BTerm × BTerm := (.add S.2 (.const 1), S.1)

theorem diffToComparison_iff (lamFn : ℕ → ℕ) (S : DiffTerm) (k : ℕ)
    (hnn : 0 ≤ S.evalZ lamFn k) :
    eval lamFn (diffToComparison S).1 k ≤ eval lamFn (diffToComparison S).2 k ↔
      S.evalZ lamFn k ≠ 0 := by
  unfold diffToComparison DiffTerm.evalZ at *
  simp only [eval]
  omega

/-! ### Abstract Unprovability Framework (Consistent Extensions of `PA`) -/

/-- Eventual comparison `t₁ ≤* t₂` for a numeral-length function `lamFn`. -/
def EvLeq (lamFn : ℕ → ℕ) (t₁ t₂ : BTerm) : Prop :=
  ∃ K : ℕ, ∀ k > K, eval lamFn t₁ k ≤ eval lamFn t₂ k

/-- Strict asymptotic dominance `t₁ ≺ t₂` (every constant multiple of `t₁` is eventually `≤ t₂`). -/
def StrictDom (lamFn : ℕ → ℕ) (t₁ t₂ : BTerm) : Prop :=
  ∀ C : ℕ, ∃ K : ℕ, ∀ k > K, C * eval lamFn t₁ k ≤ eval lamFn t₂ k

/-- Abstract refutation of Conjecture 4.1 for ANY consistent theory `S ⊇ PA`:
    If `Provable t₁ t₂ K` cannot prove any false `Π₁⁰` tail inequality (guaranteed by
    consistency + `Σ₁`-completeness of `PA`), and `f : α → BTerm × BTerm` reduces a set
    `H : Set α` to `EvLeq`, then `H` cannot equal `{x | ∃ K, Provable (f x).1 (f x).2 K}`
    whenever `H` does not belong to a family containing the `S`-provable set (e.g., r.e. sets);
    consequently there exists a TRUE eventual comparison not provable in `S` for any `K`. -/
theorem conjecture41_refuted_of_reduction
    {α : Type*} (lamFn : ℕ → ℕ)
    (Provable : BTerm → BTerm → ℕ → Prop)
    (hconsistent : ∀ t₁ t₂ K, Provable t₁ t₂ K → ∀ k > K, eval lamFn t₁ k ≤ eval lamFn t₂ k)
    (H : Set α) (f : α → BTerm × BTerm)
    (hred : ∀ x : α, x ∈ H ↔ EvLeq lamFn (f x).1 (f x).2)
    (hnot_re : {x : α | ∃ K, Provable (f x).1 (f x).2 K} ≠ H) :
    ∃ t₁ t₂ : BTerm, EvLeq lamFn t₁ t₂ ∧ ∀ K, ¬ Provable t₁ t₂ K := by
  by_contra hall
  push Not at hall
  apply hnot_re
  ext x
  constructor
  · rintro ⟨K, hP⟩
    rw [hred]
    exact ⟨K, hconsistent _ _ K hP⟩
  · intro hx
    rw [hred] at hx
    exact hall (f x).1 (f x).2 hx

/-! ## Section 2: Theorem 1 — Canonical Equal-Cost Disproof (`a = 1, c ≥ 0`, Height 1, `λ`-Depth `m`) -/

/-- General uniform-cost numeral-length function `λ(n) = a * ⌊log₂ n⌋ + c` for `n ≥ 1`,
    with arbitrary value `c0` at `n = 0`. -/
def lamUniform (a c c0 : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then c0 else a * Nat.log 2 n + c

/-- Tower of twos `twr2 0 = 1`, `twr2 (n + 1) = 2 ^ (twr2 n)`. -/
def twr2 : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ twr2 n

theorem twr2_pos (n : ℕ) : 1 ≤ twr2 n := by
  induction n with
  | zero => exact le_rfl
  | succ n _ => exact Nat.one_le_two_pow

theorem iterLamUniform_pos {a c c0 : ℕ} (ha : 1 ≤ a) (j k : ℕ)
    (hk : twr2 j ≤ k) : 1 ≤ (lamUniform a c c0)^[j] k := by
  induction j generalizing k with
  | zero => exact le_trans (twr2_pos 0) hk
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hk_pos : k ≠ 0 := by
      have := twr2_pos (j + 1)
      omega
    have hlog : twr2 j ≤ Nat.log 2 k := by
      rw [Nat.le_log_iff_pow_le (by norm_num) hk_pos]
      exact hk
    have hstep : twr2 j ≤ lamUniform a c c0 k := by
      simp only [lamUniform, hk_pos, ↓reduceIte]
      have : 1 * twr2 j ≤ a * Nat.log 2 k := Nat.mul_le_mul ha hlog
      omega
    exact ih (lamUniform a c c0 k) hstep

/-- Exact height-1, `λ`-depth-`m` terms `(t₁, t₂)` encoding `∀ x ∈ ℕ^m, D₀(x) ≠ 0`
    for `λ(n) = ⌊log₂ n⌋ + c`. -/
def a1VarDiff (c : ℕ) (j : ℕ) : DiffTerm :=
  (.mul (.const (2 ^ c)) (iterLamB j), .exp2 (iterLamB (j + 1)))

noncomputable def buildPairA1 (c : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) : BTerm × BTerm :=
  let d := D₀.totalDegree
  let scale : ℤ := (2 ^ c : ℤ)
  -- Scaled polynomial `D̃(z) = 2^(c*d) * D₀(z / 2^c)` in `ℤ[z₀, ..., z_{m-1}]`
  let Dtilde : MvPolynomial (Fin m) ℤ :=
    ∑ e ∈ D₀.support,
      MvPolynomial.monomial e (D₀.coeff e * scale ^ (d - e.sum (fun _ k => k)))
  let S : DiffTerm := (evalMvPolyDiff Dtilde (fun j => a1VarDiff c j.1)).pow 2
  diffToComparison S

theorem a1VarDiff_expHeight (c j : ℕ) : (a1VarDiff c j).maxExpHeight = 1 := by
  have hc : expHeight (.const (2 ^ c)) = 0 := rfl
  simp only [a1VarDiff, DiffTerm.maxExpHeight, expHeight_mul, expHeight_exp2, expHeight_iterLamB, hc]
  omega

theorem a1VarDiff_lamDepth (c j : ℕ) : (a1VarDiff c j).maxLamDepth = j + 1 := by
  have hc : lamDepth (.const (2 ^ c)) = 0 := rfl
  simp only [a1VarDiff, DiffTerm.maxLamDepth, lamDepth_mul, lamDepth_exp2, lamDepth_iterLamB, hc]
  omega

theorem buildPairA1_expHeight (c : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    expHeight (buildPairA1 c D₀).1 ≤ 1 ∧ expHeight (buildPairA1 c D₀).2 ≤ 1 := by
  unfold buildPairA1 diffToComparison
  dsimp only
  set Dtilde : MvPolynomial (Fin m) ℤ :=
    ∑ e ∈ D₀.support,
      MvPolynomial.monomial e (D₀.coeff e * (2 ^ c : ℤ) ^ (D₀.totalDegree - e.sum (fun _ k => k)))
  set S : DiffTerm := (evalMvPolyDiff Dtilde (fun j => a1VarDiff c j.1)).pow 2
  have hS : S.maxExpHeight ≤ 1 := by
    apply le_trans (DiffTerm.maxExpHeight_pow _ 2)
    apply maxExpHeight_evalMvPolyDiff _ _ 1
    intro i; rw [a1VarDiff_expHeight]
  have h1 : expHeight S.1 ≤ 1 := le_trans (le_max_left _ _) hS
  have h2 : expHeight S.2 ≤ 1 := le_trans (le_max_right _ _) hS
  refine ⟨?_, h1⟩
  have hc1 : expHeight (.const 1) = 0 := rfl
  simp only [expHeight_add, hc1, max_le_iff]
  exact ⟨h2, Nat.zero_le 1⟩

theorem buildPairA1_lamDepth (c : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    lamDepth (buildPairA1 c D₀).1 ≤ m ∧ lamDepth (buildPairA1 c D₀).2 ≤ m := by
  unfold buildPairA1 diffToComparison
  dsimp only
  set Dtilde : MvPolynomial (Fin m) ℤ :=
    ∑ e ∈ D₀.support,
      MvPolynomial.monomial e (D₀.coeff e * (2 ^ c : ℤ) ^ (D₀.totalDegree - e.sum (fun _ k => k)))
  set S : DiffTerm := (evalMvPolyDiff Dtilde (fun j => a1VarDiff c j.1)).pow 2
  have hS : S.maxLamDepth ≤ m := by
    apply le_trans (DiffTerm.maxLamDepth_pow _ 2)
    apply maxLamDepth_evalMvPolyDiff _ _ m
    intro i; rw [a1VarDiff_lamDepth]; omega
  have h1 : lamDepth S.1 ≤ m := le_trans (le_max_left _ _) hS
  have h2 : lamDepth S.2 ≤ m := le_trans (le_max_right _ _) hS
  refine ⟨?_, h1⟩
  have hc1 : lamDepth (.const 1) = 0 := rfl
  simp only [lamDepth_add, hc1, max_le_iff]
  exact ⟨h2, Nat.zero_le m⟩

/-- Scaling identity: `D̃(2^c · x) = 2^(c * d) · D₀(x)`. -/
theorem eval_Dtilde_scale {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) (s : ℤ) (x : Fin m → ℤ) :
    (∑ e ∈ D₀.support,
      MvPolynomial.monomial e (D₀.coeff e * s ^ (D₀.totalDegree - e.sum (fun _ k => k)))).eval
      (fun i => s * x i) = s ^ D₀.totalDegree * D₀.eval x := by
  rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hdeg : e.sum (fun _ k => k) ≤ D₀.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he
  have hprod : (∏ i : Fin m, (s * x i) ^ e i) =
      s ^ (e.sum fun _ k => k) * ∏ i : Fin m, (x i) ^ e i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Finsupp.sum_fintype]
    intro _; rfl
  rw [hprod]
  have hpow : s ^ (D₀.totalDegree - e.sum (fun _ k => k)) * s ^ (e.sum fun _ k => k) =
      s ^ D₀.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  calc D₀.coeff e * s ^ (D₀.totalDegree - e.sum (fun _ k => k)) *
        (s ^ (e.sum fun _ k => k) * ∏ i : Fin m, x i ^ e i)
      = D₀.coeff e * (s ^ (D₀.totalDegree - e.sum (fun _ k => k)) * s ^ (e.sum fun _ k => k)) *
          ∏ i : Fin m, x i ^ e i := by ring
    _ = s ^ D₀.totalDegree * (D₀.coeff e * ∏ i : Fin m, x i ^ e i) := by rw [hpow]; ring

/-- Elementary inequality `y + c < 2^y` for all `y ≥ c + 2`. -/
theorem add_lt_two_pow (c y : ℕ) (hy : c + 2 ≤ y) : y + c < 2 ^ y := by
  have hbase : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  have h2 : ∀ t : ℕ, 2 * t + 2 < 2 ^ (t + 2) := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ]; omega
  have hsub : y = (y - 2) + 2 := by omega
  have hlt := h2 (y - 2)
  rw [← hsub] at hlt
  omega

/-- Downward preimage construction for `a = 1, c ≥ 0` (arbitrary `λ(0) = c0`):
    given any tuple `x* : Fin m → ℕ` and any threshold `K`, constructs `k > K`
    with `λ^(j)(k) ≥ 1` and `λ^(j)(k) - 2^(⌊log₂ λ^(j)(k)⌋) = x* j` for all `j < m`. -/
theorem a1_downward_witness (c c0 : ℕ) {m : ℕ} (x : Fin m → ℕ) (K : ℕ) :
    ∃ k : ℕ, K < k ∧
      ∀ j : Fin m,
        1 ≤ (lamUniform 1 c c0)^[j.1] k ∧
        (a1VarDiff c j.1).evalZ (lamUniform 1 c c0) k = (2 ^ c : ℤ) * (x j : ℤ) := by
  induction m generalizing K with
  | zero =>
    exact ⟨K + 1, by omega, fun j => Fin.elim0 j⟩
  | succ m ih =>
    -- Build recursively from top down: choose `M_m` large, define `M_j = 2^(M_{j+1} - c) + x j`.
    -- We formulate the stronger downward induction by tracking the top value directly.
    have hstrong : ∀ (n : ℕ) (xs : Fin n → ℕ) (B : ℕ),
        ∃ k : ℕ, B < k ∧ (lamUniform 1 c c0)^[n] k ≥ B + c + 2 ∧
          ∀ j : Fin n,
            1 ≤ (lamUniform 1 c c0)^[j.1] k ∧
            (a1VarDiff c j.1).evalZ (lamUniform 1 c c0) k = (2 ^ c : ℤ) * (xs j : ℤ) := by
      intro n
      induction n with
      | zero =>
        intro _ B
        exact ⟨B + c + 2, by omega, by simp, fun j => Fin.elim0 j⟩
      | succ n ihn =>
        intro xs B
        let B' := max B (xs 0 + 1)
        obtain ⟨M₁, hM₁_gt, hM₁_top, hM₁_all⟩ := ihn (fun j => xs j.succ) (B' + 2 * c + 2)
        have hM₁_sub_ge : c + 2 ≤ M₁ - c := by omega
        have hx0_lt : xs 0 < 2 ^ (M₁ - c) := by
          have hpow := add_lt_two_pow c (M₁ - c) hM₁_sub_ge
          omega
        let k := 2 ^ (M₁ - c) + xs 0
        have hk_gt : B < k := by
          have hpow := add_lt_two_pow c (M₁ - c) hM₁_sub_ge
          omega
        have hk_pos : k ≠ 0 := by
          have : 1 ≤ 2 ^ (M₁ - c) := Nat.one_le_two_pow
          omega
        have hk_log : Nat.log 2 k = M₁ - c := by
          apply Nat.log_eq_of_pow_le_of_lt_pow
          · omega
          · rw [pow_succ]; omega
        have hlam_k : lamUniform 1 c c0 k = M₁ := by
          simp only [lamUniform, hk_pos, ↓reduceIte, one_mul, hk_log]
          omega
        refine ⟨k, hk_gt, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, hlam_k]
          omega
        · intro j
          cases j using Fin.cases with
          | zero =>
            refine ⟨by simp only [Fin.val_zero, Function.iterate_zero, id_eq]; omega, ?_⟩
            simp only [a1VarDiff, DiffTerm.evalZ, eval, eval_iterLamB, Fin.val_zero, zero_add,
              Function.iterate_zero, id_eq, Function.iterate_one, hlam_k]
            have hpow : (2 : ℕ) ^ M₁ = 2 ^ c * 2 ^ (M₁ - c) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            rw [hpow]
            dsimp only [k]
            push_cast
            ring
          | succ j' =>
            have hiter : ∀ r, (lamUniform 1 c c0)^[r + 1] k = (lamUniform 1 c c0)^[r] M₁ := by
              intro r; rw [Function.iterate_succ_apply, hlam_k]
            obtain ⟨hpos, heval⟩ := hM₁_all j'
            refine ⟨by simpa [hiter] using hpos, ?_⟩
            simp only [a1VarDiff, DiffTerm.evalZ, eval, eval_iterLamB, Fin.val_succ, hiter] at heval ⊢
            exact heval
    obtain ⟨k, hk_gt, _, hk_all⟩ := hstrong (m + 1) x K
    exact ⟨k, hk_gt, hk_all⟩

/-- **Theorem 1 (Canonical Equal-Cost Disproof, `a = 1, c ≥ 0`, Height 1, `λ`-Depth `m`).**
    For every `c, c0 : ℕ` and every Diophantine polynomial `D₀ ∈ ℤ[x₀, ..., x_{m-1}]`,
    the height-1, `λ`-depth-`m` pair `(t₁, t₂) = buildPairA1 c D₀` satisfies
    `(∀ x : Fin m → ℕ, D₀(x) ≠ 0) ↔ t₁ ≤* t₂`. -/
theorem a1_reduction_iff (c c0 : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    (∀ x : Fin m → ℕ, D₀.eval (fun i => (x i : ℤ)) ≠ 0) ↔
      EvLeq (lamUniform 1 c c0) (buildPairA1 c D₀).1 (buildPairA1 c D₀).2 := by
  set lam := lamUniform 1 c c0
  set d := D₀.totalDegree
  set scale : ℤ := (2 ^ c : ℤ)
  set Dtilde : MvPolynomial (Fin m) ℤ :=
    ∑ e ∈ D₀.support,
      MvPolynomial.monomial e (D₀.coeff e * scale ^ (d - e.sum (fun _ k => k)))
  set S : DiffTerm := (evalMvPolyDiff Dtilde (fun j => a1VarDiff c j.1)).pow 2
  have hS_nn : ∀ k, 0 ≤ S.evalZ lam k := by
    intro k; simp only [S, DiffTerm.evalZ_pow]; exact sq_nonneg _
  constructor
  · intro hno
    refine ⟨twr2 m, fun k hk => ?_⟩
    rw [buildPairA1, diffToComparison_iff lam S k (hS_nn k)]
    simp only [S, DiffTerm.evalZ_pow, evalZ_evalMvPolyDiff, ne_eq, sq_eq_zero_iff]
    -- Define the extracted natural-number mantissas `x j = M_j(k) - 2^(⌊log₂ M_j(k)⌋)`
    let x : Fin m → ℕ := fun j =>
      lam^[j.1] k - 2 ^ Nat.log 2 (lam^[j.1] k)
    have hvar : ∀ j : Fin m, (a1VarDiff c j.1).evalZ lam k = scale * (x j : ℤ) := by
      intro j
      have htwr : twr2 j.1 ≤ k := by
        have hmono : ∀ a b, a ≤ b → twr2 a ≤ twr2 b := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | step _ ih =>
            refine le_trans ih ?_
            exact le_of_lt (Nat.lt_two_pow_self)
        exact le_trans (hmono j.1 m (le_of_lt j.2)) (le_of_lt hk)
      have hpos : 1 ≤ lam^[j.1] k := iterLamUniform_pos le_rfl j.1 k htwr
      have hne0 : lam^[j.1] k ≠ 0 := by omega
      have hle : 2 ^ Nat.log 2 (lam^[j.1] k) ≤ lam^[j.1] k :=
        Nat.pow_log_le_self 2 hne0
      have hnext : lam^[j.1 + 1] k = Nat.log 2 (lam^[j.1] k) + c := by
        rw [Function.iterate_succ_apply']
        simp [lam, lamUniform, hne0]
      simp only [a1VarDiff, DiffTerm.evalZ, eval, eval_iterLamB, hnext, x, scale]
      rw [pow_add, mul_comm (2 ^ Nat.log 2 (lam^[j.1] k)) (2 ^ c)]
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have hfun : (fun j : Fin m => (a1VarDiff c j.1).evalZ lam k) =
        (fun j : Fin m => scale * (x j : ℤ)) := funext hvar
    rw [hfun, eval_Dtilde_scale]
    apply mul_ne_zero
    · exact pow_ne_zero _ (by positivity)
    · exact hno x
  · intro ⟨K, hK⟩ x hzero
    obtain ⟨k, hk_gt, hk_all⟩ := a1_downward_witness c c0 x K
    have hle := hK k hk_gt
    rw [buildPairA1, diffToComparison_iff lam S k (hS_nn k)] at hle
    apply hle
    simp only [S, DiffTerm.evalZ_pow, evalZ_evalMvPolyDiff]
    have hfun : (fun j : Fin m => (a1VarDiff c j.1).evalZ lam k) =
        (fun j : Fin m => scale * (x j : ℤ)) := funext (fun j => (hk_all j).2)
    rw [hfun, eval_Dtilde_scale, hzero, mul_zero, zero_pow (by norm_num)]

/-! ## Section 3: Theorem 2 — General Uniform-Cost Disproof (`a ≥ 1, c ≥ 0`, Height 1, `λ`-Depth `m + 1`) -/

/-! ### 3A. Galois-Free Companion-Matrix `a`-th Power Norm -/

section CompanionNorm

variable {R : Type*} [CommRing R]

/-- The `a × a` companion-multiplication matrix of `p(W) ∈ R[W]` on the basis
    `1, W, ..., W^(a-1)` modulo `W^a = U`, with entries in `R[U]`. -/
noncomputable def compMat (a : ℕ) (p : Polynomial R) : Matrix (Fin a) (Fin a) (Polynomial R) :=
  Matrix.of fun i j =>
    ∑ n ∈ p.support.filter (fun n => (i.1 + n) % a = j.1),
      Polynomial.C (p.coeff n) * Polynomial.X ^ ((i.1 + n) / a)

/-- The companion-matrix `a`-th power norm `compNorm a p := det (compMat a p) ∈ R[U]`. -/
noncomputable def compNorm (a : ℕ) (p : Polynomial R) : Polynomial R :=
  (compMat a p).det

/-- Fundamental eigenvector identity over any commutative `R`-algebra / ring hom `φ : R →+* S`:
    evaluating `compMat a p` at `w^a` and multiplying by `(1, w, ..., w^(a-1))` gives
    `p(w) · (1, w, ..., w^(a-1))`. -/
theorem compMat_mulVec_basis {S : Type*} [CommRing S] (φ : R →+* S)
    (a : ℕ) (ha : 0 < a) (p : Polynomial R) (w : S) (i : Fin a) :
    ∑ j : Fin a, ((compMat a p i j).map φ).eval (w ^ a) * w ^ j.1 =
      w ^ i.1 * (p.map φ).eval w := by
  simp only [compMat, Matrix.of_apply, Polynomial.map_sum, Polynomial.eval_finsetSum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.sum_mul]
  have hpart : ∀ j : Fin a,
      ∑ n ∈ p.support.filter (fun n => (i.1 + n) % a = j.1),
        φ (p.coeff n) * (w ^ a) ^ ((i.1 + n) / a) * w ^ j.1 =
      ∑ n ∈ p.support.filter (fun n => (i.1 + n) % a = j.1),
        φ (p.coeff n) * w ^ (i.1 + n) := by
    intro j
    apply Finset.sum_congr rfl
    intro n hn
    have hmod : (i.1 + n) % a = j.1 := (Finset.mem_filter.mp hn).2
    rw [mul_assoc, ← pow_mul, ← pow_add, ← hmod, Nat.div_add_mod]
  simp_rw [hpart]
  have hfib : ∑ j : Fin a, ∑ n ∈ p.support.filter (fun n => (i.1 + n) % a = j.1),
        φ (p.coeff n) * w ^ (i.1 + n) =
      ∑ j : Fin a, ∑ n ∈ p.support.filter (fun n => (⟨(i.1 + n) % a, Nat.mod_lt _ ha⟩ : Fin a) = j),
        φ (p.coeff n) * w ^ (i.1 + n) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1; ext n; simp [Fin.ext_iff]
  rw [hfib, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [pow_add]; ring

/-- Exact ring-level cofactor identity: for every `a ≥ 1`, `p : R[W]`, and `w ∈ S` with `φ : R →+* S`,
    `(p.map φ).eval w ∣ ((compNorm a p).map φ).eval (w ^ a)`. -/
theorem compNorm_eval_pow_dvd {S : Type*} [CommRing S] (φ : R →+* S)
    (a : ℕ) (ha : 0 < a) (p : Polynomial R) (w : S) :
    (p.map φ).eval w ∣ ((compNorm a p).map φ).eval (w ^ a) := by
  let ψ : Polynomial R →+* S := Polynomial.evalRingHom (w ^ a) |>.comp (Polynomial.mapRingHom φ)
  let M : Matrix (Fin a) (Fin a) S := (compMat a p).map ψ
  let v : Fin a → S := fun j => w ^ j.1
  have hdet : ((compNorm a p).map φ).eval (w ^ a) = M.det := by
    change ψ (compNorm a p) = M.det
    unfold compNorm
    rw [RingHom.map_det]
    rfl
  have hMv : M.mulVec v = ((p.map φ).eval w) • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, M, Matrix.map_apply, v, ψ,
      RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
    rw [compMat_mulVec_basis φ a ha p w i, mul_comm]
  have hadj := Matrix.adjugate_mul M
  have hvec : (M.adjugate * M).mulVec v = M.det • v := by
    rw [hadj, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul] at hvec
  have h0 := congrFun hvec ⟨0, ha⟩
  simp only [Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h0
  rw [hdet, ← h0]
  exact ⟨(M.adjugate.mulVec v) ⟨0, ha⟩, rfl⟩

/-- At `w = 0`, `compMat a p` evaluated at `0` is upper-triangular with diagonal `φ(p.coeff 0)`. -/
theorem compNorm_eval_zero {S : Type*} [CommRing S] (φ : R →+* S)
    (a : ℕ) (_ha : 0 < a) (p : Polynomial R) :
    ((compNorm a p).map φ).eval 0 = (φ (p.coeff 0)) ^ a := by
  let ψ : Polynomial R →+* S := Polynomial.evalRingHom 0 |>.comp (Polynomial.mapRingHom φ)
  let M : Matrix (Fin a) (Fin a) S := (compMat a p).map ψ
  have hdet : ((compNorm a p).map φ).eval 0 = M.det := by
    change ψ (compNorm a p) = M.det
    unfold compNorm
    rw [RingHom.map_det]
    rfl
  rw [hdet]
  have hentry : ∀ i j : Fin a, M i j =
      if i.1 ≤ j.1 then φ (p.coeff (j.1 - i.1)) else 0 := by
    intro i j
    simp only [M, Matrix.map_apply, compMat, Matrix.of_apply, ψ, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, Polynomial.map_sum,
      Polynomial.eval_finsetSum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    split_ifs with hij
    · have hterm : ∀ n ∈ p.support.filter (fun n => (i.1 + n) % a = j.1),
          φ (p.coeff n) * (0 : S) ^ ((i.1 + n) / a) =
          if n = j.1 - i.1 then φ (p.coeff (j.1 - i.1)) else 0 := by
        intro n hn
        have hmod : (i.1 + n) % a = j.1 := (Finset.mem_filter.mp hn).2
        by_cases hdiv : (i.1 + n) / a = 0
        · have hdm := Nat.div_add_mod (i.1 + n) a
          rw [hdiv, mul_zero, zero_add, hmod] at hdm
          have hne : n = j.1 - i.1 := by omega
          rw [hdiv, pow_zero, mul_one, hne, if_pos rfl]
        · have hne : n ≠ j.1 - i.1 := by
            intro heq
            have hsum : i.1 + n = j.1 := by omega
            have : (i.1 + n) / a = 0 := Nat.div_eq_of_lt (by rw [hsum]; exact j.2)
            exact hdiv this
          simp [zero_pow hdiv, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : j.1 - i.1 ∈ p.support
      · have hf : j.1 - i.1 ∈ p.support.filter (fun n => (i.1 + n) % a = j.1) := by
          rw [Finset.mem_filter]
          refine ⟨hmem, ?_⟩
          have hsum : i.1 + (j.1 - i.1) = j.1 := by omega
          rw [hsum, Nat.mod_eq_of_lt j.2]
        simp [hf]
      · have hf : j.1 - i.1 ∉ p.support.filter (fun n => (i.1 + n) % a = j.1) :=
          fun h => hmem (Finset.mem_filter.mp h).1
        have hcz : p.coeff (j.1 - i.1) = 0 := Polynomial.notMem_support_iff.mp hmem
        simp [hf, hcz]
    · apply Finset.sum_eq_zero
      intro n hn
      have hmod : (i.1 + n) % a = j.1 := (Finset.mem_filter.mp hn).2
      have hdiv : (i.1 + n) / a ≠ 0 := by
        intro h0
        have hdm := Nat.div_add_mod (i.1 + n) a
        rw [h0, mul_zero, zero_add, hmod] at hdm
        omega
      simp [zero_pow hdiv]
  have htri : M.BlockTriangular id := by
    intro i j hij
    rw [hentry]
    have : ¬ i.1 ≤ j.1 := not_le.mpr hij
    simp [this]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ i : Fin a, M i i = φ (p.coeff 0) := by
    intro i; rw [hentry]; simp
  simp [hdiag]

/-- Primitive `a`-th root of unity `ζ_a = exp(2πi / a) ∈ ℂ`. -/
noncomputable def zeta (a : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (a : ℂ))

theorem zeta_pow_a (a : ℕ) (ha : 0 < a) : (zeta a) ^ a = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (a : ℂ) * (2 * Real.pi * Complex.I / (a : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [ha0]
  rw [h, Complex.exp_two_pi_mul_I]

theorem zeta_pow_injective (a : ℕ) (ha : 0 < a) :
    Function.Injective (fun r : Fin a => (zeta a) ^ r.1) := by
  have hlt_ne : ∀ r₁ r₂ : Fin a, r₁.1 < r₂.1 → (zeta a) ^ r₁.1 ≠ (zeta a) ^ r₂.1 := by
    intro r₁ r₂ hlt heq
    unfold zeta at heq
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : ((r₁.1 : ℂ) - (r₂.1 : ℂ)) / (a : ℂ) = (k : ℂ) := by
      have h1 : ((r₁.1 : ℂ) - (r₂.1 : ℂ)) / (a : ℂ) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((r₁.1 : ℂ) - (r₂.1 : ℂ)) / (a : ℂ) * (2 * Real.pi * Complex.I)
            = (r₁.1 : ℂ) * (2 * Real.pi * Complex.I / (a : ℂ)) -
              (r₂.1 : ℂ) * (2 * Real.pi * Complex.I / (a : ℂ)) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [hk]; ring
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI) h1
    have hint : (r₁.1 : ℤ) - (r₂.1 : ℤ) = k * (a : ℤ) := by
      have h2 : ((r₁.1 : ℂ) - (r₂.1 : ℂ)) = (k : ℂ) * (a : ℂ) := by
        rwa [div_eq_iff ha0] at hrat
      exact_mod_cast h2
    have hbd : -((a : ℤ)) < (r₁.1 : ℤ) - (r₂.1 : ℤ) ∧ (r₁.1 : ℤ) - (r₂.1 : ℤ) < 0 := by omega
    rw [hint] at hbd
    have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
    have hk_neg : k ≤ -1 := by nlinarith
    nlinarith
  intro r₁ r₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hlt_ne r₁ r₂ hlt heq
  · exact hlt_ne r₂ r₁ hgt heq.symm

/-- Exact complex product formula for the companion-matrix norm:
    for every `a ≥ 1`, `φ : R →+* ℂ`, `p ∈ R[W]`, and `w ∈ ℂ`,
    `((compNorm a p).map φ).eval (w^a) = ∏ r : Fin a, (p.map φ).eval (ζ_a^r * w)`. -/
theorem compNorm_complex_prod (φ : R →+* ℂ) (a : ℕ) (ha : 0 < a)
    (p : Polynomial R) (w : ℂ) :
    ((compNorm a p).map φ).eval (w ^ a) =
      ∏ r : Fin a, (p.map φ).eval ((zeta a) ^ r.1 * w) := by
  by_cases hw : w = 0
  · subst hw
    rw [zero_pow (by omega), compNorm_eval_zero φ a ha p]
    simp only [mul_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  · let ψ : Polynomial R →+* ℂ := Polynomial.evalRingHom (w ^ a) |>.comp (Polynomial.mapRingHom φ)
    let M : Matrix (Fin a) (Fin a) ℂ := (compMat a p).map ψ
    let pts : Fin a → ℂ := fun r => (zeta a) ^ r.1 * w
    let V : Matrix (Fin a) (Fin a) ℂ := (Matrix.vandermonde pts).transpose
    let D : Matrix (Fin a) (Fin a) ℂ := Matrix.diagonal (fun r => (p.map φ).eval (pts r))
    have hdetM : ((compNorm a p).map φ).eval (w ^ a) = M.det := by
      change ψ (compNorm a p) = M.det
      unfold compNorm
      rw [RingHom.map_det]
      rfl
    have hMV : M * V = V * D := by
      ext i r
      rw [Matrix.mul_diagonal]
      simp only [Matrix.mul_apply, V, Matrix.transpose_apply, Matrix.vandermonde_apply]
      have hpow : (pts r) ^ a = w ^ a := by
        dsimp only [pts]
        rw [mul_pow, ← pow_mul, mul_comm r.1 a, pow_mul, zeta_pow_a a ha, one_pow, one_mul]
      have hrow := compMat_mulVec_basis φ a ha p (pts r) i
      rw [hpow] at hrow
      simpa only [M, Matrix.map_apply, ψ, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom] using hrow
    have hdet_eq : M.det * V.det = V.det * D.det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul, hMV]
    have hV_ne : V.det ≠ 0 := by
      simp only [V, Matrix.det_transpose, Matrix.det_vandermonde]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      apply sub_ne_zero.mpr
      intro hpt
      have hz : (zeta a) ^ j.1 = (zeta a) ^ i.1 := mul_right_cancel₀ hw hpt
      exact hij.symm (zeta_pow_injective a ha hz)
    have hdetMD : M.det = D.det := by
      have : M.det * V.det = D.det * V.det := by rw [hdet_eq, mul_comm]
      exact mul_right_cancel₀ hV_ne this
    rw [hdetM, hdetMD, Matrix.det_diagonal]

/-- Swap `Polynomial (MvPolynomial (Fin R) S) →+* MvPolynomial (Fin R) (Polynomial S)`. -/
noncomputable def polyMvToMvPoly (R : ℕ) (S : Type*) [CommRing S] :
    Polynomial (MvPolynomial (Fin R) S) →+* MvPolynomial (Fin R) (Polynomial S) :=
  Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)

/-- Swap `MvPolynomial (Fin R) (Polynomial S) →+* Polynomial (MvPolynomial (Fin R) S)`. -/
noncomputable def mvPolyToPolyMv (R : ℕ) (S : Type*) [CommRing S] :
    MvPolynomial (Fin R) (Polynomial S) →+* Polynomial (MvPolynomial (Fin R) S) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

theorem eval₂_polyMvToMvPoly {R : ℕ} {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (u : T) (v : Fin R → T) (q : Polynomial (MvPolynomial (Fin R) S)) :
    MvPolynomial.eval₂ ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom φ)) v
        (polyMvToMvPoly R S q) =
      (q.map (MvPolynomial.eval₂Hom φ v)).eval u := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]
  | monomial n c =>
    rw [Polynomial.map_monomial, Polynomial.eval_monomial]
    simp only [polyMvToMvPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_map]
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
      Polynomial.map_X, Polynomial.eval_X, MvPolynomial.coe_eval₂Hom]
    congr 1
    have hring : ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom φ)).comp Polynomial.C = φ := by
      ext s; simp
    rw [hring]

theorem eval_mvPolyToPolyMv {R : ℕ} {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (u : T) (v : Fin R → T) (r : MvPolynomial (Fin R) (Polynomial S)) :
    ((mvPolyToPolyMv R S r).map (MvPolynomial.eval₂Hom φ v)).eval u =
      MvPolynomial.eval₂ ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom φ)) v r := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    simp only [mvPolyToPolyMv, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      Polynomial.coe_mapRingHom]
    induction c using Polynomial.induction_on' with
    | add c₁ c₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial k s => simp [Polynomial.map_monomial, Polynomial.eval_monomial]
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih, MvPolynomial.eval₂_mul]
    congr 1
    simp [mvPolyToPolyMv]

/-- Iterated multivariate companion-matrix `a`-th power norm:
    maps `p(W₀, ..., W_{R-1}) ∈ S[W₀, ..., W_{R-1}]` to `Φ(U₀, ..., U_{R-1}) ∈ S[U₀, ..., U_{R-1}]`. -/
noncomputable def normMv : (R : ℕ) → (a : ℕ) → ∀ {S : Type*} [CommRing S],
    MvPolynomial (Fin R) S → MvPolynomial (Fin R) S
  | 0, _, _, _, p => p
  | R + 1, a, S, _, p =>
    let p₁ : Polynomial (MvPolynomial (Fin R) S) := MvPolynomial.finSuccEquiv S R p
    let q₁ : Polynomial (MvPolynomial (Fin R) S) := compNorm a p₁
    let q₂ : MvPolynomial (Fin R) (Polynomial S) := polyMvToMvPoly R S q₁
    let r₂ : MvPolynomial (Fin R) (Polynomial S) := normMv R a q₂
    let r₁ : Polynomial (MvPolynomial (Fin R) S) := mvPolyToPolyMv R S r₂
    (MvPolynomial.finSuccEquiv S R).symm r₁

theorem eval_finSuccEquiv_eq {R : ℕ} {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) (w : Fin (R + 1) → T) (p : MvPolynomial (Fin (R + 1)) S) :
    ((MvPolynomial.finSuccEquiv S R p).map (MvPolynomial.eval₂Hom φ (fun i => w i.succ))).eval (w 0) =
      MvPolynomial.eval₂ φ w p := by
  induction p using MvPolynomial.induction_on with
  | C s =>
    rw [MvPolynomial.eval₂_C]
    have hC : (MvPolynomial.finSuccEquiv S R) (MvPolynomial.C s) =
        Polynomial.C (MvPolynomial.C s) := by
      simpa using (MvPolynomial.finSuccEquiv S R).commutes s
    rw [hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂, MvPolynomial.eval₂_add]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]
    congr 1
    cases i using Fin.cases with
    | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
    | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]

/-- Multivariate exact divisibility / cofactor theorem:
    `p(w₀, ..., w_{R-1}) ∣ (normMv R a p)(w₀^a, ..., w_{R-1}^a)` over ANY commutative ring! -/
theorem normMv_eval_pow_dvd :
    ∀ (R a : ℕ) (_ha : 0 < a) {S T : Type*} [CommRing S] [CommRing T]
      (φ : S →+* T) (p : MvPolynomial (Fin R) S) (w : Fin R → T),
      MvPolynomial.eval₂ φ w p ∣ MvPolynomial.eval₂ φ (fun i => (w i) ^ a) (normMv R a p)
  | 0, a, _, _, _, _, _, φ, p, w => by
    have hw : (fun i : Fin 0 => (w i) ^ a) = w := funext (fun i => Fin.elim0 i)
    rw [normMv, hw]
  | R + 1, a, ha, S, T, _, _, φ, p, w => by
    unfold normMv
    dsimp only
    rw [← eval_finSuccEquiv_eq φ (fun i => (w i) ^ a), AlgEquiv.apply_symm_apply]
    rw [eval_mvPolyToPolyMv]
    have ih := normMv_eval_pow_dvd R a ha
      ((Polynomial.evalRingHom ((w 0) ^ a)).comp (Polynomial.mapRingHom φ))
      (polyMvToMvPoly R S (compNorm a (MvPolynomial.finSuccEquiv S R p)))
      (fun i => w i.succ)
    rw [eval₂_polyMvToMvPoly] at ih
    have h1 := compNorm_eval_pow_dvd (MvPolynomial.eval₂Hom φ (fun i => w i.succ)) a ha
      (MvPolynomial.finSuccEquiv S R p) (w 0)
    rw [eval_finSuccEquiv_eq] at h1
    exact dvd_trans h1 ih

/-- Multivariate complex product theorem:
    `((normMv R a p)(w₀^a, ..., w_{R-1}^a)) = ∏ ε : Fin R → Fin a, p(ζ_a^(ε 0) w₀, ..., ζ_a^(ε (R-1)) w_{R-1})`. -/
theorem normMv_complex_prod :
    ∀ (R a : ℕ) (_ha : 0 < a) {S : Type*} [CommRing S]
      (φ : S →+* ℂ) (p : MvPolynomial (Fin R) S) (w : Fin R → ℂ),
      MvPolynomial.eval₂ φ (fun i => (w i) ^ a) (normMv R a p) =
        ∏ ε : Fin R → Fin a, MvPolynomial.eval₂ φ (fun i => (zeta a) ^ (ε i).1 * w i) p
  | 0, a, _, S, _, φ, p, w => by
    have hw : (fun i : Fin 0 => (w i) ^ a) = w := funext (fun i => Fin.elim0 i)
    rw [normMv, hw]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin a)) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    rw [huniq, Finset.prod_singleton]
    congr 1; ext i; exact Fin.elim0 i
  | R + 1, a, ha, S, _, φ, p, w => by
    unfold normMv
    dsimp only
    rw [← eval_finSuccEquiv_eq φ (fun i => (w i) ^ a), AlgEquiv.apply_symm_apply]
    rw [eval_mvPolyToPolyMv]
    rw [normMv_complex_prod R a ha
      ((Polynomial.evalRingHom ((w 0) ^ a)).comp (Polynomial.mapRingHom φ))
      (polyMvToMvPoly R S (compNorm a (MvPolynomial.finSuccEquiv S R p)))
      (fun i => w i.succ)]
    have hstep : ∀ ε' : Fin R → Fin a,
        MvPolynomial.eval₂ ((Polynomial.evalRingHom ((w 0) ^ a)).comp (Polynomial.mapRingHom φ))
          (fun i => (zeta a) ^ (ε' i).1 * w i.succ)
          (polyMvToMvPoly R S (compNorm a (MvPolynomial.finSuccEquiv S R p))) =
        ∏ r : Fin a, MvPolynomial.eval₂ φ
          (Fin.cons ((zeta a) ^ r.1 * w 0) (fun i => (zeta a) ^ (ε' i).1 * w i.succ)) p := by
      intro ε'
      rw [eval₂_polyMvToMvPoly]
      rw [compNorm_complex_prod (MvPolynomial.eval₂Hom φ (fun i => (zeta a) ^ (ε' i).1 * w i.succ))
        a ha (MvPolynomial.finSuccEquiv S R p) (w 0)]
      apply Finset.prod_congr rfl
      intro r _
      have hev := eval_finSuccEquiv_eq φ
        (Fin.cons ((zeta a) ^ r.1 * w 0) (fun i => (zeta a) ^ (ε' i).1 * w i.succ)) p
      simpa [Fin.cons_zero, Fin.cons_succ] using hev
    simp_rw [hstep]
    rw [← Fintype.prod_prod_type']
    let e : (Fin R → Fin a) × Fin a ≃ (Fin (R + 1) → Fin a) :=
      { toFun := fun ⟨ε', r⟩ => Fin.cons r ε'
        invFun := fun ε => (fun i => ε i.succ, ε 0)
        left_inv := fun ⟨ε', r⟩ => by ext i <;> simp
        right_inv := fun ε => by
          ext i; cases i using Fin.cases <;> simp }
    rw [← Fintype.prod_equiv e
      (fun x : (Fin R → Fin a) × Fin a =>
        MvPolynomial.eval₂ φ (Fin.cons ((zeta a) ^ x.2.1 * w 0)
          (fun i => (zeta a) ^ (x.1 i).1 * w i.succ)) p)
      (fun ε : Fin (R + 1) → Fin a =>
        MvPolynomial.eval₂ φ (fun i => (zeta a) ^ (ε i).1 * w i) p)
      (fun ⟨ε', r⟩ => by
        congr 1; funext i; cases i using Fin.cases <;> simp [e])]

end CompanionNorm

/-! ### 3B. Modular Schedule for General `a ≥ 1, c ≥ 0` -/

/-- Recursive modular schedule `(T_j, A_j, e_j, b_j, q_j, r_j)` ensuring `a ∣ (M_j - c)`
    and `L_{j-1} + 1 ≡ 0 [MOD T_{j-1}]` at every downward step. -/
def stripTwos : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      let p := stripTwos ((n + 1) / 2)
      (p.1 + 1, p.2)
    else (0, n + 1)
termination_by n => n

theorem stripTwos_spec (n : ℕ) (hn : 0 < n) :
    2 ^ (stripTwos n).1 * (stripTwos n).2 = n ∧ (stripTwos n).2 % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ m =>
      unfold stripTwos
      split_ifs with heven
      · have hpos : 0 < (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by norm_num)
        obtain ⟨heq, hodd⟩ := ih ((m + 1) / 2) hlt hpos
        refine ⟨?_, hodd⟩
        dsimp only
        rw [pow_succ, mul_comm (2 ^ _) 2, mul_assoc, heq]
        omega
      · exact ⟨by simp, by omega⟩

theorem stripTwos_odd_pos (n : ℕ) (hn : 0 < n) : 0 < (stripTwos n).2 := by
  have := (stripTwos_spec n hn).2
  omega

/-- Compute `T_j` recursively: `T_0 = 1`, `T_{j+1} = φ(oddPart(a * T_j))`. -/
def schedT (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.totient (stripTwos (a * schedT a j)).2

theorem schedT_pos (a : ℕ) (ha : 0 < a) (j : ℕ) : 0 < schedT a j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    unfold schedT
    exact Nat.totient_pos.mpr (stripTwos_odd_pos _ (Nat.mul_pos ha ih))

def schedA (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => a * schedT a j

theorem schedA_pos (a : ℕ) (ha : 0 < a) (j : ℕ) : 0 < schedA a j := by
  cases j with
  | zero => exact Nat.zero_lt_one
  | succ j => exact Nat.mul_pos ha (schedT_pos a ha j)

def schedE (a : ℕ) (j : ℕ) : ℕ := (stripTwos (schedA a j)).1
def schedB (a : ℕ) (j : ℕ) : ℕ := (stripTwos (schedA a j)).2

def schedQ (a : ℕ) (ha : 0 < a) (j : ℕ) : ℕ :=
  have hodd : (schedB a j) % 2 = 1 := (stripTwos_spec _ (schedA_pos a ha j)).2
  have hcop : Nat.Coprime (2 ^ schedE a j) (schedB a j) := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  (Nat.chineseRemainder hcop 0 1).1 % schedA a j

def schedR (a c : ℕ) (ha : 0 < a) (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | j + 1 =>
    let A := schedA a (j + 1)
    let q := schedQ a ha (j + 1)
    ((q + A * (c + 2) + a) - 1 - c) % A

theorem schedR_lt (a c : ℕ) (ha : 0 < a) (j : ℕ) : schedR a c ha j < schedA a j := by
  cases j with
  | zero => simp [schedR, schedA]
  | succ j => exact Nat.mod_lt _ (schedA_pos a ha (j + 1))

theorem sched_two_pow_modEq (a : ℕ) (ha : 0 < a) (j L : ℕ)
    (hL_e : schedE a (j + 1) ≤ L) (hL_T : (L + 1) % schedT a (j + 1) = 0) :
    2 ^ (L + 1) ≡ schedQ a ha (j + 1) [MOD schedA a (j + 1)] := by
  set A := schedA a (j + 1)
  set e := schedE a (j + 1)
  set b := schedB a (j + 1)
  have hA_pos : 0 < A := schedA_pos a ha (j + 1)
  have hspec := stripTwos_spec A hA_pos
  have hAb : 2 ^ e * b = A := hspec.1
  have hodd : b % 2 = 1 := hspec.2
  have hcop : Nat.Coprime (2 ^ e) b :=
    Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))
  set cr := (Nat.chineseRemainder hcop 0 1).1
  have hcr2 : cr ≡ 0 [MOD 2 ^ e] := (Nat.chineseRemainder hcop 0 1).2.1
  have hcrb : cr ≡ 1 [MOD b] := (Nat.chineseRemainder hcop 0 1).2.2
  have h2_div : 2 ^ e ∣ 2 ^ (L + 1) := Nat.pow_dvd_pow 2 (by omega)
  have hmod2 : 2 ^ (L + 1) ≡ cr [MOD 2 ^ e] :=
    (Nat.modEq_zero_iff_dvd.mpr h2_div).trans hcr2.symm
  have hcop2b : Nat.Coprime 2 b := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  have hTdvd : Nat.totient b ∣ (L + 1) := by
    have hT : schedT a (j + 1) = Nat.totient b := rfl
    rw [← hT]
    exact Nat.dvd_of_mod_eq_zero hL_T
  rcases hTdvd with ⟨t, ht⟩
  have hpow1 : 2 ^ (L + 1) ≡ 1 [MOD b] := by
    rw [ht, pow_mul]
    have h1 := Nat.ModEq.pow_totient hcop2b
    simpa using h1.pow t
  have hmodb : 2 ^ (L + 1) ≡ cr [MOD b] := hpow1.trans hcrb.symm
  have hmodA : 2 ^ (L + 1) ≡ cr [MOD A] := by
    rw [← hAb]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod2, hmodb⟩
  exact hmodA.trans (Nat.mod_modEq cr A).symm

/-- Key modular step: if `L_j ≥ e_{j+1}`, `L_j + 1 ≡ 0 [MOD T_{j+1}]`,
    `M = 2^(L_j + 1) - 1 - (A_{j+1} * z + r_{j+1}) ≥ c`, then
    `a ∣ (M - c)` and `((M - c) / a + 1) % T_j = 0`. -/
theorem modSchedule_step (a c : ℕ) (ha : 0 < a) (j L z : ℕ)
    (hL_e : schedE a (j + 1) ≤ L) (hL_T : (L + 1) % schedT a (j + 1) = 0)
    (hM_ge : c + 1 + schedA a (j + 1) * z + schedR a c ha (j + 1) ≤ 2 ^ (L + 1)) :
    let M := 2 ^ (L + 1) - 1 - (schedA a (j + 1) * z + schedR a c ha (j + 1))
    a ∣ (M - c) ∧ ((M - c) / a + 1) % schedT a j = 0 := by
  intro M
  set A := schedA a (j + 1)
  set T := schedT a j
  set q := schedQ a ha (j + 1)
  set r := schedR a c ha (j + 1)
  have hA_eq : A = a * T := rfl
  have h2q : 2 ^ (L + 1) ≡ q [MOD A] := sched_two_pow_modEq a ha j L hL_e hL_T
  -- Work in `ℤ` mod `A`: `(M - c) + a ≡ 0 [ZMOD A]`
  have hZ : ((M - c : ℕ) : ℤ) + (a : ℤ) ≡ 0 [ZMOD (A : ℤ)] := by
    have hMc : ((M - c : ℕ) : ℤ) =
        ((2 ^ (L + 1) : ℕ) : ℤ) - 1 - ((A : ℤ) * (z : ℤ) + (r : ℤ)) - (c : ℤ) := by
      have h1 : c ≤ M := by
        change c ≤ 2 ^ (L + 1) - 1 - (A * z + r)
        omega
      have h2 : A * z + r ≤ 2 ^ (L + 1) - 1 := by omega
      have h3 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
      rw [Nat.cast_sub h1]
      change (((2 ^ (L + 1) - 1 - (A * z + r) : ℕ) : ℤ)) - (c : ℤ) = _
      rw [Nat.cast_sub h2, Nat.cast_sub h3]
      push_cast
      ring
    have h2qZ : ((2 ^ (L + 1) : ℕ) : ℤ) ≡ (q : ℤ) [ZMOD (A : ℤ)] := by
      exact_mod_cast h2q
    have hrZ : (r : ℤ) ≡ (q : ℤ) + (a : ℤ) - 1 - (c : ℤ) [ZMOD (A : ℤ)] := by
      have hrm : r = ((q + A * (c + 2) + a) - 1 - c) % A := rfl
      have hA1 : 1 ≤ A := schedA_pos a ha (j + 1)
      have hAc : c + 2 ≤ A * (c + 2) := Nat.le_mul_of_pos_left _ hA1
      have hge1 : 1 ≤ q + A * (c + 2) + a := by omega
      have hge2 : c ≤ q + A * (c + 2) + a - 1 := by omega
      have hmod : (r : ℤ) ≡ (((q + A * (c + 2) + a) - 1 - c : ℕ) : ℤ) [ZMOD (A : ℤ)] := by
        rw [hrm]; exact_mod_cast Nat.mod_modEq _ A
      have hcast : (((q + A * (c + 2) + a) - 1 - c : ℕ) : ℤ) =
          (q : ℤ) + (A : ℤ) * ((c : ℤ) + 2) + (a : ℤ) - 1 - (c : ℤ) := by
        rw [Nat.cast_sub hge2, Nat.cast_sub hge1]
        push_cast
        ring
      rw [hcast] at hmod
      have hdrop : (q : ℤ) + (A : ℤ) * ((c : ℤ) + 2) + (a : ℤ) - 1 - (c : ℤ) ≡
          (q : ℤ) + (a : ℤ) - 1 - (c : ℤ) [ZMOD (A : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨-((c : ℤ) + 2), by ring⟩
      exact hmod.trans hdrop
    rw [hMc]
    have h1 := h2qZ.sub (Int.ModEq.refl 1)
    have h2 : ((2 ^ (L + 1) : ℕ) : ℤ) - 1 - ((A : ℤ) * (z : ℤ) + (r : ℤ)) - (c : ℤ) + (a : ℤ) ≡
        (q : ℤ) - 1 - (0 + ((q : ℤ) + (a : ℤ) - 1 - (c : ℤ))) - (c : ℤ) + (a : ℤ) [ZMOD (A : ℤ)] := by
      have hAz : (A : ℤ) * (z : ℤ) ≡ 0 [ZMOD (A : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]; exact dvd_mul_right _ _
      exact (((h1.sub (hAz.add hrZ)).sub (Int.ModEq.refl (c : ℤ))).add (Int.ModEq.refl (a : ℤ)))
    refine h2.trans ?_
    have : (q : ℤ) - 1 - (0 + ((q : ℤ) + (a : ℤ) - 1 - (c : ℤ))) - (c : ℤ) + (a : ℤ) = 0 := by ring
    rw [this]
  have hAdvd : A ∣ (M - c + a) := by
    have : (A : ℤ) ∣ ((M - c + a : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      exact Int.modEq_zero_iff_dvd.mp hZ
    exact_mod_cast this
  rcases hAdvd with ⟨k, hk⟩
  have hdiv_a : a ∣ (M - c) := by
    refine ⟨T * k - 1, ?_⟩
    have hk_pos : 1 ≤ T * k := by
      have hT1 : 1 ≤ T := schedT_pos a ha j
      have hA_eq' : A = a * T := hA_eq
      rw [hA_eq'] at hk
      nlinarith
    have h1 : a * (T * k - 1) + a = a * (T * k) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by nlinarith)]
    rw [hA_eq, mul_assoc] at hk
    omega
  refine ⟨hdiv_a, ?_⟩
  have hquot : (M - c) / a + 1 = T * k := by
    have h1 : (M - c + a) / a = T * k := by
      rw [hk, hA_eq, mul_assoc, Nat.mul_div_cancel_left _ ha]
    rw [Nat.add_div_right _ ha] at h1
    exact h1
  rw [hquot, Nat.mul_mod_right]

/-! ### 3C. Single-Variable Geometric `p`-adic Integrality Guard -/

/-- **Single-Variable Geometric `p`-adic Integrality Lemma:**
    If `A ≥ 1`, `E₀ ≥ A + 1`, `E i = E₀^(i+1)`, and integers `w : ℤ`, `n : Fin m → ℤ`
    satisfy the cleared-denominator equation
    `A^(E₀^m) * w = ∑ i : Fin m, A^(E₀^m - E₀^(i+1)) * (n i)^(E₀^(i+1))`,
    then `A ∣ n i` for EVERY `i : Fin m`! -/
theorem single_var_padic_integrality {m : ℕ} (A E₀ : ℕ) (hA : 1 ≤ A) (hE₀ : A + 1 ≤ E₀)
    (w : ℤ) (n : Fin m → ℤ)
    (heq : (A : ℤ) ^ (E₀ ^ m) * w =
      ∑ i : Fin m, (A : ℤ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1))) :
    ∀ i : Fin m, (A : ℤ) ∣ n i := by
  have hE₀_ge2 : 2 ≤ E₀ := by omega
  have hpow_le : ∀ i : Fin m, E₀ ^ (i.1 + 1) ≤ E₀ ^ m := fun i =>
    Nat.pow_le_pow_right (by omega) i.2
  -- It suffices to prove `A ∣ (n i).natAbs` in `ℕ` for every `i`.
  suffices hnat : ∀ i : Fin m, A ∣ (n i).natAbs by
    intro i
    exact Int.natCast_dvd.mpr (hnat i)
  -- Suppose for contradiction some `i` has `¬ A ∣ (n i).natAbs`.
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i₀, hi₀⟩
  have hni₀_ne : (n i₀).natAbs ≠ 0 := by
    intro h0; exact hi₀ (by rw [h0]; exact dvd_zero A)
  -- Then there exists a prime `p` where `A.factorization p > (n i₀).natAbs.factorization p`.
  have hex_p : ∃ p : ℕ, p.Prime ∧ (n i₀).natAbs.factorization p < A.factorization p := by
    by_contra hle
    push Not at hle
    apply hi₀
    rw [← Nat.factorization_le_iff_dvd (by omega) hni₀_ne]
    intro p
    by_cases hp : p.Prime
    · exact hle p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rcases hex_p with ⟨p, hp, hvp_i₀⟩
  set ep := A.factorization p
  have hep_pos : 1 ≤ ep := by omega
  have hep_lt_A : ep < A := by
    have h1 : p ^ ep ∣ A := Nat.ordProj_dvd A p
    have h2 : p ^ ep ≤ A := Nat.le_of_dvd (by omega) h1
    have h3 : ep < 2 ^ ep := Nat.lt_two_pow_self
    have h4 : 2 ^ ep ≤ p ^ ep := Nat.pow_le_pow_left hp.two_le ep
    omega
  -- Pick the LARGEST index `j*` with `n j* ≠ 0` and `v_p(n j*) < ep`.
  let bad : Finset (Fin m) := Finset.univ.filter fun i =>
    (n i).natAbs ≠ 0 ∧ (n i).natAbs.factorization p < ep
  have hbad_ne : bad.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni₀_ne, hvp_i₀⟩⟩
  let jstar : Fin m := bad.max' hbad_ne
  have hjstar_mem : jstar ∈ bad := Finset.max'_mem bad hbad_ne
  have hjstar_ne : (n jstar).natAbs ≠ 0 := (Finset.mem_filter.mp hjstar_mem).2.1
  have hjstar_lt : (n jstar).natAbs.factorization p < ep := (Finset.mem_filter.mp hjstar_mem).2.2
  have hjstar_max : ∀ i : Fin m, jstar < i → (n i).natAbs = 0 ∨ ep ≤ (n i).natAbs.factorization p := by
    intro i hi
    by_contra hcontra
    push Not at hcontra
    have hmem : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontra.1, hcontra.2⟩
    exact absurd (Finset.le_max' bad i hmem) (not_le.mpr hi)
  -- Define the exact `p`-adic valuation `M` of the `jstar` term.
  set Ej := E₀ ^ (jstar.1 + 1)
  set Em := E₀ ^ m
  set vj := (n jstar).natAbs.factorization p
  set M := (Em - Ej) * ep + Ej * vj
  have hM_lt_Em : M + 1 ≤ Em * ep := by
    have hEj_le : Ej ≤ Em := hpow_le jstar
    have hEj_pos : 1 ≤ Ej := Nat.one_le_pow _ _ (by omega)
    have h1 : (Em - Ej) * ep + Ej * ep = Em * ep := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hEj_le]
    have h2 : Ej * vj + Ej ≤ Ej * ep := by
      have : vj + 1 ≤ ep := hjstar_lt
      calc Ej * vj + Ej = Ej * (vj + 1) := by ring
        _ ≤ Ej * ep := Nat.mul_le_mul_left Ej this
    show (Em - Ej) * ep + Ej * vj + 1 ≤ Em * ep
    omega
  -- Helper: `p^k ∣ z` in `ℤ` from `p^k ∣ z.natAbs` in `ℕ`.
  have dvd_int_of_nat : ∀ (k : ℕ) (z : ℤ), p ^ k ∣ z.natAbs → (p : ℤ) ^ k ∣ z := by
    intro k z h
    have : ((p ^ k : ℕ) : ℤ) ∣ z := Int.natCast_dvd.mpr h
    simpa using this
  -- 1. `p^(M+1) ∣ A^Em * w`
  have hdvd_lhs : (p : ℤ) ^ (M + 1) ∣ (A : ℤ) ^ Em * w := by
    apply dvd_mul_of_dvd_left
    apply dvd_int_of_nat
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    rw [hp.pow_dvd_iff_le_factorization (by positivity)]
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact hM_lt_Em
  -- 2. For every `i ≠ jstar`, `p^(M+1) ∣ A^(Em - E i) * (n i)^(E i)`
  have hdvd_other : ∀ i ∈ (Finset.univ.erase jstar),
      (p : ℤ) ^ (M + 1) ∣ (A : ℤ) ^ (Em - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1)) := by
    intro i hi
    have hne : i ≠ jstar := (Finset.mem_erase.mp hi).1
    set Ei := E₀ ^ (i.1 + 1)
    have hEi_le : Ei ≤ Em := hpow_le i
    by_cases hni0 : (n i).natAbs = 0
    · have hniZ : n i = 0 := Int.natAbs_eq_zero.mp hni0
      rw [hniZ, zero_pow (Nat.pos_iff_ne_zero.mp (Nat.one_le_pow _ _ (by omega))), mul_zero]
      exact dvd_zero _
    · apply dvd_int_of_nat
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
      have hprod_ne : A ^ (Em - Ei) * (n i).natAbs ^ Ei ≠ 0 := by positivity
      rw [hp.pow_dvd_iff_le_factorization hprod_ne,
          Nat.factorization_mul (by positivity) (by positivity),
          Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      change M + 1 ≤ (Em - Ei) * ep + Ei * (n i).natAbs.factorization p
      set vi := (n i).natAbs.factorization p
      by_cases hvi_ge : ep ≤ vi
      · have h1 : (Em - Ei) * ep + Ei * ep = Em * ep := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hEi_le]
        have h2 : Ei * ep ≤ Ei * vi := Nat.mul_le_mul_left Ei hvi_ge
        omega
      · -- Since `vi < ep`, by maximality of `jstar`, we must have `i < jstar`!
        have hi_lt : i < jstar := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hlt
          · exfalso
            rcases hjstar_max i hgt with h0 | hge
            · exact hni0 h0
            · exact hvi_ge hge
        -- Then `Ei * (ep - vi) ≤ Ei * A < Ei * E₀ ≤ Ej ≤ Ej * (ep - vj)`.
        have hEi_step : Ei * E₀ ≤ Ej := by
          have : i.1 + 2 ≤ jstar.1 + 1 := by omega
          calc Ei * E₀ = E₀ ^ (i.1 + 2) := by rw [pow_succ]
            _ ≤ E₀ ^ (jstar.1 + 1) := Nat.pow_le_pow_right (by omega) this
        have hEi_pos : 1 ≤ Ei := Nat.one_le_pow _ _ (by omega)
        have h1 : (Em - Ei) * ep + Ei * vi + Ei * (ep - vi) = Em * ep := by
          have : Ei * vi + Ei * (ep - vi) = Ei * ep := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt (not_le.mp hvi_ge))]
          have h2 : (Em - Ei) * ep + Ei * ep = Em * ep := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hEi_le]
          omega
        have h2 : M + Ej * (ep - vj) = Em * ep := by
          have : Ej * vj + Ej * (ep - vj) = Ej * ep := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt hjstar_lt)]
          have h3 : (Em - Ej) * ep + Ej * ep = Em * ep := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (hpow_le jstar)]
          show (Em - Ej) * ep + Ej * vj + Ej * (ep - vj) = Em * ep
          omega
        have hstrict : Ei * (ep - vi) + 1 ≤ Ej * (ep - vj) := by
          have hgap1 : ep - vi ≤ A := by omega
          have hgap2 : 1 ≤ ep - vj := by omega
          have ha : Ei * (ep - vi) ≤ Ei * A := Nat.mul_le_mul_left Ei hgap1
          have hb : Ei * A + 1 ≤ Ei * E₀ := by nlinarith
          have hc : Ej ≤ Ej * (ep - vj) := Nat.le_mul_of_pos_right Ej hgap2
          omega
        omega
  -- 3. Therefore `p^(M+1)` divides the `jstar` term!
  have hdvd_sum : (p : ℤ) ^ (M + 1) ∣
      ∑ i ∈ Finset.univ.erase jstar,
        (A : ℤ) ^ (Em - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1)) :=
    Finset.dvd_sum hdvd_other
  have hisol : (A : ℤ) ^ (Em - Ej) * (n jstar) ^ Ej =
      (A : ℤ) ^ Em * w -
        ∑ i ∈ Finset.univ.erase jstar,
          (A : ℤ) ^ (Em - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1)) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin m => (A : ℤ) ^ (Em - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1)))
      (Finset.mem_univ jstar)
    linarith
  have hdvd_j : (p : ℤ) ^ (M + 1) ∣ (A : ℤ) ^ (Em - Ej) * (n jstar) ^ Ej := by
    rw [hisol]; exact dvd_sub hdvd_lhs hdvd_sum
  -- 4. Contradiction: exact `p`-adic valuation of the `jstar` term is `M`, not `≥ M + 1`!
  have hdvd_nat : p ^ (M + 1) ∣ A ^ (Em - Ej) * (n jstar).natAbs ^ Ej := by
    have h1 := Int.natCast_dvd.mp (by simpa using hdvd_j : ((p ^ (M + 1) : ℕ) : ℤ) ∣ _)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hne_j : A ^ (Em - Ej) * (n jstar).natAbs ^ Ej ≠ 0 := by positivity
  rw [hp.pow_dvd_iff_le_factorization hne_j,
      Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hdvd_nat
  have : M + 1 ≤ M := hdvd_nat
  omega

/-! ### 3D. Monic Pure-Power Dominance & Nonvanishing of Spurious Norm Factors -/

/-- Elementary strict bound `(k + 1)^d < 2 * k^d` for all `d ≥ 1` and `k ≥ 2 * d + 1`.
    Also reused in Section 7 to prove `C * k^d ≤ 2^k` in `PA` / `IΔ₀ + exp`. -/
theorem succ_pow_lt_two_mul_pow (d k : ℕ) (hd : 1 ≤ d) (hk : 2 * d + 1 ≤ k) :
    (k + 1) ^ d < 2 * k ^ d := by
  have haux : ∀ r ≤ d, (2 * d - r) * (k + 1) ^ r ≤ 2 * d * k ^ r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have ihr := ih (by omega)
      have hstep : (2 * d - (r + 1)) * (k + 1) ≤ (2 * d - r) * k := by
        have h1 : 2 * d - r = (2 * d - (r + 1)) + 1 := by omega
        have h2 : 2 * d - (r + 1) ≤ k := by omega
        rw [h1]
        nlinarith
      calc (2 * d - (r + 1)) * (k + 1) ^ (r + 1)
          = ((2 * d - (r + 1)) * (k + 1)) * (k + 1) ^ r := by rw [pow_succ]; ring
        _ ≤ ((2 * d - r) * k) * (k + 1) ^ r := Nat.mul_le_mul_right _ hstep
        _ = k * ((2 * d - r) * (k + 1) ^ r) := by ring
        _ ≤ k * (2 * d * k ^ r) := Nat.mul_le_mul_left k ihr
        _ = 2 * d * k ^ (r + 1) := by rw [pow_succ]; ring
  -- At the final step `r = d - 1 → d`, the inequality is strict since `k ≥ 2 * d + 1`.
  have hprev := haux (d - 1) (by omega)
  have hstrict : d * (k + 1) < (d + 1) * k := by
    have : d < k := by omega
    nlinarith
  have hpow_pos : 0 < (k + 1) ^ (d - 1) := by positivity
  have hd_eq : (d - 1) + 1 = d := by omega
  have h1 : d * (k + 1) ^ d < (d + 1) * k * (k + 1) ^ (d - 1) := by
    have hpow_eq : (k + 1) ^ d = (k + 1) * (k + 1) ^ (d - 1) := by
      conv_lhs => rw [← hd_eq, pow_succ]
      ring
    calc d * (k + 1) ^ d = d * (k + 1) * (k + 1) ^ (d - 1) := by rw [hpow_eq]; ring
      _ < (d + 1) * k * (k + 1) ^ (d - 1) := Nat.mul_lt_mul_of_pos_right hstrict hpow_pos
  have h2 : (d + 1) * k * (k + 1) ^ (d - 1) ≤ 2 * d * k ^ d := by
    have hdm : 2 * d - (d - 1) = d + 1 := by omega
    rw [hdm] at hprev
    have hpow_eq : k ^ d = k * k ^ (d - 1) := by
      conv_lhs => rw [← hd_eq, pow_succ]
      ring
    calc (d + 1) * k * (k + 1) ^ (d - 1)
        = k * ((d + 1) * (k + 1) ^ (d - 1)) := by ring
      _ ≤ k * (2 * d * k ^ (d - 1)) := Nat.mul_le_mul_left k hprev
      _ = 2 * d * k ^ d := by rw [hpow_eq]; ring
  have h3 : d * (k + 1) ^ d < d * (2 * k ^ d) := by
    calc d * (k + 1) ^ d < (d + 1) * k * (k + 1) ^ (d - 1) := h1
      _ ≤ 2 * d * k ^ d := h2
      _ = d * (2 * k ^ d) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

/-- Polynomial magnitude bound over `ℂ`:
    `‖D₀.eval₂ (Int.castRingHom ℂ) u‖ ≤ (∑ e ∈ D₀.support, ((D₀.coeff e).natAbs : ℝ)) * B^(D₀.totalDegree)`
    whenever `1 ≤ B` and `∀ i, ‖u i‖ ≤ B`. -/
theorem mvPoly_norm_bound {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) (u : Fin m → ℂ) (B : ℝ)
    (hB1 : 1 ≤ B) (hu : ∀ i, ‖u i‖ ≤ B) :
    ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) u D₀‖ ≤
      (∑ e ∈ D₀.support, ((D₀.coeff e).natAbs : ℝ)) * B ^ D₀.totalDegree := by
  rw [MvPolynomial.eval₂_eq']
  calc ‖∑ e ∈ D₀.support, (Int.castRingHom ℂ (D₀.coeff e)) * ∏ i : Fin m, (u i) ^ (e i)‖
      ≤ ∑ e ∈ D₀.support, ‖(Int.castRingHom ℂ (D₀.coeff e)) * ∏ i : Fin m, (u i) ^ (e i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ e ∈ D₀.support, ((D₀.coeff e).natAbs : ℝ) * B ^ D₀.totalDegree := by
        apply Finset.sum_le_sum
        intro e he
        rw [norm_mul, eq_intCast, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
          Int.cast_natCast, norm_prod]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc ∏ i : Fin m, ‖(u i) ^ (e i)‖
            = ∏ i : Fin m, ‖u i‖ ^ (e i) := by
              apply Finset.prod_congr rfl; intro i _; exact norm_pow _ _
          _ ≤ ∏ i : Fin m, B ^ (e i) := by
              apply Finset.prod_le_prod (fun i _ => pow_nonneg (norm_nonneg _) _)
              intro i _; exact pow_le_pow_left₀ (norm_nonneg _) (hu i) _
          _ = B ^ (∑ i : Fin m, e i) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ B ^ D₀.totalDegree := by
              apply pow_le_pow_right₀ hB1
              rw [MvPolynomial.totalDegree]
              have hsum : (∑ i : Fin m, e i) = e.sum (fun _ k => k) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
              rw [hsum]
              exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he
    _ = (∑ e ∈ D₀.support, ((D₀.coeff e).natAbs : ℝ)) * B ^ D₀.totalDegree := by
        rw [← Finset.sum_mul]

/-- **Monic Pure-Power Nonvanishing Lemma (2-line norm separation):**
    For `D(w, u) = D₀(u)^2 + (w - ∑ i, u_i^(E₀^(i+1)))^2` with `E₀ ≥ max(2, deg(D₀) + 1)`,
    if one coordinate `z j₀` satisfies `‖z j₀‖ > (C₀ + m + 2) * M^(E₀^m)` while all other
    coordinates satisfy `‖z j‖ ≤ M` (with `M ≥ 1`), then `D(z) ≠ 0` in `ℂ`! -/
theorem monic_pure_power_nonvanishing {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) (E₀ : ℕ)
    (hE₀_ge2 : 2 ≤ E₀) (hE₀_deg : D₀.totalDegree + 1 ≤ E₀)
    (z : Fin (m + 1) → ℂ) (j₀ : Fin (m + 1)) (M : ℝ) (hM1 : 1 ≤ M)
    (hother : ∀ j : Fin (m + 1), j ≠ j₀ → ‖z j‖ ≤ M)
    (hbig : ((∑ e ∈ D₀.support, ((D₀.coeff e).natAbs : ℝ)) + (m : ℝ) + 2) * M ^ (E₀ ^ m) < ‖z j₀‖) :
    (MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => z i.succ) D₀) ^ 2 +
      (z 0 - ∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))) ^ 2 ≠ 0 := by
  set C₀ : ℝ := ∑ e ∈ D₀.support, ((D₀.coeff e).natAbs : ℝ)
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hMpow_ge1 : 1 ≤ M ^ (E₀ ^ m) := one_le_pow₀ hM1
  have hbig_ge1 : 1 ≤ ‖z j₀‖ := by
    have : 2 ≤ (C₀ + (m : ℝ) + 2) * M ^ (E₀ ^ m) := by nlinarith
    linarith
  -- It suffices to show `‖D₀(u)‖ < ‖z 0 - ∑ u_i^{E_i}‖`!
  suffices hlt : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => z i.succ) D₀‖ <
      ‖z 0 - ∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))‖ by
    intro hzero
    have hsq : (MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => z i.succ) D₀) ^ 2 =
        -((z 0 - ∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))) ^ 2) := eq_neg_of_add_eq_zero_left hzero
    have hnorm := congrArg norm hsq
    rw [norm_neg, norm_pow, norm_pow] at hnorm
    nlinarith [norm_nonneg (MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => z i.succ) D₀)]
  cases j₀ using Fin.cases with
  | zero =>
    have hu : ∀ i : Fin m, ‖z i.succ‖ ≤ M := fun i => hother i.succ (Fin.succ_ne_zero i)
    have hD : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => z i.succ) D₀‖ ≤
        C₀ * M ^ (E₀ ^ m) := by
      have h1 := mvPoly_norm_bound D₀ (fun i => z i.succ) M hM1 hu
      have hdeg_le : D₀.totalDegree ≤ E₀ ^ m := by
        cases m with
        | zero =>
          have h0 : D₀.totalDegree ≤ 0 := by
            rw [MvPolynomial.totalDegree]
            apply Finset.sup_le
            intro e _
            change e.sum (fun _ k => k) ≤ 0
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            simp
          omega
        | succ m' =>
          have : E₀ ≤ E₀ ^ (m' + 1) := le_self_pow₀ (by omega) (by omega)
          omega
      exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hdeg_le) hC₀_nn)
    have hS : ‖∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))‖ ≤ (m : ℝ) * M ^ (E₀ ^ m) := by
      calc ‖∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))‖
          ≤ ∑ i : Fin m, ‖(z i.succ) ^ (E₀ ^ (i.1 + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin m, M ^ (E₀ ^ m) := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_pow]
            calc ‖z i.succ‖ ^ (E₀ ^ (i.1 + 1))
                ≤ M ^ (E₀ ^ (i.1 + 1)) := pow_le_pow_left₀ (norm_nonneg _) (hu i) _
              _ ≤ M ^ (E₀ ^ m) := pow_le_pow_right₀ hM1 (Nat.pow_le_pow_right (by omega) i.2)
        _ = (m : ℝ) * M ^ (E₀ ^ m) := by simp
    have htri : ‖z 0‖ - ‖∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))‖ ≤
        ‖z 0 - ∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))‖ := norm_sub_norm_le _ _
    nlinarith
  | succ i₀ =>
    set E := E₀ ^ (i₀.1 + 1)
    have hE_ge : E₀ ≤ E := le_self_pow₀ (by omega) (by omega)
    have hE_ge2 : 2 ≤ E := by omega
    have hB_ge_M : M ≤ ‖z i₀.succ‖ := by
      have : M ≤ M ^ (E₀ ^ m) := le_self_pow₀ hM1 (Nat.pos_iff_ne_zero.mp (Nat.one_le_pow _ _ (by omega)))
      nlinarith
    have hu : ∀ i : Fin m, ‖z i.succ‖ ≤ ‖z i₀.succ‖ := by
      intro i
      by_cases hi : i = i₀
      · subst hi; exact le_rfl
      · exact le_trans (hother i.succ (fun h => hi (Fin.succ_injective _ h))) hB_ge_M
    have hD : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => z i.succ) D₀‖ ≤
        C₀ * ‖z i₀.succ‖ ^ (E - 1) := by
      have h1 := mvPoly_norm_bound D₀ (fun i => z i.succ) ‖z i₀.succ‖ hbig_ge1 hu
      exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbig_ge1 (by omega)) hC₀_nn)
    -- Split `z 0 - ∑ i, (z i.succ)^{E_i} = R - (z i₀.succ)^E`
    set R := z 0 - ∑ i ∈ Finset.univ.erase i₀, (z i.succ) ^ (E₀ ^ (i.1 + 1))
    have hsplit : z 0 - ∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1)) =
        R - (z i₀.succ) ^ E := by
      have hs := Finset.add_sum_erase Finset.univ
        (fun i : Fin m => (z i.succ) ^ (E₀ ^ (i.1 + 1))) (Finset.mem_univ i₀)
      dsimp only [R, E]
      rw [← hs]
      ring
    have hR : ‖R‖ ≤ ((m : ℝ) + 1) * M ^ (E₀ ^ m) := by
      have hz0 : ‖z 0‖ ≤ M := hother 0 (Fin.succ_ne_zero i₀).symm
      have hMle : M ≤ M ^ (E₀ ^ m) :=
        le_self_pow₀ hM1 (Nat.pos_iff_ne_zero.mp (Nat.one_le_pow _ _ (by omega)))
      have hsum : ‖∑ i ∈ Finset.univ.erase i₀, (z i.succ) ^ (E₀ ^ (i.1 + 1))‖ ≤
          (m : ℝ) * M ^ (E₀ ^ m) := by
        calc ‖∑ i ∈ Finset.univ.erase i₀, (z i.succ) ^ (E₀ ^ (i.1 + 1))‖
            ≤ ∑ i ∈ Finset.univ.erase i₀, ‖(z i.succ) ^ (E₀ ^ (i.1 + 1))‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ Finset.univ.erase i₀, M ^ (E₀ ^ m) := by
              apply Finset.sum_le_sum
              intro i hi
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              have hzi : ‖z i.succ‖ ≤ M := hother i.succ (fun h => hne (Fin.succ_injective _ h))
              rw [norm_pow]
              calc ‖z i.succ‖ ^ (E₀ ^ (i.1 + 1))
                  ≤ M ^ (E₀ ^ (i.1 + 1)) := pow_le_pow_left₀ (norm_nonneg _) hzi _
                _ ≤ M ^ (E₀ ^ m) := pow_le_pow_right₀ hM1 (Nat.pow_le_pow_right (by omega) i.2)
          _ = ((Finset.univ.erase i₀).card : ℝ) * M ^ (E₀ ^ m) := by simp
          _ ≤ (m : ℝ) * M ^ (E₀ ^ m) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hc : (Finset.univ.erase i₀).card ≤ m :=
                le_trans Finset.card_erase_le (by simp)
              exact_mod_cast hc
      have htri : ‖R‖ ≤ ‖z 0‖ + ‖∑ i ∈ Finset.univ.erase i₀, (z i.succ) ^ (E₀ ^ (i.1 + 1))‖ :=
        norm_sub_le _ _
      linarith
    have htri2 : ‖(z i₀.succ) ^ E‖ - ‖R‖ ≤ ‖z 0 - ∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))‖ := by
      rw [hsplit, norm_sub_rev R]
      exact norm_sub_norm_le ((z i₀.succ) ^ E) R
    rw [norm_pow] at htri2
    have hpow_split : ‖z i₀.succ‖ ^ E = ‖z i₀.succ‖ * ‖z i₀.succ‖ ^ (E - 1) := by
      have : E = (E - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hpow_ge1 : 1 ≤ ‖z i₀.succ‖ ^ (E - 1) := one_le_pow₀ hbig_ge1
    have hpow_ge_M : M ^ (E₀ ^ m) ≤ ‖z i₀.succ‖ ^ (E - 1) := by
      have h1 : M ^ (E₀ ^ m) ≤ ‖z i₀.succ‖ := by nlinarith
      have h2 : ‖z i₀.succ‖ ≤ ‖z i₀.succ‖ ^ (E - 1) := le_self_pow₀ hbig_ge1 (by omega)
      exact le_trans h1 h2
    have hR_le : ‖R‖ ≤ ((m : ℝ) + 1) * ‖z i₀.succ‖ ^ (E - 1) :=
      le_trans hR (mul_le_mul_of_nonneg_left hpow_ge_M (by positivity))
    have hcoeff : C₀ + (m : ℝ) + 1 < ‖z i₀.succ‖ := by nlinarith
    have hstrict_mul : (C₀ + (m : ℝ) + 1) * ‖z i₀.succ‖ ^ (E - 1) <
        ‖z i₀.succ‖ * ‖z i₀.succ‖ ^ (E - 1) :=
      mul_lt_mul_of_pos_right hcoeff (by linarith)
    rw [← hpow_split] at hstrict_mul
    linarith

/-- Positive lower bound on `‖ζ_a^r - 1‖` for all `r : Fin a` with `r.1 ≠ 0` (trigonometry-free!). -/
theorem exists_zeta_gap (a : ℕ) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : Fin a, r.1 ≠ 0 → δ ≤ ‖(zeta a) ^ r.1 - 1‖ := by
  let nz : Finset (Fin a) := Finset.univ.filter (fun r => r.1 ≠ 0)
  by_cases hne : nz.Nonempty
  · let vals : Finset ℝ := nz.image (fun r => ‖(zeta a) ^ r.1 - 1‖)
    have hvals_ne : vals.Nonempty := hne.image _
    refine ⟨vals.min' hvals_ne, ?_, ?_⟩
    · have hmem := Finset.min'_mem vals hvals_ne
      rcases Finset.mem_image.mp hmem with ⟨r, hr, heq⟩
      rw [← heq]
      have hr0 : r.1 ≠ 0 := (Finset.mem_filter.mp hr).2
      have hne1 : (zeta a) ^ r.1 ≠ 1 := by
        intro h1
        have h0 : (zeta a) ^ (⟨0, ha⟩ : Fin a).1 = 1 := by simp
        have heq_r := zeta_pow_injective a ha (h1.trans h0.symm)
        exact hr0 (congrArg Fin.val heq_r)
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    · intro r hr
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
  · refine ⟨1, zero_lt_one, fun r hr => ?_⟩
    exfalso
    exact hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩

/-! ### 3E. Exact Power-of-2 Guard `G_j(k)` -/

/-- Exact power-of-2 guard difference `G_j(k) = (a(M_{j+1} + a) + c) - λ(2^c (M_j + B)^a)`. -/
def pow2Guard (a c R j : ℕ) : DiffTerm :=
  (.add (.mul (.const a) (.add (iterLamB (j + 1)) (.const a))) (.const c),
   lamOfB (.mul (.const (2 ^ c)) (powB (.add (iterLamB j) (iterLamB R)) a)))

theorem pow2Guard_expHeight (a c R j : ℕ) : (pow2Guard a c R j).maxExpHeight = 0 := by
  unfold pow2Guard DiffTerm.maxExpHeight
  have h1 : expHeight (.add (.mul (.const a) (.add (iterLamB (j + 1)) (.const a))) (.const c)) = 0 := by
    have hc1 : expHeight (.const a) = 0 := rfl
    have hc2 : expHeight (.const c) = 0 := rfl
    simp only [expHeight_add, expHeight_mul, expHeight_iterLamB, hc1, hc2, max_self]
  have h2 : expHeight (lamOfB (.mul (.const (2 ^ c)) (powB (.add (iterLamB j) (iterLamB R)) a))) = 0 := by
    have hc : expHeight (.const (2 ^ c)) = 0 := rfl
    have hpow : expHeight (powB (.add (iterLamB j) (iterLamB R)) a) ≤ 0 := by
      apply le_trans (expHeight_powB_le _ a)
      simp [expHeight_add, expHeight_iterLamB]
    rw [expHeight_lamOfB, expHeight_mul, hc]
    omega
  rw [h1, h2]; rfl

theorem pow2Guard_lamDepth (a c R j : ℕ) (hj : j < R) :
    (pow2Guard a c R j).maxLamDepth ≤ R + 1 := by
  unfold pow2Guard DiffTerm.maxLamDepth
  have hc1 : lamDepth (.const a) = 0 := rfl
  have hc2 : lamDepth (.const c) = 0 := rfl
  have hc3 : lamDepth (.const (2 ^ c)) = 0 := rfl
  have h1 : lamDepth (.add (.mul (.const a) (.add (iterLamB (j + 1)) (.const a))) (.const c)) ≤ R + 1 := by
    simp only [lamDepth_add, lamDepth_mul, lamDepth_iterLamB, hc1, hc2]
    omega
  have h2 : lamDepth (lamOfB (.mul (.const (2 ^ c)) (powB (.add (iterLamB j) (iterLamB R)) a))) ≤ R + 1 := by
    rw [lamDepth_lamOfB, lamDepth_mul, hc3]
    have hpow : lamDepth (powB (.add (iterLamB j) (iterLamB R)) a) ≤ R := by
      apply le_trans (lamDepth_powB_le _ a)
      simp only [lamDepth_add, lamDepth_iterLamB]
      omega
    omega
  exact max_le h1 h2

/-- When `y_j = 2W_j - 1 - M_j ≥ B`, `G_j(k) ≥ a ≥ 1`. -/
theorem pow2Guard_ge_of_ge {a c c0 R j k : ℕ} (ha : 1 ≤ a)
    (hMj_pos : 1 ≤ (lamUniform a c c0)^[j] k)
    (hy : (lamUniform a c c0)^[R] k ≤ 2 * 2 ^ Nat.log 2 ((lamUniform a c c0)^[j] k) - 1 - (lamUniform a c c0)^[j] k) :
    (a : ℤ) ≤ (pow2Guard a c R j).evalZ (lamUniform a c c0) k := by
  set lam := lamUniform a c c0
  set Mj := lam^[j] k
  set Mj1 := lam^[j + 1] k
  set B := lam^[R] k
  set Lj := Nat.log 2 Mj
  set Wj := 2 ^ Lj
  have hMj_ne : Mj ≠ 0 := by omega
  have hMj1_eq : Mj1 = a * Lj + c := by
    change lam^[j + 1] k = a * Lj + c
    rw [Function.iterate_succ_apply']
    simp [lam, lamUniform, hMj_ne, Mj, Lj]
  have hlt_2W : Mj < 2 * Wj := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Mj
    simpa [Wj, Lj, pow_succ, mul_comm] using this
  have hsum_lt : Mj + B < 2 * Wj := by omega
  have hX_lt : 2 ^ c * (Mj + B) ^ a < 2 ^ (Mj1 + a) := by
    have hpow_lt : (Mj + B) ^ a < (2 * Wj) ^ a := Nat.pow_lt_pow_left hsum_lt (by omega)
    have hrhs : 2 ^ c * (2 * Wj) ^ a = 2 ^ (Mj1 + a) := by
      rw [hMj1_eq, mul_pow]
      change 2 ^ c * (2 ^ a * (2 ^ Lj) ^ a) = 2 ^ (a * Lj + c + a)
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    rw [← hrhs]
    exact Nat.mul_lt_mul_of_pos_left hpow_lt (by positivity)
  have hX_pos : 2 ^ c * (Mj + B) ^ a ≠ 0 := by
    have : 1 ≤ Mj + B := by omega
    positivity
  have hlog_lt : Nat.log 2 (2 ^ c * (Mj + B) ^ a) < Mj1 + a :=
    (Nat.log_lt_iff_lt_pow (by norm_num) hX_pos).mpr hX_lt
  have hlam_X : lam (2 ^ c * (Mj + B) ^ a) = a * Nat.log 2 (2 ^ c * (Mj + B) ^ a) + c := by
    simp [lam, lamUniform, hX_pos]
  simp only [pow2Guard, DiffTerm.evalZ, eval, eval_lamOfB, eval_iterLamB, eval_powB]
  change (a * (Mj1 + a) + c : ℤ) - (lam (2 ^ c * (Mj + B) ^ a) : ℤ) ≥ (a : ℤ)
  rw [hlam_X]
  have hle : Nat.log 2 (2 ^ c * (Mj + B) ^ a) + 1 ≤ Mj1 + a := hlog_lt
  push_cast
  nlinarith

/-- When `y_j = 2W_j - 1 - M_j < B` and `(2a + 1) * B ≤ 2 * W_j`, `G_j(k) = 0`. -/
theorem pow2Guard_eq_zero_of_lt {a c c0 R j k : ℕ} (ha : 1 ≤ a)
    (hMj_pos : 1 ≤ (lamUniform a c c0)^[j] k)
    (hy : 2 * 2 ^ Nat.log 2 ((lamUniform a c c0)^[j] k) - 1 - (lamUniform a c c0)^[j] k <
      (lamUniform a c c0)^[R] k)
    (hB_small : (2 * a + 1) * (lamUniform a c c0)^[R] k ≤
      2 * 2 ^ Nat.log 2 ((lamUniform a c c0)^[j] k)) :
    (pow2Guard a c R j).evalZ (lamUniform a c c0) k = 0 := by
  set lam := lamUniform a c c0
  set Mj := lam^[j] k
  set Mj1 := lam^[j + 1] k
  set B := lam^[R] k
  set Lj := Nat.log 2 Mj
  set Wj := 2 ^ Lj
  have hMj_ne : Mj ≠ 0 := by omega
  have hMj1_eq : Mj1 = a * Lj + c := by
    change lam^[j + 1] k = a * Lj + c
    rw [Function.iterate_succ_apply']
    simp [lam, lamUniform, hMj_ne, Mj, Lj]
  have hlt_2W : Mj < 2 * Wj := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Mj
    simpa [Wj, Lj, pow_succ, mul_comm] using this
  have hsum_ge : 2 * Wj ≤ Mj + B := by omega
  have hX_ge : 2 ^ (Mj1 + a) ≤ 2 ^ c * (Mj + B) ^ a := by
    have hlhs : 2 ^ (Mj1 + a) = 2 ^ c * (2 * Wj) ^ a := by
      rw [hMj1_eq, mul_pow]
      dsimp only [Wj]
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    rw [hlhs]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_ge a)
  have hX_lt : 2 ^ c * (Mj + B) ^ a < 2 ^ (Mj1 + a + 1) := by
    -- `(2a + 1)^a * (Mj + B)^a ≤ (2a + 1)^a * (2Wj + B)^a ≤ (2a + 2)^a * (2Wj)^a < 2 * (2a + 1)^a * (2Wj)^a`
    have h1 : (2 * a + 1) * (Mj + B) ≤ (2 * a + 2) * (2 * Wj) := by nlinarith
    have h2 : ((2 * a + 1) * (Mj + B)) ^ a ≤ ((2 * a + 2) * (2 * Wj)) ^ a :=
      Nat.pow_le_pow_left h1 a
    have h3 : (2 * a + 2) ^ a < 2 * (2 * a + 1) ^ a :=
      succ_pow_lt_two_mul_pow a (2 * a + 1) ha le_rfl
    have h4 : (2 * a + 1) ^ a * (Mj + B) ^ a < (2 * a + 1) ^ a * (2 * (2 * Wj) ^ a) := by
      calc (2 * a + 1) ^ a * (Mj + B) ^ a
          = ((2 * a + 1) * (Mj + B)) ^ a := (mul_pow _ _ _).symm
        _ ≤ ((2 * a + 2) * (2 * Wj)) ^ a := h2
        _ = (2 * a + 2) ^ a * (2 * Wj) ^ a := mul_pow _ _ _
        _ < (2 * (2 * a + 1) ^ a) * (2 * Wj) ^ a :=
            Nat.mul_lt_mul_of_pos_right h3 (by positivity)
        _ = (2 * a + 1) ^ a * (2 * (2 * Wj) ^ a) := by ring
    have h5 : (Mj + B) ^ a < 2 * (2 * Wj) ^ a := Nat.lt_of_mul_lt_mul_left h4
    have hrhs : 2 ^ (Mj1 + a + 1) = 2 ^ c * (2 * (2 * Wj) ^ a) := by
      rw [hMj1_eq, mul_pow]
      change 2 ^ (a * Lj + c + a + 1) = 2 ^ c * (2 * (2 ^ a * (2 ^ Lj) ^ a))
      rw [← pow_mul, ← pow_add, mul_comm 2 (2 ^ (a + Lj * a)), ← pow_succ, ← pow_add]
      congr 1; ring
    rw [hrhs]
    exact Nat.mul_lt_mul_of_pos_left h5 (by positivity)
  have hX_pos : 2 ^ c * (Mj + B) ^ a ≠ 0 := by
    have : 1 ≤ Mj + B := by omega
    positivity
  have hlog_eq : Nat.log 2 (2 ^ c * (Mj + B) ^ a) = Mj1 + a :=
    Nat.log_eq_of_pow_le_of_lt_pow hX_ge hX_lt
  have hlam_X : lam (2 ^ c * (Mj + B) ^ a) = a * (Mj1 + a) + c := by
    simp [lam, lamUniform, hX_pos, hlog_eq]
  simp only [pow2Guard, DiffTerm.evalZ, eval, eval_lamOfB, eval_iterLamB, eval_powB]
  change (a * (Mj1 + a) + c : ℤ) - (lam (2 ^ c * (Mj + B) ^ a) : ℤ) = 0
  rw [hlam_X]
  push_cast
  ring

/-! ### 3F. Complete General Uniform-Cost Reduction (`a ≥ 1, c ≥ 0`, Height 1, `λ`-Depth `m + 2`) -/

/-- Elementary exponential dominance: for any `C d : ℕ`, there exists `L₀` such that
    `C * L ^ d < 2 ^ L` for all `L ≥ L₀`. -/
theorem exists_poly_lt_two_pow (C d : ℕ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, C * L ^ d < 2 ^ L := by
  have hlin : ∀ n : ℕ, 3 ≤ n → 2 * n + 1 < 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h3 : 3 ≤ n
      · have := ih h3; rw [pow_succ]; omega
      · have : n = 2 := by omega
        subst this; norm_num
  induction d generalizing C with
  | zero =>
    refine ⟨C + 1, fun L hL => ?_⟩
    have hlt : L < 2 ^ L := Nat.lt_two_pow_self
    simp; omega
  | succ d ih =>
    obtain ⟨N₁, hN₁⟩ := ih ((C + 1) * 3 ^ d)
    refine ⟨max (2 * N₁ + 2) 10, fun L hL => ?_⟩
    set n := L / 2
    have hn_ge_N₁ : N₁ ≤ n := by omega
    have hn_ge_3 : 3 ≤ n := by omega
    have hL_le_2n1 : L ≤ 2 * n + 1 := by omega
    have hL_le_3n : L ≤ 3 * n := by omega
    have h2n_le_L : 2 * n ≤ L := by omega
    have h1 := hN₁ n hn_ge_N₁
    have h2 := hlin n hn_ge_3
    calc C * L ^ (d + 1)
        = (C * L ^ d) * L := by rw [pow_succ]; ring
      _ ≤ ((C + 1) * (3 * n) ^ d) * (2 * n + 1) := by
          apply Nat.mul_le_mul _ hL_le_2n1
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hL_le_3n d)
      _ = ((C + 1) * 3 ^ d * n ^ d) * (2 * n + 1) := by rw [mul_pow]; ring
      _ < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h2n_le_L

/-- `lamUniform a c c0` is unbounded and eventually decreasing (`lam n ≤ n`). -/
theorem lamUniform_unbdd (a c c0 : ℕ) (ha : 1 ≤ a) (j U : ℕ) :
    ∃ K : ℕ, ∀ k > K, U ≤ (lamUniform a c c0)^[j] k := by
  induction j generalizing U with
  | zero => exact ⟨U, fun k hk => by simp; omega⟩
  | succ j ih =>
    obtain ⟨K₁, hK₁⟩ := ih (2 ^ U + 1)
    refine ⟨K₁, fun k hk => ?_⟩
    have hprev := hK₁ k hk
    rw [Function.iterate_succ_apply']
    have hne : (lamUniform a c c0)^[j] k ≠ 0 := by
      have h1 : 0 < 2 ^ U + 1 := Nat.succ_pos _
      omega
    simp only [lamUniform, hne, ↓reduceIte]
    have hlog : U ≤ Nat.log 2 ((lamUniform a c c0)^[j] k) := by
      rw [Nat.le_log_iff_pow_le (by norm_num) hne]
      omega
    have : 1 * U ≤ a * Nat.log 2 ((lamUniform a c c0)^[j] k) := Nat.mul_le_mul ha hlog
    omega

theorem lamUniform_eventually_le_self (a c c0 : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, lamUniform a c c0 n ≤ n := by
  obtain ⟨L₀, hL₀⟩ := exists_poly_lt_two_pow (a + c + 1) 1
  refine ⟨2 ^ (max L₀ 1), fun n hn => ?_⟩
  have hne : n ≠ 0 := by
    have : 1 ≤ 2 ^ (max L₀ 1) := Nat.one_le_two_pow
    omega
  simp only [lamUniform, hne, ↓reduceIte]
  set L := Nat.log 2 n
  have hL_ge : max L₀ 1 ≤ L := (Nat.le_log_iff_pow_le (by norm_num) hne).mpr hn
  have hpow_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hne
  have hlt := hL₀ L (le_trans (le_max_left _ _) hL_ge)
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL_ge
  simp only [pow_one] at hlt
  have hlin : a * L + c ≤ (a + c + 1) * L := by nlinarith
  omega

/-- Least common multiple of `schedA a j` for `0 ≤ j < R`. -/
def schedLcm (a R : ℕ) : ℕ :=
  (List.range R).foldl (fun acc j => Nat.lcm acc (schedA a j)) 1

theorem schedLcm_pos_and_dvd (a R : ℕ) (ha : 0 < a) :
    1 ≤ schedLcm a R ∧ ∀ j < R, schedA a j ∣ schedLcm a R := by
  have haux : ∀ (acc : ℕ) (l : List ℕ),
      1 ≤ acc →
      1 ≤ l.foldl (fun x j => Nat.lcm x (schedA a j)) acc ∧
      acc ∣ l.foldl (fun x j => Nat.lcm x (schedA a j)) acc ∧
      ∀ j ∈ l, schedA a j ∣ l.foldl (fun x j => Nat.lcm x (schedA a j)) acc := by
    intro acc l
    induction l generalizing acc with
    | nil =>
      intro hacc
      exact ⟨hacc, dvd_refl _, fun _ h => nomatch h⟩
    | cons hd tl ih =>
      intro hacc
      have hpos_hd : 0 < schedA a hd := schedA_pos a ha hd
      have hlcm_pos : 1 ≤ Nat.lcm acc (schedA a hd) :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      obtain ⟨h1, h2, h3⟩ := ih (Nat.lcm acc (schedA a hd)) hlcm_pos
      refine ⟨h1, dvd_trans (Nat.dvd_lcm_left _ _) h2, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | htl
      · exact dvd_trans (Nat.dvd_lcm_right _ _) h2
      · exact h3 j htl
  obtain ⟨h1, _, h3⟩ := haux 1 (List.range R) le_rfl
  exact ⟨h1, fun j hj => h3 j (List.mem_range.mpr hj)⟩

/-- Evaluate a nested polynomial `Φ : MvPolynomial (Fin R) (MvPolynomial (Fin R) ℤ)`
    at `M`-terms `dM` and `V`-terms `dV` with `2^c`-scaling cleared. -/
noncomputable def evalNestedDiff {R : ℕ}
    (Φ : MvPolynomial (Fin R) (MvPolynomial (Fin R) ℤ))
    (dM dV : Fin R → DiffTerm) (c : ℕ) : DiffTerm :=
  let DU := Φ.totalDegree
  let scale : ℤ := (2 ^ c : ℤ)
  (Φ.support.toList.map fun e =>
    let coeffTerm := evalMvPolyDiff (Φ.coeff e) dM
    let scaleTerm := DiffTerm.ofInt (scale ^ (DU - e.sum (fun _ k => k)))
    let monTerm := (List.finRange R).foldl (fun acc i => acc.mul ((dV i).pow (e i))) (DiffTerm.ofNat 1)
    (coeffTerm.mul scaleTerm).mul monTerm).foldl DiffTerm.add (DiffTerm.ofNat 0)

theorem evalZ_evalNestedDiff {R : ℕ} (lamFn : ℕ → ℕ)
    (Φ : MvPolynomial (Fin R) (MvPolynomial (Fin R) ℤ))
    (dM dV : Fin R → DiffTerm) (c : ℕ) (k : ℕ)
    (W : Fin R → ℤ) (a : ℕ)
    (hdV : ∀ i, (dV i).evalZ lamFn k = (2 ^ c : ℤ) * (W i) ^ a) :
    (evalNestedDiff Φ dM dV c).evalZ lamFn k =
      ((2 ^ c : ℤ) ^ Φ.totalDegree) *
        MvPolynomial.eval₂ (MvPolynomial.eval (fun i => (dM i).evalZ lamFn k))
          (fun i => (W i) ^ a) Φ := by
  set DU := Φ.totalDegree
  set s : ℤ := (2 ^ c : ℤ)
  unfold evalNestedDiff
  dsimp only
  rw [evalZ_foldl_add]
  have h0 : (DiffTerm.ofNat 0).evalZ lamFn k = 0 := by simp [DiffTerm.ofNat, DiffTerm.evalZ, eval]
  rw [h0, zero_add, List.map_map, list_sum_toList, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Function.comp_apply, DiffTerm.evalZ_mul, evalZ_evalMvPolyDiff, DiffTerm.evalZ_ofInt]
  rw [evalZ_foldl_mul]
  have h1 : (DiffTerm.ofNat 1).evalZ lamFn k = 1 := by simp [DiffTerm.ofNat, DiffTerm.evalZ, eval]
  rw [h1, one_mul]
  have hnodup : (List.finRange R).Nodup := List.nodup_finRange R
  have hfin : (Finset.univ : Finset (Fin R)).toList.Perm (List.finRange R) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup]
    intro x; simp
  rw [← (hfin.map _).prod_eq, list_prod_toList]
  have hprod : (∏ i : Fin R, ((dV i).pow (e i)).evalZ lamFn k) =
      s ^ (e.sum fun _ r => r) * ∏ i : Fin R, ((W i) ^ a) ^ (e i) := by
    have hpt : ∀ i : Fin R, ((dV i).pow (e i)).evalZ lamFn k = s ^ (e i) * ((W i) ^ a) ^ (e i) := by
      intro i; rw [DiffTerm.evalZ_pow, hdV i, mul_pow]
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hprod]
  have hdeg : e.sum (fun _ r => r) ≤ DU := by
    dsimp only [DU]
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun t : Fin R →₀ ℕ => t.sum fun _ r => r) he
  have hpow : s ^ (DU - e.sum (fun _ r => r)) * s ^ (e.sum fun _ r => r) = s ^ DU := by
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  calc (MvPolynomial.eval (fun i => (dM i).evalZ lamFn k) (Φ.coeff e) * s ^ (DU - e.sum fun _ r => r)) *
        (s ^ (e.sum fun _ r => r) * ∏ i : Fin R, ((W i) ^ a) ^ e i)
      = MvPolynomial.eval (fun i => (dM i).evalZ lamFn k) (Φ.coeff e) *
        (s ^ (DU - e.sum fun _ r => r) * s ^ (e.sum fun _ r => r)) *
        ∏ i : Fin R, ((W i) ^ a) ^ e i := by ring
    _ = s ^ DU * (MvPolynomial.eval (fun i => (dM i).evalZ lamFn k) (Φ.coeff e) *
        ∏ i : Fin R, ((W i) ^ a) ^ e i) := by rw [hpow]; ring

theorem maxExpHeight_evalNestedDiff {R : ℕ}
    (Φ : MvPolynomial (Fin R) (MvPolynomial (Fin R) ℤ))
    (dM dV : Fin R → DiffTerm) (c h : ℕ)
    (hM : ∀ i, (dM i).maxExpHeight ≤ h) (hV : ∀ i, (dV i).maxExpHeight ≤ h) :
    (evalNestedDiff Φ dM dV c).maxExpHeight ≤ h := by
  unfold evalNestedDiff
  dsimp only
  apply maxExpHeight_foldl_add _ _ h (by rw [DiffTerm.maxExpHeight_ofNat]; exact Nat.zero_le h)
  intro x hx
  rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
  apply le_trans (DiffTerm.maxExpHeight_mul _ _)
  apply max_le
  · apply le_trans (DiffTerm.maxExpHeight_mul _ _)
    rw [DiffTerm.maxExpHeight_ofInt]
    exact max_le (maxExpHeight_evalMvPolyDiff _ dM h hM) (Nat.zero_le h)
  · apply maxExpHeight_foldl_mul _ _ _ h (by rw [DiffTerm.maxExpHeight_ofNat]; exact Nat.zero_le h)
    intro i _
    exact le_trans (DiffTerm.maxExpHeight_pow (dV i) (e i)) (hV i)

theorem maxLamDepth_evalNestedDiff {R : ℕ}
    (Φ : MvPolynomial (Fin R) (MvPolynomial (Fin R) ℤ))
    (dM dV : Fin R → DiffTerm) (c d : ℕ)
    (hM : ∀ i, (dM i).maxLamDepth ≤ d) (hV : ∀ i, (dV i).maxLamDepth ≤ d) :
    (evalNestedDiff Φ dM dV c).maxLamDepth ≤ d := by
  unfold evalNestedDiff
  dsimp only
  apply maxLamDepth_foldl_add _ _ d (by rw [DiffTerm.maxLamDepth_ofNat]; exact Nat.zero_le d)
  intro x hx
  rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
  apply le_trans (DiffTerm.maxLamDepth_mul _ _)
  apply max_le
  · apply le_trans (DiffTerm.maxLamDepth_mul _ _)
    rw [DiffTerm.maxLamDepth_ofInt]
    exact max_le (maxLamDepth_evalMvPolyDiff _ dM d hM) (Nat.zero_le d)
  · apply maxLamDepth_foldl_mul _ _ _ d (by rw [DiffTerm.maxLamDepth_ofNat]; exact Nat.zero_le d)
    intro i _
    exact le_trans (DiffTerm.maxLamDepth_pow (dV i) (e i)) (hV i)

/-- The cleared-denominator polynomial `Dtilde(y₀, ..., y_m) ∈ ℤ[y₀, ..., y_m]`. -/
noncomputable def buildDtilde (a c : ℕ) (ha : 0 < a) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    MvPolynomial (Fin (m + 1)) ℤ :=
  let R := m + 1
  let A := schedLcm a R
  let E₀ := max (A + 1) (D₀.totalDegree + 1)
  let N : Fin m → MvPolynomial (Fin R) ℤ := fun i =>
    MvPolynomial.C ((A / schedA a (i.1 + 1) : ℕ) : ℤ) *
      (MvPolynomial.X i.succ - MvPolynomial.C (schedR a c ha (i.1 + 1) : ℤ))
  let D₀_clr : MvPolynomial (Fin R) ℤ :=
    ∑ e ∈ D₀.support,
      MvPolynomial.C (D₀.coeff e * (A : ℤ) ^ (E₀ ^ m - e.sum (fun _ k => k))) *
        ∏ i : Fin m, (N i) ^ (e i)
  let W_clr : MvPolynomial (Fin R) ℤ :=
    MvPolynomial.C ((A : ℤ) ^ (E₀ ^ m)) * MvPolynomial.X 0 -
      ∑ i : Fin m,
        MvPolynomial.C ((A : ℤ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1))) * (N i) ^ (E₀ ^ (i.1 + 1))
  D₀_clr ^ 2 + W_clr ^ 2

/-- Substitute `y_j = 2 W_j - M_j - 1` into `Dtilde` and apply `normMv (m + 1) a`. -/
noncomputable def buildNormPoly (a c : ℕ) (ha : 0 < a) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (m + 1)) ℤ) :=
  let R := m + 1
  let Dtilde := buildDtilde a c ha D₀
  let P_MW : MvPolynomial (Fin R) (MvPolynomial (Fin R) ℤ) :=
    MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
      (fun j : Fin R =>
        MvPolynomial.C (MvPolynomial.C 2) * MvPolynomial.X j -
        MvPolynomial.C (MvPolynomial.X j) - 1)
      Dtilde
  normMv R a P_MW

/-- The complete height-1, `λ`-depth-`(m + 2)` comparison pair `(t₁, t₂)` for general
    uniform-cost `λ(n) = a ⌊log₂ n⌋ + c` (`a ≥ 1, c ≥ 0`). -/
noncomputable def buildPairGeneral (a c : ℕ) (ha : 0 < a) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    BTerm × BTerm :=
  let R := m + 1
  let Φ := buildNormPoly a c ha D₀
  let dM : Fin R → DiffTerm := fun j => (iterLamB j.1, .const 0)
  let dV : Fin R → DiffTerm := fun j => (.exp2 (iterLamB (j.1 + 1)), .const 0)
  let Fterm := evalNestedDiff Φ dM dV c
  let Gsum := (List.finRange R).foldl
    (fun acc j => acc.add ((pow2Guard a c R j.1).pow 2)) (Fterm.pow 2)
  diffToComparison Gsum

theorem buildPairGeneral_expHeight (a c : ℕ) (ha : 0 < a) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    expHeight (buildPairGeneral a c ha D₀).1 ≤ 1 ∧ expHeight (buildPairGeneral a c ha D₀).2 ≤ 1 := by
  unfold buildPairGeneral diffToComparison
  dsimp only
  set R := m + 1
  set Φ := buildNormPoly a c ha D₀
  set dM : Fin R → DiffTerm := fun j => (iterLamB j.1, .const 0)
  set dV : Fin R → DiffTerm := fun j => (.exp2 (iterLamB (j.1 + 1)), .const 0)
  set Fterm := evalNestedDiff Φ dM dV c
  have hM : ∀ j : Fin R, (dM j).maxExpHeight ≤ 1 := by
    intro j
    have hc0 : expHeight (.const 0) = 0 := rfl
    simp only [dM, DiffTerm.maxExpHeight, expHeight_iterLamB, hc0]; omega
  have hV : ∀ j : Fin R, (dV j).maxExpHeight ≤ 1 := by
    intro j
    have hc0 : expHeight (.const 0) = 0 := rfl
    simp only [dV, DiffTerm.maxExpHeight, expHeight_exp2, expHeight_iterLamB, hc0]; omega
  have hF : (Fterm.pow 2).maxExpHeight ≤ 1 :=
    le_trans (DiffTerm.maxExpHeight_pow _ 2) (maxExpHeight_evalNestedDiff Φ dM dV c 1 hM hV)
  have hS : ((List.finRange R).foldl
      (fun acc j => acc.add ((pow2Guard a c R j.1).pow 2)) (Fterm.pow 2)).maxExpHeight ≤ 1 := by
    have hfold : ∀ (acc : DiffTerm) (l : List (Fin R)),
        acc.maxExpHeight ≤ 1 →
        (l.foldl (fun x j => x.add ((pow2Guard a c R j.1).pow 2)) acc).maxExpHeight ≤ 1 := by
      intro acc l
      induction l generalizing acc with
      | nil => exact id
      | cons hd tl ih =>
        intro hacc
        apply ih
        apply le_trans (DiffTerm.maxExpHeight_add _ _)
        apply max_le hacc
        exact le_trans (DiffTerm.maxExpHeight_pow _ 2) (by rw [pow2Guard_expHeight]; omega)
    exact hfold (Fterm.pow 2) (List.finRange R) hF
  have h1 : expHeight _ ≤ 1 := le_trans (le_max_left _ _) hS
  have h2 : expHeight _ ≤ 1 := le_trans (le_max_right _ _) hS
  refine ⟨?_, h1⟩
  have hc1 : expHeight (.const 1) = 0 := rfl
  simp only [expHeight_add, hc1, max_le_iff]
  exact ⟨h2, Nat.zero_le 1⟩

theorem buildPairGeneral_lamDepth (a c : ℕ) (ha : 0 < a) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    lamDepth (buildPairGeneral a c ha D₀).1 ≤ m + 2 ∧ lamDepth (buildPairGeneral a c ha D₀).2 ≤ m + 2 := by
  unfold buildPairGeneral diffToComparison
  dsimp only
  set R := m + 1
  set Φ := buildNormPoly a c ha D₀
  set dM : Fin R → DiffTerm := fun j => (iterLamB j.1, .const 0)
  set dV : Fin R → DiffTerm := fun j => (.exp2 (iterLamB (j.1 + 1)), .const 0)
  set Fterm := evalNestedDiff Φ dM dV c
  have hM : ∀ j : Fin R, (dM j).maxLamDepth ≤ m + 2 := by
    intro j
    have hc0 : lamDepth (.const 0) = 0 := rfl
    simp only [dM, DiffTerm.maxLamDepth, lamDepth_iterLamB, hc0]; omega
  have hV : ∀ j : Fin R, (dV j).maxLamDepth ≤ m + 2 := by
    intro j
    have hc0 : lamDepth (.const 0) = 0 := rfl
    simp only [dV, DiffTerm.maxLamDepth, lamDepth_exp2, lamDepth_iterLamB, hc0]; omega
  have hF : (Fterm.pow 2).maxLamDepth ≤ m + 2 :=
    le_trans (DiffTerm.maxLamDepth_pow _ 2) (maxLamDepth_evalNestedDiff Φ dM dV c (m + 2) hM hV)
  have hS : ((List.finRange R).foldl
      (fun acc j => acc.add ((pow2Guard a c R j.1).pow 2)) (Fterm.pow 2)).maxLamDepth ≤ m + 2 := by
    have hfold : ∀ (acc : DiffTerm) (l : List (Fin R)),
        acc.maxLamDepth ≤ m + 2 →
        (l.foldl (fun x j => x.add ((pow2Guard a c R j.1).pow 2)) acc).maxLamDepth ≤ m + 2 := by
      intro acc l
      induction l generalizing acc with
      | nil => exact id
      | cons hd tl ih =>
        intro hacc
        apply ih
        apply le_trans (DiffTerm.maxLamDepth_add _ _)
        apply max_le hacc
        exact le_trans (DiffTerm.maxLamDepth_pow _ 2) (pow2Guard_lamDepth a c R hd.1 hd.2)
    exact hfold (Fterm.pow 2) (List.finRange R) hF
  have h1 : lamDepth _ ≤ m + 2 := le_trans (le_max_left _ _) hS
  have h2 : lamDepth _ ≤ m + 2 := le_trans (le_max_right _ _) hS
  refine ⟨?_, h1⟩
  have hc1 : lamDepth (.const 1) = 0 := rfl
  simp only [lamDepth_add, hc1, max_le_iff]
  exact ⟨h2, Nat.zero_le (m + 2)⟩

/-- Evaluation of `buildDtilde` over `ℂ`. -/
theorem evalC_buildDtilde (a c : ℕ) (ha : 0 < a) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ)
    (y : Fin (m + 1) → ℂ) :
    let R := m + 1
    let A := schedLcm a R
    let E₀ := max (A + 1) (D₀.totalDegree + 1)
    let z : Fin R → ℂ := fun j =>
      if j.1 = 0 then y j
      else (y j - (schedR a c ha j.1 : ℂ)) / (schedA a j.1 : ℂ)
    MvPolynomial.eval₂ (Int.castRingHom ℂ) y (buildDtilde a c ha D₀) =
      (A : ℂ) ^ (2 * E₀ ^ m) *
        ((MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => z i.succ) D₀) ^ 2 +
         (z 0 - ∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))) ^ 2) := by
  intro R A E₀ z
  have hA_spec := schedLcm_pos_and_dvd a R ha
  have hA_pos : 1 ≤ A := hA_spec.1
  have hE₀_ge2 : 2 ≤ E₀ := by omega
  have hNi : ∀ i : Fin m,
      ((A / schedA a (i.1 + 1) : ℕ) : ℂ) * (y i.succ - (schedR a c ha (i.1 + 1) : ℂ)) =
        (A : ℂ) * z i.succ := by
    intro i
    have hdvd : schedA a (i.1 + 1) ∣ A := hA_spec.2 (i.1 + 1) (by omega)
    have hAi_pos : 0 < schedA a (i.1 + 1) := schedA_pos a ha (i.1 + 1)
    have hAi_ne : (schedA a (i.1 + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (A / schedA a (i.1 + 1)) * schedA a (i.1 + 1) = A := Nat.div_mul_cancel hdvd
    have hmulC : ((A / schedA a (i.1 + 1) : ℕ) : ℂ) * (schedA a (i.1 + 1) : ℂ) = (A : ℂ) := by
      exact_mod_cast hmul
    simp only [z, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    field_simp [hAi_ne]
    rw [← hmulC]
    ring
  have hdeg_le : ∀ e ∈ D₀.support, e.sum (fun _ k => k) ≤ E₀ ^ m := by
    intro e he
    have h1 : e.sum (fun _ k => k) ≤ D₀.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he
    cases m with
    | zero =>
      have h0 : e.sum (fun _ k => k) = 0 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
      omega
    | succ m' =>
      have : E₀ ≤ E₀ ^ (m' + 1) := le_self_pow₀ (by omega) (by omega)
      omega
  unfold buildDtilde
  dsimp only
  rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow]
  have hD₀_eq :
      MvPolynomial.eval₂ (Int.castRingHom ℂ) y
        (∑ e ∈ D₀.support,
          MvPolynomial.C (D₀.coeff e * (A : ℤ) ^ (E₀ ^ m - e.sum fun _ k => k)) *
            ∏ i : Fin m, (MvPolynomial.C ((A / schedA a (i.1 + 1) : ℕ) : ℤ) *
              (MvPolynomial.X i.succ - MvPolynomial.C (schedR a c ha (i.1 + 1) : ℤ))) ^ e i) =
      (A : ℂ) ^ (E₀ ^ m) * MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => z i.succ) D₀ := by
    rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    simp_rw [hNi, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : (∑ i : Fin m, e i) = e.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [hsum]
    have hpow : (A : ℂ) ^ (E₀ ^ m - e.sum fun _ k => k) * (A : ℂ) ^ (e.sum fun _ k => k) =
        (A : ℂ) ^ (E₀ ^ m) := by
      rw [← pow_add, Nat.sub_add_cancel (hdeg_le e he)]
    calc ((D₀.coeff e : ℤ) : ℂ) * (A : ℂ) ^ (E₀ ^ m - e.sum fun _ k => k) *
          ((A : ℂ) ^ (e.sum fun _ k => k) * ∏ i : Fin m, z i.succ ^ e i)
        = ((D₀.coeff e : ℤ) : ℂ) * ((A : ℂ) ^ (E₀ ^ m - e.sum fun _ k => k) * (A : ℂ) ^ (e.sum fun _ k => k)) *
            ∏ i : Fin m, z i.succ ^ e i := by ring
      _ = (A : ℂ) ^ (E₀ ^ m) * (((D₀.coeff e : ℤ) : ℂ) * ∏ i : Fin m, z i.succ ^ e i) := by
            rw [hpow]; ring
  have hW_eq :
      MvPolynomial.eval₂ (Int.castRingHom ℂ) y
        (MvPolynomial.C ((A : ℤ) ^ (E₀ ^ m)) * MvPolynomial.X 0 -
          ∑ i : Fin m, MvPolynomial.C ((A : ℤ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1))) *
            (MvPolynomial.C ((A / schedA a (i.1 + 1) : ℕ) : ℤ) *
              (MvPolynomial.X i.succ - MvPolynomial.C (schedR a c ha (i.1 + 1) : ℤ))) ^ (E₀ ^ (i.1 + 1))) =
      (A : ℂ) ^ (E₀ ^ m) * (z 0 - ∑ i : Fin m, (z i.succ) ^ (E₀ ^ (i.1 + 1))) := by
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    simp only [eq_intCast, Int.cast_pow, Int.cast_natCast]
    have hz0 : z 0 = y 0 := by simp [z]
    rw [hz0, mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hNi i, mul_pow]
    have hle : E₀ ^ (i.1 + 1) ≤ E₀ ^ m := Nat.pow_le_pow_right (by omega) i.2
    have hpow : (A : ℂ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1)) * (A : ℂ) ^ (E₀ ^ (i.1 + 1)) =
        (A : ℂ) ^ (E₀ ^ m) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    calc (A : ℂ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1)) * ((A : ℂ) ^ (E₀ ^ (i.1 + 1)) * z i.succ ^ (E₀ ^ (i.1 + 1)))
        = ((A : ℂ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1)) * (A : ℂ) ^ (E₀ ^ (i.1 + 1))) * z i.succ ^ (E₀ ^ (i.1 + 1)) := by ring
      _ = (A : ℂ) ^ (E₀ ^ m) * z i.succ ^ (E₀ ^ (i.1 + 1)) := by rw [hpow]
  rw [hD₀_eq, hW_eq, two_mul, pow_add]
  ring

/-- Integer evaluation of `buildDtilde`: vanishing on a nonnegative integer tuple `y : Fin (m+1) → ℕ`
    forces a natural-number root `u : Fin m → ℕ` of `D₀` (via `single_var_padic_integrality`). -/
theorem buildDtilde_eq_zero_imp_root (a c : ℕ) (ha : 0 < a) {m : ℕ}
    (D₀ : MvPolynomial (Fin m) ℤ) (y : Fin (m + 1) → ℕ)
    (hzero : MvPolynomial.eval (fun j => (y j : ℤ)) (buildDtilde a c ha D₀) = 0) :
    ∃ u : Fin m → ℕ, D₀.eval (fun i => (u i : ℤ)) = 0 := by
  let R := m + 1
  let A := schedLcm a R
  let E₀ := max (A + 1) (D₀.totalDegree + 1)
  have hA_spec := schedLcm_pos_and_dvd a R ha
  have hA_pos : 1 ≤ A := hA_spec.1
  have hE₀_ge : A + 1 ≤ E₀ := le_max_left _ _
  unfold buildDtilde at hzero
  simp only [map_add, map_pow, map_sub, map_sum, map_mul, map_prod, MvPolynomial.eval_C,
    MvPolynomial.eval_X] at hzero
  let n : Fin m → ℤ := fun i =>
    ((A / schedA a (i.1 + 1) : ℕ) : ℤ) * ((y i.succ : ℤ) - (schedR a c ha (i.1 + 1) : ℤ))
  let X : ℤ := ∑ e ∈ D₀.support,
    D₀.coeff e * (A : ℤ) ^ (E₀ ^ m - e.sum fun _ k => k) * ∏ i : Fin m, (n i) ^ e i
  let Y : ℤ := (A : ℤ) ^ (E₀ ^ m) * (y 0 : ℤ) -
    ∑ i : Fin m, (A : ℤ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1))
  have hXY : X ^ 2 + Y ^ 2 = 0 := hzero
  have hD0_zero : X = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg X, sq_nonneg Y])
  have hW_zero :
      (A : ℤ) ^ (E₀ ^ m) * (y 0 : ℤ) =
        ∑ i : Fin m, (A : ℤ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1)) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg X, sq_nonneg Y] : Y ^ 2 = 0))
  have hdvd := single_var_padic_integrality A E₀ hA_pos hE₀_ge (y 0 : ℤ) n hW_zero
  -- Extract nonnegative integers `u i = n i / A`!
  have hu_ex : ∀ i : Fin m, ∃ u : ℕ, n i = (A : ℤ) * (u : ℤ) := by
    intro i
    rcases hdvd i with ⟨q, hq⟩
    have hq_nn : 0 ≤ q := by
      have hdvdA : schedA a (i.1 + 1) ∣ A := hA_spec.2 (i.1 + 1) (by omega)
      have hmul : (A / schedA a (i.1 + 1)) * schedA a (i.1 + 1) = A := Nat.div_mul_cancel hdvdA
      have hr_lt : schedR a c ha (i.1 + 1) < schedA a (i.1 + 1) := schedR_lt a c ha (i.1 + 1)
      have hAi_pos : 0 < schedA a (i.1 + 1) := schedA_pos a ha (i.1 + 1)
      have hqAi : (A / schedA a (i.1 + 1) : ℤ) * ((y i.succ : ℤ) - (schedR a c ha (i.1 + 1) : ℤ)) =
          (A : ℤ) * q := hq
      have hgt : -(A : ℤ) < (A : ℤ) * q := by
        have h1 : -((schedA a (i.1 + 1) : ℤ)) < (y i.succ : ℤ) - (schedR a c ha (i.1 + 1) : ℤ) := by omega
        have h2 : 0 < ((A / schedA a (i.1 + 1) : ℕ) : ℤ) := by
          have : 0 < A / schedA a (i.1 + 1) := by nlinarith
          exact_mod_cast this
        have h3 := mul_lt_mul_of_pos_left h1 h2
        have hmulZ : ((A / schedA a (i.1 + 1) : ℕ) : ℤ) * (schedA a (i.1 + 1) : ℤ) = (A : ℤ) := by
          exact_mod_cast hmul
        nlinarith
      have hA_posZ : (0 : ℤ) < (A : ℤ) := by omega
      by_contra hlt
      have hle : q ≤ -1 := by omega
      nlinarith
    exact ⟨q.toNat, by rw [hq, Int.toNat_of_nonneg hq_nn]⟩
  choose u hu using hu_ex
  refine ⟨u, ?_⟩
  have hdeg_le : ∀ e ∈ D₀.support, e.sum (fun _ k => k) ≤ E₀ ^ m := by
    intro e he
    have h1 : e.sum (fun _ k => k) ≤ D₀.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) he
    cases m with
    | zero =>
      have h0 : e.sum (fun _ k => k) = 0 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
      omega
    | succ m' =>
      have : E₀ ≤ E₀ ^ (m' + 1) := le_self_pow₀ (by omega) (by omega)
      omega
  have hfac : (A : ℤ) ^ (E₀ ^ m) * D₀.eval (fun i => (u i : ℤ)) = 0 := by
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    rw [← hD0_zero]
    apply Finset.sum_congr rfl
    intro e he
    simp_rw [hu, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : (∑ i : Fin m, e i) = e.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [hsum]
    have hpow : (A : ℤ) ^ (E₀ ^ m - e.sum fun _ k => k) * (A : ℤ) ^ (e.sum fun _ k => k) =
        (A : ℤ) ^ (E₀ ^ m) := by
      rw [← pow_add, Nat.sub_add_cancel (hdeg_le e he)]
    calc (A : ℤ) ^ (E₀ ^ m) * (D₀.coeff e * ∏ i : Fin m, (u i : ℤ) ^ e i)
        = D₀.coeff e * (A : ℤ) ^ (E₀ ^ m) * ∏ i : Fin m, (u i : ℤ) ^ e i := by ring
      _ = D₀.coeff e * ((A : ℤ) ^ (E₀ ^ m - e.sum fun _ k => k) * (A : ℤ) ^ (e.sum fun _ k => k)) *
            ∏ i : Fin m, (u i : ℤ) ^ e i := by rw [← hpow]
      _ = D₀.coeff e * (A : ℤ) ^ (E₀ ^ m - e.sum fun _ k => k) *
            ((A : ℤ) ^ (e.sum fun _ k => k) * ∏ i : Fin m, (u i : ℤ) ^ e i) := by ring
  exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (by omega))

/-- Downward witness construction for general `a ≥ 1, c ≥ 0`:
    given `u* : Fin m → ℕ` and any `K : ℕ`, constructs `k > K` such that
    `2 W_j - 1 - M_j = A_j * z*_j + r_j` and `G_j(k) = 0` for all `j < m + 1`. -/
theorem general_a_downward_witness (a c c0 : ℕ) (ha : 0 < a) {m : ℕ}
    (D₀ : MvPolynomial (Fin m) ℤ) (u : Fin m → ℕ) (K : ℕ) :
    let R := m + 1
    let A := schedLcm a R
    let E₀ := max (A + 1) (D₀.totalDegree + 1)
    let w : ℕ := ∑ i : Fin m, (u i) ^ (E₀ ^ (i.1 + 1))
    let z : Fin R → ℕ := Fin.cons w u
    let lam := lamUniform a c c0
    ∃ k : ℕ, K < k ∧
      (∀ j : Fin R,
        1 ≤ lam^[j.1] k ∧
        2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k =
          schedA a j.1 * z j + schedR a c ha j.1 ∧
        (pow2Guard a c R j.1).evalZ lam k = 0) := by
  intro R A E₀ w z lam
  set y : Fin R → ℕ := fun j => schedA a j.1 * z j + schedR a c ha j.1
  set Ymax : ℕ := (Finset.univ : Finset (Fin R)).sup y
  set Emax : ℕ := (Finset.univ : Finset (Fin R)).sup (fun j => schedE a j.1)
  have hy_le : ∀ j : Fin R, y j ≤ Ymax := fun j => Finset.le_sup (Finset.mem_univ j)
  have he_le : ∀ j : Fin R, schedE a j.1 ≤ Emax :=
    fun j => Finset.le_sup (f := fun j : Fin R => schedE a j.1) (Finset.mem_univ j)
  obtain ⟨L_exp, hL_exp⟩ := exists_poly_lt_two_pow ((2 * a + 1) * (a + c + 1) + a + 2) 1
  set Lmin := max (max L_exp (max Emax (Ymax + K + c + 10))) 10
  have hpow_step : ∀ L ≥ Lmin,
      Ymax + c + 10 < 2 ^ L ∧
      (2 * a + 1) * (a * L + c) ≤ 2 * 2 ^ L ∧
      L + 1 ≤ (2 ^ (L + 1) - 1 - Ymax - c) / a := by
    intro L hL
    have hlt := hL_exp L (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL)
    simp only [pow_one] at hlt
    have hL10 : 10 ≤ L := le_trans (le_max_right _ _) hL
    have hL_Y : Ymax + K + c + 10 ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
    have h1 : Ymax + c + 10 < 2 ^ L := by
      have h2L : (2 * a + 1) * (a + c + 1) + a + 2 ≥ 2 := by omega
      have : L < 2 ^ L := Nat.lt_two_pow_self
      omega
    have h2 : (2 * a + 1) * (a * L + c) ≤ 2 * 2 ^ L := by
      have : a * L + c ≤ (a + c + 1) * L := by nlinarith
      have : (2 * a + 1) * (a * L + c) ≤ (2 * a + 1) * (a + c + 1) * L := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ this
      nlinarith
    have h3 : L + 1 ≤ (2 ^ (L + 1) - 1 - Ymax - c) / a := by
      rw [Nat.le_div_iff_mul_le ha]
      have h2L : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      have haL : (L + 1) * a ≤ 2 * a * L := by nlinarith
      have h4 : (L + 1) * a + 1 + Ymax + c ≤ 2 * 2 ^ L := by nlinarith
      omega
    exact ⟨h1, h2, h3⟩
  -- Build downward from level `m` to `m - s`, carrying `(2a+1) * lam^[s+1] M ≤ 2 * 2^(log₂ (lam^[d] M))`
  -- for every `d ≤ s`!
  have hbuild : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ L : ℕ, Lmin ≤ L ∧ (L + 1) % schedT a (m - s) = 0 ∧
        let M := 2 ^ (L + 1) - 1 - y ⟨m - s, by omega⟩
        (∀ d (hd : d ≤ s),
          1 ≤ lam^[d] M ∧
          Nat.log 2 (lam^[d] M) ≥ Lmin ∧
          2 * 2 ^ Nat.log 2 (lam^[d] M) - 1 - lam^[d] M = y ⟨m - s + d, by omega⟩ ∧
          (2 * a + 1) * lam^[s + 1] M ≤ 2 * 2 ^ Nat.log 2 (lam^[d] M)) ∧
        lam^[s + 1] M = a * (Nat.log 2 (lam^[s] M)) + c ∧
        (2 * a + 1) * lam^[s + 1] M ≤ 2 * 2 ^ L := by
    intro s
    induction s with
    | zero =>
      intro _
      set Tm := schedT a m
      have hTm_pos : 0 < Tm := schedT_pos a ha m
      let q := Lmin + Ymax + 2
      let L := q * Tm - 1
      have hqTm : 1 ≤ q * Tm := Nat.mul_pos (by omega) hTm_pos
      have hL_ge : Lmin ≤ L := by
        have : q ≤ q * Tm := Nat.le_mul_of_pos_right q hTm_pos
        omega
      have hL_mod : (L + 1) % Tm = 0 := by
        have : L + 1 = q * Tm := Nat.sub_add_cancel hqTm
        rw [this, Nat.mul_mod_left]
      let M := 2 ^ (L + 1) - 1 - y ⟨m - 0, by omega⟩
      have hstep := hpow_step L hL_ge
      have hy_m : y ⟨m - 0, by omega⟩ ≤ Ymax := hy_le _
      have hM_ge : 2 ^ L ≤ M := by dsimp only [M]; rw [pow_succ]; omega
      have hM_lt : M < 2 ^ (L + 1) := by
        dsimp only [M]; have : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow; omega
      have hM_pos : 1 ≤ M := le_trans Nat.one_le_two_pow hM_ge
      have hM_ne : M ≠ 0 := by omega
      have hlog : Nat.log 2 M = L := Nat.log_eq_of_pow_le_of_lt_pow hM_ge hM_lt
      have hlamM : lam M = a * L + c := by simp [lam, lamUniform, hM_ne, hlog]
      refine ⟨L, hL_ge, hL_mod, ?_, ?_, ?_⟩
      · intro d hd
        have hd0 : d = 0 := by omega
        subst hd0
        refine ⟨hM_pos, by rw [Function.iterate_zero, id_eq, hlog]; exact hL_ge, ?_, ?_⟩
        · change 2 * 2 ^ Nat.log 2 M - 1 - M = y ⟨m - 0 + 0, by omega⟩
          rw [hlog]
          have h2L : 2 * 2 ^ L = 2 ^ (L + 1) := by rw [pow_succ]; ring
          have hidx0 : (⟨m - 0 + 0, by omega⟩ : Fin R) = ⟨m - 0, by omega⟩ := Fin.ext (by dsimp)
          rw [h2L, hidx0]; dsimp only [M]; omega
        · change (2 * a + 1) * lam M ≤ 2 * 2 ^ Nat.log 2 M
          rw [hlamM, hlog]
          exact hstep.2.1
      · change lam M = a * Nat.log 2 M + c
        rw [hlamM, hlog]
      · change (2 * a + 1) * lam M ≤ 2 * 2 ^ L
        rw [hlamM]; exact hstep.2.1
    | succ s ih =>
      intro hs
      obtain ⟨L_hi, hLhi_ge, hLhi_mod, hhi_all, hhi_top, hhi_B⟩ := ih (by omega)
      set j_prev := m - (s + 1)
      have hj_succ : j_prev + 1 = m - s := by omega
      let M_hi := 2 ^ (L_hi + 1) - 1 - y ⟨m - s, by omega⟩
      have hstep_hi := hpow_step L_hi hLhi_ge
      have hy_hi : y ⟨m - s, by omega⟩ ≤ Ymax := hy_le _
      have hLhi_e : schedE a (j_prev + 1) ≤ L_hi := by
        rw [hj_succ]
        have h1 : schedE a (m - s) ≤ Emax := he_le ⟨m - s, by omega⟩
        exact le_trans h1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLhi_ge)))
      have hLhi_T : (L_hi + 1) % schedT a (j_prev + 1) = 0 := by
        rw [hj_succ]; exact hLhi_mod
      have hidx_succ : (⟨j_prev + 1, by omega⟩ : Fin R) = ⟨m - s, by omega⟩ := Fin.ext hj_succ
      have hMhi_ge_c : c + 1 + schedA a (j_prev + 1) * z ⟨j_prev + 1, by omega⟩ +
          schedR a c ha (j_prev + 1) ≤ 2 ^ (L_hi + 1) := by
        have hy_eq : schedA a (j_prev + 1) * z ⟨j_prev + 1, by omega⟩ + schedR a c ha (j_prev + 1) =
            y ⟨m - s, by omega⟩ := by rw [← hidx_succ]
        rw [add_assoc (c + 1), hy_eq, pow_succ]
        omega
      have hmod := modSchedule_step a c ha j_prev L_hi (z ⟨j_prev + 1, by omega⟩) hLhi_e hLhi_T hMhi_ge_c
      have hMhi_eq : 2 ^ (L_hi + 1) - 1 -
          (schedA a (j_prev + 1) * z ⟨j_prev + 1, by omega⟩ + schedR a c ha (j_prev + 1)) = M_hi := by
        have hy_eq : schedA a (j_prev + 1) * z ⟨j_prev + 1, by omega⟩ + schedR a c ha (j_prev + 1) =
            y ⟨m - s, by omega⟩ := by rw [← hidx_succ]
        rw [hy_eq]
      rw [hMhi_eq] at hmod
      set L := (M_hi - c) / a
      have hL_gt_Lhi : L_hi + 1 ≤ L := by
        have hle : 2 ^ (L_hi + 1) - 1 - Ymax - c ≤ M_hi - c := by
          dsimp only [M_hi]; omega
        exact le_trans hstep_hi.2.2 (Nat.div_le_div_right hle)
      have hL_ge : Lmin ≤ L := by omega
      have hMhi_reconstruct : a * L + c = M_hi := by
        have h1 : a * L = M_hi - c := Nat.mul_div_cancel' hmod.1
        have h2 : c ≤ M_hi := by dsimp only [M_hi]; rw [pow_succ]; omega
        omega
      let M := 2 ^ (L + 1) - 1 - y ⟨j_prev, by omega⟩
      have hstep_L := hpow_step L hL_ge
      have hy_lo : y ⟨j_prev, by omega⟩ ≤ Ymax := hy_le _
      have hM_ge : 2 ^ L ≤ M := by dsimp only [M]; rw [pow_succ]; omega
      have hM_lt : M < 2 ^ (L + 1) := by
        dsimp only [M]; have : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow; omega
      have hM_pos : 1 ≤ M := le_trans Nat.one_le_two_pow hM_ge
      have hM_ne : M ≠ 0 := by omega
      have hlogM : Nat.log 2 M = L := Nat.log_eq_of_pow_le_of_lt_pow hM_ge hM_lt
      have hlamM : lam M = M_hi := by
        simp only [lam, lamUniform, hM_ne, ↓reduceIte, hlogM, hMhi_reconstruct]
      have hB_L : (2 * a + 1) * lam^[s + 1 + 1] M ≤ 2 * 2 ^ L := by
        rw [Function.iterate_succ_apply, hlamM]
        exact le_trans hhi_B (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
      refine ⟨L, hL_ge, hmod.2, ?_, ?_, hB_L⟩
      · intro d hd
        cases d with
        | zero =>
          refine ⟨hM_pos, by rw [Function.iterate_zero, id_eq, hlogM]; exact hL_ge, ?_, ?_⟩
          · change 2 * 2 ^ Nat.log 2 M - 1 - M = y ⟨j_prev + 0, by omega⟩
            rw [hlogM]
            have h2L : 2 * 2 ^ L = 2 ^ (L + 1) := by rw [pow_succ]; ring
            have hidx0 : (⟨j_prev + 0, by omega⟩ : Fin R) = ⟨j_prev, by omega⟩ := Fin.ext (by dsimp)
            rw [h2L, hidx0]; dsimp only [M]; omega
          · change (2 * a + 1) * lam^[s + 1 + 1] M ≤ 2 * 2 ^ Nat.log 2 M
            rw [hlogM]; exact hB_L
        | succ d' =>
          have hiter : lam^[d' + 1] M = lam^[d'] M_hi := by
            rw [Function.iterate_succ_apply, hlamM]
          have hiter_top : lam^[s + 1 + 1] M = lam^[s + 1] M_hi := by
            rw [Function.iterate_succ_apply, hlamM]
          obtain ⟨hp, hlg, hyeq, hB'⟩ := hhi_all d' (by omega)
          rw [hiter, hiter_top]
          refine ⟨hp, hlg, ?_, hB'⟩
          have hidx' : (⟨m - s + d', by omega⟩ : Fin R) = ⟨j_prev + (d' + 1), by omega⟩ := by
            ext; dsimp only [j_prev]; omega
          rw [← hidx']; exact hyeq
      · have h1 : lam^[s + 1 + 1] M = lam^[s + 1] M_hi := by rw [Function.iterate_succ_apply, hlamM]
        have h2 : lam^[s + 1] M = lam^[s] M_hi := by rw [Function.iterate_succ_apply, hlamM]
        change lam^[s + 1 + 1] M = a * Nat.log 2 (lam^[s + 1] M) + c
        rw [h1, h2]
        exact hhi_top
  obtain ⟨L₀, hL₀_ge, _, hall, htop, _⟩ := hbuild m le_rfl
  let k := 2 ^ (L₀ + 1) - 1 - y ⟨m - m, by omega⟩
  have hstep₀ := hpow_step L₀ hL₀_ge
  have hk_gt : K < k := by
    have hy0 : y ⟨m - m, by omega⟩ ≤ Ymax := hy_le _
    have hL0_K : Ymax + K + c + 10 ≤ L₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL₀_ge))
    have hlt2 : L₀ < 2 ^ L₀ := Nat.lt_two_pow_self
    dsimp only [k]; rw [pow_succ]; omega
  refine ⟨k, hk_gt, fun j => ?_⟩
  obtain ⟨hpos, _, hyeq, hB_j⟩ := hall j.1 (by omega)
  have hidx_eq : (⟨m - m + j.1, by omega⟩ : Fin R) = j := Fin.ext (by dsimp; omega)
  rw [hidx_eq] at hyeq
  refine ⟨hpos, hyeq, ?_⟩
  apply pow2Guard_eq_zero_of_lt ha hpos
  · rw [hyeq]
    have hlog_m := (hall m le_rfl).2.1
    have hlamR : lam^[R] k = a * Nat.log 2 (lam^[m] k) + c := htop
    have hyj : y j ≤ Ymax := hy_le j
    have hY_Lmin : Ymax < Lmin := by
      have : Ymax + K + c + 10 ≤ Lmin :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      omega
    have h1 : Lmin ≤ a * Lmin := Nat.le_mul_of_pos_left Lmin ha
    have h2 : a * Lmin ≤ a * Nat.log 2 (lam^[m] k) := Nat.mul_le_mul_left a hlog_m
    change y j < lam^[R] k
    omega
  · exact hB_j

/-- Evaluation of the squared sum `Gsum` in `buildPairGeneral`. -/
theorem buildPairGeneral_eval_decomp (a c c0 : ℕ) (ha : 0 < a) {m : ℕ}
    (D₀ : MvPolynomial (Fin m) ℤ) (k : ℕ) :
    let R := m + 1
    let Φ := buildNormPoly a c ha D₀
    let dM : Fin R → DiffTerm := fun j => (iterLamB j.1, .const 0)
    let dV : Fin R → DiffTerm := fun j => (.exp2 (iterLamB (j.1 + 1)), .const 0)
    let Fterm := evalNestedDiff Φ dM dV c
    let Gsum := (List.finRange R).foldl
      (fun acc j => acc.add ((pow2Guard a c R j.1).pow 2)) (Fterm.pow 2)
    let lam := lamUniform a c c0
    Gsum.evalZ lam k =
      (Fterm.evalZ lam k) ^ 2 + ∑ j : Fin R, ((pow2Guard a c R j.1).evalZ lam k) ^ 2 := by
  intro R Φ dM dV Fterm Gsum lam
  have hfold : ∀ (acc : DiffTerm) (l : List (Fin R)),
      (l.foldl (fun x j => x.add ((pow2Guard a c R j.1).pow 2)) acc).evalZ lam k =
        acc.evalZ lam k + (l.map (fun j => ((pow2Guard a c R j.1).evalZ lam k) ^ 2)).sum := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldl_cons, ih, DiffTerm.evalZ_add, DiffTerm.evalZ_pow, List.map_cons,
        List.sum_cons]
      ring
  rw [hfold, DiffTerm.evalZ_pow]
  have hfin : (Finset.univ : Finset (Fin R)).toList.Perm (List.finRange R) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange R)]
    intro x; simp
  rw [← (hfin.map _).sum_eq, list_sum_toList]

theorem buildPairGeneral_Fterm_eval (a c c0 : ℕ) (ha : 0 < a) {m : ℕ}
    (D₀ : MvPolynomial (Fin m) ℤ) (k : ℕ)
    (hpos : ∀ j : Fin (m + 1), 1 ≤ (lamUniform a c c0)^[j.1] k) :
    let R := m + 1
    let Φ := buildNormPoly a c ha D₀
    let dM : Fin R → DiffTerm := fun j => (iterLamB j.1, .const 0)
    let dV : Fin R → DiffTerm := fun j => (.exp2 (iterLamB (j.1 + 1)), .const 0)
    let lam := lamUniform a c c0
    let W : Fin R → ℤ := fun j => (2 ^ Nat.log 2 (lam^[j.1] k) : ℤ)
    (evalNestedDiff Φ dM dV c).evalZ lam k =
      ((2 ^ c : ℤ) ^ Φ.totalDegree) *
        MvPolynomial.eval₂ (MvPolynomial.eval (fun j : Fin R => (lam^[j.1] k : ℤ)))
          (fun j => (W j) ^ a) Φ := by
  intro R Φ dM dV lam W
  have hdM : ∀ j : Fin R, (dM j).evalZ lam k = (lam^[j.1] k : ℤ) := by
    intro j; simp [dM, DiffTerm.evalZ, eval]
  have hdV : ∀ j : Fin R, (dV j).evalZ lam k = (2 ^ c : ℤ) * (W j) ^ a := by
    intro j
    have hne : lam^[j.1] k ≠ 0 := Nat.pos_iff_ne_zero.mp (hpos j)
    have hnext : lam^[j.1 + 1] k = a * Nat.log 2 (lam^[j.1] k) + c := by
      rw [Function.iterate_succ_apply']
      simp [lam, lamUniform, hne]
    simp only [dV, DiffTerm.evalZ, eval, eval_iterLamB, hnext, W]
    have hnat : 2 ^ (a * Nat.log 2 (lam^[j.1] k) + c) = 2 ^ c * (2 ^ Nat.log 2 (lam^[j.1] k)) ^ a := by
      rw [← pow_mul, mul_comm (Nat.log 2 _) a, pow_add, mul_comm]
    rw [hnat]; push_cast; ring
  have hev := evalZ_evalNestedDiff lam Φ dM dV c k W a hdV
  simpa only [hdM] using hev

/-- Helper: `‖ζ_a^r‖ = 1` and `‖ζ_a^r - 1‖ ≤ 2`. -/
theorem norm_zeta_pow_sub_one_le (a r : ℕ) : ‖(zeta a) ^ r - 1‖ ≤ 2 := by
  have hz1 : ‖zeta a‖ = 1 := by
    unfold zeta
    have hre : (2 * (Real.pi : ℂ) * Complex.I / (a : ℂ)).re = 0 := by
      rw [div_eq_mul_inv, mul_comm _ ((a : ℂ)⁻¹)]
      have hinv : ((a : ℂ)⁻¹) = (((a : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hinv]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  calc ‖(zeta a) ^ r - 1‖ ≤ ‖(zeta a) ^ r‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num

/-- Composition helper for `MvPolynomial.eval₂`. -/
theorem eval₂_eval₂_eq {σ τ : Type*} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (u : σ → S) (v : τ → T) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ g v (MvPolynomial.eval₂ (MvPolynomial.C.comp f) (fun i => MvPolynomial.C (u i)) p) =
      MvPolynomial.eval₂ (g.comp f) (fun i => g (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ ih₁ ih₂ => simp [MvPolynomial.eval₂_add, ih₁, ih₂]
  | mul_X p i ih => simp [MvPolynomial.eval₂_mul, ih]

theorem eval₂_PMW {R : ℕ} {T : Type*} [CommRing T]
    (φ : MvPolynomial (Fin R) ℤ →+* T) (w : Fin R → T)
    (hφC : ∀ z : ℤ, φ (MvPolynomial.C z) = (z : T))
    (p : MvPolynomial (Fin R) ℤ) :
    MvPolynomial.eval₂ φ w
      (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
        (fun j : Fin R =>
          MvPolynomial.C (MvPolynomial.C 2) * MvPolynomial.X j -
          MvPolynomial.C (MvPolynomial.X j) - 1) p) =
      MvPolynomial.eval₂ (Int.castRingHom T) (fun j => 2 * w j - φ (MvPolynomial.X j) - 1) p := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [MvPolynomial.eval₂_C, RingHom.comp_apply, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C,
      hφC z, eq_intCast]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ih₁, ih₂]
  | mul_X p j ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ih, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one, hφC]
    push_cast; rfl

/-- Backward direction of Theorem 2: `EvLeq` implies no natural-number root of `D₀`. -/
theorem general_a_backward (a c c0 : ℕ) (ha : 0 < a) {m : ℕ}
    (D₀ : MvPolynomial (Fin m) ℤ)
    (hev : EvLeq (lamUniform a c c0) (buildPairGeneral a c ha D₀).1 (buildPairGeneral a c ha D₀).2) :
    ∀ u : Fin m → ℕ, D₀.eval (fun i => (u i : ℤ)) ≠ 0 := by
  set R := m + 1
  set A := schedLcm a R
  set E₀ := max (A + 1) (D₀.totalDegree + 1)
  set lam := lamUniform a c c0
  set Φ := buildNormPoly a c ha D₀
  set dM : Fin R → DiffTerm := fun j => (iterLamB j.1, .const 0)
  set dV : Fin R → DiffTerm := fun j => (.exp2 (iterLamB (j.1 + 1)), .const 0)
  set Fterm := evalNestedDiff Φ dM dV c
  set Gsum := (List.finRange R).foldl
    (fun acc j => acc.add ((pow2Guard a c R j.1).pow 2)) (Fterm.pow 2)
  rcases hev with ⟨K, hK⟩
  intro u hzero
  obtain ⟨k, hk_gt, hk_all⟩ := general_a_downward_witness a c c0 ha D₀ u K
  have hGsum_nn : 0 ≤ Gsum.evalZ lam k := by
    rw [buildPairGeneral_eval_decomp]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hle := hK k hk_gt
  rw [buildPairGeneral, diffToComparison_iff lam Gsum k hGsum_nn] at hle
  apply hle
  rw [buildPairGeneral_eval_decomp]
  have hG0 : ∑ j : Fin R, ((pow2Guard a c R j.1).evalZ lam k) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [(hk_all j).2.2, zero_pow (by norm_num)]
  rw [hG0, add_zero]
  have hpos : ∀ j : Fin R, 1 ≤ lam^[j.1] k := fun j => (hk_all j).1
  rw [buildPairGeneral_Fterm_eval a c c0 ha D₀ k hpos]
  set W : Fin R → ℤ := fun j => (2 ^ Nat.log 2 (lam^[j.1] k) : ℤ)
  set Mv : Fin R → ℤ := fun j => (lam^[j.1] k : ℤ)
  have hnorm_zero :
      MvPolynomial.eval₂ (MvPolynomial.eval Mv) (fun j => (W j) ^ a) Φ = 0 := by
    set P_MW : MvPolynomial (Fin R) (MvPolynomial (Fin R) ℤ) :=
      MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
        (fun j : Fin R =>
          MvPolynomial.C (MvPolynomial.C 2) * MvPolynomial.X j -
          MvPolynomial.C (MvPolynomial.X j) - 1)
        (buildDtilde a c ha D₀)
    have hdvd := normMv_eval_pow_dvd R a ha (MvPolynomial.eval Mv) P_MW W
    have hPMW_eq : MvPolynomial.eval₂ (MvPolynomial.eval Mv) W P_MW =
        MvPolynomial.eval (fun j : Fin R => 2 * W j - Mv j - 1) (buildDtilde a c ha D₀) := by
      dsimp only [P_MW]
      rw [eval₂_PMW (MvPolynomial.eval Mv) W (fun z => by simp)]
      change MvPolynomial.eval₂ (Int.castRingHom ℤ) _ _ = MvPolynomial.eval₂ (RingHom.id ℤ) _ _
      congr 1
      · funext j; simp
    have hPMW_zero : MvPolynomial.eval₂ (MvPolynomial.eval Mv) W P_MW = 0 := by
      rw [hPMW_eq]
      let w : ℕ := ∑ i : Fin m, (u i) ^ (E₀ ^ (i.1 + 1))
      let z : Fin R → ℕ := Fin.cons w u
      have hy_eq : ∀ j : Fin R, 2 * W j - Mv j - 1 = (schedA a j.1 * z j + schedR a c ha j.1 : ℤ) := by
        intro j
        have h1 := (hk_all j).2.1
        have hlt : lam^[j.1] k < 2 * 2 ^ Nat.log 2 (lam^[j.1] k) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (lam^[j.1] k)
          simpa [pow_succ, mul_comm] using this
        have hcast : ((2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k : ℕ) : ℤ) =
            2 * W j - Mv j - 1 := by
          have h2p : 1 ≤ 2 * 2 ^ Nat.log 2 (lam^[j.1] k) := by
            have := Nat.one_le_two_pow (n := Nat.log 2 (lam^[j.1] k)); omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub h2p]
          dsimp only [W, Mv]; push_cast; ring
        rw [← hcast, h1]
        push_cast; rfl
      have hfun : (fun j : Fin R => 2 * W j - Mv j - 1) =
          (fun j : Fin R => (schedA a j.1 * z j + schedR a c ha j.1 : ℤ)) := funext hy_eq
      rw [hfun]
      apply Int.cast_injective (α := ℂ)
      rw [Int.cast_zero]
      have hC := evalC_buildDtilde a c ha D₀ (fun j : Fin R => ((schedA a j.1 * z j + schedR a c ha j.1 : ℕ) : ℂ))
      have hmap : ((MvPolynomial.eval (fun j : Fin R => (schedA a j.1 * z j + schedR a c ha j.1 : ℤ))
          (buildDtilde a c ha D₀) : ℤ) : ℂ) =
          MvPolynomial.eval₂ (Int.castRingHom ℂ)
            (fun j : Fin R => ((schedA a j.1 * z j + schedR a c ha j.1 : ℕ) : ℂ))
            (buildDtilde a c ha D₀) := by
        change Int.castRingHom ℂ (MvPolynomial.eval₂ (RingHom.id ℤ) _ _) = _
        rw [MvPolynomial.hom_eval₂]
        congr 1
      rw [hmap, hC]
      dsimp only
      have hz_eq : ∀ j : Fin R,
          (if j.1 = 0 then ((schedA a j.1 * z j + schedR a c ha j.1 : ℕ) : ℂ)
           else (((schedA a j.1 * z j + schedR a c ha j.1 : ℕ) : ℂ) - (schedR a c ha j.1 : ℂ)) /
             (schedA a j.1 : ℂ)) = (z j : ℂ) := by
        intro j
        split_ifs with hj0
        · have : j = 0 := Fin.ext hj0
          subst this; simp [schedA, schedR]
        · have hAj : (schedA a j.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := schedA_pos a ha j.1; omega)
          push_cast
          field_simp [hAj]
          ring
      simp_rw [hz_eq]
      have hD0_C : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i : Fin m => (z i.succ : ℂ)) D₀ = 0 := by
        have h1 : (fun i : Fin m => (z i.succ : ℂ)) = (fun i : Fin m => ((u i : ℤ) : ℂ)) := by
          funext i; simp [z]
        rw [h1]
        have h2 : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i : Fin m => ((u i : ℤ) : ℂ)) D₀ =
            ((D₀.eval (fun i => (u i : ℤ)) : ℤ) : ℂ) := by
          symm
          change Int.castRingHom ℂ (MvPolynomial.eval₂ (RingHom.id ℤ) _ _) = _
          rw [MvPolynomial.hom_eval₂]
          rfl
        rw [h2, hzero, Int.cast_zero]
      have hW_C : (z 0 : ℂ) - ∑ i : Fin m, (z i.succ : ℂ) ^ (E₀ ^ (i.1 + 1)) = 0 := by
        simp only [z, Fin.cons_zero, Fin.cons_succ, w]
        push_cast; ring
      rw [hD0_C, hW_C]; ring
    rw [hPMW_zero] at hdvd
    exact zero_dvd_iff.mp hdvd
  rw [hnorm_zero, mul_zero, zero_pow (by norm_num)]

/-- Helper arithmetic step for `general_a_forward` (keeps heartbeat usage tiny). -/
theorem general_a_spurious_arith
    {C₀ m_r a_r c_r δ A_r M_bd z_norm : ℝ} {E_m C_nat L₀ : ℕ}
    (hδ : 0 < δ) (hA : 0 < A_r) (hL1 : (1 : ℝ) ≤ (L₀ : ℝ)) (hEm_pos : 1 ≤ E_m)
    (hC_nat : (A_r / (2 * δ)) * (((C₀ + m_r + 2) * (6 * (a_r + c_r + 2)) ^ E_m) + a_r + c_r + 2) + 2 < (C_nat : ℝ))
    (hpow_big : ((C_nat + 1 : ℕ) : ℝ) * (L₀ : ℝ) ^ E_m < (2 : ℝ) ^ L₀)
    (hM_bd : M_bd = 6 * (a_r + c_r + 2) * (L₀ : ℝ))
    (hz_low : (2 * δ / A_r) * (2 : ℝ) ^ L₀ - (a_r * (L₀ : ℝ) + c_r + 1) ≤ z_norm)
    (ha_nn : 0 ≤ a_r) (hc_nn : 0 ≤ c_r) :
    (C₀ + m_r + 2) * M_bd ^ E_m < z_norm := by
  set B₁ : ℝ := (C₀ + m_r + 2) * (6 * (a_r + c_r + 2)) ^ E_m
  set B₂ : ℝ := a_r + c_r + 2
  have h2dA : 0 < 2 * δ / A_r := by positivity
  have hmul : (2 * δ / A_r) * (A_r / (2 * δ)) = 1 := by
    have h1 : A_r ≠ 0 := ne_of_gt hA
    have h2 : 2 * δ ≠ 0 := by positivity
    field_simp [h1, h2]
  have hC1 : (A_r / (2 * δ)) * (B₁ + B₂) + 2 < ((C_nat + 1 : ℕ) : ℝ) := by
    have : (C_nat : ℝ) < ((C_nat + 1 : ℕ) : ℝ) := by push_cast; linarith
    dsimp only [B₁, B₂]; linarith
  have hC2 := mul_lt_mul_of_pos_left hC1 h2dA
  have hC3 : (2 * δ / A_r) * ((A_r / (2 * δ)) * (B₁ + B₂) + 2) = B₁ + B₂ + 2 * (2 * δ / A_r) := by
    rw [mul_add, ← mul_assoc, hmul, one_mul]; ring
  rw [hC3] at hC2
  have hB : B₁ + B₂ < (2 * δ / A_r) * ((C_nat + 1 : ℕ) : ℝ) := by linarith
  have hLpow_pos : 0 < (L₀ : ℝ) ^ E_m := by positivity
  have hstep1 : (B₁ + B₂) * (L₀ : ℝ) ^ E_m < (2 * δ / A_r) * ((C_nat + 1 : ℕ) : ℝ) * (L₀ : ℝ) ^ E_m :=
    mul_lt_mul_of_pos_right hB hLpow_pos
  have hstep2 : (2 * δ / A_r) * (((C_nat + 1 : ℕ) : ℝ) * (L₀ : ℝ) ^ E_m) < (2 * δ / A_r) * (2 : ℝ) ^ L₀ :=
    mul_lt_mul_of_pos_left hpow_big h2dA
  have hLpow_ge : (L₀ : ℝ) ≤ (L₀ : ℝ) ^ E_m := le_self_pow₀ hL1 (by omega)
  have hlin : a_r * (L₀ : ℝ) + c_r + 1 ≤ B₂ * (L₀ : ℝ) ^ E_m := by
    dsimp only [B₂]; nlinarith
  have hMpow : (C₀ + m_r + 2) * M_bd ^ E_m = B₁ * (L₀ : ℝ) ^ E_m := by
    rw [hM_bd, mul_pow]; dsimp only [B₁]; ring
  rw [hMpow]
  linarith

set_option maxHeartbeats 600000 in
/-- Forward direction of Theorem 2: no natural-number root of `D₀` implies `EvLeq`. -/
theorem general_a_forward (a c c0 : ℕ) (ha : 0 < a) {m : ℕ}
    (D₀ : MvPolynomial (Fin m) ℤ)
    (hno : ∀ u : Fin m → ℕ, D₀.eval (fun i => (u i : ℤ)) ≠ 0) :
    EvLeq (lamUniform a c c0) (buildPairGeneral a c ha D₀).1 (buildPairGeneral a c ha D₀).2 := by
  set R := m + 1
  set A := schedLcm a R
  set E₀ := max (A + 1) (D₀.totalDegree + 1)
  set lam := lamUniform a c c0
  set Φ := buildNormPoly a c ha D₀
  set dM : Fin R → DiffTerm := fun j => (iterLamB j.1, .const 0)
  set dV : Fin R → DiffTerm := fun j => (.exp2 (iterLamB (j.1 + 1)), .const 0)
  set Fterm := evalNestedDiff Φ dM dV c
  set Gsum := (List.finRange R).foldl
    (fun acc j => acc.add ((pow2Guard a c R j.1).pow 2)) (Fterm.pow 2)
  have hA_spec := schedLcm_pos_and_dvd a R ha
  have hA_pos : 1 ≤ A := hA_spec.1
  have hE₀_ge2 : 2 ≤ E₀ := by omega
  have hE₀_deg : D₀.totalDegree + 1 ≤ E₀ := le_max_right _ _
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := exists_zeta_gap a ha
  obtain ⟨N_dec, hN_dec⟩ := lamUniform_eventually_le_self a c c0
  set C₀ : ℝ := ∑ e ∈ D₀.support, ((D₀.coeff e).natAbs : ℝ)
  obtain ⟨C_nat, hC_nat⟩ := exists_nat_gt
    (((A : ℝ) / (2 * δ)) * (((C₀ + (m : ℝ) + 2) * (6 * ((a : ℝ) + (c : ℝ) + 2)) ^ (E₀ ^ m)) +
      (a : ℝ) + (c : ℝ) + 2) + 2)
  obtain ⟨L_big, hL_big⟩ := exists_poly_lt_two_pow (C_nat + 1) (E₀ ^ m)
  have hK_all_ex : ∀ n U : ℕ, ∃ K : ℕ, ∀ k > K, ∀ j ≤ n, U ≤ lam^[j] k := by
    intro n U
    induction n with
    | zero =>
      obtain ⟨K₀, hK₀⟩ := lamUniform_unbdd a c c0 ha 0 U
      exact ⟨K₀, fun k hk j hj => by
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0; exact hK₀ k hk⟩
    | succ n ih =>
      obtain ⟨K₁, hK₁⟩ := ih
      obtain ⟨K₂, hK₂⟩ := lamUniform_unbdd a c c0 ha (n + 1) U
      refine ⟨max K₁ K₂, fun k hk j hj => ?_⟩
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hK₂ k (lt_of_le_of_lt (le_max_right _ _) hk)
      · exact hK₁ k (lt_of_le_of_lt (le_max_left _ _) hk) j (by omega)
  set U_min := max (max N_dec (2 ^ (max L_big 4))) 4
  obtain ⟨K_all, hK_all⟩ := hK_all_ex R U_min
  refine ⟨K_all, fun k hk => ?_⟩
  have hGsum_nn : 0 ≤ Gsum.evalZ lam k := by
    rw [buildPairGeneral_eval_decomp]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [buildPairGeneral, diffToComparison_iff lam Gsum k hGsum_nn, buildPairGeneral_eval_decomp]
  have hge_U : ∀ j ≤ R, U_min ≤ lam^[j] k := hK_all k hk
  have hpos : ∀ j : Fin R, 1 ≤ lam^[j.1] k := fun j => by
    have := hge_U j.1 (le_of_lt j.2); omega
  have hdec_step : ∀ j < R, lam^[j + 1] k ≤ lam^[j] k := by
    intro j hj
    rw [Function.iterate_succ_apply']
    apply hN_dec
    have := hge_U j (le_of_lt hj); omega
  have hdec : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ R → lam^[j₂] k ≤ lam^[j₁] k := by
    intro j₁ j₂ hle hR
    induction hle with
    | refl => exact le_rfl
    | @step j₂ _ ih => exact le_trans (hdec_step j₂ (by omega)) (ih (by omega))
  by_cases hbad : ∃ j : Fin R,
      lam^[R] k ≤ 2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k
  · rcases hbad with ⟨j₀, hj₀⟩
    have hGge : (a : ℤ) ≤ (pow2Guard a c R j₀.1).evalZ lam k :=
      pow2Guard_ge_of_ge ha (hpos j₀) hj₀
    have hGsq : (1 : ℤ) ≤ ((pow2Guard a c R j₀.1).evalZ lam k) ^ 2 := by nlinarith
    have hsum_ge : ((pow2Guard a c R j₀.1).evalZ lam k) ^ 2 ≤
        ∑ j : Fin R, ((pow2Guard a c R j.1).evalZ lam k) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin R => ((pow2Guard a c R j.1).evalZ lam k) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
    have hF_nn : (0 : ℤ) ≤ (Fterm.evalZ lam k) ^ 2 := sq_nonneg _
    have hpos_sum : (1 : ℤ) ≤ (Fterm.evalZ lam k) ^ 2 + ∑ j : Fin R, ((pow2Guard a c R j.1).evalZ lam k) ^ 2 := by
      linarith
    linarith
  · push Not at hbad
    suffices hF_ne : Fterm.evalZ lam k ≠ 0 by
      have hF_pos : (0 : ℤ) < (Fterm.evalZ lam k) ^ 2 := sq_pos_of_ne_zero hF_ne
      have hG_nn : (0 : ℤ) ≤ ∑ j : Fin R, ((pow2Guard a c R j.1).evalZ lam k) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      linarith
    rw [buildPairGeneral_Fterm_eval a c c0 ha D₀ k hpos]
    apply mul_ne_zero (pow_ne_zero _ (by positivity))
    set W : Fin R → ℤ := fun j => (2 ^ Nat.log 2 (lam^[j.1] k) : ℤ)
    set Mv : Fin R → ℤ := fun j => (lam^[j.1] k : ℤ)
    intro hΦ0
    have hΦ0C : ((MvPolynomial.eval₂ (MvPolynomial.eval Mv) (fun j => (W j) ^ a) Φ : ℤ) : ℂ) = 0 := by
      rw [hΦ0, Int.cast_zero]
    set P_MW : MvPolynomial (Fin R) (MvPolynomial (Fin R) ℤ) :=
      MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
        (fun j : Fin R =>
          MvPolynomial.C (MvPolynomial.C 2) * MvPolynomial.X j -
          MvPolynomial.C (MvPolynomial.X j) - 1)
        (buildDtilde a c ha D₀)
    have hcastΦ :
        ((MvPolynomial.eval₂ (MvPolynomial.eval Mv) (fun j => (W j) ^ a) Φ : ℤ) : ℂ) =
        MvPolynomial.eval₂ ((Int.castRingHom ℂ).comp (MvPolynomial.eval Mv))
          (fun j => ((W j : ℂ)) ^ a) Φ := by
      change Int.castRingHom ℂ _ = _
      rw [MvPolynomial.hom_eval₂]
      congr 1; funext j; simp
    rw [hcastΦ] at hΦ0C
    have hprod := normMv_complex_prod R a ha
      ((Int.castRingHom ℂ).comp (MvPolynomial.eval Mv)) P_MW (fun j => (W j : ℂ))
    change MvPolynomial.eval₂ ((Int.castRingHom ℂ).comp (MvPolynomial.eval Mv))
      (fun j => ((W j : ℂ)) ^ a) (normMv R a P_MW) = 0 at hΦ0C
    rw [hprod, Finset.prod_eq_zero_iff] at hΦ0C
    rcases hΦ0C with ⟨ε, _, hε_zero⟩
    have hPMW_C :
        MvPolynomial.eval₂ ((Int.castRingHom ℂ).comp (MvPolynomial.eval Mv))
          (fun j => (zeta a) ^ (ε j).1 * (W j : ℂ)) P_MW =
        MvPolynomial.eval₂ (Int.castRingHom ℂ)
          (fun j => 2 * ((zeta a) ^ (ε j).1 * (W j : ℂ)) - (Mv j : ℂ) - 1)
          (buildDtilde a c ha D₀) := by
      dsimp only [P_MW]
      rw [eval₂_PMW ((Int.castRingHom ℂ).comp (MvPolynomial.eval Mv))
        (fun j => (zeta a) ^ (ε j).1 * (W j : ℂ)) (fun z => by simp)]
      congr 1; funext j; simp
    rw [hPMW_C] at hε_zero
    by_cases hε0 : ∀ j : Fin R, (ε j).1 = 0
    · let yk : Fin R → ℕ := fun j => 2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k
      have hyC : ∀ j : Fin R,
          2 * ((zeta a) ^ (ε j).1 * (W j : ℂ)) - (Mv j : ℂ) - 1 = ((yk j : ℤ) : ℂ) := by
        intro j
        rw [hε0 j, pow_zero, one_mul]
        have hlt : lam^[j.1] k < 2 * 2 ^ Nat.log 2 (lam^[j.1] k) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (lam^[j.1] k)
          simpa [pow_succ, mul_comm] using this
        have hZ : ((yk j : ℕ) : ℤ) = 2 * W j - Mv j - 1 := by
          have h2p : 1 ≤ 2 * 2 ^ Nat.log 2 (lam^[j.1] k) := by
            have := Nat.one_le_two_pow (n := Nat.log 2 (lam^[j.1] k)); omega
          dsimp only [yk]
          rw [Nat.cast_sub (by omega), Nat.cast_sub h2p]
          dsimp only [W, Mv]; push_cast; ring
        rw [hZ]; push_cast; ring
      have hfun : (fun j : Fin R => 2 * ((zeta a) ^ (ε j).1 * (W j : ℂ)) - (Mv j : ℂ) - 1) =
          (fun j : Fin R => ((yk j : ℤ) : ℂ)) := funext hyC
      rw [hfun] at hε_zero
      have hZ0 : MvPolynomial.eval (fun j => (yk j : ℤ)) (buildDtilde a c ha D₀) = 0 := by
        apply Int.cast_injective (α := ℂ)
        rw [Int.cast_zero, ← hε_zero]
        change Int.castRingHom ℂ (MvPolynomial.eval₂ (RingHom.id ℤ) _ _) = _
        rw [MvPolynomial.hom_eval₂]
        rfl
      obtain ⟨u, hu⟩ := buildDtilde_eq_zero_imp_root a c ha D₀ yk hZ0
      exact hno u hu
    · push Not at hε0
      let nz : Finset (Fin R) := Finset.univ.filter (fun j => (ε j).1 ≠ 0)
      have hnz_ne : nz.Nonempty := by
        rcases hε0 with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let j₀ : Fin R := nz.min' hnz_ne
      have hj₀_ne : (ε j₀).1 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem nz hnz_ne)).2
      have hj₀_min : ∀ j : Fin R, j < j₀ → (ε j).1 = 0 := by
        intro j hj
        by_contra hne
        have hmem : j ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        exact absurd (Finset.min'_le nz j hmem) (not_le.mpr hj)
      rw [evalC_buildDtilde] at hε_zero
      dsimp only at hε_zero
      have hA_ne : (A : ℂ) ^ (2 * E₀ ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      have hD0_zero := (mul_eq_zero.mp hε_zero).resolve_left hA_ne
      set yε : Fin R → ℂ := fun j => 2 * ((zeta a) ^ (ε j).1 * (W j : ℂ)) - (Mv j : ℂ) - 1
      set zε : Fin R → ℂ := fun j =>
        if j.1 = 0 then yε j
        else (yε j - (schedR a c ha j.1 : ℂ)) / (schedA a j.1 : ℂ)
      set L₀ := Nat.log 2 (lam^[j₀.1] k)
      have hL₀_ge : max L_big 4 ≤ L₀ := by
        have hne : lam^[j₀.1] k ≠ 0 := by have := hpos j₀; omega
        rw [Nat.le_log_iff_pow_le (by norm_num) hne]
        have := hge_U j₀.1 (le_of_lt j₀.2); omega
      have hM_j0_next : lam^[j₀.1 + 1] k = a * L₀ + c := by
        rw [Function.iterate_succ_apply']
        have hne : lam^[j₀.1] k ≠ 0 := by have := hpos j₀; omega
        simp [lam, lamUniform, hne, L₀]
      set M_bd : ℝ := 6 * ((a : ℝ) + (c : ℝ) + 2) * (L₀ : ℝ)
      have hL₀_ge4 : 4 ≤ L₀ := le_trans (le_max_right _ _) hL₀_ge
      have hL₀_ge1 : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ L₀)
      have hM_ge1 : 1 ≤ M_bd := by dsimp only [M_bd]; nlinarith
      have hB_le : lam^[R] k ≤ a * L₀ + c := by
        rw [← hM_j0_next]; exact hdec (j₀.1 + 1) R (by omega) le_rfl
      have hz_le_y : ∀ j : Fin R, ‖zε j‖ ≤ ‖yε j‖ + 1 := by
        intro j
        dsimp only [zε]
        split_ifs with hj
        · linarith
        · rw [norm_div, Complex.norm_natCast]
          have hAj_ge1 : (1 : ℝ) ≤ (schedA a j.1 : ℝ) := by exact_mod_cast schedA_pos a ha j.1
          have hr_lt : (schedR a c ha j.1 : ℝ) ≤ (schedA a j.1 : ℝ) := by
            exact_mod_cast le_of_lt (schedR_lt a c ha j.1)
          have htri : ‖yε j - (schedR a c ha j.1 : ℂ)‖ ≤ ‖yε j‖ + (schedR a c ha j.1 : ℝ) := by
            calc ‖yε j - (schedR a c ha j.1 : ℂ)‖
                ≤ ‖yε j‖ + ‖(schedR a c ha j.1 : ℂ)‖ := norm_sub_le _ _
              _ = ‖yε j‖ + (schedR a c ha j.1 : ℝ) := by rw [Complex.norm_natCast]
          rw [div_le_iff₀ (by linarith)]
          nlinarith [norm_nonneg (yε j)]
      have hother : ∀ j : Fin R, j ≠ j₀ → ‖zε j‖ ≤ M_bd := by
        intro j hjne
        have hyj_lt : 2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k < lam^[R] k := hbad j
        have hlt_Mj : lam^[j.1] k < 2 * 2 ^ Nat.log 2 (lam^[j.1] k) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (lam^[j.1] k)
          simpa [pow_succ, mul_comm] using this
        have hyj_diff : (2 * (W j : ℂ) - (Mv j : ℂ) - 1) =
            ((2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k : ℕ) : ℂ) := by
          have h2p : 1 ≤ 2 * 2 ^ Nat.log 2 (lam^[j.1] k) := by
            have := Nat.one_le_two_pow (n := Nat.log 2 (lam^[j.1] k)); omega
          have hZ : ((2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k : ℕ) : ℤ) =
              2 * W j - Mv j - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub h2p]
            dsimp only [W, Mv]; push_cast; ring
          rw [← Int.cast_natCast, hZ]; push_cast; ring
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have h0 := hj₀_min j hlt
          have hy_eq : yε j = ((2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k : ℕ) : ℂ) := by
            dsimp only [yε]; rw [h0, pow_zero, one_mul]; exact hyj_diff
          have hynorm : ‖yε j‖ ≤ (a : ℝ) * (L₀ : ℝ) + (c : ℝ) := by
            rw [hy_eq, Complex.norm_natCast]
            exact_mod_cast le_trans (le_of_lt hyj_lt) hB_le
          have := hz_le_y j; dsimp only [M_bd]; nlinarith
        · have hWj_le : 2 ^ Nat.log 2 (lam^[j.1] k) ≤ a * L₀ + c := by
            have hne : lam^[j.1] k ≠ 0 := by have := hpos j; omega
            have h1 : 2 ^ Nat.log 2 (lam^[j.1] k) ≤ lam^[j.1] k := Nat.pow_log_le_self 2 hne
            have h2 : lam^[j.1] k ≤ lam^[j₀.1 + 1] k := hdec (j₀.1 + 1) j.1 (by omega) (le_of_lt j.2)
            rw [hM_j0_next] at h2
            exact le_trans h1 h2
          have hy_split : yε j = 2 * ((zeta a) ^ (ε j).1 - 1) * (W j : ℂ) +
              ((2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k : ℕ) : ℂ) := by
            rw [← hyj_diff]; dsimp only [yε]; ring
          have hW_norm : ‖(W j : ℂ)‖ ≤ (a : ℝ) * (L₀ : ℝ) + (c : ℝ) := by
            have hW_nat : (W j : ℂ) = ((2 ^ Nat.log 2 (lam^[j.1] k) : ℕ) : ℂ) := by
              dsimp only [W]; push_cast; rfl
            rw [hW_nat, Complex.norm_natCast]; exact_mod_cast hWj_le
          have hy_norm : ‖yε j‖ ≤ 5 * ((a : ℝ) * (L₀ : ℝ) + (c : ℝ)) := by
            rw [hy_split]
            have h1 : ‖2 * ((zeta a) ^ (ε j).1 - 1) * (W j : ℂ)‖ ≤
                4 * ((a : ℝ) * (L₀ : ℝ) + (c : ℝ)) := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat]
              exact mul_le_mul (by linarith [norm_zeta_pow_sub_one_le a (ε j).1]) hW_norm
                (norm_nonneg _) (by norm_num)
            have h2 : ‖((2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k : ℕ) : ℂ)‖ ≤
                (a : ℝ) * (L₀ : ℝ) + (c : ℝ) := by
              rw [Complex.norm_natCast]; exact_mod_cast le_trans (le_of_lt hyj_lt) hB_le
            have h3 := norm_add_le (2 * ((zeta a) ^ (ε j).1 - 1) * (W j : ℂ))
              ((2 * 2 ^ Nat.log 2 (lam^[j.1] k) - 1 - lam^[j.1] k : ℕ) : ℂ)
            linarith
          have := hz_le_y j; dsimp only [M_bd]; nlinarith
      have hbig : (C₀ + (m : ℝ) + 2) * M_bd ^ (E₀ ^ m) < ‖zε j₀‖ := by
        have hyj_lt : 2 * 2 ^ L₀ - 1 - lam^[j₀.1] k < lam^[R] k := hbad j₀
        have hlt_Mj : lam^[j₀.1] k < 2 * 2 ^ L₀ := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (lam^[j₀.1] k)
          simpa [L₀, pow_succ, mul_comm] using this
        have hyj_diff : (2 * (W j₀ : ℂ) - (Mv j₀ : ℂ) - 1) =
            ((2 * 2 ^ L₀ - 1 - lam^[j₀.1] k : ℕ) : ℂ) := by
          have h2p : 1 ≤ 2 * 2 ^ L₀ := by
            have := Nat.one_le_two_pow (n := L₀); omega
          have hZ : ((2 * 2 ^ L₀ - 1 - lam^[j₀.1] k : ℕ) : ℤ) =
              2 * W j₀ - Mv j₀ - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub h2p]
            dsimp only [W, Mv, L₀]; push_cast; ring
          rw [← Int.cast_natCast, hZ]; push_cast; ring
        have hy_split : yε j₀ = 2 * ((zeta a) ^ (ε j₀).1 - 1) * (W j₀ : ℂ) +
            ((2 * 2 ^ L₀ - 1 - lam^[j₀.1] k : ℕ) : ℂ) := by
          rw [← hyj_diff]; dsimp only [yε]; ring
        have hW_norm : ‖(W j₀ : ℂ)‖ = (2 : ℝ) ^ L₀ := by
          have hW_nat : (W j₀ : ℂ) = ((2 ^ L₀ : ℕ) : ℂ) := by
            dsimp only [W, L₀]; push_cast; rfl
          rw [hW_nat, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat]
        have hy_low : 2 * δ * (2 : ℝ) ^ L₀ - ((a : ℝ) * (L₀ : ℝ) + (c : ℝ)) ≤ ‖yε j₀‖ := by
          rw [hy_split]
          have htri := norm_sub_norm_le (2 * ((zeta a) ^ (ε j₀).1 - 1) * (W j₀ : ℂ))
            (-((2 * 2 ^ L₀ - 1 - lam^[j₀.1] k : ℕ) : ℂ))
          rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, hW_norm,
            Complex.norm_natCast] at htri
          have h1 : 2 * δ * (2 : ℝ) ^ L₀ ≤ 2 * ‖(zeta a) ^ (ε j₀).1 - 1‖ * (2 : ℝ) ^ L₀ := by
            have := hδ_gap (ε j₀) hj₀_ne
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ L₀ := by positivity
            nlinarith
          have h2 : ((2 * 2 ^ L₀ - 1 - lam^[j₀.1] k : ℕ) : ℝ) ≤ (a : ℝ) * (L₀ : ℝ) + (c : ℝ) := by
            exact_mod_cast le_trans (le_of_lt hyj_lt) hB_le
          linarith
        have hz_low : (2 * δ / (A : ℝ)) * (2 : ℝ) ^ L₀ - ((a : ℝ) * (L₀ : ℝ) + (c : ℝ) + 1) ≤ ‖zε j₀‖ := by
          have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
          have hAj_le_A : (schedA a j₀.1 : ℝ) ≤ (A : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (by omega) (hA_spec.2 j₀.1 j₀.2)
          have hAj_pos : (0 : ℝ) < (schedA a j₀.1 : ℝ) := by exact_mod_cast schedA_pos a ha j₀.1
          have hAj_ge1 : (1 : ℝ) ≤ (schedA a j₀.1 : ℝ) := by exact_mod_cast schedA_pos a ha j₀.1
          dsimp only [zε]
          split_ifs with hj
          · have hdiv_le : 2 * δ / (A : ℝ) ≤ 2 * δ := div_le_self (by positivity) hA_ge1
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ L₀ := by positivity
            nlinarith
          · rw [norm_div, Complex.norm_natCast, le_div_iff₀ hAj_pos]
            have hr_lt : (schedR a c ha j₀.1 : ℝ) ≤ (schedA a j₀.1 : ℝ) := by
              exact_mod_cast le_of_lt (schedR_lt a c ha j₀.1)
            have htri : ‖yε j₀‖ - (schedR a c ha j₀.1 : ℝ) ≤ ‖yε j₀ - (schedR a c ha j₀.1 : ℂ)‖ := by
              have := norm_sub_norm_le (yε j₀) (schedR a c ha j₀.1 : ℂ)
              rwa [Complex.norm_natCast] at this
            have hdiv_mul : (2 * δ / (A : ℝ)) * (2 : ℝ) ^ L₀ * (schedA a j₀.1 : ℝ) ≤
                2 * δ * (2 : ℝ) ^ L₀ := by
              have : (2 * δ / (A : ℝ)) * (schedA a j₀.1 : ℝ) ≤ 2 * δ := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
              have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ L₀ := by positivity
              nlinarith
            have hlin_mul : (a : ℝ) * (L₀ : ℝ) + (c : ℝ) ≤
                ((a : ℝ) * (L₀ : ℝ) + (c : ℝ)) * (schedA a j₀.1 : ℝ) :=
              le_mul_of_one_le_right (by positivity) hAj_ge1
            nlinarith
        have hpow_big : ((C_nat + 1 : ℕ) : ℝ) * (L₀ : ℝ) ^ (E₀ ^ m) < (2 : ℝ) ^ L₀ := by
          exact_mod_cast hL_big L₀ (le_trans (le_max_left _ _) hL₀_ge)
        exact general_a_spurious_arith hδ_pos (by exact_mod_cast hA_pos) hL₀_ge1
          (Nat.one_le_pow _ _ (by omega)) hC_nat hpow_big rfl hz_low
          (Nat.cast_nonneg a) (Nat.cast_nonneg c)
      exact monic_pure_power_nonvanishing D₀ E₀ hE₀_ge2 hE₀_deg zε j₀ M_bd hM_ge1 hother hbig hD0_zero

/-- **Theorem 2 (General Uniform-Cost Disproof, ALL `a ≥ 1, c ≥ 0`, Height 1, `λ`-Depth `m + 2`).** -/
theorem general_a_reduction_iff (a c c0 : ℕ) (ha : 0 < a) {m : ℕ}
    (D₀ : MvPolynomial (Fin m) ℤ) :
    (∀ u : Fin m → ℕ, D₀.eval (fun i => (u i : ℤ)) ≠ 0) ↔
      EvLeq (lamUniform a c c0) (buildPairGeneral a c ha D₀).1 (buildPairGeneral a c ha D₀).2 :=
  ⟨general_a_forward a c c0 ha D₀, general_a_backward a c c0 ha D₀⟩

/-! ## Section 4: Theorem 3 — Strict Asymptotic Dominance (`t₁ ≺ t₂`) at Exponential Height 2 -/

/-- Height-2 amplification lift: given `(Q + 1, P)` from a height-1 reduction and any
    unbounded term `g`, sets `T₁ = g · 2^(g · Q)` and `T₂ = 2^(g · P)`. -/
def strictDomLift (g Q P : BTerm) : BTerm × BTerm :=
  (.mul g (.exp2 (.mul g Q)), .exp2 (.mul g P))

theorem strictDomLift_expHeight (g Q P : BTerm)
    (hg : expHeight g ≤ 1) (hQ : expHeight Q ≤ 1) (hP : expHeight P ≤ 1) :
    expHeight (strictDomLift g Q P).1 ≤ 2 ∧ expHeight (strictDomLift g Q P).2 ≤ 2 := by
  simp only [strictDomLift, expHeight_mul, expHeight_exp2]
  omega

/-- **Theorem 3 (Strict Asymptotic Dominance Amplification):**
    Suppose `P(k) ≥ Q(k)` for all `k > K₀`, and `g(k) → ∞` (i.e. `∀ B, ∃ K, ∀ k > K, B ≤ g(k)`).
    1. If `Q + 1 ≤* P` (i.e. `P(k) - Q(k) ≥ 1` eventually), then `T₁ ≺ T₂` (`StrictDom`).
    2. If `P(k) = Q(k)` infinitely often, then `T₁(k) > T₂(k)` infinitely often (so `¬ EvLeq T₁ T₂`). -/
theorem strict_dom_amplification (lamFn : ℕ → ℕ) (g Q P : BTerm)
    (hg_unbdd : ∀ B : ℕ, ∃ K : ℕ, ∀ k > K, B ≤ eval lamFn g k) :
    (EvLeq lamFn (.add Q (.const 1)) P →
      StrictDom lamFn (strictDomLift g Q P).1 (strictDomLift g Q P).2) ∧
    ((∀ K : ℕ, ∃ k > K, eval lamFn P k = eval lamFn Q k) →
      ¬ EvLeq lamFn (strictDomLift g Q P).1 (strictDomLift g Q P).2) := by
  constructor
  · intro ⟨K₁, hK₁⟩ C
    -- Choose `B` so large that `C * B ≤ 2^B` (e.g. `B = C + 4`, wait: `n < 2^n`, take `B = 2 * C + 4`!).
    -- Even simpler: for any `B ≥ 1`, `C * B ≤ 2^(C + B)`? We need `C * g ≤ 2^g`!
    -- Since `x^2 ≤ 2^x` for `x ≥ 4`, taking `B = max C 4` gives `C * g ≤ g * g ≤ 2^g`!
    have hsq_le_pow : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h4 : 4 ≤ n
        · have hih := ih h4
          rw [pow_succ]
          nlinarith
        · have : n = 3 := by omega
          subst this; norm_num
    obtain ⟨K₂, hK₂⟩ := hg_unbdd (max C 4)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have h1 : eval lamFn Q k + 1 ≤ eval lamFn P k := by
      simpa [eval] using hK₁ k (lt_of_le_of_lt (le_max_left _ _) hk)
    have h2 : max C 4 ≤ eval lamFn g k := hK₂ k (lt_of_le_of_lt (le_max_right _ _) hk)
    have hgC : C ≤ eval lamFn g k := le_trans (le_max_left _ _) h2
    have hg4 : 4 ≤ eval lamFn g k := le_trans (le_max_right _ _) h2
    have hCg : C * eval lamFn g k ≤ 2 ^ (eval lamFn g k) :=
      le_trans (Nat.mul_le_mul_right _ hgC) (hsq_le_pow _ hg4)
    simp only [strictDomLift, eval]
    have hexp : eval lamFn g k * eval lamFn Q k + eval lamFn g k ≤ eval lamFn g k * eval lamFn P k := by
      calc eval lamFn g k * eval lamFn Q k + eval lamFn g k
          = eval lamFn g k * (eval lamFn Q k + 1) := by ring
        _ ≤ eval lamFn g k * eval lamFn P k := Nat.mul_le_mul_left _ h1
    calc C * (eval lamFn g k * 2 ^ (eval lamFn g k * eval lamFn Q k))
        = (C * eval lamFn g k) * 2 ^ (eval lamFn g k * eval lamFn Q k) := by ring
      _ ≤ 2 ^ (eval lamFn g k) * 2 ^ (eval lamFn g k * eval lamFn Q k) :=
          Nat.mul_le_mul_right _ hCg
      _ = 2 ^ (eval lamFn g k * eval lamFn Q k + eval lamFn g k) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (eval lamFn g k * eval lamFn P k) := Nat.pow_le_pow_right (by norm_num) hexp
  · intro hinf ⟨K₁, hK₁⟩
    obtain ⟨K₂, hK₂⟩ := hg_unbdd 2
    obtain ⟨k, hk, heq⟩ := hinf (max K₁ K₂)
    have hle := hK₁ k (lt_of_le_of_lt (le_max_left _ _) hk)
    have hg2 : 2 ≤ eval lamFn g k := hK₂ k (lt_of_le_of_lt (le_max_right _ _) hk)
    simp only [strictDomLift, eval, heq] at hle
    have hpos : 0 < 2 ^ (eval lamFn g k * eval lamFn Q k) := by positivity
    nlinarith

/-! ## Section 5: Theorem 4 — Unequal-Cost Enderton Constructors (`b > a`) -/

/-- Binary popcount `s₂(n)` (number of `1`-bits in binary representation of `n`). -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

theorem popcount_zero : popcount 0 = 0 := by rw [popcount]

theorem popcount_eq (n : ℕ) (hn : 0 < n) :
    popcount n = n % 2 + popcount (n / 2) := by
  cases n with
  | zero => omega
  | succ m => rw [popcount]

theorem popcount_two_mul (n : ℕ) : popcount (2 * n) = popcount n := by
  cases n with
  | zero => rw [popcount]
  | succ m =>
    rw [popcount_eq (2 * (m + 1)) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

theorem popcount_two_mul_add_one (n : ℕ) : popcount (2 * n + 1) = popcount n + 1 := by
  rw [popcount_eq (2 * n + 1) (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2]; ring

theorem popcount_two_pow (m : ℕ) : popcount (2 ^ m) = 1 := by
  induction m with
  | zero => rw [pow_zero, popcount_eq 1 (by omega), popcount_zero]
  | succ m ih =>
    rw [pow_succ', popcount_two_mul, ih]

theorem popcount_two_pow_sub_one (m : ℕ) : popcount (2 ^ m - 1) = m := by
  induction m with
  | zero => simp [popcount]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ']; omega
    rw [h1, popcount_two_mul_add_one, ih]

/-- Disjoint bit-block additivity: if `b < 2^k`, then `popcount (2^k * a + b) = popcount a + popcount b`. -/
theorem popcount_two_pow_mul_add (k a b : ℕ) (hb : b < 2 ^ k) :
    popcount (2 ^ k * a + b) = popcount a + popcount b := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp [popcount_zero]
  | succ k ih =>
    have hdiv : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
    have hsplit : 2 ^ (k + 1) * a + b = 2 * (2 ^ k * a + b / 2) + b % 2 := by
      rw [pow_succ', mul_assoc]; omega
    rw [hsplit]
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · rw [h0, add_zero, popcount_two_mul, ih (b / 2) hdiv]
      cases b with
      | zero => simp [popcount_zero]
      | succ b' =>
        rw [popcount_eq (b' + 1) (by omega), h0, zero_add]
    · rw [h1, popcount_two_mul_add_one, ih (b / 2) hdiv]
      have hb_pos : 0 < b := by omega
      rw [popcount_eq b hb_pos, h1]; ring

/-- Unequal-cost Enderton numeral length: `λ(n) = a * ⌊log₂ n⌋ + Δ * s₂(n) + c₀` for `n ≥ 1`. -/
def lamUnequal (a delta c0 : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then c0 else a * Nat.log 2 n + delta * popcount n + c0

/-- **Proposition 4a (Non-Monotonicity of Unequal-Cost Binary Numerals):**
    For every `a ≥ 1`, `Δ ≥ 1`, `c₀ : ℕ`, and `m ≥ a / Δ + 2`,
    `lamUnequal a Δ c₀ (2^m - 1) > lamUnequal a Δ c₀ (2^m)` (with exact excess `Δ*(m-1) - a`). -/
theorem unequal_not_monotone (a delta c0 m : ℕ) (hdelta : 1 ≤ delta)
    (hm : a / delta + 2 ≤ m) :
    lamUnequal a delta c0 (2 ^ m) < lamUnequal a delta c0 (2 ^ m - 1) := by
  have hm2 : 2 ≤ m := by have : 0 ≤ a / delta := Nat.zero_le _; omega
  have hpow_ge4 : 4 ≤ 2 ^ m := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hm2)
  have hne1 : 2 ^ m ≠ 0 := by omega
  have hne2 : 2 ^ m - 1 ≠ 0 := by omega
  have hlog1 : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by norm_num) m
  have hlog2 : Nat.log 2 (2 ^ m - 1) = m - 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · have : 2 ^ m = 2 * 2 ^ (m - 1) := by
        have h1 : (m - 1) + 1 = m := by omega
        conv_lhs => rw [← h1, pow_succ']
      have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      omega
    · have h1 : (m - 1) + 1 = m := by omega
      rw [h1]; omega
  simp only [lamUnequal, hne1, hne2, ↓reduceIte, hlog1, hlog2, popcount_two_pow,
    popcount_two_pow_sub_one]
  have hmul : a < delta * (m - 1) := by
    have hdiv := Nat.div_add_mod a delta
    have hmod := Nat.mod_lt a hdelta
    have hstep : a / delta + 1 ≤ m - 1 := by omega
    have h2 : delta * (a / delta + 1) ≤ delta * (m - 1) := Nat.mul_le_mul_left delta hstep
    nlinarith
  have hma : a * (m - 1) + a = a * m := by
    have : (m - 1) + 1 = m := by omega
    calc a * (m - 1) + a = a * ((m - 1) + 1) := by ring
      _ = a * m := by rw [this]
  have hdm : delta * (m - 1) + delta = delta * m := by
    have : (m - 1) + 1 = m := by omega
    calc delta * (m - 1) + delta = delta * ((m - 1) + 1) := by ring
      _ = delta * m := by rw [this]
  linarith

/-- Exact height-0 `v₂`-extractor identity when `N + 1 = 2^v * q` with `q` odd and `q ≥ 3`
    (i.e. `N + 1` is not a power of 2):
    `lamUnequal a Δ c₀ (2*N + 1) - lamUnequal a Δ c₀ (2*N + 2) = Δ * v`! -/
theorem v2_extractor_not_pow2 (a delta c0 N v q : ℕ)
    (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q) (hN : N + 1 = 2 ^ v * q) :
    (lamUnequal a delta c0 (2 * N + 1) : ℤ) - (lamUnequal a delta c0 (2 * N + 2) : ℤ) =
      (delta : ℤ) * (v : ℤ) := by
  have h2N2 : 2 * N + 2 = 2 ^ (v + 1) * q := by rw [pow_succ', mul_assoc]; omega
  have h2N1 : 2 * N + 1 = 2 ^ (v + 1) * (q - 1) + (2 ^ (v + 1) - 1) := by
    have h1 : 1 ≤ 2 ^ (v + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (v + 1) * q = 2 ^ (v + 1) * (q - 1) + 2 ^ (v + 1) := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hpop2 : popcount (2 * N + 2) = popcount q := by
    rw [h2N2]
    have := popcount_two_pow_mul_add (v + 1) q 0 (Nat.one_le_two_pow)
    simpa [popcount_zero] using this
  have hpop1 : popcount (2 * N + 1) = popcount q + v := by
    rw [h2N1]
    have hlt : 2 ^ (v + 1) - 1 < 2 ^ (v + 1) := by
      have : 1 ≤ 2 ^ (v + 1) := Nat.one_le_two_pow; omega
    rw [popcount_two_pow_mul_add (v + 1) (q - 1) (2 ^ (v + 1) - 1) hlt, popcount_two_pow_sub_one]
    have hq_pop : popcount q = popcount (q - 1) + 1 := by
      have hq1 : q = 2 * (q / 2) + 1 := by omega
      have hqm : q - 1 = 2 * (q / 2) := by omega
      rw [hqm, popcount_two_mul]
      conv_lhs => rw [hq1, popcount_two_mul_add_one]
    omega
  -- Prove `Nat.log 2 (2*N + 1) = Nat.log 2 (2*N + 2)` since `2*N + 2` is not a power of 2!
  have hlog_eq : Nat.log 2 (2 * N + 1) = Nat.log 2 (2 * N + 2) := by
    set L := Nat.log 2 (2 * N + 2)
    have hle : 2 ^ L ≤ 2 * N + 2 := Nat.pow_log_le_self 2 (by omega)
    have hlt : 2 * N + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hne_pow : 2 ^ L ≠ 2 * N + 2 := by
      intro heq
      -- `2^L = 2^(v+1) * q` implies `q ∣ 2^L`, impossible since `q ≥ 3` is odd!
      have hdvd : q ∣ 2 ^ L := ⟨2 ^ (v + 1), by rw [heq, h2N2, mul_comm]⟩
      have hcop : Nat.Coprime q (2 ^ L) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hq_odd)).pow_right L
      have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
      omega
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  have hne1 : 2 * N + 1 ≠ 0 := by omega
  have hne2 : 2 * N + 2 ≠ 0 := by omega
  simp only [lamUnequal, hne1, hne2, ↓reduceIte, hlog_eq, hpop1, hpop2]
  push_cast; ring

/-- Exact height-0 `v₂`-extractor identity when `N + 1 = 2^v` (`v ≥ 1`):
    `lamUnequal a Δ c₀ (2*N + 1) - lamUnequal a Δ c₀ (2*N + 2) = Δ * v - a`! -/
theorem v2_extractor_pow2 (a delta c0 N v : ℕ) (hN : N + 1 = 2 ^ v) :
    (lamUnequal a delta c0 (2 * N + 1) : ℤ) - (lamUnequal a delta c0 (2 * N + 2) : ℤ) =
      (delta : ℤ) * (v : ℤ) - (a : ℤ) := by
  have h2N2 : 2 * N + 2 = 2 ^ (v + 1) := by rw [pow_succ']; omega
  have h2N1 : 2 * N + 1 = 2 ^ (v + 1) - 1 := by omega
  have hlog2 : Nat.log 2 (2 * N + 2) = v + 1 := by rw [h2N2, Nat.log_pow (by norm_num)]
  have hlog1 : Nat.log 2 (2 * N + 1) = v := by
    rw [h2N1]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_succ']; have : 1 ≤ 2 ^ v := Nat.one_le_two_pow; omega
    · have : 1 ≤ 2 ^ (v + 1) := Nat.one_le_two_pow; omega
  have hpop2 : popcount (2 * N + 2) = 1 := by rw [h2N2, popcount_two_pow]
  have hpop1 : popcount (2 * N + 1) = v + 1 := by rw [h2N1, popcount_two_pow_sub_one]
  have hne1 : 2 * N + 1 ≠ 0 := by omega
  have hne2 : 2 * N + 2 ≠ 0 := by omega
  simp only [lamUnequal, hne1, hne2, ↓reduceIte, hlog1, hlog2, hpop1, hpop2]
  push_cast; ring

/-- **Binary-Splitting Preimage Lemma (with the FIXED bound `L > K_bits + h * r + 2 * h`):**
    Given odd `g_odd ≥ 1`, `h = φ(g_odd)`, target residue `c' ∈ {1, ..., g_odd}` with `c' ≤ r`,
    and `K_bits + h * r + 2 * h < L`, there exists a `Finset ℕ` `S` of cardinality `r`
    contained strictly in `(K_bits, L)` such that `∑ p ∈ S, 2^p ≡ c' [MOD g_odd]`! -/
theorem binary_splitting_exponents (g_odd r c' K_bits L : ℕ)
    (hg_odd : g_odd % 2 = 1) (hc'_pos : 1 ≤ c') (hc'_le : c' ≤ r)
    (hL : K_bits + Nat.totient g_odd * r + 2 * Nat.totient g_odd < L) :
    ∃ S : Finset ℕ, S.card = r ∧
      (∀ p ∈ S, K_bits < p ∧ p < L) ∧
      (∑ p ∈ S, 2 ^ p) ≡ c' [MOD g_odd] := by
  set h := Nat.totient g_odd
  have hg_pos : 0 < g_odd := by omega
  have hh_pos : 0 < h := Nat.totient_pos.mpr hg_pos
  have h2h_mod : 2 ^ h ≡ 1 [MOD g_odd] :=
    Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hg_odd))
  -- Construct counts `n : Fin h → ℕ` with `∑ t, n t = r` and `∑ t, n t * 2^t ≡ c' [MOD g_odd]`
  -- by induction on `k = r - c'`.
  have hcounts : ∀ k : ℕ,
      ∃ n : Fin h → ℕ, (∑ t : Fin h, n t) = c' + k ∧
        (∑ t : Fin h, n t * 2 ^ t.1) ≡ c' [MOD g_odd] := by
    intro k
    induction k with
    | zero =>
      let n0 : Fin h → ℕ := fun t => if t.1 = 0 then c' else 0
      refine ⟨n0, ?_, ?_⟩
      · have h0 : (⟨0, hh_pos⟩ : Fin h) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.sum_eq_single ⟨0, hh_pos⟩]
        · simp [n0]
        · intro t _ ht; simp [n0, Fin.ext_iff] at ht ⊢; intro h; exact absurd h ht
        · intro h; exact absurd h0 h
      · rw [Finset.sum_eq_single ⟨0, hh_pos⟩]
        · simp [n0]; rfl
        · intro t _ ht; simp [n0, Fin.ext_iff] at ht ⊢; intro h; exact absurd h ht
        · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      obtain ⟨n, hsum, hmod⟩ := ih
      -- Pick any `t₀ : Fin h` with `n t₀ ≥ 1`!
      have hex : ∃ t₀ : Fin h, 1 ≤ n t₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ t : Fin h, n t = 0 := Finset.sum_eq_zero (fun t _ => by have := hall t; omega)
        omega
      rcases hex with ⟨t₀, ht₀⟩
      -- Decrement `n t₀` by 1 and increment `n t₁` by 2, where `t₁ = (t₀ + h - 1) % h`!
      let t₁ : Fin h := ⟨(t₀.1 + h - 1) % h, Nat.mod_lt _ hh_pos⟩
      let n' : Fin h → ℕ := fun t =>
        n t - (if t = t₀ then 1 else 0) + (if t = t₁ then 2 else 0)
      have h2step : 2 * 2 ^ t₁.1 ≡ 2 ^ t₀.1 [MOD g_odd] := by
        by_cases ht0 : t₀.1 = 0
        · have ht1 : t₁.1 = h - 1 := by
            dsimp only [t₁]; rw [ht0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [ht0, ht1, pow_zero, ← pow_succ', Nat.sub_add_cancel hh_pos]
          exact h2h_mod
        · have ht1 : t₁.1 = t₀.1 - 1 := by
            dsimp only [t₁]
            have : t₀.1 + h - 1 = (t₀.1 - 1) + h := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [ht1, ← pow_succ', Nat.sub_add_cancel (by omega)]
      refine ⟨n', ?_, ?_⟩
      · -- Sum increases by `2 - 1 = 1`!
        have hsplit : ∀ t : Fin h, n' t + (if t = t₀ then 1 else 0) = n t + (if t = t₁ then 2 else 0) := by
          intro t; dsimp only [n']
          split_ifs with h1 h2
          · subst h1; omega
          · subst h1; omega
          · omega
          · omega
        have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun t _ => hsplit t)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_eq
        omega
      · -- Weighted sum mod `g_odd` is preserved!
        have hsplit : ∀ t : Fin h,
            n' t * 2 ^ t.1 + (if t = t₀ then 1 else 0) * 2 ^ t.1 =
            n t * 2 ^ t.1 + (if t = t₁ then 2 else 0) * 2 ^ t.1 := by
          intro t; dsimp only [n']
          split_ifs with h1 h2
          · subst h1
            have hle := Nat.mul_le_mul_right (2 ^ t.1) ht₀
            rw [add_mul, Nat.sub_mul, one_mul]; omega
          · subst h1
            have hle := Nat.mul_le_mul_right (2 ^ t.1) ht₀
            rw [add_zero, Nat.sub_mul, one_mul, zero_mul, add_zero]; omega
          · rw [Nat.sub_zero, add_mul, zero_mul, add_zero]
          · simp
        have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun t _ => hsplit t)
        simp only [Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at hsum_eq
        -- `∑ n' * 2^t + 2^t₀ = ∑ n * 2^t + 2 * 2^t₁ ≡ c' + 2^t₀ [MOD g_odd]`!
        have hmod1 : (∑ t : Fin h, n t * 2 ^ t.1) + 2 * 2 ^ t₁.1 ≡ c' + 2 ^ t₀.1 [MOD g_odd] :=
          hmod.add h2step
        rw [← hsum_eq] at hmod1
        exact Nat.ModEq.add_right_cancel' (2 ^ t₀.1) hmod1
  obtain ⟨n, hsum_n, hmod_n⟩ := hcounts (r - c')
  rw [Nat.add_sub_cancel' hc'_le] at hsum_n
  -- Map `(t, i)` with `i < n t` to distinct exponents `((K_bits / h) + 2 + i) * h + t`!
  let base := K_bits / h + 2
  let f : (Σ t : Fin h, Fin (n t)) → ℕ := fun ⟨t, i⟩ => (base + i.1) * h + t.1
  have hf_inj : Function.Injective f := by
    intro ⟨t₁, i₁⟩ ⟨t₂, i₂⟩ heq
    dsimp only [f] at heq
    have hmod_eq : ((base + i₁.1) * h + t₁.1) % h = ((base + i₂.1) * h + t₂.1) % h :=
      congrArg (· % h) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt t₁.2, Nat.mod_eq_of_lt t₂.2] at hmod_eq
    have ht : t₁ = t₂ := Fin.ext hmod_eq
    subst ht
    have hi : i₁.1 = i₂.1 := by nlinarith
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
  let S : Finset ℕ := Finset.univ.image f
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sigma]
    simp [hsum_n]
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨t, i⟩, _, rfl⟩
    dsimp only [f, base]
    have hi_lt : i.1 < r := lt_of_lt_of_le i.2 (by
      have := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      omega)
    have hdiv := Nat.div_add_mod K_bits h
    have hmod_lt := Nat.mod_lt K_bits hh_pos
    have hlo : K_bits < (K_bits / h + 2 + i.1) * h + t.1 := by nlinarith
    have hhi : (K_bits / h + 2 + i.1) * h + t.1 < L := by
      have h1 : (K_bits / h) * h ≤ K_bits := Nat.div_mul_le_self K_bits h
      have h2 : i.1 * h + h ≤ r * h := by
        calc i.1 * h + h = (i.1 + 1) * h := by ring
          _ ≤ r * h := Nat.mul_le_mul_right h hi_lt
      have h3 : t.1 < h := t.2
      nlinarith
    exact ⟨hlo, hhi⟩
  · -- Congruence: `∑ p ∈ S, 2^p = ∑ t, ∑ i : Fin (n t), 2^((base + i)*h + t) ≡ ∑ t, n t * 2^t ≡ c'`!
    have hmod_sum : ∀ {α : Type} (s : Finset α) (u v : α → ℕ),
        (∀ x ∈ s, u x ≡ v x [MOD g_odd]) → (∑ x ∈ s, u x) ≡ (∑ x ∈ s, v x) [MOD g_odd] := by
      intro α s u v huv
      classical
      induction s using Finset.induction_on with
      | empty => simp [Nat.ModEq.refl]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (huv a (Finset.mem_insert_self _ _)).add
          (ih (fun x hx => huv x (Finset.mem_insert_of_mem hx)))
    rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
    rw [Fintype.sum_sigma]
    have hinner : ∀ t : Fin h,
        (∑ i : Fin (n t), 2 ^ f ⟨t, i⟩) ≡ n t * 2 ^ t.1 [MOD g_odd] := by
      intro t
      have hterm : ∀ i : Fin (n t), 2 ^ f ⟨t, i⟩ ≡ 2 ^ t.1 [MOD g_odd] := by
        intro i
        dsimp only [f]
        rw [pow_add, mul_comm (base + i.1) h, pow_mul]
        have h1 : (2 ^ h) ^ (base + i.1) ≡ 1 ^ (base + i.1) [MOD g_odd] := h2h_mod.pow _
        rw [one_pow] at h1
        simpa using h1.mul_right (2 ^ t.1)
      have hsum_mod : (∑ i : Fin (n t), 2 ^ f ⟨t, i⟩) ≡ ∑ _i : Fin (n t), 2 ^ t.1 [MOD g_odd] :=
        hmod_sum _ _ _ (fun i _ => hterm i)
      simpa using hsum_mod
    have houter : (∑ t : Fin h, ∑ i : Fin (n t), 2 ^ f ⟨t, i⟩) ≡
        ∑ t : Fin h, n t * 2 ^ t.1 [MOD g_odd] :=
      hmod_sum _ _ _ (fun t _ => hinner t)
    exact houter.trans hmod_n

/-! ### Full Height-0 Unequal-Cost Downward Witness (`a ≥ 1, Δ ≥ 1, c₀ : ℕ`) -/

/-- Sum of powers of 2 over `Finset.range n` is `2^n - 1`. -/
lemma sum_two_pow_range (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Any subset `S` of `Finset.range L` has `∑ p ∈ S, 2^p < 2^L`. -/
lemma sum_two_pow_lt (S : Finset ℕ) (L : ℕ) (hS : ∀ p ∈ S, p < L) :
    ∑ p ∈ S, 2 ^ p < 2 ^ L := by
  have hsub : S ⊆ Finset.range L := fun p hp => Finset.mem_range.mpr (hS p hp)
  have hle : ∑ p ∈ S, 2 ^ p ≤ ∑ p ∈ Finset.range L, 2 ^ p :=
    Finset.sum_le_sum_of_subset hsub
  rw [sum_two_pow_range] at hle
  have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  omega

/-- Popcount of a sum of distinct powers of 2 equals the cardinality of the exponent set. -/
lemma popcount_sum_two_pow (S : Finset ℕ) :
    popcount (∑ p ∈ S, 2 ^ p) = S.card := by
  induction hcard : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS; simp [popcount_zero]
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    set S' := S.erase m
    have hcard' : S'.card = n := by
      have := Finset.card_erase_of_mem hm_mem
      dsimp only [S']; omega
    have hS'_lt : ∀ p ∈ S', p < m := by
      intro p hp
      have hp_mem : p ∈ S := Finset.mem_of_mem_erase hp
      have hp_ne : p ≠ m := Finset.ne_of_mem_erase hp
      have hp_le : p ≤ m := Finset.le_max' S p hp_mem
      omega
    have hsum : ∑ p ∈ S, 2 ^ p = 2 ^ m * 1 + ∑ p ∈ S', 2 ^ p := by
      rw [mul_one, ← Finset.add_sum_erase S (fun p => 2 ^ p) hm_mem]
    rw [hsum, popcount_two_pow_mul_add m 1 _ (sum_two_pow_lt S' m hS'_lt),
        ih S' hcard']
    have hpop1 : popcount 1 = 1 := by
      rw [popcount_eq 1 (by omega), popcount_zero]
    omega

/-- Upper bound `popcount n ≤ L` for `n < 2^L`. -/
lemma popcount_le_of_lt_pow (L n : ℕ) (hn : n < 2 ^ L) : popcount n ≤ L := by
  induction L generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; rw [popcount_zero]
  | succ L ih =>
    cases n with
    | zero => rw [popcount_zero]; omega
    | succ n' =>
      rw [popcount_eq (n' + 1) (by omega)]
      have hdiv : (n' + 1) / 2 < 2 ^ L := by rw [pow_succ'] at hn; omega
      have h1 := ih ((n' + 1) / 2) hdiv
      omega

/-- Alignment offset `s = 2^e - c0 % 2^e` for `g = gcd(a, delta) = 2^e * g_odd`. -/
def unequalE (a delta : ℕ) : ℕ := (Nat.gcd a delta).factorization 2
def unequalGodd (a delta : ℕ) : ℕ := Nat.gcd a delta / 2 ^ unequalE a delta
def unequalS (a delta c0 : ℕ) : ℕ := 2 ^ unequalE a delta - c0 % 2 ^ unequalE a delta

lemma unequal_g_decomp (a delta : ℕ) (ha : 1 ≤ a) :
    Nat.gcd a delta = 2 ^ unequalE a delta * unequalGodd a delta ∧
    unequalGodd a delta % 2 = 1 ∧ 1 ≤ unequalGodd a delta := by
  set g := Nat.gcd a delta
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left delta ha
  have hdvd : 2 ^ unequalE a delta ∣ g := Nat.ordProj_dvd g 2
  have hmul : 2 ^ unequalE a delta * unequalGodd a delta = g := Nat.mul_div_cancel' hdvd
  have hnot2 : ¬ 2 ∣ unequalGodd a delta := by
    intro h2
    have h2e1 : 2 ^ (unequalE a delta + 1) ∣ g := by
      rcases h2 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc g = 2 ^ unequalE a delta * unequalGodd a delta := hmul.symm
        _ = 2 ^ unequalE a delta * (2 * k) := by rw [hk]
        _ = 2 ^ (unequalE a delta + 1) * k := by rw [pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2e1
    change unequalE a delta + 1 ≤ unequalE a delta at hle
    omega
  have hodd : unequalGodd a delta % 2 = 1 := by omega
  exact ⟨hmul.symm, hodd, by omega⟩

lemma unequalS_props (a delta c0 : ℕ) :
    1 ≤ unequalS a delta c0 ∧ unequalS a delta c0 ≤ 2 ^ unequalE a delta ∧
    2 ^ unequalE a delta ∣ c0 + unequalS a delta c0 := by
  set E := 2 ^ unequalE a delta
  have hE : 1 ≤ E := Nat.one_le_two_pow
  have hmod : c0 % E < E := Nat.mod_lt c0 hE
  have hs1 : 1 ≤ unequalS a delta c0 := by dsimp only [unequalS]; omega
  have hs2 : unequalS a delta c0 ≤ E := by dsimp only [unequalS]; omega
  have hdvd : E ∣ c0 + unequalS a delta c0 := by
    refine ⟨c0 / E + 1, ?_⟩
    have hdiv := Nat.div_add_mod c0 E
    rw [mul_add, mul_one]
    dsimp only [unequalS, E] at hdiv hmod ⊢
    omega
  exact ⟨hs1, hs2, hdvd⟩

lemma lamUnequal_modEq_gcd (a delta c0 n : ℕ) :
    lamUnequal a delta c0 n ≡ c0 [MOD Nat.gcd a delta] := by
  by_cases hn : n = 0
  · simp [lamUnequal, hn]; rfl
  · simp only [lamUnequal, hn, ↓reduceIte]
    set g := Nat.gcd a delta
    have ha : g ∣ a := Nat.gcd_dvd_left a delta
    have hd : g ∣ delta := Nat.gcd_dvd_right a delta
    rcases ha with ⟨a', ha'⟩
    rcases hd with ⟨d', hd'⟩
    rw [ha', hd']
    have : g * a' * Nat.log 2 n + g * d' * popcount n + c0 =
        c0 + g * (a' * Nat.log 2 n + d' * popcount n) := by ring
    rw [this, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- **Exact Single-Step Preimage Lemma for Unequal-Cost Enderton Numerals (`a ≥ 1, Δ ≥ 1, c₀ : ℕ`):**
    For any `v ≥ unequalE a delta` and `B_out : ℕ`, there is an explicit threshold `T_min`
    such that every `T ≥ T_min` with `T ≡ c0 [MOD gcd(a, delta)]` has a preimage `M ≥ B_out`
    satisfying:
    1. `lamUnequal a delta c0 M = T`,
    2. `M ≡ c0 [MOD gcd(a, delta)]`,
    3. `∃ q, q % 2 = 1 ∧ 3 ≤ q ∧ M + unequalS a delta c0 = 2 ^ v * q`. -/
theorem unequal_preimage_step (a delta c0 v B_out : ℕ)
    (ha : 1 ≤ a) (hdelta : 1 ≤ delta) (hv : unequalE a delta ≤ v) :
    ∃ T_min : ℕ, ∀ T : ℕ, T_min ≤ T → T ≡ c0 [MOD Nat.gcd a delta] →
      ∃ M : ℕ, B_out ≤ M ∧
        lamUnequal a delta c0 M = T ∧
        M ≡ c0 [MOD Nat.gcd a delta] ∧
        ∃ q : ℕ, q % 2 = 1 ∧ 3 ≤ q ∧ M + unequalS a delta c0 = 2 ^ v * q := by
  set g := Nat.gcd a delta
  set e := unequalE a delta
  set g_odd := unequalGodd a delta
  set s := unequalS a delta c0
  obtain ⟨hg_eq, hg_odd, hg_odd_pos⟩ := unequal_g_decomp a delta ha
  obtain ⟨hs1, hs_le, hs_dvd⟩ := unequalS_props a delta c0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left delta ha
  set a' := a / g
  set d' := delta / g
  have ha_eq : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a delta)
  have hd_eq : g * d' = delta := Nat.mul_div_cancel' (Nat.gcd_dvd_right a delta)
  have ha'_pos : 1 ≤ a' := by nlinarith
  have hd'_pos : 1 ≤ d' := by nlinarith
  have hcop_ad : Nat.Coprime a' d' := Nat.coprime_div_gcd_div_gcd hg_pos
  set h := Nat.totient g_odd
  have hh_pos : 0 < h := Nat.totient_pos.mpr hg_odd_pos
  -- Choose `R_max := a' * (v + 2 + g_odd)`. Any valid `r` we pick satisfies `v + 1 + g_odd ≤ r ≤ R_max`.
  set R_max := a' * (v + 2 + g_odd)
  set L_req := max (v + h * R_max + 2 * h + 1) (max B_out (a + e + 2))
  refine ⟨c0 + delta * R_max + a * L_req + 1, fun T hT hTmod => ?_⟩
  -- Since `T ≡ c0 [MOD g]` and `T ≥ c0`, `g ∣ T - c0`!
  have hg_dvd_sub : g ∣ T - c0 := by
    have hmod_eq : T % g = c0 % g := hTmod
    have h1 := Nat.div_add_mod T g
    have h2 := Nat.div_add_mod c0 g
    refine ⟨T / g - c0 / g, ?_⟩
    have hdiv_le : c0 / g ≤ T / g := Nat.div_le_div_right (by omega)
    have : g * (T / g - c0 / g) = g * (T / g) - g * (c0 / g) := Nat.mul_sub_left_distrib _ _ _
    omega
  set T' := (T - c0) / g
  have hT'_eq : g * T' = T - c0 := Nat.mul_div_cancel' hg_dvd_sub
  -- Solve `d' * r₀ ≡ T' [MOD a']` with `r₀ < a'` using `Nat.Coprime`!
  have hex_r0 : ∃ r₀ < a', d' * r₀ ≡ T' [MOD a'] := by
    -- By `hcop_ad.symm`, `d'` is invertible mod `a'` (`Nat.gcd_eq_gcd_ab` or `ZMod`!).
    -- Even simpler: `d' * (d' ^ (a'.totient - 1) * T' % a')`? Wait `a' = 1` works with `r₀ = 0`!
    by_cases ha'1 : a' = 1
    · refine ⟨0, by omega, ?_⟩; rw [ha'1]; exact Nat.modEq_one
    · have hinv := hcop_ad.symm
      -- `d' ^ a'.totient ≡ 1 [MOD a']`, and `a'.totient ≥ 1`!
      have htot : 1 ≤ a'.totient := Nat.totient_pos.mpr ha'_pos
      set inv := d' ^ (a'.totient - 1)
      have hmul1 : d' * inv ≡ 1 [MOD a'] := by
        have : d' * inv = d' ^ a'.totient := by
          conv_rhs => rw [← Nat.sub_add_cancel htot, pow_succ']
        rw [this]
        exact Nat.ModEq.pow_totient hinv
      refine ⟨(inv * T') % a', Nat.mod_lt _ ha'_pos, ?_⟩
      have h1 : d' * ((inv * T') % a') ≡ d' * (inv * T') [MOD a'] :=
        Nat.ModEq.mul_left d' (Nat.mod_modEq _ a')
      have h2 : d' * (inv * T') = (d' * inv) * T' := by ring
      have h3 : (d' * inv) * T' ≡ 1 * T' [MOD a'] := hmul1.mul_right T'
      rw [h2] at h1
      rw [one_mul] at h3
      exact h1.trans h3
  rcases hex_r0 with ⟨r₀, hr₀_lt, hr₀_mod⟩
  set r := r₀ + a' * (v + 1 + g_odd)
  have hr_ge : v + 1 + g_odd ≤ r := by dsimp only [r]; nlinarith
  have hr_le : r ≤ R_max := by dsimp only [r, R_max]; nlinarith
  have hT'_ge : d' * r + a' * L_req ≤ T' := by
    have h1 : g * (d' * r + a' * L_req) = delta * r + a * L_req := by
      calc g * (d' * r + a' * L_req) = (g * d') * r + (g * a') * L_req := by ring
        _ = delta * r + a * L_req := by rw [hd_eq, ha_eq]
    have h2 : delta * r ≤ delta * R_max := Nat.mul_le_mul_left delta hr_le
    have h3 : g * (d' * r + a' * L_req) ≤ g * T' := by omega
    exact Nat.le_of_mul_le_mul_left h3 hg_pos
  have ha'_dvd : a' ∣ T' - d' * r := by
    have hmod_r : d' * r ≡ T' [MOD a'] := by
      have : d' * r = d' * r₀ + a' * (d' * (v + 1 + g_odd)) := by dsimp only [r]; ring
      rw [this]
      have h1 : d' * r₀ + a' * (d' * (v + 1 + g_odd)) ≡ d' * r₀ [MOD a'] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_left]
      exact h1.trans hr₀_mod
    have hmod_eq : (d' * r) % a' = T' % a' := hmod_r
    have h1 := Nat.div_add_mod T' a'
    have h2 := Nat.div_add_mod (d' * r) a'
    refine ⟨T' / a' - (d' * r) / a', ?_⟩
    have hdiv_le : (d' * r) / a' ≤ T' / a' := Nat.div_le_div_right (by omega)
    have : a' * (T' / a' - (d' * r) / a') = a' * (T' / a') - a' * ((d' * r) / a') :=
      Nat.mul_sub_left_distrib _ _ _
    omega
  set L := (T' - d' * r) / a'
  have hL_eq : a' * L = T' - d' * r := Nat.mul_div_cancel' ha'_dvd
  have hL_ge : L_req ≤ L := by
    have : a' * L_req ≤ a' * L := by omega
    exact Nat.le_of_mul_le_mul_left this ha'_pos
  have haL_dr : a * L + delta * r + c0 = T := by
    have h1 : a' * L + d' * r = T' := by omega
    have h2 : g * (a' * L + d' * r) = g * T' := congrArg (g * ·) h1
    rw [hT'_eq] at h2
    have h3 : g * (a' * L + d' * r) = a * L + delta * r := by
      calc g * (a' * L + d' * r) = (g * a') * L + (g * d') * r := by ring
        _ = a * L + delta * r := by rw [ha_eq, hd_eq]
    omega
  -- Low block `low = 2^v - s < 2^v`, with `popcount low ≤ v`.
  have hs_le_2v : s ≤ 2 ^ v := le_trans hs_le (Nat.pow_le_pow_right (by norm_num) hv)
  set low := 2 ^ v - s
  have hlow_lt : low < 2 ^ v := by omega
  have hpop_low : popcount low ≤ v := popcount_le_of_lt_pow v low hlow_lt
  set r_mid := r - 1 - popcount low
  have hrmid_ge : g_odd ≤ r_mid := by omega
  have hrmid_le : r_mid ≤ R_max := by omega
  -- Choose `c' ∈ {1, ..., g_odd}` such that `low + 2^L + c' ≡ c0 [MOD g_odd]`!
  set rem := (low + 2 ^ L) % g_odd
  set c' := if c0 % g_odd ≤ rem then g_odd + c0 % g_odd - rem else c0 % g_odd - rem
  have hrem_lt : rem < g_odd := Nat.mod_lt _ hg_odd_pos
  have hc0_lt : c0 % g_odd < g_odd := Nat.mod_lt _ hg_odd_pos
  have hc'_pos : 1 ≤ c' := by dsimp only [c']; split_ifs <;> omega
  have hc'_le : c' ≤ g_odd := by dsimp only [c']; split_ifs <;> omega
  have hc'_mod : low + 2 ^ L + c' ≡ c0 [MOD g_odd] := by
    rw [Nat.ModEq]
    have h1 : (low + 2 ^ L + c') % g_odd = (rem + c') % g_odd := by
      rw [Nat.add_mod, Nat.add_mod rem c', Nat.mod_mod]
    rw [h1]
    dsimp only [c']
    split_ifs with hle
    · have : rem + (g_odd + c0 % g_odd - rem) = c0 % g_odd + g_odd := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc0_lt]
    · have : rem + (c0 % g_odd - rem) = c0 % g_odd := by omega
      rw [this, Nat.mod_eq_of_lt hc0_lt]
  have hL_bs : v + h * r_mid + 2 * h < L := by
    have : h * r_mid ≤ h * R_max := Nat.mul_le_mul_left h hrmid_le
    have : v + h * R_max + 2 * h + 1 ≤ L_req := le_max_left _ _
    omega
  obtain ⟨S, hS_card, hS_bounds, hS_mod⟩ :=
    binary_splitting_exponents g_odd r_mid c' v L hg_odd hc'_pos (le_trans hc'_le hrmid_ge) hL_bs
  set M := low + ∑ p ∈ S, 2 ^ p + 2 ^ L
  have hL_gt_v : v < L := by omega
  have hM_ne : M ≠ 0 := by have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
  -- 1. `M ≥ B_out` (since `M ≥ 2^L > L ≥ B_out`)
  have hM_ge : B_out ≤ M := by
    have h1 : B_out ≤ L_req := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : L < 2 ^ L := Nat.lt_two_pow_self
    omega
  -- 2. `Nat.log 2 M = L`
  have hlogM : Nat.log 2 M = L := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · -- Show `low + ∑ p ∈ S, 2^p < 2^L` using `low ≤ ∑_{p < v} 2^p` and `S ⊆ Ioo v L`!
      have hdisj : Disjoint (Finset.range v) S := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have := Finset.mem_range.mp hp1
        have := (hS_bounds p hp2).1
        omega
      have hlow_le : low ≤ ∑ p ∈ Finset.range v, 2 ^ p := by
        rw [sum_two_pow_range]; omega
      have hsub : Finset.range v ∪ S ⊆ Finset.range L := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hp1) hL_gt_v)
        · exact Finset.mem_range.mpr (hS_bounds p hp2).2
      have hsum_lt : low + ∑ p ∈ S, 2 ^ p < 2 ^ L := by
        calc low + ∑ p ∈ S, 2 ^ p
            ≤ (∑ p ∈ Finset.range v, 2 ^ p) + ∑ p ∈ S, 2 ^ p := by omega
          _ = ∑ p ∈ Finset.range v ∪ S, 2 ^ p := (Finset.sum_union hdisj).symm
          _ < 2 ^ L := sum_two_pow_lt _ L (fun p hp => Finset.mem_range.mp (hsub hp))
      rw [pow_succ']; omega
  -- 3. `popcount M = r`
  have hpopM : popcount M = r := by
    set T_exp := (insert L S).image (· - v)
    have hinj : Set.InjOn (· - v) ((insert L S : Finset ℕ) : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      have hx_ge : v < x := by
        rcases Finset.mem_insert.mp hx with rfl | hx'; exact hL_gt_v; exact (hS_bounds x hx').1
      have hy_ge : v < y := by
        rcases Finset.mem_insert.mp hy with rfl | hy'; exact hL_gt_v; exact (hS_bounds y hy').1
      dsimp only at hxy
      omega
    have hL_not_S : L ∉ S := fun h => lt_irrefl L (hS_bounds L h).2
    have hT_card : T_exp.card = r_mid + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem hL_not_S, hS_card]
    have hsum_hi : ∑ p ∈ S, 2 ^ p + 2 ^ L = 2 ^ v * ∑ q ∈ T_exp, 2 ^ q := by
      rw [Finset.mul_sum, Finset.sum_image hinj, Finset.sum_insert hL_not_S, add_comm]
      congr 1
      · rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hL_gt_v)]
      · apply Finset.sum_congr rfl
        intro p hp
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt (hS_bounds p hp).1)]
    have hM_split : M = 2 ^ v * (∑ q ∈ T_exp, 2 ^ q) + low := by
      dsimp only [M]; rw [add_assoc, hsum_hi, add_comm]
    rw [hM_split, popcount_two_pow_mul_add v _ low hlow_lt, popcount_sum_two_pow, hT_card]
    omega
  -- 4. `lamUnequal a delta c0 M = T`
  have hlamM : lamUnequal a delta c0 M = T := by
    simp only [lamUnequal, hM_ne, ↓reduceIte, hlogM, hpopM]
    exact haL_dr
  -- 5. `M + s = 2^v * q` with `q` odd and `q ≥ 3`
  set q := 1 + 2 ^ (L - v) + ∑ p ∈ S, 2 ^ (p - v)
  have hMs_eq : M + s = 2 ^ v * q := by
    have h1 : low + s = 2 ^ v := Nat.sub_add_cancel hs_le_2v
    have h2 : 2 ^ v * (2 ^ (L - v)) = 2 ^ L := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hL_gt_v)]
    have h3 : 2 ^ v * ∑ p ∈ S, 2 ^ (p - v) = ∑ p ∈ S, 2 ^ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt (hS_bounds p hp).1)]
    dsimp only [M, q]
    have hexp : 2 ^ v * (1 + 2 ^ (L - v) + ∑ p ∈ S, 2 ^ (p - v)) =
        2 ^ v + 2 ^ v * 2 ^ (L - v) + 2 ^ v * ∑ p ∈ S, 2 ^ (p - v) := by ring
    rw [hexp, h2, h3]
    omega
  have hq_odd : q % 2 = 1 := by
    have h2L : 2 ∣ 2 ^ (L - v) := dvd_pow_self 2 (by omega)
    have h2S : 2 ∣ ∑ p ∈ S, 2 ^ (p - v) := by
      apply Finset.dvd_sum
      intro p hp
      have := (hS_bounds p hp).1
      exact dvd_pow_self 2 (by omega)
    rcases h2L with ⟨k1, hk1⟩
    rcases h2S with ⟨k2, hk2⟩
    dsimp only [q]
    rw [hk1, hk2]; omega
  have hq_ge3 : 3 ≤ q := by
    have : 2 ≤ 2 ^ (L - v) := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    dsimp only [q]; omega
  -- 6. `M ≡ c0 [MOD g]` via CRT on `2^e` and `g_odd`!
  have hM_mod_2e : M ≡ c0 [MOD 2 ^ e] := by
    have h2e_dvd_Ms : 2 ^ e ∣ M + s := by
      rw [hMs_eq]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hv) q
    have h1 : M + s ≡ 0 [MOD 2 ^ e] := Nat.modEq_zero_iff_dvd.mpr h2e_dvd_Ms
    have h2 : c0 + s ≡ 0 [MOD 2 ^ e] := Nat.modEq_zero_iff_dvd.mpr hs_dvd
    exact Nat.ModEq.add_right_cancel' s (h1.trans h2.symm)
  have hM_mod_godd : M ≡ c0 [MOD g_odd] := by
    have h1 : M = low + 2 ^ L + ∑ p ∈ S, 2 ^ p := by dsimp only [M]; ring
    rw [h1]
    exact (Nat.ModEq.add_left (low + 2 ^ L) hS_mod).trans hc'_mod
  have hM_mod_g : M ≡ c0 [MOD g] := by
    dsimp only [g]; rw [hg_eq]
    have hcop : Nat.Coprime (2 ^ e) g_odd :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hg_odd)).pow_left e
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hM_mod_2e, hM_mod_godd⟩
  exact ⟨M, hM_ge, hlamM, hM_mod_g, q, hq_odd, hq_ge3, hMs_eq⟩

/-! ### Complete Height-0 Diophantine Reduction for Unequal-Cost Enderton Numerals (Theorem 4) -/

/-- Variant of `single_var_padic_integrality` for the scaled relation
    `A^(E₀^m - 1) * w = ∑ i : Fin m, A^(E₀^m - E₀^(i+1)) * (n i)^(E₀^(i+1))` (`E₀ ≥ A + 1`):
    still forces `A ∣ n i` for every `i : Fin m` because `E₀^(j*+1) - 1 ≥ E₀ - 1 ≥ A > v_p(A)`. -/
theorem single_var_padic_integrality_div {m : ℕ} (A E₀ : ℕ) (hA : 1 ≤ A) (hE₀ : A + 1 ≤ E₀)
    (w : ℤ) (n : Fin m → ℤ)
    (heq : (A : ℤ) ^ (E₀ ^ m - 1) * w =
      ∑ i : Fin m, (A : ℤ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1))) :
    ∀ i : Fin m, (A : ℤ) ∣ n i := by
  have hE₀_ge2 : 2 ≤ E₀ := by omega
  have hpow_le : ∀ i : Fin m, E₀ ^ (i.1 + 1) ≤ E₀ ^ m := fun i =>
    Nat.pow_le_pow_right (by omega) i.2
  suffices hnat : ∀ i : Fin m, A ∣ (n i).natAbs by
    intro i; exact Int.natCast_dvd.mpr (hnat i)
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i₀, hi₀⟩
  have hni₀_ne : (n i₀).natAbs ≠ 0 := by
    intro h0; exact hi₀ (by rw [h0]; exact dvd_zero A)
  have hex_p : ∃ p : ℕ, p.Prime ∧ (n i₀).natAbs.factorization p < A.factorization p := by
    by_contra hle
    push Not at hle
    apply hi₀
    rw [← Nat.factorization_le_iff_dvd (by omega) hni₀_ne]
    intro p
    by_cases hp : p.Prime
    · exact hle p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rcases hex_p with ⟨p, hp, hvp_i₀⟩
  set ep := A.factorization p
  have hep_pos : 1 ≤ ep := by omega
  have hep_lt_A : ep < A := by
    have h1 : p ^ ep ∣ A := Nat.ordProj_dvd A p
    have h2 : p ^ ep ≤ A := Nat.le_of_dvd (by omega) h1
    have h3 : ep < 2 ^ ep := Nat.lt_two_pow_self
    have h4 : 2 ^ ep ≤ p ^ ep := Nat.pow_le_pow_left hp.two_le ep
    omega
  let bad : Finset (Fin m) := Finset.univ.filter fun i =>
    (n i).natAbs ≠ 0 ∧ (n i).natAbs.factorization p < ep
  have hbad_ne : bad.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni₀_ne, hvp_i₀⟩⟩
  let jstar : Fin m := bad.max' hbad_ne
  have hjstar_mem : jstar ∈ bad := Finset.max'_mem bad hbad_ne
  have hjstar_ne : (n jstar).natAbs ≠ 0 := (Finset.mem_filter.mp hjstar_mem).2.1
  have hjstar_lt : (n jstar).natAbs.factorization p < ep := (Finset.mem_filter.mp hjstar_mem).2.2
  have hjstar_max : ∀ i : Fin m, jstar < i → (n i).natAbs = 0 ∨ ep ≤ (n i).natAbs.factorization p := by
    intro i hi
    by_contra hcontra
    push Not at hcontra
    have hmem : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontra.1, hcontra.2⟩
    exact absurd (Finset.le_max' bad i hmem) (not_le.mpr hi)
  set Ej := E₀ ^ (jstar.1 + 1)
  set Em := E₀ ^ m
  set vj := (n jstar).natAbs.factorization p
  set M := (Em - Ej) * ep + Ej * vj
  have hEj_le : Ej ≤ Em := hpow_le jstar
  have hEj_ge : E₀ ≤ Ej := le_trans (by simp : E₀ ≤ E₀ ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
  have hEm_ge1 : 1 ≤ Em := le_trans (by omega) (le_trans hEj_ge hEj_le)
  -- Key step: `M + 1 ≤ (Em - 1) * ep` because `Ej * (ep - vj) ≥ Ej ≥ A + 1 ≥ ep + 2 > ep + 1`!
  have hM_lt_Em1 : M + 1 ≤ (Em - 1) * ep := by
    have h1 : (Em - Ej) * ep + Ej * ep = Em * ep := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hEj_le]
    have h1' : (Em - 1) * ep + ep = Em * ep := by
      have : (Em - 1) + 1 = Em := Nat.sub_add_cancel hEm_ge1
      calc (Em - 1) * ep + ep = ((Em - 1) + 1) * ep := by ring
        _ = Em * ep := by rw [this]
    have h2 : Ej * vj + Ej ≤ Ej * ep := by
      have : vj + 1 ≤ ep := hjstar_lt
      calc Ej * vj + Ej = Ej * (vj + 1) := by ring
        _ ≤ Ej * ep := Nat.mul_le_mul_left Ej this
    show (Em - Ej) * ep + Ej * vj + 1 ≤ (Em - 1) * ep
    omega
  have dvd_int_of_nat : ∀ (k : ℕ) (z : ℤ), p ^ k ∣ z.natAbs → (p : ℤ) ^ k ∣ z := by
    intro k z h
    have : ((p ^ k : ℕ) : ℤ) ∣ z := Int.natCast_dvd.mpr h
    simpa using this
  have hdvd_lhs : (p : ℤ) ^ (M + 1) ∣ (A : ℤ) ^ (Em - 1) * w := by
    apply dvd_mul_of_dvd_left
    apply dvd_int_of_nat
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    rw [hp.pow_dvd_iff_le_factorization (by positivity)]
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact hM_lt_Em1
  have hdvd_other : ∀ i ∈ (Finset.univ.erase jstar),
      (p : ℤ) ^ (M + 1) ∣ (A : ℤ) ^ (Em - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1)) := by
    intro i hi
    have hne : i ≠ jstar := (Finset.mem_erase.mp hi).1
    set Ei := E₀ ^ (i.1 + 1)
    have hEi_le : Ei ≤ Em := hpow_le i
    by_cases hni0 : (n i).natAbs = 0
    · have hniZ : n i = 0 := Int.natAbs_eq_zero.mp hni0
      rw [hniZ, zero_pow (Nat.pos_iff_ne_zero.mp (Nat.one_le_pow _ _ (by omega))), mul_zero]
      exact dvd_zero _
    · apply dvd_int_of_nat
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
      have hprod_ne : A ^ (Em - Ei) * (n i).natAbs ^ Ei ≠ 0 := by positivity
      rw [hp.pow_dvd_iff_le_factorization hprod_ne,
          Nat.factorization_mul (by positivity) (by positivity),
          Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      change M + 1 ≤ (Em - Ei) * ep + Ei * (n i).natAbs.factorization p
      set vi := (n i).natAbs.factorization p
      by_cases hvi_ge : ep ≤ vi
      · have h1 : (Em - Ei) * ep + Ei * ep = Em * ep := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hEi_le]
        have h2 : Ei * ep ≤ Ei * vi := Nat.mul_le_mul_left Ei hvi_ge
        have h3 : (Em - 1) * ep ≤ Em * ep := Nat.mul_le_mul_right ep (by omega)
        omega
      · have hi_lt : i < jstar := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hlt
          · exfalso
            rcases hjstar_max i hgt with h0 | hge
            · exact hni0 h0
            · exact hvi_ge hge
        have hEi_step : Ei * E₀ ≤ Ej := by
          change E₀ ^ (i.1 + 1) * E₀ ≤ E₀ ^ (jstar.1 + 1)
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by exact Nat.succ_le_of_lt (Nat.succ_lt_succ hi_lt))
        have hEi_pos : 1 ≤ Ei := Nat.one_le_pow _ _ (by omega)
        have h1 : (Em - Ei) * ep + Ei * ep = Em * ep := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hEi_le]
        have h2 : (Em - Ej) * ep + Ej * ep = Em * ep := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hEj_le]
        have h3 : Ei * ep + 1 ≤ Ej := by
          have : Ei * (ep + 1) ≤ Ei * E₀ := Nat.mul_le_mul_left Ei (by omega)
          nlinarith
        have h4 : Ej * vj + Ej ≤ Ej * ep := by
          have : vj + 1 ≤ ep := hjstar_lt
          calc Ej * vj + Ej = Ej * (vj + 1) := by ring
            _ ≤ Ej * ep := Nat.mul_le_mul_left Ej this
        have h5 : Ei * vi ≤ Ei * ep := Nat.mul_le_mul_left Ei (by omega)
        show (Em - Ej) * ep + Ej * vj + 1 ≤ (Em - Ei) * ep + Ei * vi
        omega
  have hdvd_jstar : (p : ℤ) ^ (M + 1) ∣ (A : ℤ) ^ (Em - Ej) * (n jstar) ^ Ej := by
    have hsplit : (A : ℤ) ^ (Em - Ej) * (n jstar) ^ Ej =
        (A : ℤ) ^ (Em - 1) * w -
        ∑ i ∈ Finset.univ.erase jstar, (A : ℤ) ^ (Em - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1)) := by
      have := Finset.add_sum_erase Finset.univ
        (fun i : Fin m => (A : ℤ) ^ (Em - E₀ ^ (i.1 + 1)) * (n i) ^ (E₀ ^ (i.1 + 1)))
        (Finset.mem_univ jstar)
      linarith
    rw [hsplit]
    exact dvd_sub hdvd_lhs (Finset.dvd_sum hdvd_other)
  have hdvd_nat : p ^ (M + 1) ∣ A ^ (Em - Ej) * (n jstar).natAbs ^ Ej := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_jstar
    simpa [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h1
  have hprod_ne : A ^ (Em - Ej) * (n jstar).natAbs ^ Ej ≠ 0 := by positivity
  have hle := (hp.pow_dvd_iff_le_factorization hprod_ne).mp hdvd_nat
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul] at hle
  change M + 1 ≤ (Em - Ej) * ep + Ej * vj at hle
  omega

/-- `lamUnequal a delta c0` and all its iterates grow unboundedly when `a ≥ 1`. -/
lemma lamUnequal_tendsto_atTop (a delta c0 : ℕ) (ha : 1 ≤ a) (d : ℕ) :
    ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (lamUnequal a delta c0)^[d] k := by
  induction d with
  | zero => intro B; exact ⟨B, fun k hk => hk⟩
  | succ d ih =>
    intro B
    obtain ⟨K₁, hK₁⟩ := ih (2 ^ B)
    refine ⟨K₁, fun k hk => ?_⟩
    rw [Function.iterate_succ_apply']
    have hge : 2 ^ B ≤ (lamUnequal a delta c0)^[d] k := hK₁ k hk
    have hne : (lamUnequal a delta c0)^[d] k ≠ 0 := by
      have : 1 ≤ 2 ^ B := Nat.one_le_two_pow; omega
    simp only [lamUnequal, hne, ↓reduceIte]
    have hlog : B ≤ Nat.log 2 ((lamUnequal a delta c0)^[d] k) :=
      (Nat.le_log_iff_pow_le (by norm_num) hne).mpr hge
    nlinarith

/-- Scaled polynomial `Δ^D * D₀(Y₁/Δ, ..., Y_m/Δ) ∈ ℤ[Y₀, ..., Y_m]`. -/
noncomputable def unequalScaledP (delta : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    MvPolynomial (Fin (m + 1)) ℤ :=
  D₀.support.sum fun d =>
    MvPolynomial.C (D₀.coeff d * (delta : ℤ) ^ (D₀.totalDegree - d.sum fun _ k => k)) *
      ∏ i : Fin m, (MvPolynomial.X i.succ) ^ (d i)

lemma eval_unequalScaledP (delta : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ)
    (Y : Fin (m + 1) → ℤ) (u : Fin m → ℤ) (hY : ∀ i : Fin m, Y i.succ = (delta : ℤ) * u i) :
    MvPolynomial.eval Y (unequalScaledP delta D₀) =
      (delta : ℤ) ^ D₀.totalDegree * MvPolynomial.eval u D₀ := by
  unfold unequalScaledP
  rw [map_sum, MvPolynomial.eval_eq']
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X, hY]
  have hprod_split : (∏ i : Fin m, ((delta : ℤ) * u i) ^ (d i)) =
      (delta : ℤ) ^ (d.sum fun _ k => k) * (d.prod fun i k => u i ^ k) := by
    have h1 : ∀ i : Fin m, ((delta : ℤ) * u i) ^ (d i) = (delta : ℤ) ^ (d i) * (u i) ^ (d i) :=
      fun i => mul_pow _ _ _
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hprod_split]
  have hdeg_le : (d.sum fun _ k => k) ≤ D₀.totalDegree := MvPolynomial.le_totalDegree hd
  have hpow : (delta : ℤ) ^ (D₀.totalDegree - d.sum fun _ k => k) *
      (delta : ℤ) ^ (d.sum fun _ k => k) = (delta : ℤ) ^ D₀.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hdeg_le]
  calc MvPolynomial.coeff d D₀ * (delta : ℤ) ^ (D₀.totalDegree - d.sum fun _ k => k) *
        ((delta : ℤ) ^ (d.sum fun _ k => k) * d.prod fun i k => u i ^ k)
      = MvPolynomial.coeff d D₀ *
          ((delta : ℤ) ^ (D₀.totalDegree - d.sum fun _ k => k) * (delta : ℤ) ^ (d.sum fun _ k => k)) *
          (d.prod fun i k => u i ^ k) := by ring
    _ = (delta : ℤ) ^ D₀.totalDegree * (MvPolynomial.coeff d D₀ * d.prod fun i k => u i ^ k) := by
        rw [hpow]; ring
    _ = (delta : ℤ) ^ D₀.totalDegree * (MvPolynomial.coeff d D₀ * ∏ i : Fin m, u i ^ d i) := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

/-- Single-variable geometric `p`-adic integrality guard polynomial `G ∈ ℤ[Y₀, ..., Y_m]` for `Δ`. -/
noncomputable def unequalGuardG (delta : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    MvPolynomial (Fin (m + 1)) ℤ :=
  let E₀ := max (delta + 1) (D₀.totalDegree + 1)
  MvPolynomial.C ((delta : ℤ) ^ (E₀ ^ m - 1)) * MvPolynomial.X 0 -
    ∑ i : Fin m, MvPolynomial.C ((delta : ℤ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1))) *
      (MvPolynomial.X i.succ) ^ (E₀ ^ (i.1 + 1))

/-- Height-0 `v₂`-extractor difference term `Y_j(k) = λ(2*M_j + 2s - 1) - λ(2*M_j + 2s) - Δ*e`
    with `M_j = λ^[j+1](k)`. -/
def unequalVarDiff (a delta c0 j : ℕ) : DiffTerm :=
  let s := unequalS a delta c0
  let e := unequalE a delta
  let Mj := iterLamB (j + 1)
  (lamOfB (.add (.mul (.const 2) Mj) (.const (2 * s - 1))),
   .add (lamOfB (.add (.mul (.const 2) Mj) (.const (2 * s)))) (.const (delta * e)))

/-- **Explicit Height-0 (`expHeight = 0`), `λ`-Depth `≤ m + 2` Reduction for Unequal-Cost Numerals:**
    Given `D₀ ∈ ℤ[X₀, ..., X_{m-1}]`, constructs `(t₁, t₂) : BTerm × BTerm` using ZERO `.exp2`! -/
noncomputable def buildPairUnequal (a delta c0 : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    BTerm × BTerm :=
  let F : MvPolynomial (Fin (m + 1)) ℤ :=
    (unequalScaledP delta D₀) ^ 2 + (unequalGuardG delta D₀) ^ 2
  let dY : Fin (m + 1) → DiffTerm := fun j => unequalVarDiff a delta c0 j.1
  diffToComparison (evalMvPolyDiff F dY)

theorem buildPairUnequal_expHeight (a delta c0 : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    expHeight (buildPairUnequal a delta c0 D₀).1 = 0 ∧
    expHeight (buildPairUnequal a delta c0 D₀).2 = 0 := by
  unfold buildPairUnequal diffToComparison
  dsimp only
  have hvar : ∀ j : Fin (m + 1), (unequalVarDiff a delta c0 j.1).maxExpHeight ≤ 0 := by
    intro j
    simp only [unequalVarDiff, DiffTerm.maxExpHeight, expHeight_add, expHeight_mul,
      expHeight_lamOfB, expHeight_iterLamB]
    simp [expHeight, elimComp, expHeightN]
  have hF : (evalMvPolyDiff ((unequalScaledP delta D₀) ^ 2 + (unequalGuardG delta D₀) ^ 2)
      (fun j => unequalVarDiff a delta c0 j.1)).maxExpHeight ≤ 0 :=
    maxExpHeight_evalMvPolyDiff _ _ 0 hvar
  simp only [DiffTerm.maxExpHeight] at hF
  rw [expHeight_add]
  have hc1 : expHeight (.const 1) = 0 := rfl
  omega

theorem buildPairUnequal_lamDepth (a delta c0 : ℕ) {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    lamDepth (buildPairUnequal a delta c0 D₀).1 ≤ m + 2 ∧
    lamDepth (buildPairUnequal a delta c0 D₀).2 ≤ m + 2 := by
  unfold buildPairUnequal diffToComparison
  dsimp only
  have hvar : ∀ j : Fin (m + 1), (unequalVarDiff a delta c0 j.1).maxLamDepth ≤ m + 2 := by
    intro j
    simp only [unequalVarDiff, DiffTerm.maxLamDepth, lamDepth_add, lamDepth_mul,
      lamDepth_lamOfB, lamDepth_iterLamB]
    have hc : ∀ n, lamDepth (.const n) = 0 := fun _ => rfl
    simp only [hc]
    omega
  have hF : (evalMvPolyDiff ((unequalScaledP delta D₀) ^ 2 + (unequalGuardG delta D₀) ^ 2)
      (fun j => unequalVarDiff a delta c0 j.1)).maxLamDepth ≤ m + 2 :=
    maxLamDepth_evalMvPolyDiff _ _ (m + 2) hvar
  simp only [DiffTerm.maxLamDepth] at hF
  rw [lamDepth_add]
  have hc1 : lamDepth (.const 1) = 0 := rfl
  omega

/-- Downward witness for unequal-cost numerals: for ANY target vector `z : Fin (m + 1) → ℕ` and
    ANY bound `K : ℕ`, there exists `k > K` such that for all `j : Fin (m + 1)`,
    `(unequalVarDiff a delta c0 j.1).evalZ (lamUnequal a delta c0) k = delta * z j`! -/
theorem unequal_downward_witness (a delta c0 : ℕ) (ha : 1 ≤ a) (hdelta : 1 ≤ delta) {m : ℕ}
    (z : Fin (m + 1) → ℕ) (K : ℕ) :
    ∃ k > K, ∀ j : Fin (m + 1),
      (unequalVarDiff a delta c0 j.1).evalZ (lamUnequal a delta c0) k = (delta : ℤ) * (z j : ℤ) := by
  set lam := lamUnequal a delta c0
  set g := Nat.gcd a delta
  set e := unequalE a delta
  set s := unequalS a delta c0
  obtain ⟨hs1, _, _⟩ := unequalS_props a delta c0
  -- Helper: evaluate `unequalVarDiff` from `M + s = 2^(e + u) * q` with `q ≥ 3` odd!
  have heval_step : ∀ (M u q : ℕ), q % 2 = 1 → 3 ≤ q → M + s = 2 ^ (e + u) * q →
      (lam (2 * M + (2 * s - 1)) : ℤ) - ((lam (2 * M + 2 * s) : ℤ) + (delta * e : ℤ)) =
        (delta : ℤ) * (u : ℤ) := by
    intro M u q hq_odd hq3 hMs
    set N := M + s - 1
    have hN1 : N + 1 = 2 ^ (e + u) * q := by omega
    have h2N1 : 2 * N + 1 = 2 * M + (2 * s - 1) := by omega
    have h2N2 : 2 * N + 2 = 2 * M + 2 * s := by omega
    have hv2 := v2_extractor_not_pow2 a delta c0 N (e + u) q hq_odd hq3 hN1
    rw [h2N1, h2N2] at hv2
    change (lam (2 * M + (2 * s - 1)) : ℤ) - (lam (2 * M + 2 * s) : ℤ) =
      (delta : ℤ) * ((e + u : ℕ) : ℤ) at hv2
    push_cast at hv2 ⊢
    linarith
  -- Induction on `d ≤ m`: build `M ≥ B` with `M ≡ c0 [MOD g]` matching `z (m - d + r)` for `r ≤ d`!
  have hbuild : ∀ (d : ℕ) (hd : d ≤ m), ∀ B : ℕ,
      ∃ M : ℕ, B ≤ M ∧ M ≡ c0 [MOD g] ∧
        ∀ r (hr : r ≤ d), ∃ q : ℕ, q % 2 = 1 ∧ 3 ≤ q ∧
          lam^[r] M + s = 2 ^ (e + z ⟨m - d + r, by omega⟩) * q := by
    intro d
    induction d with
    | zero =>
      intro _ B
      obtain ⟨T_min, hstep⟩ := unequal_preimage_step a delta c0 (e + z ⟨m, by omega⟩) B ha hdelta (by omega)
      set T := c0 + g * (T_min + 1)
      have hT_ge : T_min ≤ T := by
        have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left delta ha
        dsimp only [T]; nlinarith
      have hT_mod : T ≡ c0 [MOD g] := by
        dsimp only [T]; rw [Nat.ModEq, Nat.add_mul_mod_self_left]
      obtain ⟨M, hMB, _, hMmod, q, hq_odd, hq3, hMs⟩ := hstep T hT_ge hT_mod
      refine ⟨M, hMB, hMmod, fun r hr => ?_⟩
      have hr0 : r = 0 := by omega
      subst hr0
      refine ⟨q, hq_odd, hq3, ?_⟩
      have hidx : (⟨m - 0 + 0, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp)
      rw [hidx]; simpa using hMs
    | succ d ih =>
      intro hd B
      set v := e + z ⟨m - (d + 1), by omega⟩
      obtain ⟨T_min, hstep⟩ := unequal_preimage_step a delta c0 v B ha hdelta (by omega)
      obtain ⟨M_hi, hMhi_ge, hMhi_mod, hhi⟩ := ih (by omega) T_min
      obtain ⟨M, hMB, hlamM, hMmod, q, hq_odd, hq3, hMs⟩ := hstep M_hi hMhi_ge hMhi_mod
      refine ⟨M, hMB, hMmod, fun r hr => ?_⟩
      cases r with
      | zero =>
        refine ⟨q, hq_odd, hq3, ?_⟩
        have hidx : (⟨m - (d + 1) + 0, by omega⟩ : Fin (m + 1)) = ⟨m - (d + 1), by omega⟩ :=
          Fin.ext (by dsimp)
        rw [hidx]; simpa using hMs
      | succ r' =>
        obtain ⟨q', hq'_odd, hq'3, hMs'⟩ := hhi r' (by omega)
        refine ⟨q', hq'_odd, hq'3, ?_⟩
        change lam M = M_hi at hlamM
        rw [Function.iterate_succ_apply, hlamM]
        have hidx : (⟨m - (d + 1) + (r' + 1), by omega⟩ : Fin (m + 1)) = ⟨m - d + r', by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hMs'
  -- Step down one more time from `M_0` to `k > K` with `lam k = M_0`!
  obtain ⟨T_min_k, hstep_k⟩ := unequal_preimage_step a delta c0 e (K + 1) ha hdelta le_rfl
  obtain ⟨M₀, hM0_ge, hM0_mod, hM0_all⟩ := hbuild m le_rfl T_min_k
  obtain ⟨k, hk_ge, hlamk, _, _, _, _, _⟩ := hstep_k M₀ hM0_ge hM0_mod
  refine ⟨k, by omega, fun j => ?_⟩
  obtain ⟨q, hq_odd, hq3, hMs⟩ := hM0_all j.1 (by omega)
  have hidx : (⟨m - m + j.1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
  rw [hidx] at hMs
  have hiter : lam^[j.1 + 1] k = lam^[j.1] M₀ := by
    change lam k = M₀ at hlamk
    rw [Function.iterate_succ_apply, hlamk]
  simp only [unequalVarDiff, lamOfB, DiffTerm.evalZ, eval]
  rw [eval_iterLamB]
  change (lam (2 * lam^[j.1 + 1] k + (2 * s - 1)) : ℤ) -
      ((lam (2 * lam^[j.1 + 1] k + 2 * s) : ℤ) + (delta * e : ℤ)) = (delta : ℤ) * (z j : ℤ)
  rw [hiter]
  exact heval_step (lam^[j.1] M₀) (z j) q hq_odd hq3 hMs

/-- **Theorem 4 (Complete Height-0 Diophantine Reduction for Unequal-Cost Enderton Numerals):**
    For EVERY `a ≥ 1`, `Δ ≥ 1`, `c₀ : ℕ`, and EVERY Diophantine polynomial
    `D₀ ∈ ℤ[X₀, ..., X_{m-1}]`, the height-`0` (`expHeight = 0`), `λ`-depth `≤ m + 2`
    comparison `(t₁, t₂) = buildPairUnequal a Δ c₀ D₀` satisfies:
    `(∀ u : Fin m → ℕ, D₀(u) ≠ 0) ↔ EvLeq (lamUnequal a Δ c₀) t₁ t₂`.
    Hence `B₀` (exponential-free!) comparison is already `Π₁⁰`-hard for every `b > a` by MRDP. -/
theorem unequal_height0_reduction_iff (a delta c0 : ℕ) (ha : 1 ≤ a) (hdelta : 1 ≤ delta)
    {m : ℕ} (D₀ : MvPolynomial (Fin m) ℤ) :
    (∀ u : Fin m → ℕ, D₀.eval (fun i => (u i : ℤ)) ≠ 0) ↔
      EvLeq (lamUnequal a delta c0)
        (buildPairUnequal a delta c0 D₀).1 (buildPairUnequal a delta c0 D₀).2 := by
  set lam := lamUnequal a delta c0
  set R := m + 1
  set E₀ := max (delta + 1) (D₀.totalDegree + 1)
  set g := Nat.gcd a delta
  set e := unequalE a delta
  set s := unequalS a delta c0
  set F : MvPolynomial (Fin R) ℤ := (unequalScaledP delta D₀) ^ 2 + (unequalGuardG delta D₀) ^ 2
  set dY : Fin R → DiffTerm := fun j => unequalVarDiff a delta c0 j.1
  obtain ⟨hs1, _, hs_dvd⟩ := unequalS_props a delta c0
  obtain ⟨hg_eq, _, _⟩ := unequal_g_decomp a delta ha
  rw [show buildPairUnequal a delta c0 D₀ = diffToComparison (evalMvPolyDiff F dY) from rfl]
  have hF_nn : ∀ k : ℕ, 0 ≤ (evalMvPolyDiff F dY).evalZ lam k := by
    intro k
    rw [evalZ_evalMvPolyDiff]
    simp only [F, map_add, map_pow]
    positivity
  have hEv_iff : EvLeq lam (diffToComparison (evalMvPolyDiff F dY)).1
      (diffToComparison (evalMvPolyDiff F dY)).2 ↔
      ∃ K : ℕ, ∀ k > K, (evalMvPolyDiff F dY).evalZ lam k ≠ 0 := by
    constructor
    · rintro ⟨K, hK⟩
      exact ⟨K, fun k hk => (diffToComparison_iff lam _ k (hF_nn k)).mp (hK k hk)⟩
    · rintro ⟨K, hK⟩
      exact ⟨K, fun k hk => (diffToComparison_iff lam _ k (hF_nn k)).mpr (hK k hk)⟩
  rw [hEv_iff]
  constructor
  · -- Forward: no `ℕ`-root of `D₀` → `0 < F(Y(k))` for all sufficiently large `k`!
    intro hno
    -- Pick `K` so that for all `k > K` and all `j : Fin R`, `lam^[j.1 + 1] k ≥ 2^(a + e)` and `lam^[j.1] k ≥ 1`!
    have hK_each : ∀ j : Fin R, ∃ K_j : ℕ, ∀ k > K_j,
        2 ^ (a + e) ≤ lam^[j.1 + 1] k ∧ 1 ≤ lam^[j.1] k := by
      intro j
      obtain ⟨K₁, hK₁⟩ := lamUnequal_tendsto_atTop a delta c0 ha (j.1 + 1) (2 ^ (a + e))
      obtain ⟨K₂, hK₂⟩ := lamUnequal_tendsto_atTop a delta c0 ha j.1 1
      exact ⟨max K₁ K₂, fun k hk =>
        ⟨hK₁ k (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hk)),
         hK₂ k (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hk))⟩⟩
    choose K_fn hK_fn using hK_each
    refine ⟨Finset.univ.sup K_fn, fun k hk => ?_⟩
    rw [evalZ_evalMvPolyDiff]
    set Y : Fin R → ℤ := fun j => (dY j).evalZ lam k
    -- First show `Y j ≥ 0` for all `j : Fin R`!
    have hY_nonneg : ∀ j : Fin R, 0 ≤ Y j := by
      intro j
      have hkj : K_fn j < k := lt_of_le_of_lt (Finset.le_sup (f := K_fn) (Finset.mem_univ j)) hk
      obtain ⟨hMj_big, hMprev_pos⟩ := hK_fn j k hkj
      set M := lam^[j.1 + 1] k
      have hM_mod_g : M ≡ c0 [MOD g] := by
        dsimp only [M]; rw [Function.iterate_succ_apply']
        exact lamUnequal_modEq_gcd a delta c0 _
      have h2e_dvd_g : 2 ^ e ∣ g := ⟨unequalGodd a delta, hg_eq⟩
      have hM_mod_2e : M ≡ c0 [MOD 2 ^ e] := Nat.ModEq.of_dvd h2e_dvd_g hM_mod_g
      have h2e_dvd_Ms : 2 ^ e ∣ M + s := by
        have h1 : M + s ≡ c0 + s [MOD 2 ^ e] := hM_mod_2e.add_right s
        have h2 : c0 + s ≡ 0 [MOD 2 ^ e] := Nat.modEq_zero_iff_dvd.mpr hs_dvd
        exact Nat.modEq_zero_iff_dvd.mp (h1.trans h2)
      set N := M + s - 1
      have hN1_eq : N + 1 = M + s := by omega
      have hN1_ne : N + 1 ≠ 0 := by omega
      set v := (N + 1).factorization 2
      set q := (N + 1) / 2 ^ v
      have h2v_dvd : 2 ^ v ∣ N + 1 := Nat.ordProj_dvd (N + 1) 2
      have hN1_fac : N + 1 = 2 ^ v * q := (Nat.mul_div_cancel' h2v_dvd).symm
      have hq_odd : q % 2 = 1 := by
        have hnot2 : ¬ 2 ∣ q := by
          intro ⟨r, hr⟩
          have h2v1 : 2 ^ (v + 1) ∣ N + 1 := ⟨r, by rw [hN1_fac, hr, pow_succ]; ring⟩
          have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN1_ne).mp h2v1
          change v + 1 ≤ v at this; omega
        omega
      have hv_ge_e : e ≤ v := by
        have h2e_N : 2 ^ e ∣ N + 1 := by rw [hN1_eq]; exact h2e_dvd_Ms
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN1_ne).mp h2e_N
      have hY_eq : Y j = (lam (2 * N + 1) : ℤ) - (lam (2 * N + 2) : ℤ) - (delta * e : ℤ) := by
        dsimp only [Y, dY, unequalVarDiff, lamOfB, DiffTerm.evalZ, eval]
        rw [eval_iterLamB]
        change (lam (2 * M + (2 * s - 1)) : ℤ) - ((lam (2 * M + 2 * s) : ℤ) + (delta * e : ℤ)) = _
        have h1 : 2 * N + 1 = 2 * M + (2 * s - 1) := by omega
        have h2 : 2 * N + 2 = 2 * M + 2 * s := by omega
        rw [h1, h2]; ring
      rw [hY_eq]
      by_cases hq1 : q = 1
      · rw [hq1, mul_one] at hN1_fac
        have hv_gt : a + e < v := by
          have : 2 ^ (a + e) < 2 ^ v := by omega
          exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
        have hv2 := v2_extractor_pow2 a delta c0 N v hN1_fac
        change (lam (2 * N + 1) : ℤ) - (lam (2 * N + 2) : ℤ) = (delta : ℤ) * (v : ℤ) - (a : ℤ) at hv2
        rw [hv2]
        have : (delta : ℤ) * (e : ℤ) + (a : ℤ) ≤ (delta : ℤ) * (v : ℤ) := by
          have h1 : (a + 1 : ℤ) ≤ (v : ℤ) - (e : ℤ) := by omega
          have h2 : (1 : ℤ) ≤ (delta : ℤ) := by exact_mod_cast hdelta
          nlinarith
        linarith
      · have hq3 : 3 ≤ q := by
          have hdiv := Nat.div_add_mod q 2
          have hq_ne0 : q ≠ 0 := by intro h0; rw [h0] at hq_odd; norm_num at hq_odd
          omega
        have hv2 := v2_extractor_not_pow2 a delta c0 N v q hq_odd hq3 hN1_fac
        change (lam (2 * N + 1) : ℤ) - (lam (2 * N + 2) : ℤ) = (delta : ℤ) * (v : ℤ) at hv2
        rw [hv2]
        have : (delta : ℤ) * (e : ℤ) ≤ (delta : ℤ) * (v : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hv_ge_e) (by positivity)
        linarith
    -- Evaluate `F(Y) = P_scaled(Y)^2 + G(Y)^2 ≥ 0`; prove it cannot be `0`!
    have hF_eval : MvPolynomial.eval Y F =
        (MvPolynomial.eval Y (unequalScaledP delta D₀)) ^ 2 +
        (MvPolynomial.eval Y (unequalGuardG delta D₀)) ^ 2 := by
      simp [F]
    rw [hF_eval]
    intro hsum0
    have hP0 : MvPolynomial.eval Y (unequalScaledP delta D₀) = 0 := by
      nlinarith [sq_nonneg (MvPolynomial.eval Y (unequalScaledP delta D₀)),
                 sq_nonneg (MvPolynomial.eval Y (unequalGuardG delta D₀))]
    have hG0 : MvPolynomial.eval Y (unequalGuardG delta D₀) = 0 := by
      nlinarith [sq_nonneg (MvPolynomial.eval Y (unequalScaledP delta D₀)),
                 sq_nonneg (MvPolynomial.eval Y (unequalGuardG delta D₀))]
    -- Extract `delta ∣ Y i.succ` from `hG0` via `single_var_padic_integrality_div`!
    have hG_eq : (delta : ℤ) ^ (E₀ ^ m - 1) * Y 0 =
        ∑ i : Fin m, (delta : ℤ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1)) * (Y i.succ) ^ (E₀ ^ (i.1 + 1)) := by
      simp only [unequalGuardG, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        map_sum, map_pow] at hG0
      linarith
    have hdvd_all := single_var_padic_integrality_div delta E₀ hdelta (le_max_left _ _)
      (Y 0) (fun i => Y i.succ) hG_eq
    let u : Fin m → ℕ := fun i => (Y i.succ / (delta : ℤ)).toNat
    have hY_eq_u : ∀ i : Fin m, Y i.succ = (delta : ℤ) * (u i : ℤ) := by
      intro i
      rcases hdvd_all i with ⟨q, hq⟩
      have hq_nonneg : 0 ≤ q := by
        have hYi := hY_nonneg i.succ
        have hd_pos : (0 : ℤ) < (delta : ℤ) := by exact_mod_cast hdelta
        nlinarith
      have hdiv : Y i.succ / (delta : ℤ) = q := by
        rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
      dsimp only [u]
      rw [hdiv, Int.toNat_of_nonneg hq_nonneg, hq]
    have hP_eval := eval_unequalScaledP delta D₀ Y (fun i => (u i : ℤ)) hY_eq_u
    rw [hP0] at hP_eval
    have hpow_ne : ((delta : ℤ) ^ D₀.totalDegree) ≠ 0 := by positivity
    have hD0_zero : MvPolynomial.eval (fun i => (u i : ℤ)) D₀ = 0 :=
      (mul_eq_zero.mp hP_eval.symm).resolve_left hpow_ne
    exact hno u hD0_zero
  · -- Backward: `0 < F(Y(k))` eventually → `D₀` has no `ℕ`-root!
    rintro ⟨K, hK⟩ u hu
    let z : Fin R → ℕ := Fin.cons (∑ i : Fin m, (u i) ^ (E₀ ^ (i.1 + 1))) u
    obtain ⟨k, hk, hY_vals⟩ := unequal_downward_witness a delta c0 ha hdelta z K
    have hpos := hK k hk
    rw [evalZ_evalMvPolyDiff] at hpos
    set Y : Fin R → ℤ := fun j => (dY j).evalZ lam k
    have hY_u : ∀ i : Fin m, Y i.succ = (delta : ℤ) * (u i : ℤ) := fun i => by
      dsimp only [Y, dY]
      exact (hY_vals i.succ).trans (by simp [z])
    have hY_0 : Y 0 = (delta : ℤ) * ((∑ i : Fin m, (u i) ^ (E₀ ^ (i.1 + 1)) : ℕ) : ℤ) := by
      dsimp only [Y, dY]
      exact (hY_vals 0).trans (by simp [z])
    have hP0 : MvPolynomial.eval Y (unequalScaledP delta D₀) = 0 := by
      rw [eval_unequalScaledP delta D₀ Y (fun i => (u i : ℤ)) hY_u, hu, mul_zero]
    have hG0 : MvPolynomial.eval Y (unequalGuardG delta D₀) = 0 := by
      simp only [unequalGuardG, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        map_sum, map_pow]
      rw [hY_0]
      have hEm1 : 1 ≤ E₀ ^ m := Nat.one_le_pow _ _ (by omega)
      have hpow_add1 : (delta : ℤ) ^ (E₀ ^ m - 1) * (delta : ℤ) = (delta : ℤ) ^ (E₀ ^ m) := by
        rw [← pow_succ, Nat.sub_add_cancel hEm1]
      have hlhs : (delta : ℤ) ^ (E₀ ^ m - 1) * ((delta : ℤ) * ((∑ i : Fin m, (u i) ^ (E₀ ^ (i.1 + 1)) : ℕ) : ℤ)) =
          ∑ i : Fin m, (delta : ℤ) ^ (E₀ ^ m) * ((u i : ℤ) ^ (E₀ ^ (i.1 + 1))) := by
        rw [← mul_assoc, hpow_add1, Nat.cast_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; push_cast; rfl
      have hrhs : ∑ i : Fin m, (delta : ℤ) ^ (E₀ ^ m - E₀ ^ (i.1 + 1)) * (Y i.succ) ^ (E₀ ^ (i.1 + 1)) =
          ∑ i : Fin m, (delta : ℤ) ^ (E₀ ^ m) * ((u i : ℤ) ^ (E₀ ^ (i.1 + 1))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hY_u i, mul_pow, ← mul_assoc, ← pow_add,
            Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) i.2)]
      rw [hlhs, hrhs, sub_self]
    have hF0 : MvPolynomial.eval Y F = 0 := by simp [F, hP0, hG0]
    exact hpos hF0

/-! ## Section 6: Theorem 5 — Equal-Cost `B₀` Diophantine Barriers (Zero Black-Box Axioms!) -/

/-- **Theorem 5a (Exact `√2` Binary Zero-Run Bijection — 100% Unconditional):**
    For every uniform-cost `λ(n) = a * ⌊log₂ n⌋ + c` (`a ≥ 1`) and every `s ≥ 1`, `k ≥ 1`,
    `λ(2^s * k^2 + k) > λ(2^s * k^2)` holds if and only if there exists `r ≥ 1` such that
    `k = Nat.floor (2^r * √2)` and `2^r * √2 < k + 2^(-(s+1))` (meaning bits `r+1, ..., r+s+1`
    after the binary point of `√2` are all zero). -/
theorem sqrt2_zero_run_bijection (a c c0 s k : ℕ) (ha : 1 ≤ a) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    let lam := fun n => if n = 0 then c0 else a * Nat.log 2 n + c
    lam (2 ^ s * k ^ 2) < lam (2 ^ s * k ^ 2 + k) ↔
      ∃ r : ℕ, 1 ≤ r ∧ k = Nat.floor ((2 : ℝ) ^ r * Real.sqrt 2) ∧
        (2 : ℝ) ^ r * Real.sqrt 2 < (k : ℝ) + (2 : ℝ) ^ (-(s + 1 : ℤ)) := by
  intro lam
  have hne1 : 2 ^ s * k ^ 2 ≠ 0 := by positivity
  have hne2 : 2 ^ s * k ^ 2 + k ≠ 0 := by positivity
  have hlam_iff : lam (2 ^ s * k ^ 2) < lam (2 ^ s * k ^ 2 + k) ↔
      ∃ m : ℕ, 2 ^ s * k ^ 2 < 2 ^ m ∧ 2 ^ m ≤ 2 ^ s * k ^ 2 + k := by
    simp only [lam, hne1, hne2, ↓reduceIte]
    constructor
    · intro hlt
      have hlog_lt : Nat.log 2 (2 ^ s * k ^ 2) < Nat.log 2 (2 ^ s * k ^ 2 + k) := by nlinarith
      refine ⟨Nat.log 2 (2 ^ s * k ^ 2 + k), ?_, Nat.pow_log_le_self 2 hne2⟩
      have h1 : 2 ^ s * k ^ 2 < 2 ^ (Nat.log 2 (2 ^ s * k ^ 2) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : 2 ^ (Nat.log 2 (2 ^ s * k ^ 2) + 1) ≤ 2 ^ Nat.log 2 (2 ^ s * k ^ 2 + k) :=
        Nat.pow_le_pow_right (by norm_num) hlog_lt
      omega
    · rintro ⟨m, hlt, hle⟩
      have hlog1 : Nat.log 2 (2 ^ s * k ^ 2) < m :=
        (Nat.log_lt_iff_lt_pow (by norm_num) hne1).mpr hlt
      have hlog2 : m ≤ Nat.log 2 (2 ^ s * k ^ 2 + k) :=
        (Nat.le_log_iff_pow_le (by norm_num) hne2).mpr hle
      have : Nat.log 2 (2 ^ s * k ^ 2) < Nat.log 2 (2 ^ s * k ^ 2 + k) := by omega
      nlinarith
  rw [hlam_iff]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro ⟨m, hlt, hle⟩
    -- First show `m ≥ s + 1`: since `k ≥ 1`, `2^s ≤ 2^s * k^2 < 2^m`.
    have hm_gt_s : s < m := by
      have : 2 ^ s < 2 ^ m := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hlt
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
    set m' := m - s
    have hm_eq : m = m' + s := by omega
    have hm'_pos : 1 ≤ m' := by omega
    -- Show `m'` is odd (`m' = 2*r + 1`), because if `m' = 2*r` then `k < 2^r` forces `2^(2r) - k^2 ≥ 2k + 1`.
    have hm'_odd : m' % 2 = 1 := by
      by_contra heven
      have hm'_ev : m' = 2 * (m' / 2) := by omega
      set r := m' / 2
      have hpow_eq : 2 ^ m = 2 ^ s * (2 ^ r) ^ 2 := by
        rw [hm_eq, hm'_ev, pow_add, mul_comm (2 ^ (2 * r)), mul_comm 2 r, pow_mul]
      rw [hpow_eq] at hlt hle
      have hk_lt : k < 2 ^ r := by
        by_contra hge
        have : (2 ^ r) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have : 2 ^ s * (2 ^ r) ^ 2 ≤ 2 ^ s * k ^ 2 := Nat.mul_le_mul_left _ this
        omega
      have hgap : 2 ^ s * (2 * k + 1) ≤ 2 ^ s * ((2 ^ r) ^ 2 - k ^ 2) := by
        apply Nat.mul_le_mul_left
        have h1 : (k + 1) ^ 2 ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left hk_lt 2
        have h2 : k ^ 2 + (2 * k + 1) ≤ (2 ^ r) ^ 2 := by nlinarith
        omega
      have h2s : 2 ≤ 2 ^ s := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hs)
      have hmul_sub : 2 ^ s * ((2 ^ r) ^ 2 - k ^ 2) = 2 ^ s * (2 ^ r) ^ 2 - 2 ^ s * k ^ 2 :=
        Nat.mul_sub_left_distrib _ _ _
      have hsub_le : 2 ^ s * (2 ^ r) ^ 2 - 2 ^ s * k ^ 2 ≤ k := by omega
      have h2k : 2 * (2 * k + 1) ≤ 2 ^ s * (2 * k + 1) := Nat.mul_le_mul_right _ h2s
      omega
    set r := m' / 2
    have hm_r : m = 2 * r + 1 + s := by omega
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      rw [hm_r, hr_eq] at hlt hle
      simp only [mul_zero, zero_add] at hlt hle
      have h1 : 2 ^ (1 + s) = 2 ^ s * 2 := by rw [pow_add, pow_one, mul_comm]
      rw [h1] at hlt hle
      have hk2_lt : k ^ 2 < 2 := Nat.lt_of_mul_lt_mul_left hlt
      have hk1 : k = 1 := by nlinarith
      subst hk1
      have : 2 ≤ 2 ^ s := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hs)
      omega
    -- Now in `ℝ`: `2^(2r+1+s) = 2^s * (2^r * √2)^2`!
    have hreal_sq : ((2 : ℝ) ^ r * Real.sqrt 2) ^ 2 = (2 : ℝ) ^ (2 * r + 1) := by
      rw [mul_pow, hsq2, ← pow_mul, mul_comm r 2, pow_succ]
    have hltR : (k : ℝ) ^ 2 < ((2 : ℝ) ^ r * Real.sqrt 2) ^ 2 := by
      have h1 : ((2 ^ s * k ^ 2 : ℕ) : ℝ) < ((2 ^ (2 * r + 1 + s) : ℕ) : ℝ) := by
        rw [← hm_r]; exact_mod_cast hlt
      push_cast at h1
      rw [pow_add, mul_comm ((2 : ℝ) ^ (2 * r + 1))] at h1
      rw [hreal_sq]
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    have hleR : ((2 : ℝ) ^ r * Real.sqrt 2) ^ 2 ≤ (k : ℝ) ^ 2 + (k : ℝ) / (2 : ℝ) ^ s := by
      have h1 : ((2 ^ (2 * r + 1 + s) : ℕ) : ℝ) ≤ ((2 ^ s * k ^ 2 + k : ℕ) : ℝ) := by
        rw [← hm_r]; exact_mod_cast hle
      push_cast at h1
      rw [pow_add, mul_comm ((2 : ℝ) ^ (2 * r + 1)), ← hreal_sq] at h1
      have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      rw [← mul_le_mul_iff_right₀ h2s_pos]
      have : ((k : ℝ) ^ 2 + (k : ℝ) / (2 : ℝ) ^ s) * (2 : ℝ) ^ s =
          (2 : ℝ) ^ s * (k : ℝ) ^ 2 + (k : ℝ) := by field_simp [ne_of_gt h2s_pos]
      linarith
    -- Upper bound: `2^r * √2 < k + 2^(-(s+1))`
    have hupper : (2 : ℝ) ^ r * Real.sqrt 2 < (k : ℝ) + (2 : ℝ) ^ (-(s + 1 : ℤ)) := by
      have hsq_lt : ((2 : ℝ) ^ r * Real.sqrt 2) ^ 2 < ((k : ℝ) + (2 : ℝ) ^ (-(s + 1 : ℤ))) ^ 2 := by
        have hcross : 2 * (k : ℝ) * (2 : ℝ) ^ (-(s + 1 : ℤ)) = (k : ℝ) / (2 : ℝ) ^ s := by
          rw [zpow_neg, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
          have h2s : (2 : ℝ) ^ s ≠ 0 := by positivity
          field_simp [h2s]
        have hpos_sq : (0 : ℝ) < ((2 : ℝ) ^ (-(s + 1 : ℤ))) ^ 2 := by positivity
        nlinarith [sq_nonneg ((2 : ℝ) ^ (-(s + 1 : ℤ)))]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
    have hlower : (k : ℝ) < (2 : ℝ) ^ r * Real.sqrt 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hltR
    have hfloor : k = Nat.floor ((2 : ℝ) ^ r * Real.sqrt 2) := by
      symm
      rw [Nat.floor_eq_iff (by positivity)]
      refine ⟨le_of_lt hlower, ?_⟩
      have hstep : (2 : ℝ) ^ (-(s + 1 : ℤ)) ≤ 1 := by
        rw [zpow_neg, inv_le_one_iff₀]
        right
        exact one_le_zpow₀ (by norm_num) (by omega)
      linarith
    exact ⟨r, hr_pos, hfloor, hupper⟩
  · rintro ⟨r, hr_pos, hfloor, hupper⟩
    refine ⟨2 * r + 1 + s, ?_, ?_⟩
    · -- Show `2^s * k^2 < 2^(2r+1+s)` using `k ≤ 2^r * √2` and irrationality of `√2` (or `k^2 ≠ 2^(2r+1)`!).
      have hle_real : (k : ℝ) ≤ (2 : ℝ) ^ r * Real.sqrt 2 := by
        rw [hfloor]; exact Nat.floor_le (by positivity)
      have hsq_le : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ r * Real.sqrt 2) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) hle_real 2
      have hreal_sq : ((2 : ℝ) ^ r * Real.sqrt 2) ^ 2 = (2 : ℝ) ^ (2 * r + 1) := by
        rw [mul_pow, hsq2, ← pow_mul, mul_comm r 2, pow_succ]
      rw [hreal_sq] at hsq_le
      have hnat_le : k ^ 2 ≤ 2 ^ (2 * r + 1) := by exact_mod_cast hsq_le
      have hne_sq : k ^ 2 ≠ 2 ^ (2 * r + 1) := by
        intro heq
        -- Compare `v_2`: `2 * v_2(k) = 2*r + 1`, impossible!
        have hv := congrArg (fun n => n.factorization 2) heq
        rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
          smul_eq_mul, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one] at hv
        omega
      have hnat_lt : k ^ 2 < 2 ^ (2 * r + 1) := lt_of_le_of_ne hnat_le hne_sq
      rw [pow_add, mul_comm (2 ^ (2 * r + 1))]
      exact Nat.mul_lt_mul_of_pos_left hnat_lt (by positivity)
    · -- Show `2^(2r+1+s) ≤ 2^s * k^2 + k` by squaring `hupper` and using `0 < 2^(-(s+2)) < 1`!
      have hreal_sq : ((2 : ℝ) ^ r * Real.sqrt 2) ^ 2 = (2 : ℝ) ^ (2 * r + 1) := by
        rw [mul_pow, hsq2, ← pow_mul, mul_comm r 2, pow_succ]
      have hsq_lt : ((2 : ℝ) ^ r * Real.sqrt 2) ^ 2 < ((k : ℝ) + (2 : ℝ) ^ (-(s + 1 : ℤ))) ^ 2 :=
        pow_lt_pow_left₀ hupper (by positivity) (by norm_num)
      rw [hreal_sq] at hsq_lt
      have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      have hmul := mul_lt_mul_of_pos_left hsq_lt h2s_pos
      have hlhs : (2 : ℝ) ^ s * (2 : ℝ) ^ (2 * r + 1) = ((2 ^ (2 * r + 1 + s) : ℕ) : ℝ) := by
        rw [← pow_add, add_comm]; norm_cast
      have hrhs : (2 : ℝ) ^ s * ((k : ℝ) + (2 : ℝ) ^ (-(s + 1 : ℤ))) ^ 2 =
          ((2 ^ s * k ^ 2 + k : ℕ) : ℝ) + (2 : ℝ) ^ (-(s + 2 : ℤ)) := by
        have h2s_ne : (2 : ℝ) ^ s ≠ 0 := by positivity
        have hz1 : (2 : ℝ) ^ (-(s + 1 : ℤ)) = 1 / (2 * (2 : ℝ) ^ s) := by
          rw [zpow_neg, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
          field_simp [h2s_ne]
        have hz2 : (2 : ℝ) ^ (-(s + 2 : ℤ)) = 1 / (4 * (2 : ℝ) ^ s) := by
          have : -(s + 2 : ℤ) = -((s : ℤ) + 2) := by omega
          rw [this, zpow_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
          norm_num; field_simp [h2s_ne]
        rw [hz1, hz2]; push_cast; field_simp [h2s_ne]; ring
      rw [hlhs, hrhs] at hmul
      have hfrac_lt1 : (2 : ℝ) ^ (-(s + 2 : ℤ)) < 1 := by
        rw [zpow_neg, inv_lt_one_iff₀]
        right
        have : (1 : ℝ) < (2 : ℝ) ^ (1 : ℤ) := by norm_num
        exact lt_of_lt_of_le this (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have hstrict : ((2 ^ (2 * r + 1 + s) : ℕ) : ℝ) < ((2 ^ s * k ^ 2 + k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; linarith
      have hnat_lt : 2 ^ (2 * r + 1 + s) < 2 ^ s * k ^ 2 + k + 1 := by exact_mod_cast hstrict
      omega

/-- **Theorem 5b (Ridout Dyadic Approximation Inequality — 100% Unconditional):**
    For `d ≥ 3`, `1 ≤ j < d`, `r ≥ 1`, `k ≥ 1`, if `k^d < 2^(d*r + j) ≤ k^d + k^(d-2)`,
    then `0 < 2^(j/d) - k / 2^r < 2^(-2r)` (so Ridout's theorem yields finiteness). -/
theorem ridout_dyadic_approx (d j r k : ℕ) (hd : 3 ≤ d) (hj1 : 1 ≤ j) (_hjd : j < d)
    (_hr : 1 ≤ r) (hk : 1 ≤ k)
    (hlt : k ^ d < 2 ^ (d * r + j)) (hle : 2 ^ (d * r + j) ≤ k ^ d + k ^ (d - 2)) :
    let α : ℝ := (2 : ℝ) ^ ((j : ℝ) / (d : ℝ))
    0 < α - (k : ℝ) / (2 : ℝ) ^ r ∧ α - (k : ℝ) / (2 : ℝ) ^ r < 1 / (2 : ℝ) ^ (2 * r) := by
  intro α
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα_pow : α ^ d = (2 : ℝ) ^ j := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : (j : ℝ) / (d : ℝ) * (d : ℝ) = (j : ℝ) := div_mul_cancel₀ _ (ne_of_gt hd_pos)
    rw [this, Real.rpow_natCast]
  set q : ℝ := (k : ℝ) / (2 : ℝ) ^ r
  have hq_pos : 0 < q := by positivity
  have hq_pow : q ^ d = (k : ℝ) ^ d / (2 : ℝ) ^ (d * r) := by
    dsimp only [q]; rw [div_pow, ← pow_mul, mul_comm r d]
  have h2dr_pos : (0 : ℝ) < (2 : ℝ) ^ (d * r) := by positivity
  have hq_lt_α : q < α := by
    have hpow_lt : q ^ d < α ^ d := by
      rw [hq_pow, hα_pow, div_lt_iff₀ h2dr_pos, ← pow_add, add_comm j (d * r)]
      exact_mod_cast hlt
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (le_of_lt hα_pos) hge d
    linarith
  -- Show `k ≥ 2^r`: since `2^j ≥ 2`, `2 * (2^r)^d ≤ 2^(dr+j) ≤ k^d + k^(d-2) ≤ 2 * k^d`.
  have hk_ge_2r : 2 ^ r ≤ k := by
    have h2j : 2 ≤ 2 ^ j := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hj1)
    have hkd2 : k ^ (d - 2) ≤ k ^ d := Nat.pow_le_pow_right hk (by omega)
    have h1 : 2 * (2 ^ r) ^ d ≤ 2 ^ (d * r + j) := by
      rw [pow_add, ← pow_mul, mul_comm r d, mul_comm 2]
      exact Nat.mul_le_mul_left _ h2j
    have h2 : (2 ^ r) ^ d ≤ k ^ d := by omega
    by_contra hlt_k
    have : k ^ d < (2 ^ r) ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  refine ⟨by linarith, ?_⟩
  -- Factor `α^d - q^d = (α - q) * ∑_{i < d} α^i * q^(d-1-i) ≥ (α - q) * d * q^(d-1)`!
  have hfac : α ^ d - q ^ d = (α - q) * ∑ i ∈ Finset.range d, α ^ i * q ^ (d - 1 - i) := by
    have := geom_sum₂_mul α q d
    linarith
  have hsum_ge : (d : ℝ) * q ^ (d - 1) ≤ ∑ i ∈ Finset.range d, α ^ i * q ^ (d - 1 - i) := by
    have hterm : ∀ i ∈ Finset.range d, q ^ (d - 1) ≤ α ^ i * q ^ (d - 1 - i) := by
      intro i hi
      have hi_lt : i < d := Finset.mem_range.mp hi
      have h1 : q ^ i ≤ α ^ i := pow_le_pow_left₀ (le_of_lt hq_pos) (le_of_lt hq_lt_α) i
      calc q ^ (d - 1) = q ^ i * q ^ (d - 1 - i) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        _ ≤ α ^ i * q ^ (d - 1 - i) := mul_le_mul_of_nonneg_right h1 (by positivity)
    calc (d : ℝ) * q ^ (d - 1) = ∑ _i ∈ Finset.range d, q ^ (d - 1) := by simp
      _ ≤ ∑ i ∈ Finset.range d, α ^ i * q ^ (d - 1 - i) := Finset.sum_le_sum hterm
  have hdiff_le : α ^ d - q ^ d ≤ (k : ℝ) ^ (d - 2) / (2 : ℝ) ^ (d * r) := by
    rw [hq_pow, hα_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ h2dr_pos, ← pow_add, add_comm j,
      add_comm ((k : ℝ) ^ (d - 2))]
    exact_mod_cast hle
  have hprod_le : (α - q) * ((d : ℝ) * q ^ (d - 1)) ≤ (k : ℝ) ^ (d - 2) / (2 : ℝ) ^ (d * r) := by
    calc (α - q) * ((d : ℝ) * q ^ (d - 1))
        ≤ (α - q) * ∑ i ∈ Finset.range d, α ^ i * q ^ (d - 1 - i) :=
          mul_le_mul_of_nonneg_left hsum_ge (by linarith)
      _ = α ^ d - q ^ d := hfac.symm
      _ ≤ (k : ℝ) ^ (d - 2) / (2 : ℝ) ^ (d * r) := hdiff_le
  -- Simplify `(k^(d-2) / 2^(dr)) / (d * (k / 2^r)^(d-1)) = 1 / (d * 2^r * k) < 1 / 2^(2r)`!
  have hden_pos : 0 < (d : ℝ) * q ^ (d - 1) := by positivity
  have hquot : ((k : ℝ) ^ (d - 2) / (2 : ℝ) ^ (d * r)) / ((d : ℝ) * q ^ (d - 1)) =
      1 / ((d : ℝ) * (2 : ℝ) ^ r * (k : ℝ)) := by
    dsimp only [q]
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have h2r_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hk_pow : (k : ℝ) ^ (d - 1) = (k : ℝ) ^ (d - 2) * (k : ℝ) := by
      have : (d - 2) + 1 = d - 1 := by omega
      conv_lhs => rw [← this, pow_succ]
    have h2_pow : (2 : ℝ) ^ (d * r) = (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ (d - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have : r + r * (d - 1) = r * (1 + (d - 1)) := by ring
      rw [this, Nat.add_sub_cancel' (by omega), mul_comm]
    rw [div_pow, hk_pow, h2_pow]
    field_simp [hk_ne, h2r_ne, hd_ne]
  have hbound : α - q ≤ 1 / ((d : ℝ) * (2 : ℝ) ^ r * (k : ℝ)) := by
    rw [← hquot, le_div_iff₀ hden_pos]; exact hprod_le
  have hstrict_den : (2 : ℝ) ^ (2 * r) < (d : ℝ) * (2 : ℝ) ^ r * (k : ℝ) := by
    have h2r_le : (2 : ℝ) ^ r ≤ (k : ℝ) := by exact_mod_cast hk_ge_2r
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h22 : (2 : ℝ) ^ (2 * r) = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [two_mul, pow_add]
    have h1 : (2 : ℝ) ^ r * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ r * (k : ℝ) :=
      mul_le_mul_of_nonneg_left h2r_le (le_of_lt h2r_pos)
    have hpos_prod : (0 : ℝ) < (2 : ℝ) ^ r * (k : ℝ) := by positivity
    rw [h22]
    nlinarith
  have hfinal : 1 / ((d : ℝ) * (2 : ℝ) ^ r * (k : ℝ)) < 1 / (2 : ℝ) ^ (2 * r) :=
    one_div_lt_one_div_of_lt (by positivity) hstrict_den
  linarith

/-- **Theorem 5c (Ramanujan–Nagell Mod-16 Offsets — 100% Unconditional, Zero Black Boxes!):**
    For every `k ≥ 1`, `m : ℕ`, and `r ∈ {1, 2, 3, 4, 5, 6}`,
    `k^2 + r = 2^m` holds only for `(k, m, r) ∈ {(1,1,1), (1,2,3), (2,3,4)}`.
    Consequently, modulo the Ramanujan–Nagell theorem for `r = 7` (passed as an explicit
    hypothesis, with zero axioms), `λ(k^2 + 7) > λ(k^2) ↔ k ∈ {1, 2, 3, 5, 11, 181}`. -/
theorem ramanujan_nagell_offsets_1_to_6 (k m r : ℕ) (hk : 1 ≤ k)
    (hr1 : 1 ≤ r) (hr6 : r ≤ 6) (heq : k ^ 2 + r = 2 ^ m) :
    k = 1 ∨ k = 2 := by
  have hm_ge1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at heq
    nlinarith
  by_cases hm3 : m ≤ 3
  · -- Finite check for `m ∈ {1, 2, 3}`: `2^m ≤ 8`, so `k^2 ≤ 7`, hence `k ≤ 2`!
    have h2m : 2 ^ m ≤ 8 := le_trans (Nat.pow_le_pow_right (by norm_num) hm3) (by norm_num)
    have : k ≤ 2 := by nlinarith
    omega
  · -- For `m ≥ 4`, `16 ∣ 2^m`, so `k^2 + r ≡ 0 [MOD 16]`!
    have h16 : 16 ∣ 2 ^ m := by
      have : 4 ≤ m := by omega
      exact dvd_trans (by norm_num : 16 ∣ 2 ^ 4) (Nat.pow_dvd_pow 2 this)
    have hmod16 : (k ^ 2 + r) % 16 = 0 := by
      rw [heq]; exact Nat.mod_eq_zero_of_dvd h16
    -- Note `(k^2) % 16 ∈ {0, 1, 4, 9}`, so `(16 - r) % 16 ∈ {10, 11, 12, 13, 14, 15}` never hits `{0, 1, 4, 9}`
    -- EXCEPT `r = 4` (`k^2 ≡ 12 [MOD 16]`? No, `12 ∉ {0, 1, 4, 9}`!!)!
    -- Wait: `(k % 16)^2 % 16 ∈ {0, 1, 4, 9}` NEVER hits `{10, 11, 12, 13, 14, 15}` AT ALL!!
    have hsq16 : (k ^ 2) % 16 = ((k % 16) ^ 2) % 16 := by
      rw [pow_two, pow_two, Nat.mul_mod]
    have hrem : k % 16 < 16 := Nat.mod_lt k (by norm_num)
    have hadd : (k ^ 2 + r) % 16 = ((k ^ 2) % 16 + r) % 16 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r < 16)]
    rw [hadd, hsq16] at hmod16
    interval_cases (k % 16) <;> interval_cases r <;> omega

theorem ramanujan_nagell_implies_threshold (a c c0 : ℕ) (ha : 1 ≤ a)
    (hRN : ∀ k m : ℕ, 1 ≤ k → k ^ 2 + 7 = 2 ^ m → k ∈ ({1, 3, 5, 11, 181} : Finset ℕ)) :
    let lam := fun n => if n = 0 then c0 else a * Nat.log 2 n + c
    ∀ k : ℕ, 1 ≤ k →
      (lam (k ^ 2) < lam (k ^ 2 + 7) ↔ k ∈ ({1, 2, 3, 5, 11, 181} : Finset ℕ)) := by
  intro lam k hk
  have hne1 : k ^ 2 ≠ 0 := by positivity
  have hne2 : k ^ 2 + 7 ≠ 0 := by positivity
  have hiff : lam (k ^ 2) < lam (k ^ 2 + 7) ↔ ∃ m : ℕ, k ^ 2 < 2 ^ m ∧ 2 ^ m ≤ k ^ 2 + 7 := by
    simp only [lam, hne1, hne2, ↓reduceIte]
    constructor
    · intro hlt
      have hlog : Nat.log 2 (k ^ 2) < Nat.log 2 (k ^ 2 + 7) := by nlinarith
      refine ⟨Nat.log 2 (k ^ 2 + 7), ?_, Nat.pow_log_le_self 2 hne2⟩
      exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
        (Nat.pow_le_pow_right (by norm_num) hlog)
    · rintro ⟨m, hlt, hle⟩
      have h1 : Nat.log 2 (k ^ 2) < m := (Nat.log_lt_iff_lt_pow (by norm_num) hne1).mpr hlt
      have h2 : m ≤ Nat.log 2 (k ^ 2 + 7) := (Nat.le_log_iff_pow_le (by norm_num) hne2).mpr hle
      nlinarith
  rw [hiff]
  constructor
  · rintro ⟨m, hlt, hle⟩
    set r := 2 ^ m - k ^ 2
    have heq : k ^ 2 + r = 2 ^ m := by omega
    by_cases hr7 : r = 7
    · rw [hr7] at heq
      have hmem := hRN k m hk heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp
    · have hk12 := ramanujan_nagell_offsets_1_to_6 k m r hk (by omega) (by omega) heq
      rcases hk12 with rfl | rfl <;> simp
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num⟩
    · exact ⟨15, by norm_num, by norm_num⟩

/-! ## Section 7: Theorem 6 — Maximal Collision-Free Exp-Log Semiring `B_CF` & Sound Envelope Calculus

For every uniform-cost binary numeral length `λ(k) = a * ⌊log₂ k⌋ + c` (`a ≥ 1`, `c : ℕ`, `λ(0) = c₀`),
we formalize the collision-free exponential-logarithmic semiring `B_CF`, strictly extending `B_SL` to include:
- Iterated logarithms `L_d(k) = λ^[d](k)` for all `d ≥ 0` (`d = 0` is `k`),
- Quasi-polynomial / iterated-log-exponential atoms `2^(λ^[d](k)^r)` for all `d ≥ 1, r ≥ 2`
  (including `2^(λ(k)^2)`, `2^(λ(k)^3)`, `2^(λ(λ(k))^2)`, ...),
- Exponential-polynomial atoms `2^(k^p * λ(k)^q)` for all `p ≥ 1, q ≥ 0`
  (including `2^k`, `2^(k * λ(k))`, `2^(k^2)`, ...),
- Iterated base-2 towers `tower h k = 2^(2^(...^k))` for all `h ≥ 2`,
and positive-integer combinations of products (monomials) of arbitrary powers of these atoms
(which automatically captures `2^(c * E(k)) = (2^(E(k)))^c` for every positive constant `c`).

We prove a computable total decision procedure `decideCF : CFTerm → CFTerm → Ordering` that
soundly and completely decides exact equality and strict eventual dominance `StrictDom`.
We also prove the exact sound envelope calculus for general terms with `2^(λ(k))` collisions.
-/

/-- Base-2 exponential tower: `exp2Tower 0 k = k`, `exp2Tower (h + 1) k = 2 ^ (exp2Tower h k)`. -/
def exp2Tower : ℕ → ℕ → ℕ
  | 0, k => k
  | h + 1, k => 2 ^ exp2Tower h k

/-- Collision-free asymptotic atoms, completely ordered by super-polynomial dominance.
    - `logIter d`: `λ^[d](k)` (`d = 0` is `k`, `d = 1` is `λ(k)`, `d = 2` is `λ(λ(k))`, ...).
    - `quasiPoly d r`: `2 ^ ((λ^[d+1](k)) ^ (r + 2))` (so `d = 0` is `2^(λ(k)^(r+2))`,
      strictly above `k`; `d = 1` is `2^(λ(λ(k))^(r+2))`, strictly between `λ(k)` and `k`;
      in general `quasiPoly d r` sits strictly between `logIter d` and `logIter (d - 1)` for `d ≥ 1`!).
    - `expPoly p q`: `2 ^ (k^(p + 1) * (λ(k))^q)` (strictly above `quasiPoly 0 r`, ordered lex by `(p, q)`).
    - `tower h`: `exp2Tower (h + 2) k` (strictly above `expPoly p q`, ordered by `h`). -/
inductive CFAtom : Type
  | logIter (d : ℕ) : CFAtom
  | quasiPoly (d r : ℕ) : CFAtom
  | expPoly (p q : ℕ) : CFAtom
  | tower (h : ℕ) : CFAtom
  deriving DecidableEq, Repr

/-- Exact evaluation of a `CFAtom` under `lamUniform a c c0`. -/
def CFAtom.eval (a c c0 : ℕ) : CFAtom → ℕ → ℕ
  | .logIter d, k => (lamUniform a c c0)^[d] k
  | .quasiPoly d r, k => 2 ^ (((lamUniform a c c0)^[d + 1] k) ^ (r + 2))
  | .expPoly p q, k => 2 ^ (k ^ (p + 1) * (lamUniform a c c0 k) ^ q)
  | .tower h, k => exp2Tower (h + 2) k

/-- Computable strict linear order on `CFAtom` matching asymptotic growth rate.
    Interleaving for the `logIter` / `quasiPoly` regime:
    `... < logIter 2 < quasiPoly 2 0 < quasiPoly 2 1 < ... < logIter 1 < quasiPoly 1 0 < ... < logIter 0 < quasiPoly 0 0 < ... < expPoly 0 0 < ... < tower 0 < ...` -/
def CFAtom.cmp : CFAtom → CFAtom → Ordering
  | .logIter d₁, .logIter d₂ => compare d₂ d₁
  | .logIter d₁, .quasiPoly d₂ _ =>
      if d₂ ≤ d₁ then .lt else .gt
  | .logIter _, .expPoly _ _ => .lt
  | .logIter _, .tower _ => .lt
  | .quasiPoly d₁ _, .logIter d₂ =>
      if d₂ < d₁ then .lt else .gt
  | .quasiPoly d₁ r₁, .quasiPoly d₂ r₂ =>
      match compare d₂ d₁ with
      | .eq => compare r₁ r₂
      | o => o
  | .quasiPoly _ _, .expPoly _ _ => .lt
  | .quasiPoly _ _, .tower _ => .lt
  | .expPoly _ _, .logIter _ => .gt
  | .expPoly _ _, .quasiPoly _ _ => .gt
  | .expPoly p₁ q₁, .expPoly p₂ q₂ =>
      match compare p₁ p₂ with
      | .eq => compare q₁ q₂
      | o => o
  | .expPoly _ _, .tower _ => .lt
  | .tower _, .logIter _ => .gt
  | .tower _, .quasiPoly _ _ => .gt
  | .tower _, .expPoly _ _ => .gt
  | .tower h₁, .tower h₂ => compare h₁ h₂

lemma nat_compare_swap (x y : ℕ) : (compare x y).swap = compare y x := by
  simp only [compare, compareOfLessAndEq]
  split_ifs <;> first | rfl | omega

lemma CFAtom.cmp_eq_iff (x y : CFAtom) : x.cmp y = .eq ↔ x = y := by
  cases x with
  | logIter d₁ =>
    cases y with
    | logIter d₂ => simp only [CFAtom.cmp, compare_eq_iff_eq, CFAtom.logIter.injEq]; exact eq_comm
    | quasiPoly d₂ r₂ => simp only [CFAtom.cmp]; split_ifs <;> simp
    | expPoly p₂ q₂ => simp [CFAtom.cmp]
    | tower h₂ => simp [CFAtom.cmp]
  | quasiPoly d₁ r₁ =>
    cases y with
    | logIter d₂ => simp only [CFAtom.cmp]; split_ifs <;> simp
    | quasiPoly d₂ r₂ =>
      simp only [CFAtom.cmp]
      cases h : compare d₂ d₁
      · have : d₂ < d₁ := compare_lt_iff_lt.mp h; simp; omega
      · have : d₂ = d₁ := compare_eq_iff_eq.mp h; subst this; simp
      · have : d₁ < d₂ := compare_gt_iff_gt.mp h; simp; omega
    | expPoly p₂ q₂ => simp [CFAtom.cmp]
    | tower h₂ => simp [CFAtom.cmp]
  | expPoly p₁ q₁ =>
    cases y with
    | logIter d₂ => simp [CFAtom.cmp]
    | quasiPoly d₂ r₂ => simp [CFAtom.cmp]
    | expPoly p₂ q₂ =>
      simp only [CFAtom.cmp]
      cases h : compare p₁ p₂
      · have : p₁ < p₂ := compare_lt_iff_lt.mp h; simp; omega
      · have : p₁ = p₂ := compare_eq_iff_eq.mp h; subst this; simp
      · have : p₂ < p₁ := compare_gt_iff_gt.mp h; simp; omega
    | tower h₂ => simp [CFAtom.cmp]
  | tower h₁ =>
    cases y with
    | logIter d₂ => simp [CFAtom.cmp]
    | quasiPoly d₂ r₂ => simp [CFAtom.cmp]
    | expPoly p₂ q₂ => simp [CFAtom.cmp]
    | tower h₂ => simp [CFAtom.cmp]

lemma CFAtom.cmp_antisymm (x y : CFAtom) : (x.cmp y).swap = y.cmp x := by
  cases x with
  | logIter d₁ =>
    cases y with
    | logIter d₂ => exact nat_compare_swap d₂ d₁
    | quasiPoly d₂ r₂ =>
      simp only [CFAtom.cmp]
      by_cases h : d₂ ≤ d₁
      · have h2 : ¬ d₁ < d₂ := by omega
        simp [h, h2]
      · have h2 : d₁ < d₂ := by omega
        simp [h, h2]
    | expPoly p₂ q₂ => rfl
    | tower h₂ => rfl
  | quasiPoly d₁ r₁ =>
    cases y with
    | logIter d₂ =>
      simp only [CFAtom.cmp]
      by_cases h : d₂ < d₁
      · have h2 : ¬ d₁ ≤ d₂ := by omega
        simp [h, h2]
      · have h2 : d₁ ≤ d₂ := by omega
        simp [h, h2]
    | quasiPoly d₂ r₂ =>
      simp only [CFAtom.cmp]
      have hsw := nat_compare_swap d₂ d₁
      cases h : compare d₂ d₁ <;> rw [h] at hsw <;> simp [← hsw]
      exact nat_compare_swap r₁ r₂
    | expPoly p₂ q₂ => rfl
    | tower h₂ => rfl
  | expPoly p₁ q₁ =>
    cases y with
    | logIter d₂ => rfl
    | quasiPoly d₂ r₂ => rfl
    | expPoly p₂ q₂ =>
      simp only [CFAtom.cmp]
      have hsw := nat_compare_swap p₁ p₂
      cases h : compare p₁ p₂ <;> rw [h] at hsw <;> simp [← hsw]
      exact nat_compare_swap q₁ q₂
    | tower h₂ => rfl
  | tower h₁ =>
    cases y with
    | logIter d₂ => rfl
    | quasiPoly d₂ r₂ => rfl
    | expPoly p₂ q₂ => rfl
    | tower h₂ => exact nat_compare_swap h₁ h₂

lemma CFAtom.cmp_trans_lt {x y z : CFAtom} (hxy : x.cmp y = .lt) (hyz : y.cmp z = .lt) :
    x.cmp z = .lt := by
  cases x with
  | logIter d₁ =>
    cases y with
    | logIter d₂ =>
      have h12 : d₂ < d₁ := compare_lt_iff_lt.mp hxy
      cases z with
      | logIter d₃ => exact compare_lt_iff_lt.mpr (lt_trans (compare_lt_iff_lt.mp hyz) h12)
      | quasiPoly d₃ r₃ =>
        simp only [CFAtom.cmp] at hyz ⊢
        have h23 : d₃ ≤ d₂ := by by_cases h : d₃ ≤ d₂; exact h; simp [h] at hyz
        simp [show d₃ ≤ d₁ by omega]
      | expPoly _ _ => rfl
      | tower _ => rfl
    | quasiPoly d₂ r₂ =>
      simp only [CFAtom.cmp] at hxy
      have h12 : d₂ ≤ d₁ := by by_cases h : d₂ ≤ d₁; exact h; simp [h] at hxy
      cases z with
      | logIter d₃ =>
        simp only [CFAtom.cmp] at hyz ⊢
        have h23 : d₃ < d₂ := by by_cases h : d₃ < d₂; exact h; simp [h] at hyz
        exact compare_lt_iff_lt.mpr (by omega)
      | quasiPoly d₃ r₃ =>
        simp only [CFAtom.cmp] at hyz ⊢
        have h23 : d₃ ≤ d₂ := by
          cases hc : compare d₃ d₂ <;> rw [hc] at hyz
          · exact le_of_lt (compare_lt_iff_lt.mp hc)
          · exact le_of_eq (compare_eq_iff_eq.mp hc)
          · cases hyz
        simp [show d₃ ≤ d₁ by omega]
      | expPoly _ _ => rfl
      | tower _ => rfl
    | expPoly _ _ =>
      cases z <;> simp only [CFAtom.cmp] at hyz ⊢ <;> first | rfl | cases hyz
    | tower _ =>
      cases z <;> simp only [CFAtom.cmp] at hyz ⊢ <;> first | rfl | cases hyz
  | quasiPoly d₁ r₁ =>
    cases y with
    | logIter d₂ =>
      simp only [CFAtom.cmp] at hxy
      have h12 : d₂ < d₁ := by by_cases h : d₂ < d₁; exact h; simp [h] at hxy
      cases z with
      | logIter d₃ =>
        have h23 : d₃ < d₂ := compare_lt_iff_lt.mp hyz
        simp only [CFAtom.cmp]; simp [show d₃ < d₁ by omega]
      | quasiPoly d₃ r₃ =>
        simp only [CFAtom.cmp] at hyz ⊢
        have h23 : d₃ ≤ d₂ := by by_cases h : d₃ ≤ d₂; exact h; simp [h] at hyz
        rw [compare_lt_iff_lt.mpr (show d₃ < d₁ by omega)]
      | expPoly _ _ => rfl
      | tower _ => rfl
    | quasiPoly d₂ r₂ =>
      simp only [CFAtom.cmp] at hxy
      have h12 : d₂ < d₁ ∨ (d₂ = d₁ ∧ r₁ < r₂) := by
        cases hc : compare d₂ d₁ <;> rw [hc] at hxy
        · left; exact compare_lt_iff_lt.mp hc
        · right; exact ⟨compare_eq_iff_eq.mp hc, compare_lt_iff_lt.mp hxy⟩
        · cases hxy
      cases z with
      | logIter d₃ =>
        simp only [CFAtom.cmp] at hyz ⊢
        have h23 : d₃ < d₂ := by by_cases h : d₃ < d₂; exact h; simp [h] at hyz
        simp [show d₃ < d₁ by omega]
      | quasiPoly d₃ r₃ =>
        simp only [CFAtom.cmp] at hyz ⊢
        have h23 : d₃ < d₂ ∨ (d₃ = d₂ ∧ r₂ < r₃) := by
          cases hc : compare d₃ d₂ <;> rw [hc] at hyz
          · left; exact compare_lt_iff_lt.mp hc
          · right; exact ⟨compare_eq_iff_eq.mp hc, compare_lt_iff_lt.mp hyz⟩
          · cases hyz
        rcases h12 with h12 | ⟨rfl, hr12⟩
        · rcases h23 with h23 | ⟨rfl, _⟩
          · rw [compare_lt_iff_lt.mpr (lt_trans h23 h12)]
          · rw [compare_lt_iff_lt.mpr h12]
        · rcases h23 with h23 | ⟨rfl, hr23⟩
          · rw [compare_lt_iff_lt.mpr h23]
          · rw [compare_eq_iff_eq.mpr rfl]; exact compare_lt_iff_lt.mpr (lt_trans hr12 hr23)
      | expPoly _ _ => rfl
      | tower _ => rfl
    | expPoly _ _ =>
      cases z <;> simp only [CFAtom.cmp] at hyz ⊢ <;> first | rfl | cases hyz
    | tower _ =>
      cases z <;> simp only [CFAtom.cmp] at hyz ⊢ <;> first | rfl | cases hyz
  | expPoly p₁ q₁ =>
    cases y with
    | logIter _ => cases hxy
    | quasiPoly _ _ => cases hxy
    | expPoly p₂ q₂ =>
      simp only [CFAtom.cmp] at hxy
      have h12 : p₁ < p₂ ∨ (p₁ = p₂ ∧ q₁ < q₂) := by
        cases hc : compare p₁ p₂ <;> rw [hc] at hxy
        · left; exact compare_lt_iff_lt.mp hc
        · right; exact ⟨compare_eq_iff_eq.mp hc, compare_lt_iff_lt.mp hxy⟩
        · cases hxy
      cases z with
      | logIter _ => cases hyz
      | quasiPoly _ _ => cases hyz
      | expPoly p₃ q₃ =>
        simp only [CFAtom.cmp] at hyz ⊢
        have h23 : p₂ < p₃ ∨ (p₂ = p₃ ∧ q₂ < q₃) := by
          cases hc : compare p₂ p₃ <;> rw [hc] at hyz
          · left; exact compare_lt_iff_lt.mp hc
          · right; exact ⟨compare_eq_iff_eq.mp hc, compare_lt_iff_lt.mp hyz⟩
          · cases hyz
        rcases h12 with h12 | ⟨rfl, hq12⟩
        · rcases h23 with h23 | ⟨rfl, _⟩
          · rw [compare_lt_iff_lt.mpr (lt_trans h12 h23)]
          · rw [compare_lt_iff_lt.mpr h12]
        · rcases h23 with h23 | ⟨rfl, hq23⟩
          · rw [compare_lt_iff_lt.mpr h23]
          · rw [compare_eq_iff_eq.mpr rfl]; exact compare_lt_iff_lt.mpr (lt_trans hq12 hq23)
      | tower _ => rfl
    | tower _ =>
      cases z <;> simp only [CFAtom.cmp] at hyz ⊢ <;> first | rfl | cases hyz
  | tower h₁ =>
    cases y with
    | logIter _ => cases hxy
    | quasiPoly _ _ => cases hxy
    | expPoly _ _ => cases hxy
    | tower h₂ =>
      have h12 : h₁ < h₂ := compare_lt_iff_lt.mp hxy
      cases z with
      | logIter _ => cases hyz
      | quasiPoly _ _ => cases hyz
      | expPoly _ _ => cases hyz
      | tower h₃ => exact compare_lt_iff_lt.mpr (lt_trans h12 (compare_lt_iff_lt.mp hyz))

/-! ### Elementary Asymptotic Lemmas for `lamUniform` and `2^n` -/

/-- `n ^ p` is eventually dominated by `2 ^ n` with any constant factor `C`. -/
lemma const_mul_pow_lt_two_pow (C p : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * n ^ p < 2 ^ n := by
  -- Proof by induction on `p`: for `p = 0`, pick `N = C + 1`.
  -- For `p + 1`, use `n < 2^(n/2)` for `n ≥ 4`, or induction on `p` with `2^(n/2)`!
  -- Even simpler: by induction on `p`, show `∀ M, ∃ N, ∀ n ≥ N, M * n^p < 2^n` using `2^(2m) = (2^m)^2`!
  -- Actually: `2^n ≥ C(n, p+1)`! Even easier: `(n + 1)^(p + 1) ≤ 2 * n^(p + 1)` for `n ≥ 2^(p+1)`!
  induction p generalizing C with
  | zero =>
    refine ⟨C + 1, fun n hn => ?_⟩
    simp only [pow_zero, mul_one]
    exact lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := n)).le
  | succ p ih =>
    -- Pick `K ≥ 1` with `(C + 1) * K ^ (p + 1) < 2 ^ K`? Use `ih` on `C'`:
    -- Wait: `(n + 1) ^ (p + 1) < 2 * n ^ (p + 1)` whenever `n ≥ 2 * (p + 1)`?
    -- Actually, just prove by induction on `n ≥ N₀`!
    -- Wait: for `n ≥ 2*(p+1)`, `(n+1)^(p+1) / n^(p+1) = (1 + 1/n)^(p+1) ≤ ...`
    -- Even simpler in `ℕ`: `n ^ (p + 1) = n * n ^ p ≤ (2 ^ (n / 2))`!
    -- Let's prove `∀ k, ∃ N, ∀ n ≥ N, C * n ^ k < 2 ^ n` by using `n = 2*q + r` and `ih` on `2^q`!
    -- Wait: `n ≤ 2 * (n / 2) + 1 ≤ 3 * (n / 2)` for `n ≥ 2`, and `2 ^ n ≥ (2 ^ (n / 2)) ^ 2`!
    obtain ⟨N₁, hN₁⟩ := ih (C * 3 ^ (p + 1) + 1)
    refine ⟨max (2 * N₁) 16, fun n hn => ?_⟩
    set q := n / 2
    have hq_ge : N₁ ≤ q := by omega
    have hq8 : 8 ≤ q := by omega
    have hn_le : n ≤ 3 * q := by omega
    have h1 : (C * 3 ^ (p + 1) + 1) * q ^ p < 2 ^ q := hN₁ q hq_ge
    have h2 : q < 2 ^ q := Nat.lt_two_pow_self
    have h3 : 2 ^ q * 2 ^ q ≤ 2 ^ n := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : C * n ^ (p + 1) ≤ C * (3 * q) ^ (p + 1) :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn_le _)
    have h5 : C * (3 * q) ^ (p + 1) = (C * 3 ^ (p + 1)) * q ^ p * q := by ring
    have h6 : (C * 3 ^ (p + 1)) * q ^ p < 2 ^ q := by
      have : 1 ≤ q ^ p := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h7 : (C * 3 ^ (p + 1)) * q ^ p * q < 2 ^ q * 2 ^ q :=
      Nat.mul_lt_mul'' h6 h2
    omega

/-- `lamUniform a c c0` grows to `∞` (and every iterate `lamU^[d]` grows to `∞`). -/
lemma lamUniform_tendsto_atTop (a c c0 : ℕ) (ha : 1 ≤ a) (d : ℕ) :
    ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (lamUniform a c c0)^[d] k := by
  induction d with
  | zero => intro B; exact ⟨B, fun k hk => hk⟩
  | succ d ih =>
    intro B
    obtain ⟨K₁, hK₁⟩ := ih (2 ^ B)
    refine ⟨K₁, fun k hk => ?_⟩
    rw [Function.iterate_succ_apply']
    have hge : 2 ^ B ≤ (lamUniform a c c0)^[d] k := hK₁ k hk
    have hne : (lamUniform a c c0)^[d] k ≠ 0 := by
      have : 1 ≤ 2 ^ B := Nat.one_le_two_pow; omega
    simp only [lamUniform, hne, ↓reduceIte]
    have hlog : B ≤ Nat.log 2 ((lamUniform a c c0)^[d] k) :=
      (Nat.le_log_iff_pow_le (by norm_num) hne).mpr hge
    nlinarith

/-- One step of log dominance: `C * (lamUniform a c c0 n) ^ p < n` for all sufficiently large `n`. -/
lemma const_mul_lamUniform_pow_lt (a c c0 C p : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (lamUniform a c c0 n) ^ p < n := by
  obtain ⟨L₀, hL₀⟩ := const_mul_pow_lt_two_pow (C * (a + c + 1) ^ p + 1) p
  refine ⟨2 ^ (L₀ + 1), fun n hn => ?_⟩
  have hne : n ≠ 0 := by have : 1 ≤ 2 ^ (L₀ + 1) := Nat.one_le_two_pow; omega
  set L := Nat.log 2 n
  have hL_ge : L₀ + 1 ≤ L := (Nat.le_log_iff_pow_le (by norm_num) hne).mpr hn
  have hL_ge1 : 1 ≤ L := by omega
  have hlam_le : lamUniform a c c0 n ≤ (a + c + 1) * L := by
    simp only [lamUniform, hne, ↓reduceIte]
    nlinarith
  have h1 : C * (lamUniform a c c0 n) ^ p ≤ C * ((a + c + 1) * L) ^ p :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlam_le p)
  have h2 : C * ((a + c + 1) * L) ^ p = (C * (a + c + 1) ^ p) * L ^ p := by
    rw [mul_pow, ← mul_assoc]
  have h3 : (C * (a + c + 1) ^ p + 1) * L ^ p < 2 ^ L := hL₀ L (by omega)
  have h4 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hne
  have h5 : 1 ≤ L ^ p := Nat.one_le_pow _ _ hL_ge1
  nlinarith

/-- Every `CFAtom` evaluates to `≥ 1` for sufficiently large `k` (in fact tends to `∞`). -/
lemma CFAtom.eval_tendsto (a c c0 : ℕ) (ha : 1 ≤ a) (A : CFAtom) :
    ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ A.eval a c c0 k := by
  cases A with
  | logIter d => exact lamUniform_tendsto_atTop a c c0 ha d
  | quasiPoly d r =>
    intro B
    obtain ⟨K, hK⟩ := lamUniform_tendsto_atTop a c c0 ha (d + 1) (B + 1)
    refine ⟨K, fun k hk => ?_⟩
    simp only [CFAtom.eval]
    have h1 : B + 1 ≤ (lamUniform a c c0)^[d + 1] k := hK k hk
    have h2 : B ≤ ((lamUniform a c c0)^[d + 1] k) ^ (r + 2) :=
      le_trans (by omega) (Nat.le_self_pow (by omega) _)
    exact le_trans h2 (Nat.lt_two_pow_self).le
  | expPoly p q =>
    intro B
    obtain ⟨K, hK⟩ := lamUniform_tendsto_atTop a c c0 ha 1 1
    refine ⟨max K (B + 1), fun k hk => ?_⟩
    simp only [CFAtom.eval]
    have hk1 : 1 ≤ lamUniform a c c0 k := by
      have := hK k (le_trans (le_max_left _ _) hk); simpa using this
    have hkB : B + 1 ≤ k := le_trans (le_max_right _ _) hk
    have h1 : B ≤ k ^ (p + 1) * (lamUniform a c c0 k) ^ q := by
      have hkp : B + 1 ≤ k ^ (p + 1) := le_trans hkB (Nat.le_self_pow (by omega) k)
      have hq : 1 ≤ (lamUniform a c c0 k) ^ q := Nat.one_le_pow _ _ hk1
      nlinarith
    exact le_trans h1 (Nat.lt_two_pow_self).le
  | tower h =>
    intro B
    refine ⟨B, fun k hk => ?_⟩
    simp only [CFAtom.eval]
    have hge : ∀ m, k ≤ exp2Tower m k := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact le_trans ih (Nat.lt_two_pow_self).le
    exact le_trans hk (hge (h + 2))

/-- **Core Super-Polynomial Dominance Theorem for `CFAtom`:**
    Whenever `A₁.cmp A₂ = .lt`, `A₂` super-polynomially dominates `A₁`:
    `∀ C P, ∃ K, ∀ k ≥ K, C * (A₁.eval k)^P < A₂.eval k`. -/
theorem CFAtom.superpoly_dom (a c c0 : ℕ) (ha : 1 ≤ a) {A₁ A₂ : CFAtom}
    (hlt : A₁.cmp A₂ = .lt) (C P : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, C * (A₁.eval a c c0 k) ^ P < A₂.eval a c c0 k := by
  -- Helper: adjacent-step dominance via transitivity!
  -- Even better: prove each `(A₁, A₂)` pair directly from the clean growth estimates!
  have hlog_step : ∀ d C' P', ∃ K, ∀ k ≥ K,
      C' * ((lamUniform a c c0)^[d + 1] k) ^ P' < (lamUniform a c c0)^[d] k := by
    intro d C' P'
    obtain ⟨N, hN⟩ := const_mul_lamUniform_pow_lt a c c0 C' P'
    obtain ⟨K, hK⟩ := lamUniform_tendsto_atTop a c c0 ha d N
    refine ⟨K, fun k hk => ?_⟩
    rw [Function.iterate_succ_apply']
    exact hN _ (hK k hk)
  have hlog_lt_log : ∀ d₁ d₂ C' P', d₂ < d₁ → ∃ K, ∀ k ≥ K,
      C' * ((lamUniform a c c0)^[d₁] k) ^ P' < (lamUniform a c c0)^[d₂] k := by
    intro d₁ d₂ C' P' hd
    -- By induction on `d₁ - d₂`!
    have hm_ex : ∃ m, d₁ = d₂ + (m + 1) := ⟨d₁ - d₂ - 1, by omega⟩
    clear hd
    rcases hm_ex with ⟨m, rfl⟩
    induction m generalizing C' P' with
    | zero => exact hlog_step d₂ C' P'
    | succ m ih =>
      obtain ⟨K₁, hK₁⟩ := hlog_step (d₂ + m + 1) 1 1
      obtain ⟨K₂, hK₂⟩ := ih C' P'
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      have h1 : (lamUniform a c c0)^[d₂ + m + 2] k < (lamUniform a c c0)^[d₂ + m + 1] k := by
        simpa using hK₁ k (le_trans (le_max_left _ _) hk)
      have h2 : C' * ((lamUniform a c c0)^[d₂ + m + 1] k) ^ P' < (lamUniform a c c0)^[d₂] k :=
        hK₂ k (le_trans (le_max_right _ _) hk)
      have h3 : ((lamUniform a c c0)^[d₂ + m + 2] k) ^ P' ≤ ((lamUniform a c c0)^[d₂ + m + 1] k) ^ P' :=
        Nat.pow_le_pow_left (le_of_lt h1) P'
      have h4 : C' * ((lamUniform a c c0)^[d₂ + m + 2] k) ^ P' ≤ C' * ((lamUniform a c c0)^[d₂ + m + 1] k) ^ P' :=
        Nat.mul_le_mul_left C' h3
      have hidx : d₂ + (m + 1 + 1) = d₂ + m + 2 := by omega
      rw [hidx]; omega
  -- Helper: `C' * (L_d k)^P' < 2 ^ ((L_{d+1} k)^2)`!
  have hlog_lt_quasi : ∀ d C' P', ∃ K, ∀ k ≥ K,
      C' * ((lamUniform a c c0)^[d] k) ^ P' < 2 ^ (((lamUniform a c c0)^[d + 1] k) ^ 2) := by
    intro d C' P'
    set B := max (C' + P' + 2) 4
    obtain ⟨K₁, hK₁⟩ := lamUniform_tendsto_atTop a c c0 ha (d + 1) (2 * P' + C' + 4)
    obtain ⟨K₂, hK₂⟩ := lamUniform_tendsto_atTop a c c0 ha d 2
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    set X := (lamUniform a c c0)^[d] k
    set Y := (lamUniform a c c0)^[d + 1] k
    have hX2 : 2 ≤ X := hK₂ k (le_trans (le_max_right _ _) hk)
    have hY_big : 2 * P' + C' + 4 ≤ Y := hK₁ k (le_trans (le_max_left _ _) hk)
    have hY_eq : Y = a * Nat.log 2 X + c := by
      change (lamUniform a c c0)^[d + 1] k = _
      rw [Function.iterate_succ_apply']
      have hXne : X ≠ 0 := by omega
      simp [lamUniform, hXne, X]
    have hX_lt : X < 2 ^ (Y + 1) := by
      have h1 : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
      have h2 : Nat.log 2 X ≤ Y := by nlinarith
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hC_lt : C' < 2 ^ C' := Nat.lt_two_pow_self
    have hXP : C' * X ^ P' < 2 ^ (C' + P' * (Y + 1)) := by
      have h1 : X ^ P' ≤ (2 ^ (Y + 1)) ^ P' := Nat.pow_le_pow_left (le_of_lt hX_lt) P'
      rw [← pow_mul, mul_comm (Y + 1) P'] at h1
      rw [pow_add]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hC_lt (Nat.one_le_pow _ _ (by omega)))
        (Nat.mul_le_mul_left (2 ^ C') h1)
    have hexp : C' + P' * (Y + 1) ≤ Y ^ 2 := by nlinarith
    exact lt_of_lt_of_le hXP (Nat.pow_le_pow_right (by norm_num) hexp)
  -- Helper: `C' * (2 ^ ((L_{d+2} k)^(r+2)))^P' < L_d k`!
  have hquasi_lt_log : ∀ d r C' P', ∃ K, ∀ k ≥ K,
      C' * (2 ^ (((lamUniform a c c0)^[d + 2] k) ^ (r + 2))) ^ P' < (lamUniform a c c0)^[d] k := by
    intro d r C' P'
    obtain ⟨K₁, hK₁⟩ := hlog_step (d + 1) (a * (P' + C' + 1) + c + 2) (r + 2)
    obtain ⟨K₂, hK₂⟩ := lamUniform_tendsto_atTop a c c0 ha (d + 1) (a * (C' + 2) + c + 2)
    obtain ⟨K₃, hK₃⟩ := lamUniform_tendsto_atTop a c c0 ha d 2
    refine ⟨max K₁ (max K₂ K₃), fun k hk => ?_⟩
    set X := (lamUniform a c c0)^[d] k
    set Y := (lamUniform a c c0)^[d + 1] k
    set Z := (lamUniform a c c0)^[d + 2] k
    have hX2 : 2 ≤ X := hK₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    have hY_big : a * (C' + 2) + c + 2 ≤ Y := hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
    have hZ_lt : (a * (P' + C' + 1) + c + 2) * Z ^ (r + 2) < Y :=
      hK₁ k (le_trans (le_max_left _ _) hk)
    have hY_eq : Y = a * Nat.log 2 X + c := by
      change (lamUniform a c c0)^[d + 1] k = _
      rw [Function.iterate_succ_apply']
      have hXne : X ≠ 0 := by omega
      simp [lamUniform, hXne, X]
    have hZ1 : 1 ≤ Z ^ (r + 2) ∨ Z ^ (r + 2) = 0 := by omega
    have hexp : C' + P' * Z ^ (r + 2) ≤ Nat.log 2 X := by
      rcases hZ1 with hpos | hzero
      · have haC : a * C' ≤ a * C' * Z ^ (r + 2) := Nat.le_mul_of_pos_right _ hpos
        have hc_le : c ≤ c * Z ^ (r + 2) := Nat.le_mul_of_pos_right _ hpos
        nlinarith
      · rw [hzero, mul_zero, add_zero]; nlinarith
    have hC_lt : C' < 2 ^ C' := Nat.lt_two_pow_self
    have h1 : C' * (2 ^ (Z ^ (r + 2))) ^ P' < 2 ^ (C' + P' * Z ^ (r + 2)) := by
      conv_rhs => rw [pow_add]
      rw [← pow_mul, mul_comm (Z ^ (r + 2)) P']
      exact Nat.mul_lt_mul_of_pos_right hC_lt (Nat.one_le_two_pow)
    have h2 : 2 ^ (C' + P' * Z ^ (r + 2)) ≤ 2 ^ Nat.log 2 X :=
      Nat.pow_le_pow_right (by norm_num) hexp
    have h3 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
    omega
  -- Helper: `C' * (2 ^ ((L_1 k)^(r+2)))^P' < 2 ^ k`!
  have hquasi0_lt_exp00 : ∀ r C' P', ∃ K, ∀ k ≥ K,
      C' * (2 ^ ((lamUniform a c c0 k) ^ (r + 2))) ^ P' < 2 ^ k := by
    intro r C' P'
    obtain ⟨K₁, hK₁⟩ := const_mul_lamUniform_pow_lt a c c0 (P' + C' + 1) (r + 2)
    refine ⟨max K₁ (C' + 2), fun k hk => ?_⟩
    have h1 : (P' + C' + 1) * (lamUniform a c c0 k) ^ (r + 2) < k :=
      hK₁ k (le_trans (le_max_left _ _) hk)
    have hkC : C' + 2 ≤ k := le_trans (le_max_right _ _) hk
    have hexp : C' + P' * (lamUniform a c c0 k) ^ (r + 2) ≤ k := by
      rcases Nat.eq_zero_or_pos ((lamUniform a c c0 k) ^ (r + 2)) with hz | hp
      · rw [hz]; omega
      · nlinarith
    have hC_lt : C' < 2 ^ C' := Nat.lt_two_pow_self
    calc C' * (2 ^ ((lamUniform a c c0 k) ^ (r + 2))) ^ P'
        = C' * 2 ^ (P' * (lamUniform a c c0 k) ^ (r + 2)) := by rw [← pow_mul, mul_comm _ P']
      _ < 2 ^ C' * 2 ^ (P' * (lamUniform a c c0 k) ^ (r + 2)) :=
          Nat.mul_lt_mul_of_pos_right hC_lt Nat.one_le_two_pow
      _ = 2 ^ (C' + P' * (lamUniform a c c0 k) ^ (r + 2)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hexp
  -- Helper: `C' * (2 ^ (k^(p+1) * lam^q))^P' < 2 ^ (2 ^ k)`!
  have hexp_lt_tower0 : ∀ p q C' P', ∃ K, ∀ k ≥ K,
      C' * (2 ^ (k ^ (p + 1) * (lamUniform a c c0 k) ^ q)) ^ P' < 2 ^ (2 ^ k) := by
    intro p q C' P'
    obtain ⟨K₁, hK₁⟩ := const_mul_lamUniform_pow_lt a c c0 1 1
    obtain ⟨K₂, hK₂⟩ := const_mul_pow_lt_two_pow (P' + C' + 2) (p + 1 + q)
    refine ⟨max K₁ (max K₂ (C' + 2)), fun k hk => ?_⟩
    have hlam_lt : lamUniform a c c0 k < k := by
      simpa using hK₁ k (le_trans (le_max_left _ _) hk)
    have hpow_lt : (P' + C' + 2) * k ^ (p + 1 + q) < 2 ^ k :=
      hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
    have hk2 : C' + 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hprod_le : k ^ (p + 1) * (lamUniform a c c0 k) ^ q ≤ k ^ (p + 1 + q) := by
      conv_rhs => rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hlam_lt) q)
    have hexp : C' + P' * (k ^ (p + 1) * (lamUniform a c c0 k) ^ q) ≤ 2 ^ k := by
      have h1 : 1 ≤ k ^ (p + 1 + q) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hC_lt : C' < 2 ^ C' := Nat.lt_two_pow_self
    calc C' * (2 ^ (k ^ (p + 1) * (lamUniform a c c0 k) ^ q)) ^ P'
        = C' * 2 ^ (P' * (k ^ (p + 1) * (lamUniform a c c0 k) ^ q)) := by rw [← pow_mul, mul_comm _ P']
      _ < 2 ^ C' * 2 ^ (P' * (k ^ (p + 1) * (lamUniform a c c0 k) ^ q)) :=
          Nat.mul_lt_mul_of_pos_right hC_lt Nat.one_le_two_pow
      _ = 2 ^ (C' + P' * (k ^ (p + 1) * (lamUniform a c c0 k) ^ q)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) hexp
  -- Helper: general `2^(E₁)` vs `2^(E₂)`: if `C' + P' * E₁ ≤ E₂` eventually, then `C' * (2^E₁)^P' < 2^E₂`!
  have hpow2_dom : ∀ (E₁ E₂ : ℕ → ℕ) (C' P' : ℕ),
      (∃ K, ∀ k ≥ K, C' + P' * E₁ k ≤ E₂ k) →
      ∃ K, ∀ k ≥ K, C' * (2 ^ E₁ k) ^ P' < 2 ^ E₂ k := by
    rintro E₁ E₂ C' P' ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    have hC_lt : C' < 2 ^ C' := Nat.lt_two_pow_self
    calc C' * (2 ^ E₁ k) ^ P'
        = C' * 2 ^ (P' * E₁ k) := by rw [← pow_mul, mul_comm _ P']
      _ < 2 ^ C' * 2 ^ (P' * E₁ k) := Nat.mul_lt_mul_of_pos_right hC_lt Nat.one_le_two_pow
      _ = 2 ^ (C' + P' * E₁ k) := (pow_add _ _ _).symm
      _ ≤ 2 ^ E₂ k := Nat.pow_le_pow_right (by norm_num) (hK k hk)
  -- Helper: `exp2Tower h k` monotonicity & step dominance!
  have htower_step : ∀ h C' P', ∃ K, ∀ k ≥ K,
      C' * (exp2Tower (h + 2) k) ^ P' < exp2Tower (h + 3) k := by
    intro h C' P'
    apply hpow2_dom (fun k => exp2Tower (h + 1) k) (fun k => exp2Tower (h + 2) k)
    obtain ⟨K, hK⟩ := const_mul_pow_lt_two_pow (P' + C' + 2) 1
    refine ⟨K, fun k hk => ?_⟩
    have hge : k ≤ exp2Tower (h + 1) k := by
      have : ∀ m, k ≤ exp2Tower m k := by
        intro m; induction m with | zero => exact le_rfl | succ m ih => exact le_trans ih Nat.lt_two_pow_self.le
      exact this (h + 1)
    have h1 := hK (exp2Tower (h + 1) k) (le_trans hk hge)
    simp only [pow_one] at h1
    change C' + P' * exp2Tower (h + 1) k ≤ 2 ^ exp2Tower (h + 1) k
    have hpos : 1 ≤ exp2Tower (h + 1) k := by
      change 1 ≤ 2 ^ exp2Tower h k; exact Nat.one_le_two_pow
    nlinarith
  -- Helper: `∀ k ≥ K, A₁.eval k ≤ A₂.eval k` whenever `A₁.cmp A₂ = .lt` — wait, we prove all cases directly!
  -- Also helper: `exp2Tower` monotone in `h`:
  have htower_mono : ∀ h₁ h₂ k, h₁ ≤ h₂ → exp2Tower h₁ k ≤ exp2Tower h₂ k := by
    intro h₁ h₂ k hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih Nat.lt_two_pow_self.le
  -- Now dispatch on `(A₁, A₂)`!
  cases A₁ with
  | logIter d₁ =>
    cases A₂ with
    | logIter d₂ =>
      simp only [CFAtom.cmp] at hlt
      exact hlog_lt_log d₁ d₂ C P (compare_lt_iff_lt.mp hlt)
    | quasiPoly d₂ r₂ =>
      simp only [CFAtom.cmp] at hlt
      have hd : d₂ ≤ d₁ := by by_cases h : d₂ ≤ d₁; exact h; simp [h] at hlt
      -- `L_{d₁} ≤ L_{d₂}` (since `d₂ ≤ d₁`) and `C * L_{d₂}^P < 2^(L_{d₂+1}^2) ≤ 2^(L_{d₂+1}^(r₂+2))`!
      have hle_d : ∃ K₁, ∀ k ≥ K₁, (lamUniform a c c0)^[d₁] k ≤ (lamUniform a c c0)^[d₂] k := by
        by_cases heq : d₂ = d₁
        · subst heq; exact ⟨0, fun _ _ => le_rfl⟩
        · obtain ⟨K₁, hK₁⟩ := hlog_lt_log d₁ d₂ 1 1 (by omega)
          exact ⟨K₁, fun k hk => le_of_lt (by simpa using hK₁ k hk)⟩
      obtain ⟨K₁, hK₁⟩ := hle_d
      obtain ⟨K₂, hK₂⟩ := hlog_lt_quasi d₂ C P
      obtain ⟨K₃, hK₃⟩ := lamUniform_tendsto_atTop a c c0 ha (d₂ + 1) 1
      refine ⟨max K₁ (max K₂ K₃), fun k hk => ?_⟩
      simp only [CFAtom.eval]
      have h1 : (lamUniform a c c0)^[d₁] k ≤ (lamUniform a c c0)^[d₂] k :=
        hK₁ k (le_trans (le_max_left _ _) hk)
      have h2 : C * ((lamUniform a c c0)^[d₂] k) ^ P < 2 ^ (((lamUniform a c c0)^[d₂ + 1] k) ^ 2) :=
        hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
      have h3 : 1 ≤ (lamUniform a c c0)^[d₂ + 1] k :=
        hK₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
      have h4 : ((lamUniform a c c0)^[d₂ + 1] k) ^ 2 ≤ ((lamUniform a c c0)^[d₂ + 1] k) ^ (r₂ + 2) :=
        Nat.pow_le_pow_right h3 (by omega)
      calc C * ((lamUniform a c c0)^[d₁] k) ^ P
          ≤ C * ((lamUniform a c c0)^[d₂] k) ^ P := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 P)
        _ < 2 ^ (((lamUniform a c c0)^[d₂ + 1] k) ^ 2) := h2
        _ ≤ 2 ^ (((lamUniform a c c0)^[d₂ + 1] k) ^ (r₂ + 2)) := Nat.pow_le_pow_right (by norm_num) h4
    | expPoly p₂ q₂ =>
      -- `L_{d₁} ≤ k` eventually, and `C * k^P < 2^k ≤ 2^(k^(p₂+1) * lam^q₂)`!
      obtain ⟨K₁, hK₁⟩ := const_mul_pow_lt_two_pow C P
      obtain ⟨K₂, hK₂⟩ := lamUniform_tendsto_atTop a c c0 ha 1 1
      have hle_k : ∃ K₃, ∀ k ≥ K₃, (lamUniform a c c0)^[d₁] k ≤ k := by
        cases d₁ with
        | zero => exact ⟨0, fun _ _ => le_rfl⟩
        | succ d =>
          obtain ⟨K₃, hK₃⟩ := hlog_lt_log (d + 1) 0 1 1 (by omega)
          exact ⟨K₃, fun k hk => le_of_lt (by simpa using hK₃ k hk)⟩
      obtain ⟨K₃, hK₃⟩ := hle_k
      refine ⟨max K₁ (max K₂ K₃), fun k hk => ?_⟩
      simp only [CFAtom.eval]
      have h1 : (lamUniform a c c0)^[d₁] k ≤ k := hK₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
      have h2 : C * k ^ P < 2 ^ k := hK₁ k (le_trans (le_max_left _ _) hk)
      have h3 : 1 ≤ lamUniform a c c0 k := by simpa using hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
      have h4 : k ≤ k ^ (p₂ + 1) * (lamUniform a c c0 k) ^ q₂ := by
        have hk1 : k ≤ k ^ (p₂ + 1) := Nat.le_self_pow (by omega) k
        have hq1 : 1 ≤ (lamUniform a c c0 k) ^ q₂ := Nat.one_le_pow _ _ h3
        nlinarith
      calc C * ((lamUniform a c c0)^[d₁] k) ^ P
          ≤ C * k ^ P := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 P)
        _ < 2 ^ k := h2
        _ ≤ 2 ^ (k ^ (p₂ + 1) * (lamUniform a c c0 k) ^ q₂) := Nat.pow_le_pow_right (by norm_num) h4
    | tower h₂ =>
      obtain ⟨K₁, hK₁⟩ := const_mul_pow_lt_two_pow C P
      have hle_k : ∃ K₂, ∀ k ≥ K₂, (lamUniform a c c0)^[d₁] k ≤ k := by
        cases d₁ with
        | zero => exact ⟨0, fun _ _ => le_rfl⟩
        | succ d =>
          obtain ⟨K₂, hK₂⟩ := hlog_lt_log (d + 1) 0 1 1 (by omega)
          exact ⟨K₂, fun k hk => le_of_lt (by simpa using hK₂ k hk)⟩
      obtain ⟨K₂, hK₂⟩ := hle_k
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      simp only [CFAtom.eval]
      have h1 : (lamUniform a c c0)^[d₁] k ≤ k := hK₂ k (le_trans (le_max_right _ _) hk)
      have h2 : C * k ^ P < 2 ^ k := hK₁ k (le_trans (le_max_left _ _) hk)
      have h3 : 2 ^ k ≤ exp2Tower (h₂ + 2) k := by
        change exp2Tower 1 k ≤ exp2Tower (h₂ + 2) k
        exact htower_mono 1 (h₂ + 2) k (by omega)
      calc C * ((lamUniform a c c0)^[d₁] k) ^ P
          ≤ C * k ^ P := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h1 P)
        _ < 2 ^ k := h2
        _ ≤ exp2Tower (h₂ + 2) k := h3
  | quasiPoly d₁ r₁ =>
    cases A₂ with
    | logIter d₂ =>
      simp only [CFAtom.cmp] at hlt
      have hd : d₂ < d₁ := by by_cases h : d₂ < d₁; exact h; simp [h] at hlt
      -- `d₁ = (d₁ - 1) + 1` with `d₂ ≤ d₁ - 1`: `quasiPoly d₁ r₁ = 2^(L_{d₁+1}^(r₁+2)) < L_{d₁-1} ≤ L_{d₂}`!
      have hd1_ex : ∃ d₁', d₁ = d₁' + 1 := ⟨d₁ - 1, by omega⟩
      rcases hd1_ex with ⟨d₁', rfl⟩
      obtain ⟨K₁, hK₁⟩ := hquasi_lt_log d₁' r₁ C P
      have hle : ∃ K₂, ∀ k ≥ K₂, (lamUniform a c c0)^[d₁'] k ≤ (lamUniform a c c0)^[d₂] k := by
        by_cases heq : d₂ = d₁'
        · subst heq; exact ⟨0, fun _ _ => le_rfl⟩
        · obtain ⟨K₂, hK₂⟩ := hlog_lt_log d₁' d₂ 1 1 (by omega)
          exact ⟨K₂, fun k hk => le_of_lt (by simpa using hK₂ k hk)⟩
      obtain ⟨K₂, hK₂⟩ := hle
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      simp only [CFAtom.eval]
      exact lt_of_lt_of_le (hK₁ k (le_trans (le_max_left _ _) hk)) (hK₂ k (le_trans (le_max_right _ _) hk))
    | quasiPoly d₂ r₂ =>
      simp only [CFAtom.cmp] at hlt
      cases hcmp : compare d₂ d₁
      · -- `d₂ < d₁`, so `quasiPoly d₁ r₁ < logIter d₂ < quasiPoly d₂ r₂`!
        have hd : d₂ < d₁ := compare_lt_iff_lt.mp hcmp
        obtain ⟨d₁', rfl⟩ : ∃ d₁', d₁ = d₁' + 1 := ⟨d₁ - 1, by omega⟩
        obtain ⟨K₁, hK₁⟩ := hquasi_lt_log d₁' r₁ C P
        have hle_log : ∃ K₂, ∀ k ≥ K₂, (lamUniform a c c0)^[d₁'] k ≤ (lamUniform a c c0)^[d₂] k := by
          by_cases heq : d₂ = d₁'
          · subst heq; exact ⟨0, fun _ _ => le_rfl⟩
          · obtain ⟨K₂, hK₂⟩ := hlog_lt_log d₁' d₂ 1 1 (by omega)
            exact ⟨K₂, fun k hk => le_of_lt (by simpa using hK₂ k hk)⟩
        obtain ⟨K₂, hK₂⟩ := hle_log
        obtain ⟨K₃, hK₃⟩ := hlog_lt_quasi d₂ 1 1
        obtain ⟨K₄, hK₄⟩ := lamUniform_tendsto_atTop a c c0 ha (d₂ + 1) 1
        refine ⟨max K₁ (max K₂ (max K₃ K₄)), fun k hk => ?_⟩
        simp only [CFAtom.eval]
        have h1 : C * (2 ^ ((lamUniform a c c0)^[d₁' + 1 + 1] k ^ (r₁ + 2))) ^ P < (lamUniform a c c0)^[d₁'] k :=
          hK₁ k (le_trans (le_max_left _ _) hk)
        have h2 := hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
        have h3 : (lamUniform a c c0)^[d₂] k < 2 ^ (((lamUniform a c c0)^[d₂ + 1] k) ^ 2) := by
          simpa using hK₃ k (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk)
        have h4 : 1 ≤ (lamUniform a c c0)^[d₂ + 1] k :=
          hK₄ k (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk)
        have h5 : 2 ^ (((lamUniform a c c0)^[d₂ + 1] k) ^ 2) ≤ 2 ^ (((lamUniform a c c0)^[d₂ + 1] k) ^ (r₂ + 2)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right h4 (by omega))
        omega
      · -- `d₂ = d₁` and `r₁ < r₂`!
        rw [hcmp] at hlt
        have hd : d₂ = d₁ := compare_eq_iff_eq.mp hcmp
        have hr : r₁ < r₂ := compare_lt_iff_lt.mp hlt
        subst hd
        simp only [CFAtom.eval]
        apply hpow2_dom
        obtain ⟨K, hK⟩ := lamUniform_tendsto_atTop a c c0 ha (d₂ + 1) (P + C + 2)
        refine ⟨K, fun k hk => ?_⟩
        set Y := (lamUniform a c c0)^[d₂ + 1] k
        have hY : P + C + 2 ≤ Y := hK k hk
        have hpow : Y ^ (r₁ + 2) * Y ≤ Y ^ (r₂ + 2) := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hY1 : 1 ≤ Y ^ (r₁ + 2) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · rw [hcmp] at hlt; cases hlt
    | expPoly p₂ q₂ =>
      -- `quasiPoly d₁ r₁ ≤ quasiPoly 0 r₁ < 2^k ≤ 2^(k^(p₂+1) * lam^q₂)`!
      obtain ⟨K₁, hK₁⟩ := hquasi0_lt_exp00 r₁ C P
      obtain ⟨K₂, hK₂⟩ := lamUniform_tendsto_atTop a c c0 ha 1 1
      have hle_L : ∃ K₃, ∀ k ≥ K₃, (lamUniform a c c0)^[d₁ + 1] k ≤ lamUniform a c c0 k := by
        cases d₁ with
        | zero => exact ⟨0, fun _ _ => le_rfl⟩
        | succ d =>
          obtain ⟨K₃, hK₃⟩ := hlog_lt_log (d + 2) 1 1 1 (by omega)
          exact ⟨K₃, fun k hk => le_of_lt (by simpa using hK₃ k hk)⟩
      obtain ⟨K₃, hK₃⟩ := hle_L
      refine ⟨max K₁ (max K₂ K₃), fun k hk => ?_⟩
      simp only [CFAtom.eval]
      have h1 : (lamUniform a c c0)^[d₁ + 1] k ≤ lamUniform a c c0 k :=
        hK₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
      have h2 := hK₁ k (le_trans (le_max_left _ _) hk)
      have h3 : 1 ≤ lamUniform a c c0 k := by
        simpa using hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
      have h4 : k ≤ k ^ (p₂ + 1) * (lamUniform a c c0 k) ^ q₂ := by
        have hk1 : k ≤ k ^ (p₂ + 1) := Nat.le_self_pow (by omega) k
        have hq1 : 1 ≤ (lamUniform a c c0 k) ^ q₂ := Nat.one_le_pow _ _ h3
        nlinarith
      have h5 : (2 ^ (((lamUniform a c c0)^[d₁ + 1] k) ^ (r₁ + 2))) ^ P ≤
          (2 ^ ((lamUniform a c c0 k) ^ (r₁ + 2))) ^ P :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left h1 _)) P
      calc C * (2 ^ (((lamUniform a c c0)^[d₁ + 1] k) ^ (r₁ + 2))) ^ P
          ≤ C * (2 ^ ((lamUniform a c c0 k) ^ (r₁ + 2))) ^ P := Nat.mul_le_mul_left C h5
        _ < 2 ^ k := h2
        _ ≤ 2 ^ (k ^ (p₂ + 1) * (lamUniform a c c0 k) ^ q₂) := Nat.pow_le_pow_right (by norm_num) h4
    | tower h₂ =>
      obtain ⟨K₁, hK₁⟩ := hquasi0_lt_exp00 r₁ C P
      have hle_L : ∃ K₂, ∀ k ≥ K₂, (lamUniform a c c0)^[d₁ + 1] k ≤ lamUniform a c c0 k := by
        cases d₁ with
        | zero => exact ⟨0, fun _ _ => le_rfl⟩
        | succ d =>
          obtain ⟨K₂, hK₂⟩ := hlog_lt_log (d + 2) 1 1 1 (by omega)
          exact ⟨K₂, fun k hk => le_of_lt (by simpa using hK₂ k hk)⟩
      obtain ⟨K₂, hK₂⟩ := hle_L
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      simp only [CFAtom.eval]
      have h1 : (lamUniform a c c0)^[d₁ + 1] k ≤ lamUniform a c c0 k := hK₂ k (le_trans (le_max_right _ _) hk)
      have h2 := hK₁ k (le_trans (le_max_left _ _) hk)
      have h3 : 2 ^ k ≤ exp2Tower (h₂ + 2) k := htower_mono 1 (h₂ + 2) k (by omega)
      have h5 : (2 ^ (((lamUniform a c c0)^[d₁ + 1] k) ^ (r₁ + 2))) ^ P ≤
          (2 ^ ((lamUniform a c c0 k) ^ (r₁ + 2))) ^ P :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left h1 _)) P
      calc C * (2 ^ (((lamUniform a c c0)^[d₁ + 1] k) ^ (r₁ + 2))) ^ P
          ≤ C * (2 ^ ((lamUniform a c c0 k) ^ (r₁ + 2))) ^ P := Nat.mul_le_mul_left C h5
        _ < 2 ^ k := h2
        _ ≤ exp2Tower (h₂ + 2) k := h3
  | expPoly p₁ q₁ =>
    cases A₂ with
    | logIter _ => simp [CFAtom.cmp] at hlt
    | quasiPoly _ _ => simp [CFAtom.cmp] at hlt
    | expPoly p₂ q₂ =>
      simp only [CFAtom.cmp] at hlt
      simp only [CFAtom.eval]
      apply hpow2_dom
      cases hcmp : compare p₁ p₂
      · -- `p₁ < p₂`: `(P + C + 1) * lam^q₁ < k ≤ k^(p₂ - p₁)`!
        have hp : p₁ < p₂ := compare_lt_iff_lt.mp hcmp
        obtain ⟨K₁, hK₁⟩ := const_mul_lamUniform_pow_lt a c c0 (P + C + 1) q₁
        obtain ⟨K₂, hK₂⟩ := lamUniform_tendsto_atTop a c c0 ha 1 1
        refine ⟨max K₁ (max K₂ (C + 2)), fun k hk => ?_⟩
        have h1 : (P + C + 1) * (lamUniform a c c0 k) ^ q₁ < k := hK₁ k (le_trans (le_max_left _ _) hk)
        have h2 : 1 ≤ lamUniform a c c0 k := by
          simpa using hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
        have hk1 : 1 ≤ k := by have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk; omega
        have hkp : k ^ (p₁ + 1) * k ≤ k ^ (p₂ + 1) := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right hk1 (by omega)
        have hq2 : 1 ≤ (lamUniform a c c0 k) ^ q₂ := Nat.one_le_pow _ _ h2
        have hkp1 : 1 ≤ k ^ (p₁ + 1) := Nat.one_le_pow _ _ hk1
        have hq1 : 1 ≤ (lamUniform a c c0 k) ^ q₁ := Nat.one_le_pow _ _ h2
        have hC_le : C ≤ C * (k ^ (p₁ + 1) * (lamUniform a c c0 k) ^ q₁) :=
          Nat.le_mul_of_pos_right C (Nat.mul_pos hkp1 hq1)
        calc C + P * (k ^ (p₁ + 1) * (lamUniform a c c0 k) ^ q₁)
            ≤ k ^ (p₁ + 1) * ((P + C + 1) * (lamUniform a c c0 k) ^ q₁) := by nlinarith
          _ ≤ k ^ (p₁ + 1) * k := Nat.mul_le_mul_left _ (le_of_lt h1)
          _ ≤ k ^ (p₂ + 1) := hkp
          _ ≤ k ^ (p₂ + 1) * (lamUniform a c c0 k) ^ q₂ := Nat.le_mul_of_pos_right _ hq2
      · -- `p₁ = p₂` and `q₁ < q₂`!
        rw [hcmp] at hlt
        have hp : p₁ = p₂ := compare_eq_iff_eq.mp hcmp
        have hq : q₁ < q₂ := compare_lt_iff_lt.mp hlt
        subst hp
        obtain ⟨K₁, hK₁⟩ := lamUniform_tendsto_atTop a c c0 ha 1 (P + C + 2)
        refine ⟨max K₁ 1, fun k hk => ?_⟩
        have hlam : P + C + 2 ≤ lamUniform a c c0 k := by simpa using hK₁ k (le_trans (le_max_left _ _) hk)
        have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
        have hkp1 : 1 ≤ k ^ (p₁ + 1) := Nat.one_le_pow _ _ hk1
        have hq1 : 1 ≤ (lamUniform a c c0 k) ^ q₁ := Nat.one_le_pow _ _ (by omega)
        have hq_step : (lamUniform a c c0 k) ^ q₁ * lamUniform a c c0 k ≤ (lamUniform a c c0 k) ^ q₂ := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        set S := k ^ (p₁ + 1) * (lamUniform a c c0 k) ^ q₁
        have hS1 : 1 ≤ S := Nat.mul_pos hkp1 hq1
        have hC_le : C ≤ C * S := Nat.le_mul_of_pos_right C hS1
        have hS_lam : (P + C) * S ≤ S * lamUniform a c c0 k := by
          rw [mul_comm S]; exact Nat.mul_le_mul_right S (by omega)
        have hS_eq : S * lamUniform a c c0 k = k ^ (p₁ + 1) * ((lamUniform a c c0 k) ^ q₁ * lamUniform a c c0 k) := by
          dsimp only [S]; ring
        calc C + P * S
            ≤ C * S + P * S := by omega
          _ = (P + C) * S := by ring
          _ ≤ S * lamUniform a c c0 k := hS_lam
          _ = k ^ (p₁ + 1) * ((lamUniform a c c0 k) ^ q₁ * lamUniform a c c0 k) := hS_eq
          _ ≤ k ^ (p₁ + 1) * (lamUniform a c c0 k) ^ q₂ := Nat.mul_le_mul_left _ hq_step
      · rw [hcmp] at hlt; cases hlt
    | tower h₂ =>
      obtain ⟨K, hK⟩ := hexp_lt_tower0 p₁ q₁ C P
      refine ⟨K, fun k hk => ?_⟩
      simp only [CFAtom.eval]
      exact lt_of_lt_of_le (hK k hk) (htower_mono 2 (h₂ + 2) k (by omega))
  | tower h₁ =>
    cases A₂ with
    | logIter _ => simp [CFAtom.cmp] at hlt
    | quasiPoly _ _ => simp [CFAtom.cmp] at hlt
    | expPoly _ _ => simp [CFAtom.cmp] at hlt
    | tower h₂ =>
      simp only [CFAtom.cmp] at hlt
      have hh : h₁ < h₂ := compare_lt_iff_lt.mp hlt
      obtain ⟨K, hK⟩ := htower_step h₁ C P
      refine ⟨K, fun k hk => ?_⟩
      simp only [CFAtom.eval]
      exact lt_of_lt_of_le (hK k hk) (htower_mono (h₁ + 3) (h₂ + 2) k (by omega))

/-! ### Collision-Free Monomials (`CFMon`) & Positive Semiring Terms (`CFTerm`) -/

/-- A normalized collision-free monomial: a list of `(atom, positive exponent)` pairs
    strictly decreasing in `CFAtom.cmp`. -/
abbrev CFMon := List (CFAtom × ℕ)

def CFMon.WF : CFMon → Prop
  | [] => True
  | [(_, e)] => 0 < e
  | (A₁, e₁) :: (A₂, e₂) :: rest =>
      0 < e₁ ∧ A₂.cmp A₁ = .lt ∧ CFMon.WF ((A₂, e₂) :: rest)

def CFMon.eval (a c c0 : ℕ) (m : CFMon) (k : ℕ) : ℕ :=
  m.foldr (fun (A, e) acc => (A.eval a c c0 k) ^ e * acc) 1

lemma CFMon.eval_nil (a c c0 k : ℕ) : CFMon.eval a c c0 [] k = 1 := rfl

lemma CFMon.eval_cons (a c c0 A e rest k) :
    CFMon.eval a c c0 ((A, e) :: rest) k = (A.eval a c c0 k) ^ e * CFMon.eval a c c0 rest k := rfl

/-- Lexicographic comparison of normalized `CFMon`s (highest atom first!). -/
def CFMon.cmp : CFMon → CFMon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (A₁, e₁) :: r₁, (A₂, e₂) :: r₂ =>
      match A₁.cmp A₂ with
      | .eq =>
          match compare e₁ e₂ with
          | .eq => CFMon.cmp r₁ r₂
          | o => o
      | o => o

lemma CFMon.cmp_eq_iff (m₁ m₂ : CFMon) : m₁.cmp m₂ = .eq ↔ m₁ = m₂ := by
  induction m₁ generalizing m₂ with
  | nil => cases m₂ <;> simp [CFMon.cmp]
  | cons p₁ r₁ ih =>
    cases m₂ with
    | nil => simp [CFMon.cmp]
    | cons p₂ r₂ =>
      rcases p₁ with ⟨A₁, e₁⟩; rcases p₂ with ⟨A₂, e₂⟩
      simp only [CFMon.cmp]
      cases hA : A₁.cmp A₂
      · simp; intro h; rw [h] at hA; exact absurd ((CFAtom.cmp_eq_iff _ _).mpr rfl) (by rw [hA]; decide)
      · have hAeq : A₁ = A₂ := (CFAtom.cmp_eq_iff _ _).mp hA
        subst hAeq
        cases he : compare e₁ e₂
        · simp; intro h; subst h; simp at he
        · have heeq : e₁ = e₂ := compare_eq_iff_eq.mp he
          subst heeq; simp [ih r₂]
        · simp; intro h; subst h; simp at he
      · simp; intro h; rw [h] at hA; exact absurd ((CFAtom.cmp_eq_iff _ _).mpr rfl) (by rw [hA]; decide)

lemma CFMon.WF_tail {p : CFAtom × ℕ} {r : CFMon} (h : CFMon.WF (p :: r)) : CFMon.WF r := by
  cases r with
  | nil => trivial
  | cons q r' => exact h.2.2

lemma CFMon.WF_all_lt {A : CFAtom} {e : ℕ} {r : CFMon} (h : CFMon.WF ((A, e) :: r)) :
    ∀ p ∈ r, p.1.cmp A = .lt := by
  induction r generalizing A e with
  | nil => intro p hp; cases hp
  | cons q r' ih =>
    rcases q with ⟨A₂, e₂⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h.2.1
    · exact CFAtom.cmp_trans_lt (ih h.2.2 p hp') h.2.1

lemma CFMon.eval_pos (a c c0 : ℕ) (ha : 1 ≤ a) (m : CFMon) :
    ∃ K : ℕ, ∀ k ≥ K, 1 ≤ m.eval a c c0 k := by
  induction m with
  | nil => exact ⟨0, fun _ _ => le_rfl⟩
  | cons p r ih =>
    rcases p with ⟨A, e⟩
    obtain ⟨K₁, hK₁⟩ := A.eval_tendsto a c c0 ha 1
    obtain ⟨K₂, hK₂⟩ := ih
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    rw [CFMon.eval_cons]
    have h1 : 1 ≤ (A.eval a c c0 k) ^ e := Nat.one_le_pow _ _ (hK₁ k (le_trans (le_max_left _ _) hk))
    have h2 : 1 ≤ CFMon.eval a c c0 r k := hK₂ k (le_trans (le_max_right _ _) hk)
    exact Nat.mul_pos h1 h2

lemma CFMon.eval_le_pow_max (a c c0 : ℕ) (ha : 1 ≤ a) (m : CFMon) (B : CFAtom)
    (hall : ∀ p ∈ m, p.1.cmp B = .lt) :
    ∃ K : ℕ, ∀ k ≥ K, CFMon.eval a c c0 m k ≤ (B.eval a c c0 k) ^ (m.map Prod.snd).sum := by
  induction m with
  | nil => exact ⟨0, fun _ _ => by simp [CFMon.eval_nil]⟩
  | cons p r ih =>
    rcases p with ⟨A, e⟩
    have hAB : A.cmp B = .lt := hall (A, e) (List.mem_cons_self ..)
    have hr : ∀ q ∈ r, q.1.cmp B = .lt := fun q hq => hall q (List.mem_cons_of_mem _ hq)
    obtain ⟨K₁, hK₁⟩ := CFAtom.superpoly_dom a c c0 ha hAB 1 1
    obtain ⟨K₂, hK₂⟩ := ih hr
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    rw [CFMon.eval_cons, List.map_cons, List.sum_cons, pow_add]
    have h1 : A.eval a c c0 k ≤ B.eval a c c0 k := le_of_lt (by simpa using hK₁ k (le_trans (le_max_left _ _) hk))
    have h2 : CFMon.eval a c c0 r k ≤ (B.eval a c c0 k) ^ (r.map Prod.snd).sum :=
      hK₂ k (le_trans (le_max_right _ _) hk)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 e) h2

/-- Every atom strictly below `B` in a well-formed monomial means the entire monomial is dominated by `B`! -/
lemma CFMon.dom_by_atom (a c c0 : ℕ) (ha : 1 ≤ a) (m : CFMon) (B : CFAtom)
    (hm : m.WF) (hall : ∀ p ∈ m, p.1.cmp B = .lt) (C : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, C * CFMon.eval a c c0 m k < B.eval a c c0 k := by
  cases m with
  | nil =>
    obtain ⟨K, hK⟩ := B.eval_tendsto a c c0 ha (C + 1)
    exact ⟨K, fun k hk => by simp only [CFMon.eval_nil, mul_one]; have := hK k hk; omega⟩
  | cons p r =>
    rcases p with ⟨A, e⟩
    have hAB : A.cmp B = .lt := hall (A, e) (List.mem_cons_self ..)
    have hr_lt_A : ∀ q ∈ r, q.1.cmp A = .lt := CFMon.WF_all_lt hm
    obtain ⟨K₁, hK₁⟩ := CFMon.eval_le_pow_max a c c0 ha r A hr_lt_A
    obtain ⟨K₂, hK₂⟩ := CFAtom.superpoly_dom a c c0 ha hAB C (e + (r.map Prod.snd).sum)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    rw [CFMon.eval_cons]
    have h1 : CFMon.eval a c c0 r k ≤ (A.eval a c c0 k) ^ (r.map Prod.snd).sum :=
      hK₁ k (le_trans (le_max_left _ _) hk)
    have h2 : (A.eval a c c0 k) ^ e * CFMon.eval a c c0 r k ≤ (A.eval a c c0 k) ^ (e + (r.map Prod.snd).sum) := by
      rw [pow_add]; exact Nat.mul_le_mul_left _ h1
    have h3 : C * ((A.eval a c c0 k) ^ e * CFMon.eval a c c0 r k) ≤
        C * (A.eval a c c0 k) ^ (e + (r.map Prod.snd).sum) := Nat.mul_le_mul_left C h2
    have h4 := hK₂ k (le_trans (le_max_right _ _) hk)
    omega

/-- **Monomial Dominance Theorem:** If `m₁` and `m₂` are well-formed and `m₁.cmp m₂ = .lt`,
    then `m₂` dominates any constant multiple of `m₁` eventually. -/
theorem CFMon.dom (a c c0 : ℕ) (ha : 1 ≤ a) :
    ∀ {m₁ m₂ : CFMon}, m₁.WF → m₂.WF → m₁.cmp m₂ = .lt →
      ∀ C : ℕ, ∃ K : ℕ, ∀ k ≥ K, C * CFMon.eval a c c0 m₁ k < CFMon.eval a c c0 m₂ k
  | [], [], _, _, hlt, _ => by simp [CFMon.cmp] at hlt
  | [], (A₂, e₂) :: r₂, _, hm₂, _, C => by
    have he₂ : 0 < e₂ := by cases r₂ with | nil => exact hm₂ | cons _ _ => exact hm₂.1
    obtain ⟨K₁, hK₁⟩ := A₂.eval_tendsto a c c0 ha (C + 1)
    obtain ⟨K₂, hK₂⟩ := CFMon.eval_pos a c c0 ha r₂
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    rw [CFMon.eval_nil, mul_one, CFMon.eval_cons]
    have hA : C + 1 ≤ A₂.eval a c c0 k := hK₁ k (le_trans (le_max_left _ _) hk)
    have hApow : A₂.eval a c c0 k ≤ (A₂.eval a c c0 k) ^ e₂ := Nat.le_self_pow (by omega) _
    have hr : 1 ≤ CFMon.eval a c c0 r₂ k := hK₂ k (le_trans (le_max_right _ _) hk)
    nlinarith
  | _ :: _, [], _, _, hlt, _ => by simp [CFMon.cmp] at hlt
  | (A₁, e₁) :: r₁, (A₂, e₂) :: r₂, hm₁, hm₂, hlt, C => by
    have he₂ : 0 < e₂ := by cases r₂ with | nil => exact hm₂ | cons _ _ => exact hm₂.1
    simp only [CFMon.cmp] at hlt
    cases hA : A₁.cmp A₂
    · -- `A₁ < A₂`: every atom of `m₁` is `< A₂`!
      have hall : ∀ p ∈ (A₁, e₁) :: r₁, p.1.cmp A₂ = .lt := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hA
        · exact CFAtom.cmp_trans_lt (CFMon.WF_all_lt hm₁ p hp') hA
      obtain ⟨K₁, hK₁⟩ := CFMon.dom_by_atom a c c0 ha ((A₁, e₁) :: r₁) A₂ hm₁ hall C
      obtain ⟨K₂, hK₂⟩ := CFMon.eval_pos a c c0 ha r₂
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
      have h2 : 1 ≤ CFMon.eval a c c0 r₂ k := hK₂ k (le_trans (le_max_right _ _) hk)
      have h3 : A₂.eval a c c0 k ≤ (A₂.eval a c c0 k) ^ e₂ := Nat.le_self_pow (by omega) _
      conv_rhs => rw [CFMon.eval_cons]
      nlinarith
    · -- `A₁ = A₂`
      rw [hA] at hlt
      have hAeq : A₁ = A₂ := (CFAtom.cmp_eq_iff _ _).mp hA
      subst hAeq
      cases he : compare e₁ e₂
      · -- `e₁ < e₂`: `C * r₁ < A₁`, multiply by `A₁^e₁`!
        have he_lt : e₁ < e₂ := compare_lt_iff_lt.mp he
        obtain ⟨K₁, hK₁⟩ := CFMon.dom_by_atom a c c0 ha r₁ A₁ (CFMon.WF_tail hm₁)
          (CFMon.WF_all_lt hm₁) C
        obtain ⟨K₂, hK₂⟩ := A₁.eval_tendsto a c c0 ha 1
        obtain ⟨K₃, hK₃⟩ := CFMon.eval_pos a c c0 ha r₂
        refine ⟨max K₁ (max K₂ K₃), fun k hk => ?_⟩
        rw [CFMon.eval_cons, CFMon.eval_cons]
        have h1 : C * CFMon.eval a c c0 r₁ k < A₁.eval a c c0 k := hK₁ k (le_trans (le_max_left _ _) hk)
        have hA1 : 1 ≤ A₁.eval a c c0 k := hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
        have hr2 : 1 ≤ CFMon.eval a c c0 r₂ k := hK₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
        have hpow_pos : 0 < (A₁.eval a c c0 k) ^ e₁ := Nat.one_le_pow _ _ hA1
        have hstep : C * ((A₁.eval a c c0 k) ^ e₁ * CFMon.eval a c c0 r₁ k) <
            (A₁.eval a c c0 k) ^ e₁ * A₁.eval a c c0 k := by
          have : C * ((A₁.eval a c c0 k) ^ e₁ * CFMon.eval a c c0 r₁ k) =
              (A₁.eval a c c0 k) ^ e₁ * (C * CFMon.eval a c c0 r₁ k) := by ring
          rw [this]
          exact Nat.mul_lt_mul_of_pos_left h1 hpow_pos
        have hpow_le : (A₁.eval a c c0 k) ^ (e₁ + 1) ≤ (A₁.eval a c c0 k) ^ e₂ :=
          Nat.pow_le_pow_right hA1 he_lt
        rw [pow_succ] at hpow_le
        have hr2_le : (A₁.eval a c c0 k) ^ e₂ ≤ (A₁.eval a c c0 k) ^ e₂ * CFMon.eval a c c0 r₂ k :=
          Nat.le_mul_of_pos_right _ hr2
        omega
      · -- `e₁ = e₂`: recurse on `r₁.cmp r₂ = .lt`!
        rw [he] at hlt
        have heeq : e₁ = e₂ := compare_eq_iff_eq.mp he
        subst heeq
        obtain ⟨K₁, hK₁⟩ := CFMon.dom a c c0 ha (CFMon.WF_tail hm₁) (CFMon.WF_tail hm₂) hlt C
        obtain ⟨K₂, hK₂⟩ := A₁.eval_tendsto a c c0 ha 1
        refine ⟨max K₁ K₂, fun k hk => ?_⟩
        rw [CFMon.eval_cons, CFMon.eval_cons]
        have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
        have hA1 : 1 ≤ A₁.eval a c c0 k := hK₂ k (le_trans (le_max_right _ _) hk)
        have hpow_pos : 0 < (A₁.eval a c c0 k) ^ e₁ := Nat.one_le_pow _ _ hA1
        have : C * ((A₁.eval a c c0 k) ^ e₁ * CFMon.eval a c c0 r₁ k) =
            (A₁.eval a c c0 k) ^ e₁ * (C * CFMon.eval a c c0 r₁ k) := by ring
        rw [this]
        exact Nat.mul_lt_mul_of_pos_left h1 hpow_pos
      · rw [he] at hlt; cases hlt
    · rw [hA] at hlt; cases hlt

lemma CFMon.cmp_antisymm (m₁ m₂ : CFMon) : (m₁.cmp m₂).swap = m₂.cmp m₁ := by
  induction m₁ generalizing m₂ with
  | nil => cases m₂ <;> rfl
  | cons p₁ r₁ ih =>
    cases m₂ with
    | nil => rfl
    | cons p₂ r₂ =>
      rcases p₁ with ⟨A₁, e₁⟩; rcases p₂ with ⟨A₂, e₂⟩
      simp only [CFMon.cmp]
      have hA := CFAtom.cmp_antisymm A₁ A₂
      cases h1 : A₁.cmp A₂ <;> rw [h1] at hA <;> simp [← hA]
      have he := nat_compare_swap e₁ e₂
      cases h2 : compare e₁ e₂ <;> rw [h2] at he <;> simp [← he, ih r₂]

lemma CFMon.cmp_trans_lt {m₁ m₂ m₃ : CFMon} (h12 : m₁.cmp m₂ = .lt) (h23 : m₂.cmp m₃ = .lt) :
    m₁.cmp m₃ = .lt := by
  induction m₁ generalizing m₂ m₃ with
  | nil =>
    cases m₂ with
    | nil => simp [CFMon.cmp] at h12
    | cons _ _ =>
      cases m₃ with
      | nil => simp [CFMon.cmp] at h23
      | cons _ _ => rfl
  | cons p₁ r₁ ih =>
    cases m₂ with
    | nil => simp [CFMon.cmp] at h12
    | cons p₂ r₂ =>
      cases m₃ with
      | nil => simp [CFMon.cmp] at h23
      | cons p₃ r₃ =>
        rcases p₁ with ⟨A₁, e₁⟩; rcases p₂ with ⟨A₂, e₂⟩; rcases p₃ with ⟨A₃, e₃⟩
        simp only [CFMon.cmp] at h12 h23 ⊢
        cases hA12 : A₁.cmp A₂
        · rw [hA12] at h12
          cases hA23 : A₂.cmp A₃
          · rw [CFAtom.cmp_trans_lt hA12 hA23]
          · have heq := (CFAtom.cmp_eq_iff _ _).mp hA23; subst heq; rw [hA12]
          · rw [hA23] at h23; cases h23
        · rw [hA12] at h12
          have heq12 := (CFAtom.cmp_eq_iff _ _).mp hA12; subst heq12
          cases hA23 : A₁.cmp A₃
          · rfl
          · rw [hA23] at h23
            have heq23 := (CFAtom.cmp_eq_iff _ _).mp hA23; subst heq23
            cases he12 : compare e₁ e₂
            · cases he23 : compare e₂ e₃
              · rw [compare_lt_iff_lt.mpr (lt_trans (compare_lt_iff_lt.mp he12) (compare_lt_iff_lt.mp he23))]
              · have := compare_eq_iff_eq.mp he23; subst this; rw [he12]
              · rw [he23] at h23; cases h23
            · rw [he12] at h12
              have := compare_eq_iff_eq.mp he12; subst this
              cases he23 : compare e₁ e₃
              · rfl
              · rw [he23] at h23
                have := compare_eq_iff_eq.mp he23; subst this
                exact ih h12 h23
              · rw [he23] at h23; cases h23
            · rw [he12] at h12; cases h12
          · rw [hA23] at h23; cases h23
        · rw [hA12] at h12; cases h12

/-- A normalized `B_CF` semiring term: list of `(monomial, positive coeff)` strictly decreasing in `CFMon.cmp`. -/
abbrev CFTerm := List (CFMon × ℕ)

def CFTerm.WF : CFTerm → Prop
  | [] => True
  | [(m, c)] => m.WF ∧ 0 < c
  | (m₁, c₁) :: (m₂, c₂) :: rest =>
      m₁.WF ∧ 0 < c₁ ∧ m₂.cmp m₁ = .lt ∧ CFTerm.WF ((m₂, c₂) :: rest)

def CFTerm.eval (a c c0 : ℕ) (t : CFTerm) (k : ℕ) : ℕ :=
  t.foldr (fun (m, coeff) acc => coeff * m.eval a c c0 k + acc) 0

lemma CFTerm.eval_nil (a c c0 k : ℕ) : CFTerm.eval a c c0 [] k = 0 := rfl

lemma CFTerm.eval_cons (a c c0 m coeff rest k) :
    CFTerm.eval a c c0 ((m, coeff) :: rest) k = coeff * m.eval a c c0 k + CFTerm.eval a c c0 rest k := rfl

lemma CFTerm.WF_tail {p : CFMon × ℕ} {r : CFTerm} (h : CFTerm.WF (p :: r)) : CFTerm.WF r := by
  cases r with | nil => trivial | cons _ _ => exact h.2.2.2

lemma CFTerm.WF_all_lt {m : CFMon} {coeff : ℕ} {r : CFTerm} (h : CFTerm.WF ((m, coeff) :: r)) :
    ∀ p ∈ r, p.1.cmp m = .lt := by
  induction r generalizing m coeff with
  | nil => intro p hp; cases hp
  | cons q r' ih =>
    rcases q with ⟨m₂, c₂⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h.2.2.1
    · exact CFMon.cmp_trans_lt (ih h.2.2.2 p hp') h.2.2.1

/-- Any `CFTerm` whose monomials are all strictly smaller than `M` is eventually dominated by `M`! -/
lemma CFTerm.dom_by_mon (a c c0 : ℕ) (ha : 1 ≤ a) (t : CFTerm) (M : CFMon)
    (ht : t.WF) (hM : M.WF) (hall : ∀ p ∈ t, p.1.cmp M = .lt) (C : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, C * t.eval a c c0 k < M.eval a c c0 k := by
  induction t generalizing C with
  | nil =>
    obtain ⟨K, hK⟩ := CFMon.eval_pos a c c0 ha M
    exact ⟨K, fun k hk => by rw [CFTerm.eval_nil, mul_zero]; exact hK k hk⟩
  | cons p r ih =>
    rcases p with ⟨m, coeff⟩
    have hm_wf : m.WF := by cases r with | nil => exact ht.1 | cons _ _ => exact ht.1
    have hmr : ∀ q ∈ r, q.1.cmp M = .lt := fun q hq => hall q (List.mem_cons_of_mem _ hq)
    have hmM : m.cmp M = .lt := hall (m, coeff) (List.mem_cons_self ..)
    obtain ⟨K₁, hK₁⟩ := CFMon.dom a c c0 ha hm_wf hM hmM (2 * C * coeff + 1)
    obtain ⟨K₂, hK₂⟩ := ih (CFTerm.WF_tail ht) hmr (2 * C + 1)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    rw [CFTerm.eval_cons]
    have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
    have h2 := hK₂ k (le_trans (le_max_right _ _) hk)
    have hmul : 2 * C * (coeff * m.eval a c c0 k) ≤ (2 * C * coeff + 1) * m.eval a c c0 k := by
      have : 2 * C * (coeff * m.eval a c c0 k) = (2 * C * coeff) * m.eval a c c0 k := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    have hr_le : 2 * C * CFTerm.eval a c c0 r k ≤ (2 * C + 1) * CFTerm.eval a c c0 r k :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith

/-- **Computable Exact Decision Procedure `decideCF` for `B_CF`:**
    Compares two normalized `CFTerm`s lexicographically from highest monomial down. -/
def decideCF : CFTerm → CFTerm → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (m₁, c₁) :: r₁, (m₂, c₂) :: r₂ =>
      match m₁.cmp m₂ with
      | .eq =>
          match compare c₁ c₂ with
          | .eq => decideCF r₁ r₂
          | o => o
      | o => o

lemma decideCF_eq_iff (t₁ t₂ : CFTerm) : decideCF t₁ t₂ = .eq ↔ t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | nil => cases t₂ <;> simp [decideCF]
  | cons p₁ r₁ ih =>
    cases t₂ with
    | nil => simp [decideCF]
    | cons p₂ r₂ =>
      rcases p₁ with ⟨m₁, c₁⟩; rcases p₂ with ⟨m₂, c₂⟩
      simp only [decideCF]
      cases hm : m₁.cmp m₂
      · simp; intro h; rw [h] at hm; exact absurd ((CFMon.cmp_eq_iff _ _).mpr rfl) (by rw [hm]; decide)
      · have hmeq : m₁ = m₂ := (CFMon.cmp_eq_iff _ _).mp hm
        subst hmeq
        cases hc : compare c₁ c₂
        · simp; intro h; subst h; simp at hc
        · have hceq : c₁ = c₂ := compare_eq_iff_eq.mp hc
          subst hceq; simp [ih r₂]
        · simp; intro h; subst h; simp at hc
      · simp; intro h; rw [h] at hm; exact absurd ((CFMon.cmp_eq_iff _ _).mpr rfl) (by rw [hm]; decide)

lemma decideCF_antisymm (t₁ t₂ : CFTerm) : (decideCF t₁ t₂).swap = decideCF t₂ t₁ := by
  induction t₁ generalizing t₂ with
  | nil => cases t₂ <;> rfl
  | cons p₁ r₁ ih =>
    cases t₂ with
    | nil => rfl
    | cons p₂ r₂ =>
      rcases p₁ with ⟨m₁, c₁⟩; rcases p₂ with ⟨m₂, c₂⟩
      simp only [decideCF]
      have hm := CFMon.cmp_antisymm m₁ m₂
      cases h1 : m₁.cmp m₂ <;> rw [h1] at hm <;> simp [← hm]
      have hc := nat_compare_swap c₁ c₂
      cases h2 : compare c₁ c₂ <;> rw [h2] at hc <;> simp [← hc, ih r₂]

theorem decideCF_lt_sound (a c c0 : ℕ) (ha : 1 ≤ a) :
    ∀ {t₁ t₂ : CFTerm}, t₁.WF → t₂.WF → decideCF t₁ t₂ = .lt →
      ∃ K : ℕ, ∀ k ≥ K, t₁.eval a c c0 k < t₂.eval a c c0 k
  | [], [], _, _, h => by simp [decideCF] at h
  | [], (m₂, c₂) :: r₂, _, ht₂, _ => by
    have hc₂ : 0 < c₂ := by cases r₂ with | nil => exact ht₂.2 | cons _ _ => exact ht₂.2.1
    obtain ⟨K, hK⟩ := CFMon.eval_pos a c c0 ha m₂
    refine ⟨K, fun k hk => ?_⟩
    rw [CFTerm.eval_nil, CFTerm.eval_cons]
    have := hK k hk
    nlinarith
  | _ :: _, [], _, _, h => by simp [decideCF] at h
  | (m₁, c₁) :: r₁, (m₂, c₂) :: r₂, ht₁, ht₂, h => by
    have hm₂_wf : m₂.WF := by cases r₂ with | nil => exact ht₂.1 | cons _ _ => exact ht₂.1
    have hc₂ : 0 < c₂ := by cases r₂ with | nil => exact ht₂.2 | cons _ _ => exact ht₂.2.1
    simp only [decideCF] at h
    cases hm : m₁.cmp m₂
    · have hall : ∀ p ∈ (m₁, c₁) :: r₁, p.1.cmp m₂ = .lt := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hm
        · exact CFMon.cmp_trans_lt (CFTerm.WF_all_lt ht₁ p hp') hm
      obtain ⟨K, hK⟩ := CFTerm.dom_by_mon a c c0 ha ((m₁, c₁) :: r₁) m₂ ht₁ hm₂_wf hall 1
      refine ⟨K, fun k hk => ?_⟩
      have h1 : CFTerm.eval a c c0 ((m₁, c₁) :: r₁) k < CFMon.eval a c c0 m₂ k := by simpa using hK k hk
      conv_rhs => rw [CFTerm.eval_cons]
      nlinarith
    · rw [hm] at h
      have hmeq : m₁ = m₂ := (CFMon.cmp_eq_iff _ _).mp hm
      subst hmeq
      cases hc : compare c₁ c₂
      · have hclt : c₁ < c₂ := compare_lt_iff_lt.mp hc
        obtain ⟨K, hK⟩ := CFTerm.dom_by_mon a c c0 ha r₁ m₁ (CFTerm.WF_tail ht₁) hm₂_wf
          (CFTerm.WF_all_lt ht₁) 1
        refine ⟨K, fun k hk => ?_⟩
        rw [CFTerm.eval_cons, CFTerm.eval_cons]
        have h1 : CFTerm.eval a c c0 r₁ k < CFMon.eval a c c0 m₁ k := by simpa using hK k hk
        nlinarith
      · rw [hc] at h
        have hceq : c₁ = c₂ := compare_eq_iff_eq.mp hc
        subst hceq
        obtain ⟨K, hK⟩ := decideCF_lt_sound a c c0 ha (CFTerm.WF_tail ht₁) (CFTerm.WF_tail ht₂) h
        refine ⟨K, fun k hk => ?_⟩
        rw [CFTerm.eval_cons, CFTerm.eval_cons]
        have := hK k hk; omega
      · rw [hc] at h; cases h
    · rw [hm] at h; cases h

/-- **Theorem 6 (Total Computable Decision Procedure for `B_CF`):**
    For EVERY uniform-cost `λ(k) = a * ⌊log₂ k⌋ + c` (`a ≥ 1`) and any well-formed `t₁, t₂ ∈ B_CF`,
    `decideCF t₁ t₂` returns `.lt` (eventual strict `<`), `.gt` (eventual strict `>`), or `.eq`
    (exact equality for all `k`), and is both sound and complete! -/
theorem decideCF_sound (a c c0 : ℕ) (ha : 1 ≤ a) {t₁ t₂ : CFTerm} (ht₁ : t₁.WF) (ht₂ : t₂.WF) :
    match decideCF t₁ t₂ with
    | .lt => ∃ K : ℕ, ∀ k ≥ K, t₁.eval a c c0 k < t₂.eval a c c0 k
    | .gt => ∃ K : ℕ, ∀ k ≥ K, t₂.eval a c c0 k < t₁.eval a c c0 k
    | .eq => ∀ k : ℕ, t₁.eval a c c0 k = t₂.eval a c c0 k := by
  cases h : decideCF t₁ t₂
  · exact decideCF_lt_sound a c c0 ha ht₁ ht₂ h
  · have heq : t₁ = t₂ := (decideCF_eq_iff t₁ t₂).mp h
    subst heq; intro k; rfl
  · have hlt : decideCF t₂ t₁ = .lt := by rw [← decideCF_antisymm, h]; rfl
    exact decideCF_lt_sound a c c0 ha ht₂ ht₁ hlt

/-- **Sound Envelope Transfer:** If `f ≤ t_hi` and `s_lo ≤ g` eventually and `decideCF t_hi s_lo = .lt`,
    then `f < g` eventually (strict eventual dominance). -/
theorem envelope_transfer (a c c0 : ℕ) (ha : 1 ≤ a) (f g : ℕ → ℕ)
    {t_hi s_lo : CFTerm} (ht : t_hi.WF) (hs : s_lo.WF)
    (hf : ∃ K₁, ∀ k ≥ K₁, f k ≤ t_hi.eval a c c0 k)
    (hg : ∃ K₂, ∀ k ≥ K₂, s_lo.eval a c c0 k ≤ g k)
    (hcmp : decideCF t_hi s_lo = .lt) :
    ∃ K : ℕ, ∀ k ≥ K, f k < g k := by
  obtain ⟨K₁, hK₁⟩ := hf
  obtain ⟨K₂, hK₂⟩ := hg
  obtain ⟨K₃, hK₃⟩ := decideCF_lt_sound a c c0 ha ht hs hcmp
  refine ⟨max K₁ (max K₂ K₃), fun k hk => ?_⟩
  have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
  have h2 := hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
  have h3 := hK₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
  omega

/-! ### Sound Envelope Calculus for General Terms with `2^(λ(k))` Collisions -/

/-- Upper envelope for `2^(λ(k))`: for all `k ≥ 1`, `2^(lamUniform a c c0 k) ≤ 2^c * k^a`. -/
theorem exp2_lamUniform_le (a c c0 k : ℕ) (hk : 1 ≤ k) :
    2 ^ (lamUniform a c c0 k) ≤ 2 ^ c * k ^ a := by
  have hne : k ≠ 0 := by omega
  simp only [lamUniform, hne, ↓reduceIte]
  rw [pow_add, mul_comm, mul_comm a (Nat.log 2 k), pow_mul]
  exact Nat.mul_le_mul_left (2 ^ c) (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hne) a)

/-- Lower envelope for `2^(λ(k))`: for all `a ≥ 1` and `k ≥ 1`, `2^c * k^a < 2^a * 2^(lamUniform a c c0 k)`. -/
theorem exp2_lamUniform_gt (a c c0 k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    2 ^ c * k ^ a < 2 ^ a * 2 ^ (lamUniform a c c0 k) := by
  have hne : k ≠ 0 := by omega
  simp only [lamUniform, hne, ↓reduceIte]
  have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hpow : k ^ a < (2 ^ (Nat.log 2 k + 1)) ^ a := Nat.pow_lt_pow_left hlt (by omega)
  have hrhs : 2 ^ c * (2 ^ (Nat.log 2 k + 1)) ^ a = 2 ^ a * 2 ^ (a * Nat.log 2 k + c) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  rw [← hrhs]
  exact Nat.mul_lt_mul_of_pos_left hpow Nat.one_le_two_pow

/-- Exact `λ(2^x) = a * x + c` for all `x : ℕ`. -/
theorem lamUniform_exp2_eq (a c c0 x : ℕ) :
    lamUniform a c c0 (2 ^ x) = a * x + c := by
  have hne : 2 ^ x ≠ 0 := by positivity
  simp only [lamUniform, hne, ↓reduceIte, Nat.log_pow (by norm_num : 1 < 2)]

/-- Envelope for `λ(x * y)`: `λ(x * y) ≤ λ(x) + λ(y) + a` (for `x, y ≥ 1`). -/
theorem lamUniform_mul_le (a c c0 x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    lamUniform a c c0 (x * y) ≤ lamUniform a c c0 x + lamUniform a c c0 y + a := by
  have hxne : x ≠ 0 := by omega
  have hyne : y ≠ 0 := by omega
  have hxyne : x * y ≠ 0 := Nat.mul_ne_zero hxne hyne
  simp only [lamUniform, hxne, hyne, hxyne, ↓reduceIte]
  have hlog : Nat.log 2 (x * y) ≤ Nat.log 2 x + Nat.log 2 y + 1 := by
    have hlt : x * y < 2 ^ (Nat.log 2 x + Nat.log 2 y + 2) := by
      have h1 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
      have h2 : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
      have h3 : x * y < 2 ^ (Nat.log 2 x + 1) * 2 ^ (Nat.log 2 y + 1) := Nat.mul_lt_mul'' h1 h2
      rw [← pow_add] at h3
      have : Nat.log 2 x + 1 + (Nat.log 2 y + 1) = Nat.log 2 x + Nat.log 2 y + 2 := by ring
      rwa [this] at h3
    have := (Nat.log_lt_iff_lt_pow (by norm_num) hxyne).mpr hlt
    omega
  nlinarith

/-- Envelope for `λ(x + y)`: `λ(x + y) ≤ max (λ(x)) (λ(y)) + a` (for `x, y ≥ 1`). -/
theorem lamUniform_add_le (a c c0 x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    lamUniform a c c0 (x + y) ≤ max (lamUniform a c c0 x) (lamUniform a c c0 y) + a := by
  have hxne : x ≠ 0 := by omega
  have hyne : y ≠ 0 := by omega
  have hxyne : x + y ≠ 0 := by omega
  simp only [lamUniform, hxne, hyne, hxyne, ↓reduceIte]
  have hlog : Nat.log 2 (x + y) ≤ max (Nat.log 2 x) (Nat.log 2 y) + 1 := by
    set M := max (Nat.log 2 x) (Nat.log 2 y)
    have h1 : x < 2 ^ (M + 1) := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) x)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : y < 2 ^ (M + 1) := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) y)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : x + y < 2 ^ (M + 2) := by
      have : 2 ^ (M + 2) = 2 ^ (M + 1) + 2 ^ (M + 1) := by rw [pow_succ]; ring
      omega
    have := (Nat.log_lt_iff_lt_pow (by norm_num) hxyne).mpr h3
    omega
  rcases le_total (Nat.log 2 x) (Nat.log 2 y) with h | h
  · have hmax : max (Nat.log 2 x) (Nat.log 2 y) = Nat.log 2 y := max_eq_right h
    have hmax2 : max (a * Nat.log 2 x + c) (a * Nat.log 2 y + c) = a * Nat.log 2 y + c :=
      max_eq_right (by nlinarith)
    rw [hmax] at hlog; rw [hmax2]; nlinarith
  · have hmax : max (Nat.log 2 x) (Nat.log 2 y) = Nat.log 2 x := max_eq_left h
    have hmax2 : max (a * Nat.log 2 x + c) (a * Nat.log 2 y + c) = a * Nat.log 2 x + c :=
      max_eq_left (by nlinarith)
    rw [hmax] at hlog; rw [hmax2]; nlinarith

end MAIS_O13
