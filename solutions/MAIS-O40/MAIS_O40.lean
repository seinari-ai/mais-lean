/-
  MAIS-O40: Regular pentagon as global minimizer of a ReLU autoencoder
  (also establishing MAIS-O42 and MAIS-O47(1) with explicit quantitative threshold p_0 = 10^-9)

  Prepared by Seinari's AI-assisted research group (Talya and Sara).

  Verified with Lean 4.33.0 (`lake env lean --trust=0 MAIS_O40.lean`),
  zero proof gaps or warnings; standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

noncomputable section

namespace MaisO40

open Real

/-!
## Part 1: Verified Reflective Bivariate Integer Polynomial & Bernstein Engine
-/

section BernsteinEngine

def eval1D (cs : List Int) (x : ℝ) : ℝ :=
  cs.foldr (fun c acc => (c : ℝ) + x * acc) 0

def eval2D (P : List (List Int)) (s u : ℝ) : ℝ :=
  P.foldr (fun row acc => eval1D row u + s * acc) 0

def add1D : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: add1D xs ys

def scale1D (k : Int) (xs : List Int) : List Int := xs.map (k * ·)

def mul1D : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => add1D (scale1D x ys) (0 :: mul1D xs ys)

def pow1D (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => mul1D p (pow1D p n)

def poly2dAdd : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | r1 :: P, r2 :: Q => add1D r1 r2 :: poly2dAdd P Q

def poly2dScale (k : Int) (P : List (List Int)) : List (List Int) :=
  P.map (scale1D k)

def poly2dSub (P Q : List (List Int)) : List (List Int) :=
  poly2dAdd P (poly2dScale (-1) Q)

def poly2dMul : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: P, Q => poly2dAdd (Q.map (mul1D r)) ([] :: poly2dMul P Q)

def poly2dPow (P : List (List Int)) : Nat → List (List Int)
  | 0 => [[1]]
  | n + 1 => poly2dMul P (poly2dPow P n)

def trim1D (xs : List Int) : List Int :=
  xs.foldr (fun c acc => if acc.isEmpty && c == 0 then [] else c :: acc) []

def trim2D (P : List (List Int)) : List (List Int) :=
  (P.map trim1D).foldr (fun r acc => if acc.isEmpty && r.isEmpty then [] else r :: acc) []

lemma eval1D_nil (x : ℝ) : eval1D [] x = 0 := rfl
lemma eval1D_cons (c : Int) (cs : List Int) (x : ℝ) :
    eval1D (c :: cs) x = (c : ℝ) + x * eval1D cs x := rfl

lemma eval1D_add (xs ys : List Int) (x : ℝ) :
    eval1D (add1D xs ys) x = eval1D xs x + eval1D ys x := by
  induction xs generalizing ys with
  | nil => simp [add1D, eval1D]
  | cons a xs ih =>
    cases ys with
    | nil => simp [add1D, eval1D]
    | cons b ys =>
      simp only [add1D, eval1D_cons, Int.cast_add, ih ys]
      ring

lemma eval1D_scale (k : Int) (xs : List Int) (x : ℝ) :
    eval1D (scale1D k xs) x = (k : ℝ) * eval1D xs x := by
  induction xs with
  | nil => simp [scale1D, eval1D]
  | cons a xs ih =>
    simp only [scale1D, List.map_cons, eval1D_cons, Int.cast_mul]
    rw [show eval1D (List.map (k * ·) xs) x = (k : ℝ) * eval1D xs x from ih]
    ring

lemma eval1D_mul (xs ys : List Int) (x : ℝ) :
    eval1D (mul1D xs ys) x = eval1D xs x * eval1D ys x := by
  induction xs with
  | nil => simp [mul1D, eval1D]
  | cons a xs ih =>
    simp only [mul1D, eval1D_add, eval1D_scale, eval1D_cons, Int.cast_zero, zero_add, ih]
    ring

lemma eval1D_pow (p : List Int) (n : Nat) (x : ℝ) :
    eval1D (pow1D p n) x = (eval1D p x) ^ n := by
  induction n with
  | zero => simp [pow1D, eval1D]
  | succ n ih =>
    simp only [pow1D, eval1D_mul, ih, pow_succ']

lemma eval2D_nil (s u : ℝ) : eval2D [] s u = 0 := rfl
lemma eval2D_cons (r : List Int) (P : List (List Int)) (s u : ℝ) :
    eval2D (r :: P) s u = eval1D r u + s * eval2D P s u := rfl

lemma eval2D_add (P Q : List (List Int)) (s u : ℝ) :
    eval2D (poly2dAdd P Q) s u = eval2D P s u + eval2D Q s u := by
  induction P generalizing Q with
  | nil => simp [poly2dAdd, eval2D]
  | cons r1 P ih =>
    cases Q with
    | nil => simp [poly2dAdd, eval2D]
    | cons r2 Q =>
      simp only [poly2dAdd, eval2D_cons, eval1D_add, ih Q]
      ring

lemma eval2D_scale (k : Int) (P : List (List Int)) (s u : ℝ) :
    eval2D (poly2dScale k P) s u = (k : ℝ) * eval2D P s u := by
  induction P with
  | nil => simp [poly2dScale, eval2D]
  | cons r P ih =>
    simp only [poly2dScale, List.map_cons, eval2D_cons, eval1D_scale]
    rw [show eval2D (List.map (scale1D k) P) s u = (k : ℝ) * eval2D P s u from ih]
    ring

lemma eval2D_sub (P Q : List (List Int)) (s u : ℝ) :
    eval2D (poly2dSub P Q) s u = eval2D P s u - eval2D Q s u := by
  simp only [poly2dSub, eval2D_add, eval2D_scale, Int.cast_neg, Int.cast_one]
  ring

lemma eval2D_map_mul1D (r : List Int) (Q : List (List Int)) (s u : ℝ) :
    eval2D (Q.map (mul1D r)) s u = eval1D r u * eval2D Q s u := by
  induction Q with
  | nil => simp [eval2D]
  | cons r2 Q ih =>
    simp only [List.map_cons, eval2D_cons, eval1D_mul, ih]
    ring

lemma eval2D_mul (P Q : List (List Int)) (s u : ℝ) :
    eval2D (poly2dMul P Q) s u = eval2D P s u * eval2D Q s u := by
  induction P with
  | nil => simp [poly2dMul, eval2D]
  | cons r P ih =>
    simp only [poly2dMul, eval2D_add, eval2D_map_mul1D, eval2D_cons, eval1D_nil, zero_add, ih]
    ring

lemma eval2D_pow (P : List (List Int)) (n : Nat) (s u : ℝ) :
    eval2D (poly2dPow P n) s u = (eval2D P s u) ^ n := by
  induction n with
  | zero => simp [poly2dPow, eval2D, eval1D]
  | succ n ih => simp only [poly2dPow, eval2D_mul, ih, pow_succ']

lemma eval1D_trim1D (xs : List Int) (x : ℝ) : eval1D (trim1D xs) x = eval1D xs x := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [trim1D, List.foldr_cons]
    split_ifs with h
    · have h' := Bool.and_eq_true_iff.mp h
      have h1 : trim1D cs = [] := by
        simpa [trim1D, List.isEmpty_iff] using h'.1
      have h2 : c = 0 := by simpa using h'.2
      rw [eval1D_nil, eval1D_cons, ← ih, h1, h2]
      simp [eval1D]
    · rw [eval1D_cons, eval1D_cons]
      exact congrArg (fun z => (c : ℝ) + x * z) ih

lemma eval2D_trim2D (P : List (List Int)) (s u : ℝ) : eval2D (trim2D P) s u = eval2D P s u := by
  induction P with
  | nil => rfl
  | cons r P ih =>
    simp only [trim2D, List.map_cons, List.foldr_cons]
    split_ifs with h
    · have h' := Bool.and_eq_true_iff.mp h
      have h1 : trim2D P = [] := by simpa [trim2D, List.isEmpty_iff] using h'.1
      have h2 : trim1D r = [] := by simpa [List.isEmpty_iff] using h'.2
      rw [eval2D_nil, eval2D_cons, ← ih, h1, ← eval1D_trim1D, h2]
      simp [eval1D, eval2D]
    · rw [eval2D_cons, eval2D_cons, eval1D_trim1D]
      exact congrArg (fun z => eval1D r u + s * z) ih

lemma eval2D_eq_of_trim_eq {P Q : List (List Int)} (h : trim2D P = trim2D Q) (s u : ℝ) :
    eval2D P s u = eval2D Q s u := by
  rw [← eval2D_trim2D P, h, eval2D_trim2D Q]

/-- Homogeneous Bernstein evaluator: `evalHom1D d bs t = ∑ k, bs[k] * (1 - t)^(d - k) * t^k`. -/
def evalHom1D (d : Nat) (bs : List Int) (t : ℝ) : ℝ :=
  (bs.zipIdx).foldr (fun ⟨c, k⟩ acc => (c : ℝ) * (1 - t) ^ (d - k) * t ^ k + acc) 0

/-- Exact 1D Bernstein basis conversion of degree `d` on `[a/den, b/den]`. -/
def toBern1D (a b den : Int) (d : Nat) (cs : List Int) : List Int :=
  let rec go (i : Nat) : List Int → List Int
    | [] => []
    | c :: rest =>
      let term := scale1D c (mul1D (pow1D [a, b] i) (pow1D [den, den] (d - i)))
      add1D term (go (i + 1) rest)
  go 0 cs

def toBern2D (a1 b1 d1 a2 b2 d2 : Int) (P : List (List Int)) : List (List Int) :=
  let ds := P.length - 1
  let du := (P.map List.length).foldl max 0 - 1
  let rowsU := P.map (toBern1D a2 b2 d2 du)
  let getCol (j : Nat) : List Int := rowsU.map (fun r => r.getD j 0)
  (List.range (du + 1)).map (fun j => toBern1D a1 b1 d1 ds (getCol j))

def allPos1D (bs : List Int) : Bool := bs.all (fun c => decide (0 < c))
def allPos2D (B : List (List Int)) : Bool := B.all allPos1D

/-- Relating `evalHom1D` to ordinary `eval1D` at `t / (1 - t)` (for `t ≠ 1`) and by continuity for all `t`. -/
lemma evalHom1D_eq_eval1D_of_ne_one (d : Nat) (bs : List Int) (hbs : bs.length ≤ d + 1)
    (t : ℝ) (ht : 1 - t ≠ 0) :
    evalHom1D d bs t = (1 - t) ^ d * eval1D bs (t / (1 - t)) := by
  -- Prove generalized version for zipIdx starting at offset m
  suffices ∀ (m : Nat) (ls : List Int), m + ls.length ≤ d + 1 →
      (ls.zipIdx m).foldr (fun ⟨c, k⟩ acc => (c : ℝ) * (1 - t) ^ (d - k) * t ^ k + acc) 0 =
      (1 - t) ^ (d - m) * t ^ m * eval1D ls (t / (1 - t)) by
    have h0 := this 0 bs (by simpa using hbs)
    simpa [evalHom1D] using h0
  intro m ls
  induction ls generalizing m with
  | nil => intro _; simp [eval1D]
  | cons c cs ih =>
    intro hlen
    simp only [List.zipIdx_cons, List.foldr_cons, eval1D_cons]
    have hlen' : (m + 1) + cs.length ≤ d + 1 := by simp only [List.length_cons] at hlen; omega
    rw [ih (m + 1) hlen']
    by_cases hcs : cs = []
    · subst hcs; simp [eval1D]; ring
    · have hm : m + 1 ≤ d := by
        cases cs with
        | nil => contradiction
        | cons _ _ => simp only [List.length_cons] at hlen; omega
      have hsub : d - m = (d - (m + 1)) + 1 := by omega
      rw [hsub, pow_succ, pow_succ]
      field_simp [ht]

lemma eval1D_toBern1D_go (a b den : Int) (d : Nat) (i : Nat) (cs : List Int)
    (hlen : i + cs.length ≤ d + 1) (z : ℝ) :
    eval1D (toBern1D.go a b den d i cs) z =
      ((a : ℝ) + (b : ℝ) * z) ^ i * ((den : ℝ) + (den : ℝ) * z) ^ (d - i) *
      eval1D cs (((a : ℝ) + (b : ℝ) * z) / ((den : ℝ) + (den : ℝ) * z)) ∨
      ((den : ℝ) + (den : ℝ) * z = 0) := by
  by_cases hz : (den : ℝ) + (den : ℝ) * z = 0
  · exact Or.inr hz
  · left
    induction cs generalizing i with
    | nil => simp [toBern1D.go, eval1D]
    | cons c rest ih =>
      simp only [toBern1D.go, eval1D_add, eval1D_scale, eval1D_mul, eval1D_pow, eval1D_cons,
        eval1D_nil, mul_zero, add_zero]
      have hlen' : (i + 1) + rest.length ≤ d + 1 := by simp only [List.length_cons] at hlen; omega
      rw [ih (i + 1) hlen']
      by_cases hrest : rest = []
      · subst hrest; simp [eval1D]; ring
      · have hi : i + 1 ≤ d := by
          cases rest with
          | nil => contradiction
          | cons _ _ => simp only [List.length_cons] at hlen; omega
        have hsub : d - i = (d - (i + 1)) + 1 := by omega
        rw [hsub, pow_succ, pow_succ]
        have hdiv : ((a : ℝ) + (b : ℝ) * z) / ((den : ℝ) + (den : ℝ) * z) * ((den : ℝ) + (den : ℝ) * z) =
            (a : ℝ) + (b : ℝ) * z := div_mul_cancel₀ _ hz
        set w := eval1D rest (((a : ℝ) + (b : ℝ) * z) / ((den : ℝ) + (den : ℝ) * z))
        calc (c : ℝ) * (((a : ℝ) + z * (b : ℝ)) ^ i * (((den : ℝ) + z * (den : ℝ)) ^ (d - (i + 1)) * ((den : ℝ) + z * (den : ℝ)))) +
              ((a : ℝ) + (b : ℝ) * z) ^ i * ((a : ℝ) + (b : ℝ) * z) * ((den : ℝ) + (den : ℝ) * z) ^ (d - (i + 1)) * w
            = (c : ℝ) * (((a : ℝ) + (b : ℝ) * z) ^ i * (((den : ℝ) + (den : ℝ) * z) ^ (d - (i + 1)) * ((den : ℝ) + (den : ℝ) * z))) +
              ((a : ℝ) + (b : ℝ) * z) ^ i * (((a : ℝ) + (b : ℝ) * z) / ((den : ℝ) + (den : ℝ) * z) * ((den : ℝ) + (den : ℝ) * z)) *
              ((den : ℝ) + (den : ℝ) * z) ^ (d - (i + 1)) * w := by rw [hdiv]; ring
          _ = ((a : ℝ) + (b : ℝ) * z) ^ i * (((den : ℝ) + (den : ℝ) * z) ^ (d - (i + 1)) * ((den : ℝ) + (den : ℝ) * z)) *
              ((c : ℝ) + ((a : ℝ) + (b : ℝ) * z) / ((den : ℝ) + (den : ℝ) * z) * w) := by ring

lemma toBern1D_go_length (a b den : Int) (d : Nat) (i : Nat) (cs : List Int)
    (hlen : i + cs.length ≤ d + 1) :
    (toBern1D.go a b den d i cs).length ≤ d + 1 := by
  have hadd : ∀ xs ys : List Int, (add1D xs ys).length ≤ max xs.length ys.length := by
    intro xs ys; induction xs generalizing ys with
    | nil => simp [add1D]
    | cons x xs ih =>
      cases ys with
      | nil => simp [add1D]
      | cons y ys => simp only [add1D, List.length_cons]; have := ih ys; omega
  have hmul : ∀ xs ys : List Int, (mul1D xs ys).length ≤ xs.length + ys.length := by
    intro xs ys; induction xs with
    | nil => simp [mul1D]
    | cons x xs ih =>
      simp only [mul1D]
      have h1 := hadd (scale1D x ys) (0 :: mul1D xs ys)
      have h2 : (scale1D x ys).length = ys.length := by simp [scale1D]
      simp only [List.length_cons] at h1 ⊢
      omega
  have hmul' : ∀ xs ys : List Int, ys ≠ [] → (mul1D xs ys).length ≤ xs.length + ys.length - 1 := by
    intro xs ys hys; induction xs with
    | nil => simp [mul1D]
    | cons x xs ih =>
      simp only [mul1D]
      have h1 := hadd (scale1D x ys) (0 :: mul1D xs ys)
      have h2 : (scale1D x ys).length = ys.length := by simp [scale1D]
      have h3 : 1 ≤ ys.length := List.length_pos_of_ne_nil hys
      simp only [List.length_cons] at h1 ⊢
      by_cases hxs : xs = []
      · subst hxs; simp [mul1D] at h1 ⊢; omega
      · have h4 : 1 ≤ xs.length := List.length_pos_of_ne_nil hxs
        omega
  have hpow : ∀ (p : List Int) (n : Nat), p.length = 2 → (pow1D p n).length ≤ n + 1 ∧ pow1D p n ≠ [] := by
    intro p n hp; induction n with
    | zero => simp [pow1D]
    | succ n ih =>
      simp only [pow1D]
      have hm := hmul' p (pow1D p n) ih.2
      refine ⟨by omega, ?_⟩
      cases p with
      | nil => simp at hp
      | cons a ps =>
        cases hq : pow1D (a :: ps) n with
        | nil => exact absurd hq ih.2
        | cons b qs => simp [mul1D, scale1D, add1D]
  induction cs generalizing i with
  | nil => simp [toBern1D.go]
  | cons c rest ih =>
    simp only [toBern1D.go]
    have h1 := hadd (scale1D c (mul1D (pow1D [a, b] i) (pow1D [den, den] (d - i))))
                    (toBern1D.go a b den d (i + 1) rest)
    have h2 : (scale1D c (mul1D (pow1D [a, b] i) (pow1D [den, den] (d - i)))).length ≤ d + 1 := by
      simp only [scale1D, List.length_map]
      have hp1 := hpow [a, b] i rfl
      have hp2 := hpow [den, den] (d - i) rfl
      have hm := hmul' (pow1D [a, b] i) (pow1D [den, den] (d - i)) hp2.2
      simp only [List.length_cons] at hlen
      omega
    have h3 := ih (i + 1) (by simp only [List.length_cons] at hlen; omega)
    omega

/-- Fundamental 1D Bernstein identity: on `x = (a*(1-t) + b*t) / den`, `den^d * eval1D cs x = evalHom1D d (toBern1D a b den d cs) t`. -/
lemma evalHom1D_toBern1D (a b den : Int) (d : Nat) (cs : List Int)
    (hlen : cs.length ≤ d + 1) (hden : (den : ℝ) ≠ 0) (t : ℝ) :
    evalHom1D d (toBern1D a b den d cs) t =
      (den : ℝ) ^ d * eval1D cs (((a : ℝ) * (1 - t) + (b : ℝ) * t) / (den : ℝ)) := by
  -- Both sides are polynomials (hence continuous) in `t`; prove for `t ≠ 1` and extend by continuity!
  have hcontL : Continuous (fun t : ℝ => evalHom1D d (toBern1D a b den d cs) t) := by
    unfold evalHom1D
    induction (toBern1D a b den d cs).zipIdx with
    | nil => exact continuous_const
    | cons p ps ih => exact (((continuous_const.mul ((continuous_const.sub continuous_id).pow _)).mul (continuous_id.pow _)).add ih)
  have hcontR : Continuous (fun t : ℝ => (den : ℝ) ^ d * eval1D cs (((a : ℝ) * (1 - t) + (b : ℝ) * t) / (den : ℝ))) := by
    have hlin : Continuous (fun t : ℝ => ((a : ℝ) * (1 - t) + (b : ℝ) * t) / (den : ℝ)) := by fun_prop
    have hev : ∀ ls : List Int, Continuous (fun x : ℝ => eval1D ls x) := by
      intro ls; induction ls with
      | nil => exact continuous_const
      | cons c ls ih => exact continuous_const.add (continuous_id.mul ih)
    exact continuous_const.mul ((hev cs).comp hlin)
  have heq_ne : ∀ t : ℝ, t ≠ 1 →
      evalHom1D d (toBern1D a b den d cs) t =
        (den : ℝ) ^ d * eval1D cs (((a : ℝ) * (1 - t) + (b : ℝ) * t) / (den : ℝ)) := by
    intro t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    have hblen : (toBern1D a b den d cs).length ≤ d + 1 :=
      toBern1D_go_length a b den d 0 cs (by simpa using hlen)
    rw [evalHom1D_eq_eval1D_of_ne_one d _ hblen t h1t]
    have hgo := eval1D_toBern1D_go a b den d 0 cs (by simpa using hlen) (t / (1 - t))
    have hdenz : (den : ℝ) + (den : ℝ) * (t / (1 - t)) ≠ 0 := by
      have : (den : ℝ) + (den : ℝ) * (t / (1 - t)) = (den : ℝ) / (1 - t) := by field_simp [h1t]; ring
      rw [this]; exact div_ne_zero hden h1t
    rcases hgo with hgo | hbad
    · unfold toBern1D; rw [hgo]
      have harg : ((a : ℝ) + (b : ℝ) * (t / (1 - t))) / ((den : ℝ) + (den : ℝ) * (t / (1 - t))) =
          ((a : ℝ) * (1 - t) + (b : ℝ) * t) / (den : ℝ) := by field_simp [h1t, hden]; ring
      have hfac : (1 - t) ^ d * (((a : ℝ) + (b : ℝ) * (t / (1 - t))) ^ 0 *
          ((den : ℝ) + (den : ℝ) * (t / (1 - t))) ^ (d - 0)) = (den : ℝ) ^ d := by
        simp only [pow_zero, one_mul, Nat.sub_zero]
        have h1 : (den : ℝ) + (den : ℝ) * (t / (1 - t)) = (den : ℝ) / (1 - t) := by field_simp [h1t]; ring
        rw [h1, div_pow]
        field_simp [h1t]
      rw [harg, ← mul_assoc, hfac]
    · exact absurd hbad hdenz
  have hdense : Dense ({t : ℝ | t ≠ 1}) := by
    rw [dense_iff_closure_eq]
    have : ({t : ℝ | t ≠ 1} : Set ℝ) = ({1} : Set ℝ)ᶜ := rfl
    rw [this]
    exact Dense.closure_eq (dense_compl_singleton (1 : ℝ))
  exact congrFun (hcontL.ext_on hdense hcontR (fun x hx => heq_ne x hx)) t

/-- Strictly positive Bernstein coefficients of full length `d + 1` give strictly positive evaluation on `[0, 1]`. -/
lemma evalHom1D_nonneg_go (d : Nat) (m : Nat) (bs : List Int)
    (hpos : ∀ c ∈ bs, 0 < c) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (bs.zipIdx m).foldr (fun ⟨c, k⟩ acc => (c : ℝ) * (1 - t) ^ (d - k) * t ^ k + acc) 0 := by
  induction bs generalizing m with
  | nil => simp
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.foldr_cons]
    have hc : (0 : ℝ) < c := Int.cast_pos.mpr (hpos c (by simp))
    have hterm : 0 ≤ (c : ℝ) * (1 - t) ^ (d - m) * t ^ m := by
      have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      positivity
    have hrest := ih (m + 1) (fun x hx => hpos x (by simp [hx]))
    linarith

lemma evalHom1D_pos_go_of_mem (d : Nat) (m : Nat) (bs : List Int)
    (hpos : ∀ c ∈ bs, 0 < c) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (k0 : Nat) (hk0 : m ≤ k0) (hk1 : k0 < m + bs.length)
    (hterm_pos : 0 < (1 - t) ^ (d - k0) * t ^ k0) :
    0 < (bs.zipIdx m).foldr (fun ⟨c, k⟩ acc => (c : ℝ) * (1 - t) ^ (d - k) * t ^ k + acc) 0 := by
  induction bs generalizing m with
  | nil => simp at hk1; omega
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.foldr_cons]
    have hc : (0 : ℝ) < c := Int.cast_pos.mpr (hpos c (by simp))
    by_cases hkm : k0 = m
    · subst hkm
      have h1 : 0 < (c : ℝ) * (1 - t) ^ (d - k0) * t ^ k0 := by
        rw [mul_assoc]; exact mul_pos hc hterm_pos
      have h2 := evalHom1D_nonneg_go d (k0 + 1) cs (fun x hx => hpos x (by simp [hx])) t ht0 ht1
      linarith
    · have h1 : 0 ≤ (c : ℝ) * (1 - t) ^ (d - m) * t ^ m := by
        have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        positivity
      have h2 := ih (m + 1) (fun x hx => hpos x (by simp [hx])) (by omega)
        (by simp only [List.length_cons] at hk1; omega)
      linarith

lemma evalHom1D_pos_of_allPos (d : Nat) (bs : List Int) (hlen : bs.length = d + 1)
    (hpos : allPos1D bs = true) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalHom1D d bs t := by
  have hall : ∀ c ∈ bs, 0 < c := fun c hc => of_decide_eq_true (List.all_eq_true.mp hpos c hc)
  unfold evalHom1D
  by_cases ht : t < 1
  · exact evalHom1D_pos_go_of_mem d 0 bs hall t ht0 ht1 0 (by omega) (by omega) (by
      have h1 : 0 < 1 - t := sub_pos.mpr ht
      simp [pow_pos h1])
  · have hteq : t = 1 := le_antisymm ht1 (not_lt.mp ht)
    subst hteq
    exact evalHom1D_pos_go_of_mem d 0 bs hall 1 (by norm_num) (by norm_num) d (by omega) (by omega) (by simp)

/-- Check that `B = toBern2D a1 b1 d1 a2 b2 d2 P` has full shape `(du+1) × (ds+1)` and all entries `> 0`. -/
def certBern2D (a1 b1 d1 a2 b2 d2 : Int) (P : List (List Int)) : Bool :=
  let ds := P.length - 1
  let du := (P.map List.length).foldl max 0 - 1
  let B := toBern2D a1 b1 d1 a2 b2 d2 P
  decide (0 < P.length) && decide (B.length = du + 1) &&
    B.all (fun row => decide (row.length = ds + 1) && allPos1D row)

lemma foldl_max_ge (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons]
    have ⟨h1, h2⟩ := ih (max init a)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hmem

lemma eval2D_eq_sum_getD (P : List (List Int)) (s u : ℝ) :
    eval2D P s u = ∑ i ∈ Finset.range P.length, eval1D (P.getD i []) u * s ^ i := by
  induction P with
  | nil => simp [eval2D]
  | cons r P ih =>
    rw [eval2D_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
    rw [Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma eval1D_eq_sum_getD (cs : List Int) (x : ℝ) :
    eval1D cs x = ∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℝ) * x ^ i := by
  induction cs with
  | nil => simp [eval1D]
  | cons c cs ih =>
    rw [eval1D_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
    rw [Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma evalHom1D_eq_sum_getD (d : Nat) (bs : List Int) (hlen : bs.length ≤ d + 1) (t : ℝ) :
    evalHom1D d bs t = ∑ k ∈ Finset.range (d + 1), (bs.getD k 0 : ℝ) * (1 - t) ^ (d - k) * t ^ k := by
  have hgo : ∀ (m : Nat) (ls : List Int),
      (ls.zipIdx m).foldr (fun ⟨c, k⟩ acc => (c : ℝ) * (1 - t) ^ (d - k) * t ^ k + acc) 0 =
      ∑ k ∈ Finset.range ls.length, (ls.getD k 0 : ℝ) * (1 - t) ^ (d - (m + k)) * t ^ (m + k) := by
    intro m ls
    induction ls generalizing m with
    | nil => simp
    | cons c cs ih =>
      simp only [List.zipIdx_cons, List.foldr_cons, List.length_cons, Finset.sum_range_succ',
        List.getD_cons_zero, List.getD_cons_succ, add_zero]
      rw [ih (m + 1)]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have : m + (k + 1) = m + 1 + k := by omega
      rw [this]
  unfold evalHom1D
  rw [hgo 0 bs]
  simp only [zero_add]
  have hsub : Finset.range bs.length ⊆ Finset.range (d + 1) := Finset.range_mono hlen
  rw [← Finset.sum_subset hsub]
  intro k hk hnot
  have hge : bs.length ≤ k := by
    simp only [Finset.mem_range] at hnot; omega
  have hget : bs.getD k 0 = 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  rw [hget]; simp

/-- Main 2D Reflective Bernstein Positivity Theorem:
    If `certBern2D a1 b1 d1 a2 b2 d2 P = true`, then `eval2D P s u > 0` for all
    `(s, u) ∈ [a1/d1, b1/d1] × [a2/d2, b2/d2]`. -/
theorem eval2D_pos_of_bernstein (P : List (List Int)) (a1 b1 d1 a2 b2 d2 : Int)
    (hd1 : (0 : ℝ) < d1) (hd2 : (0 : ℝ) < d2) (hab1 : (a1 : ℝ) < b1) (hab2 : (a2 : ℝ) < b2)
    (hcert : certBern2D a1 b1 d1 a2 b2 d2 P = true)
    (s u : ℝ) (hs1 : (a1 : ℝ) / d1 ≤ s) (hs2 : s ≤ (b1 : ℝ) / d1)
    (hu1 : (a2 : ℝ) / d2 ≤ u) (hu2 : u ≤ (b2 : ℝ) / d2) :
    0 < eval2D P s u := by
  set ds := P.length - 1
  set du := (P.map List.length).foldl max 0 - 1
  set rowsU := P.map (toBern1D a2 b2 d2 du)
  set B := toBern2D a1 b1 d1 a2 b2 d2 P
  simp only [certBern2D, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hPpos, hBlen⟩, hBall⟩
  have hP_len : P.length = ds + 1 := by omega
  have hd1_ne : (d1 : ℝ) ≠ 0 := ne_of_gt hd1
  have hd2_ne : (d2 : ℝ) ≠ 0 := ne_of_gt hd2
  -- Reparametrize s = (a1*(1-x) + b1*x)/d1, u = (a2*(1-y) + b2*y)/d2 with x, y ∈ [0, 1]
  set x : ℝ := (s * d1 - a1) / (b1 - a1)
  set y : ℝ := (u * d2 - a2) / (b2 - a2)
  have hba1 : (0 : ℝ) < b1 - a1 := sub_pos.mpr hab1
  have hba2 : (0 : ℝ) < b2 - a2 := sub_pos.mpr hab2
  have hs1' : (a1 : ℝ) ≤ s * d1 := (div_le_iff₀ hd1).mp hs1
  have hs2' : s * d1 ≤ (b1 : ℝ) := (le_div_iff₀ hd1).mp hs2
  have hu1' : (a2 : ℝ) ≤ u * d2 := (div_le_iff₀ hd2).mp hu1
  have hu2' : u * d2 ≤ (b2 : ℝ) := (le_div_iff₀ hd2).mp hu2
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (le_of_lt hba1)
  have hx1 : x ≤ 1 := (div_le_one hba1).mpr (by linarith)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt hba2)
  have hy1 : y ≤ 1 := (div_le_one hba2).mpr (by linarith)
  have hs_eq : s = ((a1 : ℝ) * (1 - x) + (b1 : ℝ) * x) / (d1 : ℝ) := by
    dsimp [x]; field_simp [ne_of_gt hba1, hd1_ne]; ring
  have hu_eq : u = ((a2 : ℝ) * (1 - y) + (b2 : ℝ) * y) / (d2 : ℝ) := by
    dsimp [y]; field_simp [ne_of_gt hba2, hd2_ne]; ring
  -- Key identity: d1^ds * d2^du * eval2D P s u = ∑ j ∈ range(du+1), evalHom1D ds (B[j]) x * (1-y)^(du-j) * y^j
  have hrow_len : ∀ i < P.length, (P.getD i []).length ≤ du + 1 := by
    intro i hi
    have hmem : (P.getD i []).length ∈ P.map List.length := by
      rw [List.mem_map]
      refine ⟨P.getD i [], ?_, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    have hmax := (foldl_max_ge (P.map List.length) 0).2 _ hmem
    by_cases hzero : (P.map List.length).foldl max 0 = 0
    · omega
    · omega
  have hident : (d1 : ℝ) ^ ds * (d2 : ℝ) ^ du * eval2D P s u =
      ∑ j ∈ Finset.range (du + 1), evalHom1D ds (B.getD j []) x * (1 - y) ^ (du - j) * y ^ j := by
    rw [eval2D_eq_sum_getD, Finset.mul_sum]
    have hstep1 : ∀ i ∈ Finset.range P.length,
        (d1 : ℝ) ^ ds * (d2 : ℝ) ^ du * (eval1D (P.getD i []) u * s ^ i) =
        (d1 : ℝ) ^ ds * s ^ i *
          ∑ j ∈ Finset.range (du + 1),
            ((rowsU.getD i []).getD j 0 : ℝ) * (1 - y) ^ (du - j) * y ^ j := by
      intro i hi
      have hi' : i < P.length := Finset.mem_range.mp hi
      have hru : rowsU.getD i [] = toBern1D a2 b2 d2 du (P.getD i []) := by
        simp [rowsU, List.getD_eq_getElem?_getD, hi']
      have hblen : (rowsU.getD i []).length ≤ du + 1 := by
        rw [hru]; exact toBern1D_go_length a2 b2 d2 du 0 _ (by simpa using hrow_len i hi')
      rw [← evalHom1D_eq_sum_getD du _ hblen y, hru,
          evalHom1D_toBern1D a2 b2 d2 du _ (hrow_len i hi') hd2_ne y, ← hu_eq]
      ring
    rw [Finset.sum_congr rfl hstep1]
    -- Swap sums over i and j
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < du + 1 := Finset.mem_range.mp hj
    have hBj : B.getD j [] = toBern1D a1 b1 d1 ds (rowsU.map (fun r => r.getD j 0)) := by
      simp [B, toBern2D, rowsU, ds, du, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hj']
    have hcol_len : (rowsU.map (fun r => r.getD j 0)).length ≤ ds + 1 := by
      simp [rowsU]; omega
    rw [hBj, evalHom1D_toBern1D a1 b1 d1 ds _ hcol_len hd1_ne x, ← hs_eq, eval1D_eq_sum_getD]
    have hlen_eq : (rowsU.map (fun r => r.getD j 0)).length = P.length := by simp [rowsU]
    rw [hlen_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < P.length := Finset.mem_range.mp hi
    have hget : (rowsU.map (fun r => r.getD j 0)).getD i 0 = (rowsU.getD i []).getD j 0 := by
      have hi_ru : i < rowsU.length := by simp [rowsU, hi']
      simp [List.getD_eq_getElem?_getD, hi_ru]
    rw [hget]
    ring
  -- Show RHS > 0!
  have hterm_pos : ∀ j ∈ Finset.range (du + 1), 0 < evalHom1D ds (B.getD j []) x := by
    intro j hj
    have hj' : j < B.length := by rw [hBlen]; exact Finset.mem_range.mp hj
    have hmem : B.getD j [] ∈ B := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      exact List.getElem_mem hj'
    have hrow := List.all_eq_true.mp hBall (B.getD j []) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
    exact evalHom1D_pos_of_allPos ds (B.getD j []) hrow.1 hrow.2 x hx0 hx1
  have hrhs_pos : 0 < ∑ j ∈ Finset.range (du + 1),
      evalHom1D ds (B.getD j []) x * (1 - y) ^ (du - j) * y ^ j := by
    have hnonneg : ∀ j ∈ Finset.range (du + 1),
        0 ≤ evalHom1D ds (B.getD j []) x * (1 - y) ^ (du - j) * y ^ j := by
      intro j hj
      have h1 := le_of_lt (hterm_pos j hj)
      have h2 : 0 ≤ 1 - y := sub_nonneg.mpr hy1
      positivity
    by_cases hy : y < 1
    · exact Finset.sum_pos' hnonneg ⟨0, Finset.mem_range.mpr (by omega), by
        have h1 := hterm_pos 0 (Finset.mem_range.mpr (by omega))
        have h2 : 0 < 1 - y := sub_pos.mpr hy
        simp only [Nat.sub_zero, pow_zero, mul_one]
        exact mul_pos h1 (pow_pos h2 du)⟩
    · have hyeq : y = 1 := le_antisymm hy1 (not_lt.mp hy)
      exact Finset.sum_pos' hnonneg ⟨du, Finset.mem_range.mpr (by omega), by
        have h1 := hterm_pos du (Finset.mem_range.mpr (by omega))
        rw [hyeq]; simp only [sub_self, Nat.sub_self, pow_zero, one_pow, mul_one]; exact h1⟩
  have hprod_pos : 0 < (d1 : ℝ) ^ ds * (d2 : ℝ) ^ du * eval2D P s u := hident.symm ▸ hrhs_pos
  have hscale_pos : 0 < (d1 : ℝ) ^ ds * (d2 : ℝ) ^ du := mul_pos (pow_pos hd1 ds) (pow_pos hd2 du)
  exact (mul_pos_iff_of_pos_left hscale_pos).mp hprod_pos

end BernsteinEngine

/-!
## Part 2: Exact Bivariate Polynomials & All 8 Kernel-Checked Bernstein Certificates
-/

section PolynomialCertificates

def D_hat_poly : List (List Int) := [[1, 0, 2], [0, -3, -6], [0, 0, 9], [0, 0, -2, -1]]

def N_su_poly : List (List Int) := [[0, 0, 8], [0, 0, -24], [0, 0, 27], [0, 0, -8, -8], [0, 0, 0, 0, 6], [], [0, 0, 0, 0, 0, 0, -1]]

def P_su_poly : List (List Int) := [[4, -4], [-9, 10, -4], [4, -5, 10], [0, 2, -11], [0, 0, 2, 1]]

def C_tt_poly : List (List Int) := [[54, -144, -72, 288, -72], [-48, -48, 1200, -1440, 0, -96], [0, 144, -1530, 576, 1692, 288, 288], [0, 0, 756, 1260, -2484, -972, -1152], [0, 0, -192, -1260, 684, 1428, 1728, 0, -120], [0, 0, 0, 288, 504, -360, -1368, 360, 576], [0, 0, 0, 0, -72, -288, 216, -792, -1332], [0, 0, 0, 0, 0, 0, 36, 828, 1692, 36], [0, 0, 0, 0, 0, 0, 0, -108, -1242, -108], [0, 0, 0, 0, 0, 0, 0, 0, 288, 144], [0, 0, 0, 0, 0, 0, 0, 0, -24, -24, -6]]

def C_tu_poly : List (List Int) := [[-24, 48, 144, -96], [0, 72, -792, 0, 144], [24, 0, 726, 1440, -324, 96], [0, -120, -288, -2022, -708, -288, -192], [0, 0, 162, 864, 1566, 432, 648], [0, 0, 48, -90, -648, -294, -576, 0, 48], [0, 0, 0, -96, -66, -288, -30, -96, -180], [0, 0, 0, 0, 36, 342, 432, 126, 252], [0, 0, 0, 0, 0, 0, -306, 0, -126], [0, 0, 0, 0, 0, 0, 24, -30, -72, 6], [0, 0, 0, 0, 0, 0, 0, 0, 90], [0, 0, 0, 0, 0, 0, 0, 0, -12, -6]]

def C_uu_poly : List (List Int) := [[16, 0, -96], [0, -96, 288, 288], [0, 0, 36, -864, -216], [-16, 0, -192, 324, 648, -96], [0, 96, 288, 576, -348, 288, 144], [0, 0, -324, -864, -432, -108, -432], [0, 0, 0, 540, 648, -192, 204, 0, -24], [0, 0, 0, 0, -300, 288, 288, 12, 72], [0, 0, 0, 0, 0, -180, -432, 0, -36], [0, 0, 0, 0, 0, 0, 228, 0, -48, -4], [0, 0, 0, 0, 0, 0, 0, -12, 72], [0, 0, 0, 0, 0, 0, 0, 0, -36], [0, 0, 0, 0, 0, 0, 0, 0, 0, 4]]

def H_tt_shift_poly : List (List Int) := [[258, -720, -432, 1440, -504, 0, -96], [-240, -132, 6216, -6768, 864, -48, 864], [0, 720, -8298, 1584, 5220, -1152, -2448], [0, 0, 3852, 8604, -6300, 3060, 4896, 144], [0, 0, -960, -6732, -3492, -5820, -11016, -864, -600], [0, 0, 0, 1440, 4464, 10512, 17136, 4392, 2880], [0, 0, 0, 0, -504, -5472, -17712, -8136, -6732], [0, 0, 0, 0, 0, 432, 7308, 8028, 8676, 180], [0, 0, 0, 0, 0, 0, -1296, -1836, -6534, -540], [0, 0, 0, 0, 0, 0, 96, 144, 1512, 732], [0, 0, 0, 0, 0, 0, 0, 0, -120, -120, -30]]

def Q_det5_poly : List (List Int) := [[732, 1440, -12336, 2880, 480, -5760, 12288, -11520, 4800, 0, 768], [-3360, -2496, 43488, 65904, -36000, 56160, -98112, 96576, -40320, -1920, -11520], [5760, 7200, -134208, -217872, -69912, -72000, 282240, -345024, 127008, 34560, 74880], [-4128, -17280, 250200, 563160, 230568, 164328, -685440, 810720, -191712, -205152, -303360, -1920], [960, 14496, -250560, -1017480, -581700, 162504, 1266096, -1058400, 64800, 728928, 898368, 23040, 4800], [0, -2880, 145944, 1100160, 1194840, -633132, -2609568, 251928, -87840, -1933920, -2151936, -155520, -51840], [0, 0, -51168, -696624, -1520760, 437400, 3667332, 2247480, 1319760, 4252320, 4467360, 675840, 280992], [0, 0, 5760, 232992, 1111704, 383400, -2965800, -3913500, -3793968, -7655184, -8004960, -2043360, -968928, -6240], [0, 0, 0, -23040, -383508, -756720, 981360, 2603520, 4393512, 10054224, 11770992, 4344480, 2338560, 50400], [0, 0, 0, 0, 32448, 311916, 348192, -304920, -1668720, -8471064, -12963360, -6586176, -4075200, -203520], [0, 0, 0, 0, 0, -21888, -223140, -666864, -585360, 3496560, 9939144, 6918912, 5186568, 502560, 4320], [0, 0, 0, 0, 0, 0, 24552, 258804, 762120, -376560, -4568760, -4986432, -4715064, -822744, -24480], [0, 0, 0, 0, 0, 0, 0, -37440, -165480, -107520, 1358880, 2224920, 3005052, 878664, 63696], [0, 0, 0, 0, 0, 0, 0, 0, 15840, -35592, -399144, -795600, -1240200, -580668, -83808, -840], [0, 0, 0, 0, 0, 0, 0, 0, 0, 14400, 97272, 295632, 422280, 175320, 42228, 2520], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12432, -45432, -140280, -7800, 27720, -1596], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576, 18492, -13296, -46800, -1680, -60], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 288, 3996, 28656, 3240], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -192, -6132, -2928], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360, 420, 120]]

def Q_lin_poly : List (List Int) := [[300, -792, 2200, -1584], [0, -900, -4224, 4752], [0, 0, 8100, -7128], [0, 0, -2200, -316, 792], [0, 0, 0, 0, 1200], [], [0, 0, 0, 0, 0, 0, -200]]

-- Exact polynomial algebraic identities verified by kernel reduction
lemma eval2D_D_hat (s u : ℝ) :
    eval2D D_hat_poly s u = (1 - s * u) ^ 3 + 2 * u ^ 2 * (1 - s) ^ 3 := by
  simp [D_hat_poly, eval2D, eval1D]; ring

lemma eval2D_N_su (s u : ℝ) :
    eval2D N_su_poly s u = (s * u) ^ 2 * (3 + s * u) * (1 - s * u) ^ 3 + 8 * u ^ 2 * (1 - s) ^ 3 := by
  simp [N_su_poly, eval2D, eval1D]; ring

lemma eval2D_P_su (s u : ℝ) :
    eval2D P_su_poly s u =
      s ^ 4 * u ^ 3 + 2 * s ^ 4 * u ^ 2 - 11 * s ^ 3 * u ^ 2 + 2 * s ^ 3 * u +
      10 * s ^ 2 * u ^ 2 - 5 * s ^ 2 * u + 4 * s ^ 2 - 4 * s * u ^ 2 +
      10 * s * u - 9 * s - 4 * u + 4 := by
  simp [P_su_poly, eval2D, eval1D]; ring

lemma eval2D_Q_lin (s u : ℝ) :
    eval2D Q_lin_poly s u =
      200 * eval2D N_su_poly s u - 12 * eval2D D_hat_poly s u * (66 * u - 25) := by
  have h : trim2D Q_lin_poly =
      trim2D (poly2dSub (poly2dScale 200 N_su_poly)
        (poly2dScale 12 (poly2dMul D_hat_poly [[-25, 66]]))) := by decide
  rw [eval2D_eq_of_trim_eq h, eval2D_sub, eval2D_scale, eval2D_scale, eval2D_mul]
  simp [eval2D, eval1D]; ring

lemma eval2D_H_tt_shift (s u : ℝ) :
    eval2D H_tt_shift_poly s u = 5 * eval2D C_tt_poly s u - 12 * (eval2D D_hat_poly s u) ^ 3 := by
  have h : trim2D H_tt_shift_poly =
      trim2D (poly2dSub (poly2dScale 5 C_tt_poly) (poly2dScale 12 (poly2dPow D_hat_poly 3))) := by
    decide
  rw [eval2D_eq_of_trim_eq h, eval2D_sub, eval2D_scale, eval2D_scale, eval2D_pow]
  norm_num

set_option maxRecDepth 4096 in
lemma eval2D_det5_factor (s u : ℝ) :
    (5 * eval2D C_tt_poly s u - 12 * (eval2D D_hat_poly s u) ^ 3) *
      (eval2D C_uu_poly s u - 2 * (eval2D D_hat_poly s u) ^ 3) -
      5 * (eval2D C_tu_poly s u) ^ 2 =
    eval2D D_hat_poly s u * eval2D Q_det5_poly s u := by
  have h : trim2D (poly2dSub
      (poly2dMul (poly2dSub (poly2dScale 5 C_tt_poly) (poly2dScale 12 (poly2dPow D_hat_poly 3)))
        (poly2dSub C_uu_poly (poly2dScale 2 (poly2dPow D_hat_poly 3))))
      (poly2dScale 5 (poly2dPow C_tu_poly 2))) =
      trim2D (poly2dMul D_hat_poly Q_det5_poly) := by decide
  have hev := eval2D_eq_of_trim_eq h s u
  simp only [eval2D_sub, eval2D_mul, eval2D_scale, eval2D_pow] at hev
  norm_num at hev
  exact hev

-- All 8 Kernel-Checked 2D Bernstein Positivity Certificates
theorem cert_box1_P_su_pos (s u : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) : 0 < eval2D P_su_poly s u :=
  eval2D_pos_of_bernstein P_su_poly 0 1 2 0 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) s u (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

theorem cert_box2_P_su_neg (s u : ℝ) (hs0 : 4 / 5 ≤ s) (hs1 : s ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) : eval2D P_su_poly s u < 0 := by
  have h := eval2D_pos_of_bernstein (poly2dScale (-1) P_su_poly) 4 5 5 0 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) s u
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  rw [eval2D_scale] at h; norm_num at h; linarith

theorem cert_box3_H_tt_pos (s u : ℝ) (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 4 / 5)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) : 0 < eval2D H_tt_shift_poly s u :=
  eval2D_pos_of_bernstein H_tt_shift_poly 5 8 10 0 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) s u (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

theorem cert_box4_Q_det5_pos (s u : ℝ) (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 4 / 5)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) : 0 < eval2D Q_det5_poly s u :=
  eval2D_pos_of_bernstein Q_det5_poly 5 8 10 0 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) s u (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

theorem cert_box5_Q_lin_pos (s u : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 9 / 20)
    (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) : 0 < eval2D Q_lin_poly s u :=
  eval2D_pos_of_bernstein Q_lin_poly 0 9 20 1 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) s u (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

theorem cert_box6_Q_lin_pos (s u : ℝ) (hs0 : 9 / 20 ≤ s) (hs1 : s ≤ 27 / 40)
    (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 3 / 4) : 0 < eval2D Q_lin_poly s u :=
  eval2D_pos_of_bernstein Q_lin_poly 18 27 40 2 3 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) s u (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

theorem cert_box7_Q_lin_pos (s u : ℝ) (hs0 : 27 / 40 ≤ s) (hs1 : s ≤ 9 / 10)
    (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 3 / 4) : 0 < eval2D Q_lin_poly s u :=
  eval2D_pos_of_bernstein Q_lin_poly 27 36 40 2 3 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) s u (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

theorem cert_box8_Q_lin_pos (s u : ℝ) (hs0 : 9 / 20 ≤ s) (hs1 : s ≤ 9 / 10)
    (hu0 : 3 / 4 ≤ u) (hu1 : u ≤ 1) : 0 < eval2D Q_lin_poly s u :=
  eval2D_pos_of_bernstein Q_lin_poly 9 18 20 3 4 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) s u (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

theorem Q_lin_pos_all (s u : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 9 / 10)
    (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) : 0 < eval2D Q_lin_poly s u := by
  by_cases hs : s ≤ 9 / 20
  · exact cert_box5_Q_lin_pos s u hs0 hs hu0 hu1
  · by_cases hu : u ≤ 3 / 4
    · by_cases hs2 : s ≤ 27 / 40
      · exact cert_box6_Q_lin_pos s u (le_of_not_ge hs) hs2 hu0 hu
      · exact cert_box7_Q_lin_pos s u (le_of_not_ge hs2) hs1 hu0 hu
    · exact cert_box8_Q_lin_pos s u (le_of_not_ge hs) hs1 (le_of_not_ge hu) hu1

end PolynomialCertificates

/-!
## Part 3: Exact 1D Integrals, Quadratic Elimination, Positive-Bias SOS, and Saturation
-/

section OneDIntegralsAndElimination

/-- Diagonal squared-error integral `D(a, b) = ∫_0^1 (w - max(a*w + b, 0))^2 dw` for `a ≥ 0`. -/
def D_diag (a b : ℝ) : ℝ :=
  if 0 ≤ b then (1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2
  else if a + b ≤ 0 then 1 / 3
  else 1 / 3 - (a + b) ^ 2 * (2 * a - b) / (3 * a ^ 2) + (a + b) ^ 3 / (3 * a)

/-- Cross-interference integral `C(g, b) = ∫_0^1 max(g*w + b, 0)^2 dw`. -/
def C_cross (g b : ℝ) : ℝ :=
  if 0 ≤ b then
    if 0 ≤ g + b then g ^ 2 / 3 + g * b + b ^ 2
    else b ^ 3 / (3 * (-g))
  else
    if g + b ≤ 0 then 0
    else (g + b) ^ 3 / (3 * g)

/-- Exact verification that `D_diag` equals the Lebesgue/interval integral for `a ≥ 0, b ≥ 0`. -/
theorem D_diag_eq_integral_pos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ w in (0 : ℝ)..1, (w - max (a * w + b) 0) ^ 2 = D_diag a b := by
  have hcongr : Set.EqOn (fun w : ℝ => (w - max (a * w + b) 0) ^ 2)
      (fun w : ℝ => ((1 - a) * w - b) ^ 2) (Set.uIcc 0 1) := by
    intro w hw
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hw
    have hnn : 0 ≤ a * w + b := by nlinarith [hw.1]
    rw [max_eq_left hnn]; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (1 - a) ^ 2 * x ^ 3 / 3 - (1 - a) * b * x ^ 2 + b ^ 2 * x)
        (((1 - a) * w - b) ^ 2) w := by
    intro w _
    have h1 := ((hasDerivAt_pow 3 w).const_mul ((1 - a) ^ 2)).div_const 3
    have h2 := (hasDerivAt_pow 2 w).const_mul ((1 - a) * b)
    have h3 := (hasDerivAt_id w).const_mul (b ^ 2)
    exact ((h1.sub h2).add h3).congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ => ((1 - a) * x - b) ^ 2).intervalIntegrable _ _)]
  simp [D_diag, hb]

theorem D_diag_eq_integral_neg (a b : ℝ) (ha : 0 < a) (hb : b ≤ 0) (hab : 0 ≤ a + b) :
    ∫ w in (0 : ℝ)..1, (w - max (a * w + b) 0) ^ 2 = D_diag a b := by
  set t : ℝ := -b / a
  have ht0 : 0 ≤ t := div_nonneg (neg_nonneg.mpr hb) (le_of_lt ha)
  have ht1 : t ≤ 1 := (div_le_one ha).mpr (by linarith)
  have hcont : Continuous (fun w : ℝ => (w - max (a * w + b) 0) ^ 2) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := t) (c := 1) (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)).symm
  rw [hsplit]
  have hleft : ∫ w in (0 : ℝ)..t, (w - max (a * w + b) 0) ^ 2 = t ^ 3 / 3 := by
    have hcongr : Set.EqOn (fun w : ℝ => (w - max (a * w + b) 0) ^ 2) (fun w : ℝ => w ^ 2) (Set.uIcc 0 t) := by
      intro w hw; dsimp only
      rw [Set.uIcc_of_le ht0] at hw
      have hnp : a * w + b ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hw.2 (le_of_lt ha)
        have hat : a * t = -b := mul_div_cancel₀ (-b) (ne_of_gt ha)
        linarith
      rw [max_eq_right hnp]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ w ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (w ^ 2) w := by
      intro w _
      exact ((hasDerivAt_pow 3 w).div_const 3).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable _ _)]
    ring
  have hright : ∫ w in t..1, (w - max (a * w + b) 0) ^ 2 =
      ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) -
      ((1 - a) ^ 2 * t ^ 3 / 3 - (1 - a) * b * t ^ 2 + b ^ 2 * t) := by
    have hcongr : Set.EqOn (fun w : ℝ => (w - max (a * w + b) 0) ^ 2)
        (fun w : ℝ => ((1 - a) * w - b) ^ 2) (Set.uIcc t 1) := by
      intro w hw; dsimp only
      rw [Set.uIcc_of_le ht1] at hw
      have hnn : 0 ≤ a * w + b := by
        have := mul_le_mul_of_nonneg_left hw.1 (le_of_lt ha)
        have hat : a * t = -b := mul_div_cancel₀ (-b) (ne_of_gt ha)
        linarith
      rw [max_eq_left hnn]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ w ∈ Set.uIcc t 1,
        HasDerivAt (fun x : ℝ => (1 - a) ^ 2 * x ^ 3 / 3 - (1 - a) * b * x ^ 2 + b ^ 2 * x)
          (((1 - a) * w - b) ^ 2) w := by
      intro w _
      have h1 := ((hasDerivAt_pow 3 w).const_mul ((1 - a) ^ 2)).div_const 3
      have h2 := (hasDerivAt_pow 2 w).const_mul ((1 - a) * b)
      have h3 := (hasDerivAt_id w).const_mul (b ^ 2)
      exact ((h1.sub h2).add h3).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => ((1 - a) * x - b) ^ 2).intervalIntegrable _ _)]
    ring
  rw [hleft, hright]
  unfold D_diag
  by_cases hb0 : 0 ≤ b
  · have hbeq : b = 0 := le_antisymm hb hb0
    subst hbeq; simp [t]
  · simp only [hb0, ↓reduceIte]
    by_cases hab0 : a + b ≤ 0
    · have habe : a + b = 0 := le_antisymm hab0 hab
      have hbeq : b = -a := by linarith
      subst hbeq; simp only [hab0, ↓reduceIte, t]
      field_simp [ne_of_gt ha]; ring
    · simp only [hab0, ↓reduceIte, t]
      field_simp [ne_of_gt ha]; ring

theorem C_cross_eq_integral_neg_pos (g b : ℝ) (hb : b ≤ 0) (hgb : 0 < g + b) :
    ∫ w in (0 : ℝ)..1, (max (g * w + b) 0) ^ 2 = C_cross g b := by
  have hg : 0 < g := by linarith
  set t : ℝ := -b / g
  have ht0 : 0 ≤ t := div_nonneg (neg_nonneg.mpr hb) (le_of_lt hg)
  have ht1 : t ≤ 1 := (div_le_one hg).mpr (by linarith)
  have hcont : Continuous (fun w : ℝ => (max (g * w + b) 0) ^ 2) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := t) (c := 1) (μ := MeasureTheory.volume)
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)).symm
  rw [hsplit]
  have hleft : ∫ w in (0 : ℝ)..t, (max (g * w + b) 0) ^ 2 = 0 := by
    have hcongr : Set.EqOn (fun w : ℝ => (max (g * w + b) 0) ^ 2) (fun _ => 0) (Set.uIcc 0 t) := by
      intro w hw; dsimp only; rw [Set.uIcc_of_le ht0] at hw
      have hnp : g * w + b ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hw.2 (le_of_lt hg)
        have hgt : g * t = -b := mul_div_cancel₀ (-b) (ne_of_gt hg)
        linarith
      rw [max_eq_right hnp]; ring
    rw [intervalIntegral.integral_congr hcongr]; simp
  have hright : ∫ w in t..1, (max (g * w + b) 0) ^ 2 = (g + b) ^ 3 / (3 * g) := by
    have hcongr : Set.EqOn (fun w : ℝ => (max (g * w + b) 0) ^ 2)
        (fun w : ℝ => (g * w + b) ^ 2) (Set.uIcc t 1) := by
      intro w hw; dsimp only; rw [Set.uIcc_of_le ht1] at hw
      have hnn : 0 ≤ g * w + b := by
        have := mul_le_mul_of_nonneg_left hw.1 (le_of_lt hg)
        have hgt : g * t = -b := mul_div_cancel₀ (-b) (ne_of_gt hg)
        linarith
      rw [max_eq_left hnn]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ w ∈ Set.uIcc t 1,
        HasDerivAt (fun x : ℝ => (g * x + b) ^ 3 / (3 * g)) ((g * w + b) ^ 2) w := by
      intro w _
      have h1 : HasDerivAt (fun x : ℝ => g * x + b) g w := by
        simpa using ((hasDerivAt_id w).const_mul g).add_const b
      exact ((h1.pow 3).div_const (3 * g)).congr_deriv (by
        have hgne : g ≠ 0 := ne_of_gt hg
        norm_num; field_simp [hgne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => (g * x + b) ^ 2).intervalIntegrable _ _)]
    have hgt : g * t + b = 0 := by dsimp [t]; field_simp [ne_of_gt hg]; ring
    rw [hgt]; ring
  rw [hleft, hright, zero_add]
  unfold C_cross
  by_cases hb0 : 0 ≤ b
  · have hbeq : b = 0 := le_antisymm hb hb0
    subst hbeq
    have hg0 : 0 ≤ g + 0 := by linarith
    simp only [le_refl, ↓reduceIte, hg0]
    field_simp [ne_of_gt hg]; ring
  · simp [hb0, not_le.mpr hgb]

/-- Reduced pair energy `Psi(t, u)` after exact quadratic elimination of squared norm `a > 0`. -/
def Psi (t u : ℝ) : ℝ :=
  if u ≤ 0 then t ^ 2 * (3 + t) / 12
  else
    let q := (1 - t) ^ 3 + 2 * (max (u - t) 0) ^ 3 / u
    1 / 3 - (1 - t) ^ 4 * (2 + t) ^ 2 / (12 * q)

/-- Saturated reduced energy `Phi_sat(u) = 2*u^2 / (3*(1 + 2*u^2))` for `u ≥ 0`. -/
def Phi_sat (u : ℝ) : ℝ := 2 * u ^ 2 / (3 * (1 + 2 * u ^ 2))

/-- Exact nonnegative algebraic form of `Psi(t, u)` for `0 ≤ t ≤ u`, `u > 0`, `t < 1`. -/
lemma Psi_eq_nonneg_form (t u : ℝ) (hu : 0 < u) (htu : t ≤ u) (ht1 : t < 1) :
    Psi t u = (t ^ 2 * (3 + t) * (1 - t) ^ 3 + 8 * (u - t) ^ 3 / u) /
      (12 * ((1 - t) ^ 3 + 2 * (u - t) ^ 3 / u)) := by
  have h1 : ¬ u ≤ 0 := not_le.mpr hu
  have h2 : max (u - t) 0 = u - t := max_eq_left (sub_nonneg.mpr htu)
  have hden : 0 < (1 - t) ^ 3 + 2 * (u - t) ^ 3 / u := by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hut : 0 ≤ u - t := sub_nonneg.mpr htu
    positivity
  unfold Psi
  simp only [h1, ↓reduceIte, h2]
  have hden12 : 12 * ((1 - t) ^ 3 + 2 * (u - t) ^ 3 / u) ≠ 0 := by positivity
  rw [div_sub_div _ _ (by norm_num : (3 : ℝ) ≠ 0) hden12]
  have hnum : 1 * (12 * ((1 - t) ^ 3 + 2 * (u - t) ^ 3 / u)) - 3 * ((1 - t) ^ 4 * (2 + t) ^ 2) =
      3 * (t ^ 2 * (3 + t) * (1 - t) ^ 3 + 8 * (u - t) ^ 3 / u) := by
    field_simp [ne_of_gt hu]; ring
  rw [hnum]
  field_simp [hden12]

/-- Relation between `Psi(s*u, u)` and our reflective bivariate polynomials `N_su_poly`, `D_hat_poly`. -/
lemma Psi_su_eq_eval2D (s u : ℝ) (hu : 0 < u) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsu : s * u < 1) :
    Psi (s * u) u = eval2D N_su_poly s u / (12 * eval2D D_hat_poly s u) := by
  have htu : s * u ≤ u := by nlinarith
  rw [Psi_eq_nonneg_form (s * u) u hu htu hsu, eval2D_N_su, eval2D_D_hat]
  have h1 : 8 * (u - s * u) ^ 3 / u = 8 * u ^ 2 * (1 - s) ^ 3 := by
    field_simp [ne_of_gt hu]
  have h2 : 2 * (u - s * u) ^ 3 / u = 2 * u ^ 2 * (1 - s) ^ 3 := by
    field_simp [ne_of_gt hu]
  rw [h1, h2]

/-- Exact quadratic elimination in `a > 0` for negative bias `b = -a * t` (`t ∈ [0, 1)`). -/
theorem quad_elim_identity (a t B : ℝ) (hB : 0 < B) :
    let A := (1 - t) ^ 2 * (2 + t)
    1 / 3 - A * a / 3 + B * a ^ 2 / 3 =
      (1 / 3 - A ^ 2 / (12 * B)) + (B / 3) * (a - A / (2 * B)) ^ 2 := by
  intro A
  field_simp [ne_of_gt hB]
  ring

/-- AM-HM neighbor splitting: averaging denominators increases `1/3 - A^2/(12*B)`, with exact equality iff `Q1 = Q2`. -/
theorem am_hm_neighbor_split (A Q1 Q2 : ℝ) (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) :
    (1 / 3 - A ^ 2 / (12 * ((Q1 + Q2) / 2))) -
      ((1 / 3 - A ^ 2 / (12 * Q1)) + (1 / 3 - A ^ 2 / (12 * Q2))) / 2 =
    A ^ 2 * (Q1 - Q2) ^ 2 / (24 * Q1 * Q2 * (Q1 + Q2)) := by
  have hsum : 0 < Q1 + Q2 := add_pos hQ1 hQ2
  field_simp [ne_of_gt hQ1, ne_of_gt hQ2, ne_of_gt hsum]
  ring

theorem am_hm_neighbor_ge (A Q1 Q2 : ℝ) (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) :
    ((1 / 3 - A ^ 2 / (12 * Q1)) + (1 / 3 - A ^ 2 / (12 * Q2))) / 2 ≤
      1 / 3 - A ^ 2 / (12 * ((Q1 + Q2) / 2)) := by
  have h := am_hm_neighbor_split A Q1 Q2 hQ1 hQ2
  have hnn : 0 ≤ A ^ 2 * (Q1 - Q2) ^ 2 / (24 * Q1 * Q2 * (Q1 + Q2)) := by positivity
  linarith

/-- Zero-column elimination: any vertex with `a = 0` pays at least `17/60 > 1/9` in `5 * L_1`. -/
theorem zero_col_loss_ge (b : ℝ) :
    17 / 60 ≤ D_diag 0 b + 4 * C_cross 0 b := by
  unfold D_diag C_cross
  by_cases hb : 0 ≤ b
  · simp only [hb, ↓reduceIte, zero_add]
    have hsq : (1 - 0) ^ 2 / 3 - (1 - 0) * b + b ^ 2 + 4 * (0 ^ 2 / 3 + 0 * b + b ^ 2) =
        17 / 60 + 5 * (b - 1 / 10) ^ 2 := by ring
    nlinarith [sq_nonneg (b - 1 / 10)]
  · have hb_le : 0 + b ≤ 0 := by linarith
    simp only [hb, ↓reduceIte, hb_le]
    norm_num

/-- Exact Sum-of-Squares Identity 1 (one positive neighbor, positive bias): `R_1(a, b) ≥ 1/6`. -/
theorem R_1_sos_identity (a b : ℝ) :
    ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) + (a ^ 2 / 3 + a * b + b ^ 2) =
      1 / 6 + (2 * a + 3 * b - 1) ^ 2 / 6 + b ^ 2 / 2 := by
  ring

/-- For ALL `a ≥ 0, b ≥ 0, u ≥ 0`, one positive neighbor with positive bias satisfies
    `D(a, b) + C(a*u, b) ≥ Phi_sat(u) / 2`, strictly if `b > 0`. -/
theorem R_u_ge_half_Phi_sat (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    Phi_sat u / 2 ≤ D_diag a b + C_cross (a * u) b ∧
    (0 < b → Phi_sat u / 2 < D_diag a b + C_cross (a * u) b) := by
  have hau : 0 ≤ a * u + b := by nlinarith
  have hval : D_diag a b + C_cross (a * u) b =
      (1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2 + ((a * u) ^ 2 / 3 + (a * u) * b + b ^ 2) := by
    simp [D_diag, C_cross, hb, hau]
  rw [hval]
  by_cases hu1 : u ≤ 1
  · -- For 0 ≤ u ≤ 1, complete the square in (a, b) around (1/(1+u^2), 0)!
    have hden : 0 < 1 + u ^ 2 := by positivity
    have hden2 : 0 < 1 + 2 * u ^ 2 := by positivity
    have hident :
        ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2 + ((a * u) ^ 2 / 3 + (a * u) * b + b ^ 2)) -
          u ^ 2 / (3 * (1 + u ^ 2)) =
        (1 + u ^ 2) / 3 * (a - 1 / (1 + u ^ 2) + 3 * (1 + u) / (2 * (1 + u ^ 2)) * b) ^ 2 +
          (5 - 6 * u + 5 * u ^ 2) / (4 * (1 + u ^ 2)) * b ^ 2 +
          u * (1 - u) / (1 + u ^ 2) * b := by
      field_simp [ne_of_gt hden]; ring
    have hq5 : 0 < 5 - 6 * u + 5 * u ^ 2 := by nlinarith [sq_nonneg (u - 3 / 5)]
    have hlin : 0 ≤ u * (1 - u) / (1 + u ^ 2) * b := by
      have : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      positivity
    have hcmp : Phi_sat u / 2 ≤ u ^ 2 / (3 * (1 + u ^ 2)) := by
      unfold Phi_sat
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg u]
    have hsq1 : 0 ≤ (1 + u ^ 2) / 3 * (a - 1 / (1 + u ^ 2) + 3 * (1 + u) / (2 * (1 + u ^ 2)) * b) ^ 2 := by
      positivity
    have hsq2 : 0 ≤ (5 - 6 * u + 5 * u ^ 2) / (4 * (1 + u ^ 2)) * b ^ 2 := by positivity
    refine ⟨by linarith, fun hbpos => ?_⟩
    have hsq2_pos : 0 < (5 - 6 * u + 5 * u ^ 2) / (4 * (1 + u ^ 2)) * b ^ 2 := by positivity
    linarith
  · have h1 : a ^ 2 ≤ (a * u) ^ 2 := by
      have : (a * u) ^ 2 - a ^ 2 = a ^ 2 * (u - 1) * (u + 1) := by ring
      have : 0 ≤ a ^ 2 * (u - 1) * (u + 1) := by
        have : 0 ≤ u - 1 := by linarith
        have : 0 ≤ u + 1 := by linarith
        positivity
      linarith
    have h2 : a * b ≤ a * u * b := by
      have : a * u * b - a * b = a * b * (u - 1) := by ring
      have : 0 ≤ a * b * (u - 1) := by
        have : 0 ≤ u - 1 := by linarith
        positivity
      linarith
    have hmono : ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) + (a ^ 2 / 3 + a * b + b ^ 2) ≤
        ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) + ((a * u) ^ 2 / 3 + (a * u) * b + b ^ 2) := by
      linarith
    have hsos := R_1_sos_identity a b
    have hphi_lt : Phi_sat u / 2 < 1 / 6 := by
      unfold Phi_sat
      have hden : 0 < 3 * (1 + 2 * u ^ 2) * 2 := by positivity
      rw [div_div, div_lt_div_iff₀ hden (by norm_num)]
      nlinarith
    have hge_sixth : 1 / 6 ≤ ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) + (a ^ 2 / 3 + a * b + b ^ 2) := by
      rw [hsos]; nlinarith [sq_nonneg (2 * a + 3 * b - 1), sq_nonneg b]
    exact ⟨by linarith, fun _ => by linarith⟩

/-- Exact Sum-of-Squares Identity 2 (two positive neighbors, positive bias): `Q_1(a, b) ≥ 2/9`. -/
theorem Q_1_sos_identity (a b : ℝ) :
    ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) + 2 * (a ^ 2 / 3 + a * b + b ^ 2) =
      2 / 9 + (a + 3 * b / 2 - 1 / 3) ^ 2 + 3 * b ^ 2 / 4 := by
  ring

/-- For `u ≥ 1`, `a ≥ 0, b ≥ 0`: `D(a, b) + 2*C(a*u, b) ≥ 2/9` (hence vertex cost `≥ 1/9 > 5*Phi*`). -/
theorem Q_u_ge_two_ninths_of_ge_one (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 1 ≤ u) :
    2 / 9 ≤ D_diag a b + 2 * C_cross (a * u) b := by
  have hau : 0 ≤ a * u + b := by nlinarith
  have hval : D_diag a b + 2 * C_cross (a * u) b =
      (1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2 + 2 * ((a * u) ^ 2 / 3 + (a * u) * b + b ^ 2) := by
    simp [D_diag, C_cross, hb, hau]
  rw [hval]
  have hmono : ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) + 2 * (a ^ 2 / 3 + a * b + b ^ 2) ≤
      ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) + 2 * ((a * u) ^ 2 / 3 + (a * u) * b + b ^ 2) := by
    have h1 : a ^ 2 ≤ (a * u) ^ 2 := by
      have : (a * u) ^ 2 - a ^ 2 = a ^ 2 * (u - 1) * (u + 1) := by ring
      have : 0 ≤ a ^ 2 * (u - 1) * (u + 1) := by
        have : 0 ≤ u - 1 := by linarith
        have : 0 ≤ u + 1 := by linarith
        positivity
      linarith
    have h2 : a * b ≤ a * u * b := by
      have : a * u * b - a * b = a * b * (u - 1) := by ring
      have : 0 ≤ a * b * (u - 1) := by
        have : 0 ≤ u - 1 := by linarith
        positivity
      linarith
    linarith
  have hsos := Q_1_sos_identity a b
  nlinarith [sq_nonneg (a + 3 * b / 2 - 1 / 3), sq_nonneg b]

/-- For `0 ≤ u ≤ 1`, `a ≥ 0, b ≥ 0`: `D(a, b) + 2*C(a*u, b) ≥ Phi_sat(u)`, strictly if `b > 0`. -/
theorem Q_u_ge_Phi_sat_of_le_one (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Phi_sat u ≤ D_diag a b + 2 * C_cross (a * u) b ∧
    (0 < b → Phi_sat u < D_diag a b + 2 * C_cross (a * u) b) := by
  have hau : 0 ≤ a * u + b := by nlinarith
  have hval : D_diag a b + 2 * C_cross (a * u) b =
      (1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2 + 2 * ((a * u) ^ 2 / 3 + (a * u) * b + b ^ 2) := by
    simp [D_diag, C_cross, hb, hau]
  rw [hval]
  have hden : 0 < 1 + 2 * u ^ 2 := by positivity
  have hident :
      ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2 + 2 * ((a * u) ^ 2 / 3 + (a * u) * b + b ^ 2)) - Phi_sat u =
      (1 + 2 * u ^ 2) / 3 * (a - 1 / (1 + 2 * u ^ 2) + 3 * (1 + 2 * u) / (2 * (1 + 2 * u ^ 2)) * b) ^ 2 +
        (3 * (3 - 4 * u + 4 * u ^ 2)) / (4 * (1 + 2 * u ^ 2)) * b ^ 2 +
        2 * u * (1 - u) / (1 + 2 * u ^ 2) * b := by
    unfold Phi_sat; field_simp [ne_of_gt hden]; ring
  have hq3 : 0 < 3 - 4 * u + 4 * u ^ 2 := by nlinarith [sq_nonneg (2 * u - 1)]
  have hlin : 0 ≤ 2 * u * (1 - u) / (1 + 2 * u ^ 2) * b := by
    have : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    positivity
  have hsq1 : 0 ≤ (1 + 2 * u ^ 2) / 3 *
      (a - 1 / (1 + 2 * u ^ 2) + 3 * (1 + 2 * u) / (2 * (1 + 2 * u ^ 2)) * b) ^ 2 := by positivity
  have hsq2 : 0 ≤ (3 * (3 - 4 * u + 4 * u ^ 2)) / (4 * (1 + 2 * u ^ 2)) * b ^ 2 := by positivity
  refine ⟨by linarith, fun hbpos => ?_⟩
  have hsq2_pos : 0 < (3 * (3 - 4 * u + 4 * u ^ 2)) / (4 * (1 + 2 * u ^ 2)) * b ^ 2 := by positivity
  linarith

/-- Saturation for `u ≥ 1`: `Psi(t, u) ≥ Phi_sat(u) = Psi(0, u)` for all `t ∈ [0, 1)`. -/
theorem Psi_ge_Phi_sat_of_ge_one (t u : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (hu : 1 ≤ u) :
    Phi_sat u ≤ Psi t u := by
  have hu_pos : 0 < u := by linarith
  have htu : t ≤ u := by linarith
  rw [Psi_eq_nonneg_form t u hu_pos htu ht1]
  unfold Phi_sat
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hut : 0 < u - t := by linarith
  have hden1 : 0 < 3 * (1 + 2 * u ^ 2) := by positivity
  have hden2 : 0 < 12 * ((1 - t) ^ 3 + 2 * (u - t) ^ 3 / u) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  -- Exact nonnegative expansion in `d = u - 1 ≥ 0`, `s = 1 - t ∈ (0, 1]`, `t ∈ [0, 1)`:
  set d : ℝ := u - 1
  set s : ℝ := 1 - t
  have hd : 0 ≤ d := sub_nonneg.mpr hu
  have hs0 : 0 < s := sub_pos.mpr ht1
  have hs1 : s ≤ 1 := by linarith
  have hmul_u :
      ((t ^ 2 * (3 + t) * (1 - t) ^ 3 + 8 * (u - t) ^ 3 / u) * (3 * (1 + 2 * u ^ 2)) -
        2 * u ^ 2 * (12 * ((1 - t) ^ 3 + 2 * (u - t) ^ 3 / u))) * u =
      9 * s ^ 3 * (4 - s) * t ^ 2 +
      3 * d * s ^ 2 * t * (7 * s * (1 - s) * (4 - s) + 24) +
      18 * d ^ 2 * s * t * (s ^ 2 * (1 - s) * (4 - s) + 4 * s + 4) +
      6 * d ^ 3 * t * (2 + s * (2 - s)) * (2 + s ^ 2 * (3 - s)) := by
    dsimp [d, s]
    field_simp [ne_of_gt hu_pos]
    ring
  have hrhs_nn : 0 ≤
      9 * s ^ 3 * (4 - s) * t ^ 2 +
      3 * d * s ^ 2 * t * (7 * s * (1 - s) * (4 - s) + 24) +
      18 * d ^ 2 * s * t * (s ^ 2 * (1 - s) * (4 - s) + 4 * s + 4) +
      6 * d ^ 3 * t * (2 + s * (2 - s)) * (2 + s ^ 2 * (3 - s)) := by
    have h4s : 0 ≤ 4 - s := by linarith
    have h1s : 0 ≤ 1 - s := by linarith
    have h2s : 0 ≤ 2 - s := by linarith
    have h3s : 0 ≤ 3 - s := by linarith
    positivity
  have hdiff_nn : 0 ≤
      (t ^ 2 * (3 + t) * (1 - t) ^ 3 + 8 * (u - t) ^ 3 / u) * (3 * (1 + 2 * u ^ 2)) -
        2 * u ^ 2 * (12 * ((1 - t) ^ 3 + 2 * (u - t) ^ 3 / u)) := by
    nlinarith
  linarith

/-- Strict concavity of `s ↦ Phi_sat(exp s) = 2*e^(2s) / (3*(1 + 2*e^(2s)))` on `[0, ∞)`. -/
theorem Phi_sat_exp_concave_on_nonneg :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun s => Phi_sat (Real.exp s)) := by
  -- Use `concaveOn_of_deriv2_nonpos`: let f(s) = 2*e^(2s)/(3*(1+2*e^(2s))) = 1/3 - 1/(3*(1+2*e^(2s)))
  have hf_eq : (fun s => Phi_sat (Real.exp s)) = (fun s => 1 / 3 - 1 / (3 * (1 + 2 * Real.exp (2 * s)))) := by
    ext s; unfold Phi_sat
    have he : Real.exp (2 * s) = (Real.exp s) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [he]
    have hpos : (0 : ℝ) < 1 + 2 * (Real.exp s) ^ 2 := by positivity
    field_simp [ne_of_gt hpos]; ring
  rw [hf_eq]
  have hd1 : ∀ s : ℝ, HasDerivAt (fun x => 1 / 3 - 1 / (3 * (1 + 2 * Real.exp (2 * x))))
      (4 * Real.exp (2 * s) / (3 * (1 + 2 * Real.exp (2 * s)) ^ 2)) s := by
    intro s
    have h2x : HasDerivAt (fun x => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    have h1 : HasDerivAt (fun x => 1 + 2 * Real.exp (2 * x)) (4 * Real.exp (2 * s)) s :=
      ((h2x.exp.const_mul 2).const_add 1).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => 3 * (1 + 2 * Real.exp (2 * x))) (12 * Real.exp (2 * s)) s :=
      (h1.const_mul 3).congr_deriv (by ring)
    have hden : 3 * (1 + 2 * Real.exp (2 * s)) ≠ 0 := by positivity
    have hinv := h3.inv hden
    have hsub := hinv.const_sub (1 / 3 : ℝ)
    have hfun : (fun x => 1 / 3 - 1 / (3 * (1 + 2 * Real.exp (2 * x)))) =
        (fun x => 1 / 3 - (3 * (1 + 2 * Real.exp (2 * x)))⁻¹) := by ext x; simp [one_div]
    rw [hfun]
    exact hsub.congr_deriv (by
      have hpos : 1 + 2 * Real.exp (2 * s) ≠ 0 := by positivity
      field_simp [hpos]; ring)
  have hd2 : ∀ s : ℝ, HasDerivAt (fun x => 4 * Real.exp (2 * x) / (3 * (1 + 2 * Real.exp (2 * x)) ^ 2))
      (8 * Real.exp (2 * s) * (1 - 2 * Real.exp (2 * s)) / (3 * (1 + 2 * Real.exp (2 * s)) ^ 3)) s := by
    intro s
    have h2x : HasDerivAt (fun x => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
    have he := h2x.exp
    have hnum : HasDerivAt (fun x => 4 * Real.exp (2 * x)) (8 * Real.exp (2 * s)) s :=
      (he.const_mul 4).congr_deriv (by ring)
    have hbase : HasDerivAt (fun x => 1 + 2 * Real.exp (2 * x)) (4 * Real.exp (2 * s)) s :=
      ((he.const_mul 2).const_add 1).congr_deriv (by ring)
    have hden : HasDerivAt (fun x => 3 * (1 + 2 * Real.exp (2 * x)) ^ 2)
        (24 * (1 + 2 * Real.exp (2 * s)) * Real.exp (2 * s)) s :=
      ((hbase.pow 2).const_mul 3).congr_deriv (by norm_num; ring)
    have hdn0 : 3 * (1 + 2 * Real.exp (2 * s)) ^ 2 ≠ 0 := by positivity
    exact (hnum.div hden hdn0).congr_deriv (by
      have hpos : 1 + 2 * Real.exp (2 * s) ≠ 0 := by positivity
      field_simp [hpos]; ring)
  apply concaveOn_of_deriv2_nonpos (convex_Ici 0)
  · exact Continuous.continuousOn (by
      refine continuous_const.sub (continuous_const.div ?_ (fun x => by positivity))
      fun_prop)
  · exact fun x _ => (hd1 x).differentiableAt.differentiableWithinAt
  · intro x _
    have heq : deriv (fun y => 1 / 3 - 1 / (3 * (1 + 2 * Real.exp (2 * y)))) =
        (fun y => 4 * Real.exp (2 * y) / (3 * (1 + 2 * Real.exp (2 * y)) ^ 2)) := by
      ext y; exact (hd1 y).deriv
    rw [heq]; exact (hd2 x).differentiableAt.differentiableWithinAt
  · intro x hx
    have heq : deriv (fun y => 1 / 3 - 1 / (3 * (1 + 2 * Real.exp (2 * y)))) =
        (fun y => 4 * Real.exp (2 * y) / (3 * (1 + 2 * Real.exp (2 * y)) ^ 2)) := by
      ext y; exact (hd1 y).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [heq, (hd2 x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    have hexp_ge : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
    have hnum_le : 8 * Real.exp (2 * x) * (1 - 2 * Real.exp (2 * x)) ≤ 0 := by
      have : 0 < Real.exp (2 * x) := Real.exp_pos _
      nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum_le (by positivity)

end OneDIntegralsAndElimination

/-!
## Part 4: Pentagon Constants, Convex Minorant, Quadratic Stability, and Full L₁ Global Optimality
-/

section PentagonGlobalL1

def u_star : ℝ := (Real.sqrt 5 - 1) / 4
def s_star : ℝ := Real.sqrt (1 - u_star ^ 2)

def P_tu (t u : ℝ) : ℝ :=
  t ^ 4 * u + 2 * t ^ 4 - 11 * t ^ 3 * u + 2 * t ^ 3 +
  10 * t ^ 2 * u ^ 2 - 5 * t ^ 2 * u + 4 * t ^ 2 -
  4 * t * u ^ 3 + 10 * t * u ^ 2 - 9 * t * u - 4 * u ^ 3 + 4 * u ^ 2

lemma sqrt5_bounds : (2236067977 / 1000000000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2236067978 / 1000000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma u_star_bounds : (309016994 / 1000000000 : ℝ) < u_star ∧ u_star < 309016995 / 1000000000 := by
  have ⟨h1, h2⟩ := sqrt5_bounds
  unfold u_star; constructor <;> linarith

lemma s_star_bounds : (95105651 / 100000000 : ℝ) < s_star ∧ s_star < 95105653 / 100000000 := by
  have ⟨h1, h2⟩ := u_star_bounds
  unfold s_star
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

lemma u_star_eq_cos : Real.cos (2 * Real.pi / 5) = u_star := by
  have h : 2 * Real.pi / 5 = Real.pi / 5 + Real.pi / 5 := by ring
  rw [h, Real.cos_add, Real.cos_pi_div_five]
  have hsin : Real.sin (Real.pi / 5) ^ 2 = 1 - Real.cos (Real.pi / 5) ^ 2 := Real.sin_sq _
  rw [← sq, ← sq, hsin, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold u_star
  nlinarith

lemma s_star_eq_sin : Real.sin (2 * Real.pi / 5) = s_star := by
  unfold s_star
  rw [← u_star_eq_cos, ← Real.sin_sq]
  have hpos : 0 ≤ Real.sin (2 * Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  exact (Real.sqrt_sq hpos).symm

lemma arcsin_u_star : Real.arcsin u_star = Real.pi / 10 := by
  have h : Real.sin (Real.pi / 10) = u_star := by
    rw [← u_star_eq_cos]
    have : 2 * Real.pi / 5 = Real.pi / 2 - Real.pi / 10 := by ring
    rw [this, Real.cos_pi_div_two_sub]
  rw [← h, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

lemma arccos_u_star : Real.arccos u_star = 2 * Real.pi / 5 := by
  rw [← u_star_eq_cos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

lemma exists_t_star :
    ∃ t ∈ Set.Ioo (206060 / 1000000 : ℝ) (206061 / 1000000), P_tu t u_star = 0 := by
  have ⟨hu1, hu2⟩ := u_star_bounds
  have hu_sq : u_star ^ 2 = (1 - 2 * u_star) / 4 := by
    unfold u_star; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith
  have hu_cu : u_star ^ 3 = (4 * u_star - 1) / 8 := by
    have : u_star ^ 3 = u_star * u_star ^ 2 := by ring
    rw [this, hu_sq]; nlinarith
  have hlo : 0 < P_tu (206060 / 1000000) u_star := by
    unfold P_tu; rw [hu_sq, hu_cu]; norm_num; linarith
  have hhi : P_tu (206061 / 1000000) u_star < 0 := by
    unfold P_tu; rw [hu_sq, hu_cu]; norm_num; linarith
  have hcont : ContinuousOn (fun t => P_tu t u_star) (Set.Icc (206060 / 1000000) (206061 / 1000000)) :=
    Continuous.continuousOn (by unfold P_tu; fun_prop)
  have hmem : (0 : ℝ) ∈ Set.Icc (P_tu (206061 / 1000000) u_star) (P_tu (206060 / 1000000) u_star) :=
    ⟨le_of_lt hhi, le_of_lt hlo⟩
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (by norm_num : (206060 / 1000000 : ℝ) ≤ 206061 / 1000000) hcont hmem
  refine ⟨t, ⟨?_, ?_⟩, hzero⟩
  · exact lt_of_le_of_ne ht.1 (fun heq => by rw [← heq] at hzero; linarith)
  · exact lt_of_le_of_ne ht.2 (fun heq => by rw [heq] at hzero; linarith)

def t_star : ℝ := Classical.choose exists_t_star

lemma t_star_bounds : (206060 / 1000000 : ℝ) < t_star ∧ t_star < 206061 / 1000000 :=
  (Classical.choose_spec exists_t_star).1

lemma P_tu_t_star : P_tu t_star u_star = 0 :=
  (Classical.choose_spec exists_t_star).2

def D_star : ℝ := (1 - t_star) ^ 3 + 2 * (u_star - t_star) ^ 3 / u_star
def a_star : ℝ := (1 - t_star) ^ 2 * (2 + t_star) / (2 * D_star)
def r_star : ℝ := Real.sqrt a_star
def b_star : ℝ := -(a_star * t_star)
def g_star : ℝ := a_star * u_star
def Phi_star : ℝ := Psi t_star u_star
def dPhi_star : ℝ := (1 - t_star) ^ 4 * (2 + t_star) ^ 2 * (u_star - t_star) ^ 2 *
    (2 * u_star + t_star) / (6 * u_star ^ 2 * D_star ^ 2)
def lam_abs : ℝ := s_star * dPhi_star
def lam : ℝ := -lam_abs

/-- The affine minorant in angle `δ`, expressed in `s = log(cos δ) ≤ 0`. -/
def phi_log (s : ℝ) : ℝ := Phi_star + lam * (Real.arccos (Real.exp s) - 2 * Real.pi / 5)

def phi_zero : ℝ := Phi_star + lam_abs * (2 * Real.pi / 5)
def phi_half : ℝ := Phi_star + lam_abs * (Real.pi / 15)
def alpha_slope : ℝ := (phi_zero - phi_half) / Real.log 2

/-- Two-piece 1D convex minorant `ψ(s)` on `(-∞, log(5/2)]`, joined at `s = -log 2` (`u = 1/2`). -/
def psi_minorant (s : ℝ) : ℝ :=
  if s ≤ -Real.log 2 then phi_log s
  else phi_half + alpha_slope * (s + Real.log 2)

lemma D_star_bounds : (50750 / 100000 : ℝ) < D_star ∧ D_star < 50755 / 100000 := by
  have ⟨hu1, hu2⟩ := u_star_bounds
  have ⟨ht1, ht2⟩ := t_star_bounds
  unfold D_star
  have hu_pos : 0 < u_star := by linarith
  have h1t_pos : 0 < 1 - t_star := by linarith
  have hut_pos : 0 < u_star - t_star := by linarith
  constructor
  · have h1 : (1 - 206061 / 1000000 : ℝ) ^ 3 < (1 - t_star) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h2 : (309016994 / 1000000000 - 206061 / 1000000 : ℝ) ^ 3 < (u_star - t_star) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h3 : 2 * (309016994 / 1000000000 - 206061 / 1000000 : ℝ) ^ 3 / (309016995 / 1000000000) <
        2 * (u_star - t_star) ^ 3 / u_star := by
      rw [div_lt_div_iff₀ (by norm_num) hu_pos]; nlinarith
    have h1' : (50045 / 100000 : ℝ) < (1 - t_star) ^ 3 := by norm_num at h1; linarith
    have h3' : (706 / 100000 : ℝ) < 2 * (u_star - t_star) ^ 3 / u_star := by norm_num at h3; linarith
    linarith
  · have h1 : (1 - t_star) ^ 3 < (1 - 206060 / 1000000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (le_of_lt h1t_pos) (by norm_num)
    have h2 : (u_star - t_star) ^ 3 < (309016995 / 1000000000 - 206060 / 1000000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (le_of_lt hut_pos) (by norm_num)
    have h3 : 2 * (u_star - t_star) ^ 3 / u_star <
        2 * (309016995 / 1000000000 - 206060 / 1000000 : ℝ) ^ 3 / (309016994 / 1000000000) := by
      rw [div_lt_div_iff₀ hu_pos (by norm_num)]; nlinarith
    have h1' : (1 - t_star) ^ 3 < (50046 / 100000 : ℝ) := by norm_num at h1; linarith
    have h3' : 2 * (u_star - t_star) ^ 3 / u_star < (707 / 100000 : ℝ) := by norm_num at h3; linarith
    linarith

lemma D_star_bounds_tight : (5074 / 10000 : ℝ) < D_star ∧ D_star < 5076 / 10000 := by
  have ⟨h1, h2⟩ := D_star_bounds; constructor <;> linarith

lemma Phi_star_bounds : (1581 / 100000 : ℝ) < Phi_star ∧ Phi_star < 1584 / 100000 := by
  have ⟨hu1, hu2⟩ := u_star_bounds
  have ⟨ht1, ht2⟩ := t_star_bounds
  have ⟨hd1, hd2⟩ := D_star_bounds
  unfold Phi_star
  rw [Psi_eq_nonneg_form t_star u_star (by linarith) (by linarith) (by linarith)]
  have hD : (1 - t_star) ^ 3 + 2 * (u_star - t_star) ^ 3 / u_star = D_star := rfl
  rw [hD]
  have hu_pos : 0 < u_star := by linarith
  have hD_pos : 0 < D_star := by linarith
  have h1t_pos : 0 < 1 - t_star := by linarith
  have hut_pos : 0 < u_star - t_star := by linarith
  have hnum_lo : (9630 / 100000 : ℝ) < t_star ^ 2 * (3 + t_star) * (1 - t_star) ^ 3 + 8 * (u_star - t_star) ^ 3 / u_star := by
    have p1 : (206060 / 1000000 : ℝ) ^ 2 < t_star ^ 2 := pow_lt_pow_left₀ ht1 (by norm_num) (by norm_num)
    have p2 : (3 + 206060 / 1000000 : ℝ) < 3 + t_star := by linarith
    have p3 : (1 - 206061 / 1000000 : ℝ) ^ 3 < (1 - t_star) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h1 : (206060 / 1000000 : ℝ) ^ 2 * (3 + 206060 / 1000000) * (1 - 206061 / 1000000) ^ 3 <
        t_star ^ 2 * (3 + t_star) * (1 - t_star) ^ 3 := by gcongr
    have p4 : (30901697 / 100000000 - 206061 / 1000000 : ℝ) ^ 3 < (u_star - t_star) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h2 : 8 * (30901697 / 100000000 - 206061 / 1000000 : ℝ) ^ 3 / (30901700 / 100000000) <
        8 * (u_star - t_star) ^ 3 / u_star := by
      rw [div_lt_div_iff₀ (by norm_num) hu_pos]; nlinarith
    norm_num at h1 h2; linarith
  have hnum_hi : t_star ^ 2 * (3 + t_star) * (1 - t_star) ^ 3 + 8 * (u_star - t_star) ^ 3 / u_star < 9642 / 100000 := by
    have p1 : t_star ^ 2 < (206061 / 1000000 : ℝ) ^ 2 := pow_lt_pow_left₀ ht2 (by linarith) (by norm_num)
    have p2 : 3 + t_star < (3 + 206061 / 1000000 : ℝ) := by linarith
    have p3 : (1 - t_star) ^ 3 < (1 - 206060 / 1000000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (le_of_lt h1t_pos) (by norm_num)
    have h1 : t_star ^ 2 * (3 + t_star) * (1 - t_star) ^ 3 <
        (206061 / 1000000 : ℝ) ^ 2 * (3 + 206061 / 1000000) * (1 - 206060 / 1000000) ^ 3 := by
      have h12 : t_star ^ 2 * (3 + t_star) < (206061 / 1000000 : ℝ) ^ 2 * (3 + 206061 / 1000000) := by
        nlinarith
      nlinarith [pow_pos h1t_pos 3]
    have p4 : (u_star - t_star) ^ 3 < (30901700 / 100000000 - 206060 / 1000000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (le_of_lt hut_pos) (by norm_num)
    have h2 : 8 * (u_star - t_star) ^ 3 / u_star <
        8 * (30901700 / 100000000 - 206060 / 1000000 : ℝ) ^ 3 / (30901697 / 100000000) := by
      rw [div_lt_div_iff₀ hu_pos (by norm_num)]; nlinarith
    norm_num at h1 h2; linarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

lemma dPhi_star_bounds : (11440 / 100000 : ℝ) < dPhi_star ∧ dPhi_star < 11452 / 100000 := by
  have ⟨hu1, hu2⟩ := u_star_bounds
  have ⟨ht1, ht2⟩ := t_star_bounds
  have ⟨hd1, hd2⟩ := D_star_bounds
  unfold dPhi_star
  have h1t_pos : 0 < 1 - t_star := by linarith
  have hut_pos : 0 < u_star - t_star := by linarith
  have hden_lo : 6 * (30901697 / 100000000 : ℝ) ^ 2 * (5074 / 10000) ^ 2 < 6 * u_star ^ 2 * D_star ^ 2 := by
    have : (30901697 / 100000000 : ℝ) ^ 2 < u_star ^ 2 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have : (5074 / 10000 : ℝ) ^ 2 < D_star ^ 2 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    nlinarith
  have hden_hi : 6 * u_star ^ 2 * D_star ^ 2 < 6 * (30901700 / 100000000 : ℝ) ^ 2 * (5076 / 10000) ^ 2 := by
    have : u_star ^ 2 < (30901700 / 100000000 : ℝ) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    have : D_star ^ 2 < (5076 / 10000 : ℝ) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    nlinarith
  have hnum_lo : (1 - 206061 / 1000000 : ℝ) ^ 4 * (2 + 206060 / 1000000) ^ 2 *
      (30901697 / 100000000 - 206061 / 1000000) ^ 2 * (2 * 30901697 / 100000000 + 206060 / 1000000) <
      (1 - t_star) ^ 4 * (2 + t_star) ^ 2 * (u_star - t_star) ^ 2 * (2 * u_star + t_star) := by
    have p1 : (1 - 206061 / 1000000 : ℝ) ^ 4 < (1 - t_star) ^ 4 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have p2 : (2 + 206060 / 1000000 : ℝ) ^ 2 < (2 + t_star) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have p3 : (30901697 / 100000000 - 206061 / 1000000 : ℝ) ^ 2 < (u_star - t_star) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have p4 : (2 * 30901697 / 100000000 + 206060 / 1000000 : ℝ) < 2 * u_star + t_star := by linarith
    have h12 : (1 - 206061 / 1000000 : ℝ) ^ 4 * (2 + 206060 / 1000000) ^ 2 < (1 - t_star) ^ 4 * (2 + t_star) ^ 2 := by nlinarith
    have h34 : (30901697 / 100000000 - 206061 / 1000000 : ℝ) ^ 2 * (2 * 30901697 / 100000000 + 206060 / 1000000) <
        (u_star - t_star) ^ 2 * (2 * u_star + t_star) := by nlinarith
    nlinarith
  have hnum_hi : (1 - t_star) ^ 4 * (2 + t_star) ^ 2 * (u_star - t_star) ^ 2 * (2 * u_star + t_star) <
      (1 - 206060 / 1000000 : ℝ) ^ 4 * (2 + 206061 / 1000000) ^ 2 *
      (30901700 / 100000000 - 206060 / 1000000) ^ 2 * (2 * 30901700 / 100000000 + 206061 / 1000000) := by
    have p1 : (1 - t_star) ^ 4 < (1 - 206060 / 1000000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ (by linarith) (le_of_lt h1t_pos) (by norm_num)
    have p2 : (2 + t_star) ^ 2 < (2 + 206061 / 1000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    have p3 : (u_star - t_star) ^ 2 < (30901700 / 100000000 - 206060 / 1000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (le_of_lt hut_pos) (by norm_num)
    have p4 : 2 * u_star + t_star < (2 * 30901700 / 100000000 + 206061 / 1000000 : ℝ) := by linarith
    have h12 : (1 - t_star) ^ 4 * (2 + t_star) ^ 2 < (1 - 206060 / 1000000 : ℝ) ^ 4 * (2 + 206061 / 1000000) ^ 2 := by
      nlinarith [pow_pos h1t_pos 4]
    have h34 : (u_star - t_star) ^ 2 * (2 * u_star + t_star) <
        (30901700 / 100000000 - 206060 / 1000000 : ℝ) ^ 2 * (2 * 30901700 / 100000000 + 206061 / 1000000) := by
      nlinarith [pow_pos hut_pos 2]
    have h12_pos : 0 < (1 - t_star) ^ 4 * (2 + t_star) ^ 2 := by positivity
    have h34_pos : 0 < (u_star - t_star) ^ 2 * (2 * u_star + t_star) := by positivity
    nlinarith
  have hden_pos : 0 < 6 * u_star ^ 2 * D_star ^ 2 := by positivity
  norm_num at hden_lo hden_hi hnum_lo hnum_hi
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden_pos]; nlinarith
  · rw [div_lt_div_iff₀ hden_pos (by norm_num)]; nlinarith

lemma lam_abs_bounds : (10880 / 100000 : ℝ) < lam_abs ∧ lam_abs < 10892 / 100000 := by
  have ⟨hs1, hs2⟩ := s_star_bounds
  have ⟨hd1, hd2⟩ := dPhi_star_bounds
  unfold lam_abs
  constructor <;> nlinarith

lemma phi_zero_bounds : (15250 / 100000 : ℝ) < phi_zero ∧ phi_zero < 15275 / 100000 := by
  have ⟨hp1, hp2⟩ := Phi_star_bounds
  have ⟨hl1, hl2⟩ := lam_abs_bounds
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  unfold phi_zero
  constructor <;> nlinarith

lemma phi_half_bounds : (3855 / 100000 : ℝ) < phi_half ∧ phi_half < 3870 / 100000 := by
  have ⟨hp1, hp2⟩ := Phi_star_bounds
  have ⟨hl1, hl2⟩ := lam_abs_bounds
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  unfold phi_half
  constructor <;> nlinarith

lemma alpha_slope_bounds : (1640 / 10000 : ℝ) < alpha_slope ∧ alpha_slope < 1650 / 10000 := by
  have ⟨hz1, hz2⟩ := phi_zero_bounds
  have ⟨hh1, hh2⟩ := phi_half_bounds
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hlpos : 0 < Real.log 2 := by linarith
  unfold alpha_slope
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlpos]; nlinarith
  · rw [div_lt_div_iff₀ hlpos (by norm_num)]; nlinarith

/-- Certified scalar endpoint inequalities for the 1D convex envelope proof. -/
theorem half_Phi_5_2_gt_phi_zero : phi_zero < Phi_sat (5 / 2) / 2 := by
  have ⟨_, hz2⟩ := phi_zero_bounds
  unfold Phi_sat; norm_num; linarith

theorem Phi_1_gt_phi_zero : phi_zero < Phi_sat 1 := by
  have ⟨_, hz2⟩ := phi_zero_bounds
  unfold Phi_sat; norm_num; linarith

theorem Phi_5_2_gt_psi_5_2 : phi_half + alpha_slope * Real.log 5 < Phi_sat (5 / 2) := by
  have ⟨_, hh2⟩ := phi_half_bounds
  have ⟨ha1, ha2⟩ := alpha_slope_bounds
  have hlog2 := Real.log_two_lt_d9
  -- Elementary bound: log 5 = log(10/9) + log(9/8) + 2*log 2 ≤ 1/9 + 1/8 + 2*log 2
  have hlog5 : Real.log 5 ≤ 17 / 72 + 2 * Real.log 2 := by
    have h1 : Real.log (10 / 9 : ℝ) ≤ 10 / 9 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (9 / 8 : ℝ) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : Real.log (10 / 9 : ℝ) + Real.log (9 / 8 : ℝ) = Real.log (5 / 4 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h4 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have h4' : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4', Real.log_pow]; ring
    linarith
  unfold Phi_sat; norm_num at *
  nlinarith

theorem phi_pi_half_neg : Phi_star + lam * (Real.pi / 2 - 2 * Real.pi / 5) < 0 := by
  have ⟨_, hp2⟩ := Phi_star_bounds
  have ⟨hl1, _⟩ := lam_abs_bounds
  have hpi1 := Real.pi_gt_d6
  unfold lam
  nlinarith

theorem psi_le_lin_on_half_one (u : ℝ) (hu1 : 1 / 2 ≤ u) (_hu2 : u ≤ 1) :
    phi_half + alpha_slope * Real.log (2 * u) ≤ 33 / 100 * u - 1 / 8 := by
  have ⟨_, hh2⟩ := phi_half_bounds
  have ⟨ha1, ha2⟩ := alpha_slope_bounds
  have hlog : Real.log (2 * u) ≤ 2 * u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  nlinarith

/-- On `[1/2, 1]`, for ALL `t ∈ [0, u]`, `Psi(t, u) > 33/100 * u - 1/8 ≥ ψ(log u)`. -/
theorem Psi_gt_psi_on_half_one (t u : ℝ) (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1)
    (ht0 : 0 ≤ t) (htu : t ≤ u) (ht1 : t < 1) :
    phi_half + alpha_slope * Real.log (2 * u) < Psi t u := by
  have hlin := psi_le_lin_on_half_one u hu1 hu2
  have hu_pos : 0 < u := by linarith
  set s : ℝ := t / u
  have hs0 : 0 ≤ s := div_nonneg ht0 (le_of_lt hu_pos)
  have hs1 : s ≤ 1 := (div_le_one hu_pos).mpr htu
  have hsu : s * u = t := div_mul_cancel₀ t (ne_of_gt hu_pos)
  by_cases hs9 : s ≤ 9 / 10
  · -- Use our 4 kernel-checked Bernstein boxes covering `[0, 9/10] × [1/2, 1]`!
    have hq := Q_lin_pos_all s u hs0 hs9 hu1 hu2
    rw [eval2D_Q_lin] at hq
    have hD_pos : 0 < eval2D D_hat_poly s u := by
      rw [eval2D_D_hat]
      have h1 : 0 < 1 - s * u := by linarith
      have h2 : 0 ≤ 1 - s := by linarith
      positivity
    have hpsi : Psi t u = eval2D N_su_poly s u / (12 * eval2D D_hat_poly s u) := by
      rw [← hsu]; exact Psi_su_eq_eval2D s u hu_pos hs0 hs1 (by linarith)
    have hgt : 33 / 100 * u - 1 / 8 < Psi t u := by
      rw [hpsi, lt_div_iff₀ (by positivity)]
      linarith
    linarith
  · -- Tail `s > 9/10`: `Psi(t, u)` is a convex combination of `t^2*(3+t)/12` and `1/3`, both `> 33/100*u - 1/8`!
    have hs_gt : 9 / 10 < s := not_le.mp hs9
    have ht_ge : 9 / 10 * u ≤ t := by nlinarith
    have htail : 33 / 100 * u - 1 / 8 < t ^ 2 * (3 + t) / 12 := by
      have h1 : (9 / 10 * u) ^ 2 * (3 + 9 / 10 * u) ≤ t ^ 2 * (3 + t) := by gcongr
      have hcu : (9 / 10 * (1 / 2 : ℝ)) ^ 3 ≤ (9 / 10 * u) ^ 3 := by gcongr
      have hsub : (9 / 10 * u) ^ 2 * (3 + 9 / 10 * u) = (9 / 10 * u) ^ 3 + 3 * (9 / 10 * u) ^ 2 := by ring
      norm_num at hcu
      nlinarith [sq_nonneg (u - 22 / 27)]
    have hthird : 33 / 100 * u - 1 / 8 < 1 / 3 := by linarith
    rw [Psi_eq_nonneg_form t u hu_pos htu ht1]
    have h1t : 0 < (1 - t) ^ 3 := pow_pos (sub_pos.mpr ht1) 3
    have hut : 0 ≤ 2 * (u - t) ^ 3 / u := by
      have : 0 ≤ u - t := sub_nonneg.mpr htu; positivity
    have hden : 0 < 12 * ((1 - t) ^ 3 + 2 * (u - t) ^ 3 / u) := by positivity
    have hgt : 33 / 100 * u - 1 / 8 <
        (t ^ 2 * (3 + t) * (1 - t) ^ 3 + 8 * (u - t) ^ 3 / u) / (12 * ((1 - t) ^ 3 + 2 * (u - t) ^ 3 / u)) := by
      rw [lt_div_iff₀ hden]
      have hm1 : 12 * (33 / 100 * u - 1 / 8) * (1 - t) ^ 3 < t ^ 2 * (3 + t) * (1 - t) ^ 3 :=
        mul_lt_mul_of_pos_right (by linarith) h1t
      have hm2 : 12 * (33 / 100 * u - 1 / 8) * (2 * (u - t) ^ 3 / u) ≤ 8 * (u - t) ^ 3 / u := by
        have hlt : 12 * (33 / 100 * u - 1 / 8) ≤ 4 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hlt hut
        have h42 : 4 * (2 * (u - t) ^ 3 / u) = 8 * (u - t) ^ 3 / u := by ring
        linarith
      linarith
    linarith

/-- Quadratic upper bound on `arcsin u - π/10` on `[0, 1/2]`:
    `arcsin u - π/10 ≤ (u - u*) / s* + (2/5) * (u - u*)^2`. -/
theorem arcsin_quad_upper_on_half (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.arcsin u - Real.pi / 10 ≤ (u - u_star) / s_star + 2 / 5 * (u - u_star) ^ 2 := by
  set f : ℝ → ℝ := fun x => (x - u_star) / s_star + 2 / 5 * (x - u_star) ^ 2 - (Real.arcsin x - Real.pi / 10)
  have hf_star : f u_star = 0 := by simp [f, arcsin_u_star]
  have hdf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (1 / s_star + 4 / 5 * (x - u_star) - (Real.sqrt (1 - x ^ 2))⁻¹) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => (y - u_star) / s_star) (1 / s_star) x := by
      simpa using ((hasDerivAt_id x).sub_const u_star).div_const s_star
    have h2 : HasDerivAt (fun y => 2 / 5 * (y - u_star) ^ 2) (4 / 5 * (x - u_star)) x :=
      ((((hasDerivAt_id x).sub_const u_star).pow 2).const_mul (2 / 5)).congr_deriv (by norm_num; ring)
    have h3 : HasDerivAt (fun y => Real.arcsin y - Real.pi / 10) (Real.sqrt (1 - x ^ 2))⁻¹ x :=
      ((Real.hasDerivAt_arcsin (x := x) (by linarith [hx.1]) (by linarith [hx.2])).sub_const (Real.pi / 10)).congr_deriv (one_div _)
    exact (h1.add h2).sub h3
  set g : ℝ → ℝ := fun x => 1 / s_star + 4 / 5 * (x - u_star) - (Real.sqrt (1 - x ^ 2))⁻¹
  have hg_star : g u_star = 0 := by
    simp [g, s_star, one_div]
  have hdg : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (4 / 5 - x / (Real.sqrt (1 - x ^ 2)) ^ 3) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => 1 / s_star + 4 / 5 * (y - u_star)) (4 / 5) x :=
      ((((hasDerivAt_id x).sub_const u_star).const_mul (4 / 5)).const_add _).congr_deriv (by ring)
    have hsq_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq_ne : 1 - x ^ 2 ≠ 0 := ne_of_gt hsq_pos
    have hrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hsq_pos
    have hrt_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt hrt_pos
    have h2 : HasDerivAt (fun y => 1 - y ^ 2) (-2 * x) x :=
      ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv (by norm_num)
    have h3 : HasDerivAt (fun y => Real.sqrt (1 - y ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x :=
      (h2.sqrt hsq_ne).congr_deriv (by field_simp [hrt_ne])
    have h4 : HasDerivAt (fun y => (Real.sqrt (1 - y ^ 2))⁻¹) (x / (Real.sqrt (1 - x ^ 2)) ^ 3) x :=
      (h3.inv hrt_ne).congr_deriv (by field_simp [hrt_ne])
    exact (h1.sub h4).congr_deriv (by ring)
  have hdg_pos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < 4 / 5 - x / (Real.sqrt (1 - x ^ 2)) ^ 3 := by
    intro x hx
    have h1 : 3 / 4 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hcube : (5 / 8 : ℝ) < (Real.sqrt (1 - x ^ 2)) ^ 3 := by
      have hsq : ((5 / 8 : ℝ) ^ 2) < ((Real.sqrt (1 - x ^ 2)) ^ 3) ^ 2 := by
        have : ((Real.sqrt (1 - x ^ 2)) ^ 3) ^ 2 = (1 - x ^ 2) ^ 3 := by
          rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by linarith)]
        rw [this]
        have h34 : (3 / 4 : ℝ) ^ 3 ≤ (1 - x ^ 2) ^ 3 := by gcongr
        norm_num at h34 ⊢; linarith
      nlinarith [pow_pos hrt_pos 3]
    have hdiv : x / (Real.sqrt (1 - x ^ 2)) ^ 3 < 4 / 5 := by
      rw [div_lt_iff₀ (pow_pos hrt_pos 3)]; nlinarith [hx.2]
    linarith
  have hg_mono : StrictMonoOn g (Set.Icc 0 (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    · exact fun x hx => (hdg x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
      rw [(hdg x hx').deriv]; exact hdg_pos x hx'
  have hu_mem : u_star ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    have ⟨h1, h2⟩ := u_star_bounds; exact ⟨by linarith, by linarith⟩
  have hf_ge : 0 ≤ f u := by
    rcases le_total u u_star with hle | hge
    · have hanti : AntitoneOn f (Set.Icc 0 u_star) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u_star)
        · exact fun x hx => (hdf x ⟨hx.1, by linarith [hx.2, hu_mem.2]⟩).continuousAt.continuousWithinAt
        · exact fun x hx => (hdf x ⟨(interior_subset hx).1, by linarith [(interior_subset hx).2, hu_mem.2]⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc (0 : ℝ) u_star := interior_subset hx
          rw [(hdf x ⟨hx'.1, by linarith [hx'.2, hu_mem.2]⟩).deriv]
          have hgx : g x ≤ g u_star := hg_mono.monotoneOn ⟨hx'.1, by linarith [hx'.2, hu_mem.2]⟩ hu_mem hx'.2
          dsimp only [g] at hgx
          linarith [hg_star]
      have := hanti ⟨hu0, hle⟩ ⟨hu_mem.1, le_refl _⟩ hle
      linarith [hf_star]
    · have hmono : MonotoneOn f (Set.Icc u_star (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc u_star (1 / 2))
        · exact fun x hx => (hdf x ⟨by linarith [hx.1, hu_mem.1], hx.2⟩).continuousAt.continuousWithinAt
        · exact fun x hx => (hdf x ⟨by linarith [(interior_subset hx).1, hu_mem.1], (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc u_star (1 / 2) := interior_subset hx
          rw [(hdf x ⟨by linarith [hx'.1, hu_mem.1], hx'.2⟩).deriv]
          have hgx : g u_star ≤ g x := hg_mono.monotoneOn hu_mem ⟨by linarith [hx'.1, hu_mem.1], hx'.2⟩ hx'.1
          dsimp only [g] at hgx
          linarith [hg_star]
      have := hmono ⟨le_refl _, hu_mem.2⟩ ⟨hge, hu1⟩ hge
      linarith [hf_star]
  dsimp [f] at hf_ge; linarith

/-!
### Global Convexity of `psi_minorant` and Minorant Property on `[1, 5/2]`
-/

lemma phi_log_eq_arcsin (s : ℝ) :
    phi_log s = Phi_star + lam_abs * (Real.arcsin (Real.exp s) - Real.pi / 10) := by
  unfold phi_log lam
  rw [Real.arccos]
  ring

lemma hasDerivAt_phi_log {s : ℝ} (hs : s < 0) :
    HasDerivAt phi_log (lam_abs * Real.exp s / Real.sqrt (1 - (Real.exp s) ^ 2)) s := by
  have hfun : phi_log = fun x => Phi_star + lam_abs * (Real.arcsin (Real.exp x) - Real.pi / 10) := by
    ext x; exact phi_log_eq_arcsin x
  rw [hfun]
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_lt : Real.exp s < 1 := Real.exp_lt_one_iff.mpr hs
  have h1 : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
  have h2 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.exp s) ^ 2)) (Real.exp s) :=
    Real.hasDerivAt_arcsin (by linarith) (by linarith)
  have h3 := (h2.comp s h1).sub_const (Real.pi / 10)
  have h4 := (h3.const_mul lam_abs).const_add Phi_star
  exact h4.congr_deriv (by ring)

lemma phi_log_deriv_mono :
    StrictMonoOn (fun s => lam_abs * Real.exp s / Real.sqrt (1 - (Real.exp s) ^ 2)) (Set.Iio 0) := by
  intro x hx y hy hxy
  have ⟨hl1, _⟩ := lam_abs_bounds
  have hx_lt : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
  have hy_lt : Real.exp y < 1 := Real.exp_lt_one_iff.mpr hy
  have hxy_e : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have hpos_x : 0 < Real.exp x := Real.exp_pos x
  have hpos_y : 0 < Real.exp y := Real.exp_pos y
  have hsq : (Real.exp x) ^ 2 < (Real.exp y) ^ 2 := by nlinarith
  have hsx : 0 < Real.sqrt (1 - (Real.exp x) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsy : 0 < Real.sqrt (1 - (Real.exp y) ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsqrt_lt : Real.sqrt (1 - (Real.exp y) ^ 2) < Real.sqrt (1 - (Real.exp x) ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
  have hmul : Real.exp x * Real.sqrt (1 - (Real.exp y) ^ 2) <
      Real.exp y * Real.sqrt (1 - (Real.exp x) ^ 2) :=
    mul_lt_mul' (le_of_lt hxy_e) hsqrt_lt (le_of_lt hsy) hpos_y
  rw [div_lt_div_iff₀ hsx hsy]
  nlinarith

lemma phi_log_continuousOn_Iic : ContinuousOn phi_log (Set.Iic 0) := by
  have hfun : phi_log = fun x => Phi_star + lam_abs * (Real.arcsin (Real.exp x) - Real.pi / 10) := by
    ext x; exact phi_log_eq_arcsin x
  rw [hfun]
  exact Continuous.continuousOn (by fun_prop)

lemma phi_log_convexOn_Iic : ConvexOn ℝ (Set.Iic (0 : ℝ)) phi_log := by
  apply MonotoneOn.convexOn_of_deriv (convex_Iic 0) phi_log_continuousOn_Iic
  · intro x hx
    have hx' : x < 0 := by simpa [interior_Iic] using hx
    exact (hasDerivAt_phi_log hx').differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : x < 0 := by simpa [interior_Iic] using hx
    have hy' : y < 0 := by simpa [interior_Iic] using hy
    rw [(hasDerivAt_phi_log hx').deriv, (hasDerivAt_phi_log hy').deriv]
    exact phi_log_deriv_mono.monotoneOn hx' hy' hxy

lemma phi_log_neg_log_two : phi_log (-Real.log 2) = phi_half := by
  unfold phi_log phi_half lam
  have he : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hac : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    rw [← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [he, hac]; ring

lemma phi_log_zero : phi_log 0 = phi_zero := by
  unfold phi_log phi_zero lam
  rw [Real.exp_zero, Real.arccos_one]; ring

lemma phi_log_deriv_at_neg_log_two_lt_alpha :
    lam_abs * Real.exp (-Real.log 2) / Real.sqrt (1 - (Real.exp (-Real.log 2)) ^ 2) < alpha_slope := by
  have he : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [he]
  have ⟨hl1, hl2⟩ := lam_abs_bounds
  have ⟨ha1, _⟩ := alpha_slope_bounds
  have hs : (17 / 20 : ℝ) < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

lemma phi_log_ge_tangent {c x : ℝ} (hc : c < 0) (hx : x ≤ 0) :
    phi_log c + (lam_abs * Real.exp c / Real.sqrt (1 - (Real.exp c) ^ 2)) * (x - c) ≤ phi_log x := by
  set m : ℝ := lam_abs * Real.exp c / Real.sqrt (1 - (Real.exp c) ^ 2)
  set g : ℝ → ℝ := fun y => phi_log y - phi_log c - m * (y - c)
  have hg0 : g c = 0 := by simp [g]
  have hcont : ContinuousOn g (Set.Iic 0) :=
    (phi_log_continuousOn_Iic.sub continuousOn_const).sub (Continuous.continuousOn (by fun_prop))
  have hdg : ∀ y < 0, HasDerivAt g (lam_abs * Real.exp y / Real.sqrt (1 - (Real.exp y) ^ 2) - m) y := by
    intro y hy
    have h1 := (hasDerivAt_phi_log hy).sub_const (phi_log c)
    have h2 : HasDerivAt (fun z => m * (z - c)) m y := by
      simpa using ((hasDerivAt_id y).sub_const c).const_mul m
    exact h1.sub h2
  have hge : 0 ≤ g x := by
    rcases le_total c x with hle | hle
    · have hmono : MonotoneOn g (Set.Icc c 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc c 0)
        · exact hcont.mono (fun y hy => hy.2)
        · exact fun y hy => (hdg y (by rw [interior_Icc] at hy; exact hy.2)).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo c 0 := by rwa [interior_Icc] at hy
          rw [(hdg y hy'.2).deriv]
          have := phi_log_deriv_mono.monotoneOn hc hy'.2 (le_of_lt hy'.1)
          linarith
      linarith [hmono ⟨le_refl _, le_of_lt hc⟩ ⟨hle, hx⟩ hle, hg0]
    · have hanti : AntitoneOn g (Set.Icc x c) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x c)
        · exact hcont.mono (fun y hy => le_trans hy.2 (le_of_lt hc))
        · exact fun y hy => (hdg y (lt_of_le_of_lt (interior_subset hy).2 hc)).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo x c := by rwa [interior_Icc] at hy
          rw [(hdg y (lt_trans hy'.2 hc)).deriv]
          have := phi_log_deriv_mono.monotoneOn (lt_trans hy'.2 hc) hc (le_of_lt hy'.2)
          linarith
      linarith [hanti ⟨le_refl _, hle⟩ ⟨hle, le_refl _⟩ hle, hg0]
  dsimp [g] at hge; linarith

/-- Supporting line of `psi_minorant` at any `c ∈ ℝ`: proves global convexity of `psi_minorant` on `ℝ`. -/
theorem psi_minorant_convex : ConvexOn ℝ Set.univ psi_minorant := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsupp : ∀ c : ℝ, ∃ m : ℝ, ∀ x : ℝ, psi_minorant c + m * (x - c) ≤ psi_minorant x := by
    intro c
    by_cases hc : c ≤ -Real.log 2
    · refine ⟨lam_abs * Real.exp c / Real.sqrt (1 - (Real.exp c) ^ 2), fun x => ?_⟩
      have hc0 : c < 0 := by linarith
      have hmc_le : lam_abs * Real.exp c / Real.sqrt (1 - (Real.exp c) ^ 2) ≤ alpha_slope := by
        have h1 := phi_log_deriv_mono.monotoneOn hc0 (by linarith : -Real.log 2 < 0) hc
        linarith [phi_log_deriv_at_neg_log_two_lt_alpha]
      unfold psi_minorant
      simp only [hc, ↓reduceIte]
      split_ifs with hx
      · exact phi_log_ge_tangent hc0 (by linarith)
      · have h_at_half := phi_log_ge_tangent hc0 (by linarith : -Real.log 2 ≤ 0)
        rw [phi_log_neg_log_two] at h_at_half
        have hx_gt : -Real.log 2 < x := not_le.mp hx
        nlinarith
    · refine ⟨alpha_slope, fun x => ?_⟩
      have hc_gt : -Real.log 2 < c := not_le.mp hc
      unfold psi_minorant
      simp only [hc, ↓reduceIte]
      split_ifs with hx
      · have h_at_half := phi_log_ge_tangent (by linarith : -Real.log 2 < 0) (by linarith : x ≤ 0)
        rw [phi_log_neg_log_two] at h_at_half
        have hm := phi_log_deriv_at_neg_log_two_lt_alpha
        nlinarith
      · linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain ⟨m, hm⟩ := hsupp (a * x + b * y)
  have hx := hm x
  have hy := hm y
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have hlin : a * (psi_minorant (a * x + b * y) + m * (x - (a * x + b * y))) +
      b * (psi_minorant (a * x + b * y) + m * (y - (a * x + b * y))) =
      psi_minorant (a * x + b * y) := by
    have : a * (x - (a * x + b * y)) + b * (y - (a * x + b * y)) = (a + b - (a + b) ^ 2) * 0 + (1 - (a + b)) * (a * x + b * y) := by
      ring
    calc a * (psi_minorant (a * x + b * y) + m * (x - (a * x + b * y))) +
          b * (psi_minorant (a * x + b * y) + m * (y - (a * x + b * y)))
        = (a + b) * psi_minorant (a * x + b * y) + m * ((a * x + b * y) * (1 - (a + b))) := by ring
      _ = psi_minorant (a * x + b * y) := by rw [hab]; ring
  simp only [smul_eq_mul]; nlinarith

/-- On `(-∞, 0]`, the globally convex minorant `psi_minorant` dominates `phi_log`. -/
theorem psi_minorant_ge_phi_log {s : ℝ} (hs : s ≤ 0) : phi_log s ≤ psi_minorant s := by
  unfold psi_minorant
  split_ifs with h
  · exact le_refl _
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hs_gt : -Real.log 2 < s := not_le.mp h
    set a : ℝ := (-s) / Real.log 2
    set b : ℝ := (s + Real.log 2) / Real.log 2
    have ha : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hlog2_pos)
    have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hlog2_pos)
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [ne_of_gt hlog2_pos]; ring
    have hs_eq : a * (-Real.log 2) + b * 0 = s := by
      dsimp [a, b]; field_simp [ne_of_gt hlog2_pos]; ring
    have hconv := phi_log_convexOn_Iic.2 (show (-Real.log 2 : ℝ) ≤ 0 by linarith)
      (by norm_num : (0 : ℝ) ∈ Set.Iic 0) ha hb hab
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hs_eq, phi_log_neg_log_two, phi_log_zero] at hconv
    have hrhs : a * phi_half + b * phi_zero = phi_half + alpha_slope * (s + Real.log 2) := by
      dsimp [a, b]; unfold alpha_slope; field_simp [ne_of_gt hlog2_pos]; ring
    linarith

/-- Global strict minorant on `[1, 5/2]`: `psi_minorant (log u) < Psi t u` for all `t ∈ [0, 1)`. -/
theorem Psi_gt_psi_on_one_to_five_halves (t u : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ 5 / 2)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    psi_minorant (Real.log u) < Psi t u := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hs_hi : Real.log u ≤ Real.log (5 / 2) := Real.log_le_log (by linarith) hu2
  have hlog52_pos : 0 < Real.log (5 / 2) := Real.log_pos (by norm_num)
  have hpsi_eq : psi_minorant (Real.log u) = phi_half + alpha_slope * (Real.log u + Real.log 2) := by
    unfold psi_minorant; rw [if_neg (by linarith)]
  rw [hpsi_eq]
  have hsat := Psi_ge_Phi_sat_of_ge_one t u ht0 ht1 hu1
  set b : ℝ := Real.log u / Real.log (5 / 2)
  set a : ℝ := 1 - b
  have hb0 : 0 ≤ b := div_nonneg hs0 (le_of_lt hlog52_pos)
  have hb1 : b ≤ 1 := (div_le_one hlog52_pos).mpr hs_hi
  have ha0 : 0 ≤ a := by linarith
  have hab : a + b = 1 := by ring
  have hcomb : a * 0 + b * Real.log (5 / 2) = Real.log u := by
    dsimp [b]; field_simp [ne_of_gt hlog52_pos]; ring
  have hconc := Phi_sat_exp_concave_on_nonneg.2 (by norm_num : (0 : ℝ) ∈ Set.Ici 0)
    (le_of_lt hlog52_pos : Real.log (5 / 2) ∈ Set.Ici 0) ha0 hb0 hab
  simp only [smul_eq_mul] at hconc
  rw [hcomb, Real.exp_zero, Real.exp_log (by norm_num), Real.exp_log (by linarith)] at hconc
  have h0 : phi_zero < Phi_sat 1 := Phi_1_gt_phi_zero
  have h52 : phi_half + alpha_slope * Real.log 5 < Phi_sat (5 / 2) := Phi_5_2_gt_psi_5_2
  have hlog5_eq : Real.log (5 / 2) + Real.log 2 = Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hphi0_eq : phi_half + alpha_slope * Real.log 2 = phi_zero := by
    unfold alpha_slope; field_simp [ne_of_gt hlog2_pos]; ring
  have hlin : phi_half + alpha_slope * (Real.log u + Real.log 2) =
      a * phi_zero + b * (phi_half + alpha_slope * Real.log 5) := by
    rw [← hphi0_eq, ← hlog5_eq, ← hcomb]; dsimp [a]; ring
  have hstrict : a * phi_zero + b * (phi_half + alpha_slope * Real.log 5) <
      a * Phi_sat 1 + b * Phi_sat (5 / 2) := by
    by_cases ha_pos : 0 < a
    · have h1 := mul_lt_mul_of_pos_left h0 ha_pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt h52) hb0
      linarith
    · have ha_eq : a = 0 := le_antisymm (not_lt.mp ha_pos) ha0
      have hb_eq : b = 1 := by linarith
      rw [ha_eq, hb_eq]; linarith
  linarith

/-!
### 2D Quadratic Stability of `Psi(t, u)` on `(0, 1/2]` via Kernel-Checked Hessian Certificates
-/

def N_tu (t u : ℝ) : ℝ := t ^ 2 * (3 + t) * (1 - t) ^ 3 * u + 8 * (u - t) ^ 3
def D_tu (t u : ℝ) : ℝ := u * (1 - t) ^ 3 + 2 * (u - t) ^ 3

lemma Psi_eq_N_div_12D (t u : ℝ) (hu : 0 < u) (htu : t ≤ u) (ht1 : t < 1) :
    Psi t u = N_tu t u / (12 * D_tu t u) := by
  rw [Psi_eq_nonneg_form t u hu htu ht1]
  unfold N_tu D_tu
  have hu0 : u ≠ 0 := ne_of_gt hu
  field_simp [hu0]

def N_t_fn (t u : ℝ) : ℝ := -6 * (t ^ 5 * u - 4 * t ^ 3 * u + 4 * t ^ 2 * u + 4 * t ^ 2 - 9 * t * u + 4 * u ^ 2)
def N_u_fn (t u : ℝ) : ℝ := -t ^ 6 + 6 * t ^ 4 - 8 * t ^ 3 + 27 * t ^ 2 - 48 * t * u + 24 * u ^ 2
def D_t_fn (t u : ℝ) : ℝ := -3 * (t ^ 2 * u + 2 * t ^ 2 - 6 * t * u + 2 * u ^ 2 + u)
def D_u_fn (t u : ℝ) : ℝ := -t ^ 3 + 9 * t ^ 2 - 12 * t * u - 3 * t + 6 * u ^ 2 + 1
def N_tt_fn (t u : ℝ) : ℝ := -6 * (5 * t ^ 4 * u - 12 * t ^ 2 * u + 8 * t * u + 8 * t - 9 * u)
def N_td_fn (t u : ℝ) : ℝ := -6 * (t ^ 5 - 4 * t ^ 3 + 4 * t ^ 2 - 9 * t + 8 * u)
def N_uu_fn (t u : ℝ) : ℝ := -48 * (t - u)
def D_tt_fn (t u : ℝ) : ℝ := -6 * (t * u + 2 * t - 3 * u)
def D_td_fn (t u : ℝ) : ℝ := -3 * (t ^ 2 - 6 * t + 4 * u + 1)
def D_uu_fn (t u : ℝ) : ℝ := -12 * (t - u)

-- Compact 2D integer polynomials for the partial derivatives at t = s * u
def Nt_su_poly : List (List Int) := [[0, 0, -24], [0, 0, 54], [0, 0, -24, -24], [0, 0, 0, 0, 24], [], [0, 0, 0, 0, 0, 0, -6]]
def Nu_su_poly : List (List Int) := [[0, 0, 24], [0, 0, -48], [0, 0, 27], [0, 0, 0, -8], [0, 0, 0, 0, 6], [], [0, 0, 0, 0, 0, 0, -1]]
def Dt_su_poly : List (List Int) := [[0, -3, -6], [0, 0, 18], [0, 0, -6, -3]]
def Du_su_poly : List (List Int) := [[1, 0, 6], [0, -3, -12], [0, 0, 9], [0, 0, 0, -1]]
def Ntt_su_poly : List (List Int) := [[0, 54], [0, -48, -48], [0, 0, 0, 72], [], [0, 0, 0, 0, 0, -30]]
def Ntd_su_poly : List (List Int) := [[0, -48], [0, 54], [0, 0, -24], [0, 0, 0, 24], [], [0, 0, 0, 0, 0, -6]]
def Nuu_su_poly : List (List Int) := [[0, 48], [0, -48]]
def Dtt_su_poly : List (List Int) := [[0, 18], [0, -12, -6]]
def Dtd_su_poly : List (List Int) := [[-3, -12], [0, 18], [0, 0, -3]]
def Duu_su_poly : List (List Int) := [[0, 12], [0, -12]]

lemma eval_deriv_polys (s u : ℝ) :
    eval2D Nt_su_poly s u = N_t_fn (s * u) u ∧
    eval2D Nu_su_poly s u = N_u_fn (s * u) u ∧
    eval2D Dt_su_poly s u = D_t_fn (s * u) u ∧
    eval2D Du_su_poly s u = D_u_fn (s * u) u ∧
    eval2D Ntt_su_poly s u = N_tt_fn (s * u) u ∧
    eval2D Ntd_su_poly s u = N_td_fn (s * u) u ∧
    eval2D Nuu_su_poly s u = N_uu_fn (s * u) u ∧
    eval2D Dtt_su_poly s u = D_tt_fn (s * u) u ∧
    eval2D Dtd_su_poly s u = D_td_fn (s * u) u ∧
    eval2D Duu_su_poly s u = D_uu_fn (s * u) u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [Nt_su_poly, Nu_su_poly, Dt_su_poly, Du_su_poly, Ntt_su_poly, Ntd_su_poly,
      Nuu_su_poly, Dtt_su_poly, Dtd_su_poly, Duu_su_poly, N_t_fn, N_u_fn, D_t_fn, D_u_fn,
      N_tt_fn, N_td_fn, N_uu_fn, D_tt_fn, D_td_fn, D_uu_fn, eval2D, eval1D]; ring)

set_option maxRecDepth 4096 in
lemma B_hess_eq_C_polys (s u : ℝ) :
    let t := s * u
    ((N_tt_fn t u * D_tu t u - N_tu t u * D_tt_fn t u) * D_tu t u -
      2 * (N_t_fn t u * D_tu t u - N_tu t u * D_t_fn t u) * D_t_fn t u = u ^ 3 * eval2D C_tt_poly s u) ∧
    ((N_td_fn t u * D_tu t u - N_tu t u * D_td_fn t u) * D_tu t u -
      (N_t_fn t u * D_tu t u - N_tu t u * D_t_fn t u) * D_u_fn t u -
      (N_u_fn t u * D_tu t u - N_tu t u * D_u_fn t u) * D_t_fn t u = u ^ 3 * eval2D C_tu_poly s u) ∧
    ((N_uu_fn t u * D_tu t u - N_tu t u * D_uu_fn t u) * D_tu t u -
      2 * (N_u_fn t u * D_tu t u - N_tu t u * D_u_fn t u) * D_u_fn t u = u ^ 3 * eval2D C_uu_poly s u) := by
  have h1 : trim2D (poly2dSub
      (poly2dMul (poly2dSub (poly2dMul Ntt_su_poly (poly2dMul [[0, 1]] D_hat_poly))
        (poly2dMul (poly2dMul [[0, 1]] N_su_poly) Dtt_su_poly)) (poly2dMul [[0, 1]] D_hat_poly))
      (poly2dScale 2 (poly2dMul (poly2dSub (poly2dMul Nt_su_poly (poly2dMul [[0, 1]] D_hat_poly))
        (poly2dMul (poly2dMul [[0, 1]] N_su_poly) Dt_su_poly)) Dt_su_poly))) =
      trim2D (poly2dMul [[0, 0, 0, 1]] C_tt_poly) := by decide
  have h2 : trim2D (poly2dSub (poly2dSub
      (poly2dMul (poly2dSub (poly2dMul Ntd_su_poly (poly2dMul [[0, 1]] D_hat_poly))
        (poly2dMul (poly2dMul [[0, 1]] N_su_poly) Dtd_su_poly)) (poly2dMul [[0, 1]] D_hat_poly))
      (poly2dMul (poly2dSub (poly2dMul Nt_su_poly (poly2dMul [[0, 1]] D_hat_poly))
        (poly2dMul (poly2dMul [[0, 1]] N_su_poly) Dt_su_poly)) Du_su_poly))
      (poly2dMul (poly2dSub (poly2dMul Nu_su_poly (poly2dMul [[0, 1]] D_hat_poly))
        (poly2dMul (poly2dMul [[0, 1]] N_su_poly) Du_su_poly)) Dt_su_poly)) =
      trim2D (poly2dMul [[0, 0, 0, 1]] C_tu_poly) := by decide
  have h3 : trim2D (poly2dSub
      (poly2dMul (poly2dSub (poly2dMul Nuu_su_poly (poly2dMul [[0, 1]] D_hat_poly))
        (poly2dMul (poly2dMul [[0, 1]] N_su_poly) Duu_su_poly)) (poly2dMul [[0, 1]] D_hat_poly))
      (poly2dScale 2 (poly2dMul (poly2dSub (poly2dMul Nu_su_poly (poly2dMul [[0, 1]] D_hat_poly))
        (poly2dMul (poly2dMul [[0, 1]] N_su_poly) Du_su_poly)) Du_su_poly))) =
      trim2D (poly2dMul [[0, 0, 0, 1]] C_uu_poly) := by decide
  have ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := eval_deriv_polys s u
  have hN : N_tu (s * u) u = u * eval2D N_su_poly s u := by rw [eval2D_N_su]; unfold N_tu; ring
  have hD : D_tu (s * u) u = u * eval2D D_hat_poly s u := by rw [eval2D_D_hat]; unfold D_tu; ring
  have hv1 := eval2D_eq_of_trim_eq h1 s u
  have hv2 := eval2D_eq_of_trim_eq h2 s u
  have hv3 := eval2D_eq_of_trim_eq h3 s u
  simp only [eval2D_sub, eval2D_mul, eval2D_scale, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at hv1 hv2 hv3
  have hu1 : eval2D [[0, 1]] s u = u := by simp [eval2D, eval1D]
  have hu3 : eval2D [[0, 0, 0, 1]] s u = u ^ 3 := by simp [eval2D, eval1D]; ring
  rw [hu1, hu3] at hv1 hv2 hv3
  rw [← hN, ← hD] at hv1 hv2 hv3
  exact ⟨by norm_num at hv1; linarith, by linarith, by norm_num at hv3; linarith⟩

lemma hasDerivAt_N_tu_line (t0 u0 dt du τ : ℝ) :
    let t := t0 + τ * dt; let u := u0 + τ * du
    HasDerivAt (fun x => N_tu (t0 + x * dt) (u0 + x * du)) (N_t_fn t u * dt + N_u_fn t u * du) τ := by
  have ht : HasDerivAt (fun x => t0 + x * dt) dt τ := by
    simpa using ((hasDerivAt_id τ).mul_const dt).const_add t0
  have hu : HasDerivAt (fun x => u0 + x * du) du τ := by
    simpa using ((hasDerivAt_id τ).mul_const du).const_add u0
  unfold N_tu
  have h1 : HasDerivAt (fun x => (t0 + x * dt) ^ 2 * (3 + (t0 + x * dt)) * (1 - (t0 + x * dt)) ^ 3 * (u0 + x * du))
      ((((2 * (t0 + τ * dt) ^ (2 - 1) * dt) * (3 + (t0 + τ * dt)) + (t0 + τ * dt) ^ 2 * dt) *
        (1 - (t0 + τ * dt)) ^ 3 +
        ((t0 + τ * dt) ^ 2 * (3 + (t0 + τ * dt))) * (3 * (1 - (t0 + τ * dt)) ^ (3 - 1) * (-dt))) * (u0 + τ * du) +
       ((t0 + τ * dt) ^ 2 * (3 + (t0 + τ * dt)) * (1 - (t0 + τ * dt)) ^ 3) * du) τ := by
    have ha := (ht.pow 2).mul (ht.const_add 3)
    have hb := (ht.const_sub 1).pow 3
    exact ((ha.mul hb).mul hu).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun x => 8 * ((u0 + x * du) - (t0 + x * dt)) ^ 3)
      (24 * ((u0 + τ * du) - (t0 + τ * dt)) ^ 2 * (du - dt)) τ :=
    (((hu.sub ht).pow 3).const_mul 8).congr_deriv (by norm_num; ring)
  exact (h1.add h2).congr_deriv (by unfold N_t_fn N_u_fn; ring)

lemma hasDerivAt_D_tu_line (t0 u0 dt du τ : ℝ) :
    let t := t0 + τ * dt; let u := u0 + τ * du
    HasDerivAt (fun x => D_tu (t0 + x * dt) (u0 + x * du)) (D_t_fn t u * dt + D_u_fn t u * du) τ := by
  have ht : HasDerivAt (fun x => t0 + x * dt) dt τ := by
    simpa using ((hasDerivAt_id τ).mul_const dt).const_add t0
  have hu : HasDerivAt (fun x => u0 + x * du) du τ := by
    simpa using ((hasDerivAt_id τ).mul_const du).const_add u0
  unfold D_tu
  have h1 := hu.mul ((ht.const_sub 1).pow 3)
  have h2 := ((hu.sub ht).pow 3).const_mul 2
  exact (h1.add h2).congr_deriv (by unfold D_t_fn D_u_fn; norm_num; ring)

lemma hasDerivAt_Np_line (t0 u0 dt du τ : ℝ) :
    let t := t0 + τ * dt; let u := u0 + τ * du
    HasDerivAt (fun x => N_t_fn (t0 + x * dt) (u0 + x * du) * dt + N_u_fn (t0 + x * dt) (u0 + x * du) * du)
      (N_tt_fn t u * dt ^ 2 + 2 * N_td_fn t u * dt * du + N_uu_fn t u * du ^ 2) τ := by
  have ht : HasDerivAt (fun x => t0 + x * dt) dt τ := by
    simpa using ((hasDerivAt_id τ).mul_const dt).const_add t0
  have hu : HasDerivAt (fun x => u0 + x * du) du τ := by
    simpa using ((hasDerivAt_id τ).mul_const du).const_add u0
  unfold N_t_fn N_u_fn
  have h1 := (((((((ht.pow 5).mul hu).sub (((ht.pow 3).const_mul 4).mul hu)).add
    (((ht.pow 2).const_mul 4).mul hu)).add ((ht.pow 2).const_mul 4)).sub
    ((ht.const_mul 9).mul hu)).add ((hu.pow 2).const_mul 4)).const_mul (-6)
  have h2 := ((((((ht.pow 6).neg).add ((ht.pow 4).const_mul 6)).sub ((ht.pow 3).const_mul 8)).add
    ((ht.pow 2).const_mul 27)).sub ((ht.const_mul 48).mul hu)).add ((hu.pow 2).const_mul 24)
  exact ((h1.mul_const dt).add (h2.mul_const du)).congr_deriv (by unfold N_tt_fn N_td_fn N_uu_fn; norm_num; ring)

lemma hasDerivAt_Dp_line (t0 u0 dt du τ : ℝ) :
    let t := t0 + τ * dt; let u := u0 + τ * du
    HasDerivAt (fun x => D_t_fn (t0 + x * dt) (u0 + x * du) * dt + D_u_fn (t0 + x * dt) (u0 + x * du) * du)
      (D_tt_fn t u * dt ^ 2 + 2 * D_td_fn t u * dt * du + D_uu_fn t u * du ^ 2) τ := by
  have ht : HasDerivAt (fun x => t0 + x * dt) dt τ := by
    simpa using ((hasDerivAt_id τ).mul_const dt).const_add t0
  have hu : HasDerivAt (fun x => u0 + x * du) du τ := by
    simpa using ((hasDerivAt_id τ).mul_const du).const_add u0
  unfold D_t_fn D_u_fn
  have h1 := ((((((ht.pow 2).mul hu).add ((ht.pow 2).const_mul 2)).sub
    ((ht.const_mul 6).mul hu)).add ((hu.pow 2).const_mul 2)).add hu).const_mul (-3)
  have h2 := ((((((ht.pow 3).neg).add ((ht.pow 2).const_mul 9)).sub
    ((ht.const_mul 12).mul hu)).sub (ht.const_mul 3)).add ((hu.pow 2).const_mul 6)).add_const 1
  exact ((h1.mul_const dt).add (h2.mul_const du)).congr_deriv (by unfold D_tt_fn D_td_fn D_uu_fn; norm_num; ring)

set_option maxHeartbeats 800000 in
/-- 2D quadratic stability of `Psi(t, u)` on the strongly convex triangle `T = {0 < u ≤ 1/2, u/2 ≤ t ≤ 4u/5}`. -/
theorem Psi_quad_stability_on_T (t u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1 / 2)
    (ht_lo : u / 2 ≤ t) (ht_hi : t ≤ 4 * u / 5) :
    1 / 10 * (t - t_star) ^ 2 + 1 / 30 * (u - u_star) ^ 2 ≤ Psi t u - phi_log (Real.log u) := by
  set dt : ℝ := t - t_star
  set du : ℝ := u - u_star
  have ⟨hu_s1, hu_s2⟩ := u_star_bounds
  have ⟨ht_s1, ht_s2⟩ := t_star_bounds
  -- First prove the Taylor quadratic bound: Psi(t, u) ≥ Phi* + dPhi*(u - u*) + (1/10)*dt^2 + (1/12)*du^2
  set F : ℝ → ℝ := fun τ =>
    N_tu (t_star + τ * dt) (u_star + τ * du) / (12 * D_tu (t_star + τ * dt) (u_star + τ * du)) -
    Phi_star - dPhi_star * (τ * du) - 1 / 10 * (τ * dt) ^ 2 - 1 / 12 * (τ * du) ^ 2
  set dF : ℝ → ℝ := fun τ =>
    let tt := t_star + τ * dt; let uu := u_star + τ * du
    ((N_t_fn tt uu * dt + N_u_fn tt uu * du) * D_tu tt uu -
      N_tu tt uu * (D_t_fn tt uu * dt + D_u_fn tt uu * du)) / (12 * (D_tu tt uu) ^ 2) -
    dPhi_star * du - 1 / 5 * τ * dt ^ 2 - 1 / 6 * τ * du ^ 2
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      let tt := t_star + τ * dt; let uu := u_star + τ * du
      0 < uu ∧ uu ≤ 1 / 2 ∧ uu / 2 ≤ tt ∧ tt ≤ 4 * uu / 5 ∧ tt < 1 ∧ 0 < D_tu tt uu := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := hτ.1; have hτ1 : τ ≤ 1 := hτ.2
    have huu0 : 0 < u_star + τ * du := by dsimp [du]; nlinarith
    have huu1 : u_star + τ * du ≤ 1 / 2 := by dsimp [du]; nlinarith
    have htt_lo : (u_star + τ * du) / 2 ≤ t_star + τ * dt := by dsimp [dt, du]; nlinarith
    have htt_hi : t_star + τ * dt ≤ 4 * (u_star + τ * du) / 5 := by dsimp [dt, du]; nlinarith
    have htt1 : t_star + τ * dt < 1 := by linarith
    have hD : 0 < D_tu (t_star + τ * dt) (u_star + τ * du) := by
      unfold D_tu
      have h1 : 0 < 1 - (t_star + τ * dt) := by linarith
      have h2 : 0 ≤ (u_star + τ * du) - (t_star + τ * dt) := by linarith
      positivity
    exact ⟨huu0, huu1, htt_lo, htt_hi, htt1, hD⟩
  have hF0 : F 0 = 0 := by
    dsimp [F]
    have hpsi0 : N_tu t_star u_star / (12 * D_tu t_star u_star) = Phi_star := by
      unfold Phi_star; rw [Psi_eq_N_div_12D t_star u_star (by linarith) (by linarith) (by linarith)]
    simp only [zero_mul, add_zero]
    linarith
  have hdF0 : dF 0 = 0 := by
    dsimp [dF]
    simp only [zero_mul, add_zero]
    have hAt : N_t_fn t_star u_star * D_tu t_star u_star - N_tu t_star u_star * D_t_fn t_star u_star = 0 := by
      have hfac : N_t_fn t_star u_star * D_tu t_star u_star - N_tu t_star u_star * D_t_fn t_star u_star =
          -3 * u_star * (1 - t_star) ^ 3 * (2 + t_star) * P_tu t_star u_star := by
        unfold N_t_fn N_tu D_t_fn D_tu P_tu; ring
      rw [hfac, P_tu_t_star, mul_zero]
    have hAu : N_u_fn t_star u_star * D_tu t_star u_star - N_tu t_star u_star * D_u_fn t_star u_star =
        2 * (1 - t_star) ^ 4 * (2 + t_star) ^ 2 * (u_star - t_star) ^ 2 * (2 * u_star + t_star) := by
      unfold N_u_fn N_tu D_u_fn D_tu; ring
    have hD_eq : D_tu t_star u_star = u_star * D_star := by
      unfold D_tu D_star; have hu0' : u_star ≠ 0 := by linarith
      field_simp [hu0']
    have hD_pos : 0 < D_tu t_star u_star := by simpa using (hseg 0 ⟨le_refl _, by norm_num⟩).2.2.2.2.2
    have hsplit : (N_t_fn t_star u_star * dt + N_u_fn t_star u_star * du) * D_tu t_star u_star -
        N_tu t_star u_star * (D_t_fn t_star u_star * dt + D_u_fn t_star u_star * du) =
        (N_t_fn t_star u_star * D_tu t_star u_star - N_tu t_star u_star * D_t_fn t_star u_star) * dt +
        (N_u_fn t_star u_star * D_tu t_star u_star - N_tu t_star u_star * D_u_fn t_star u_star) * du := by ring
    rw [hsplit, hAt, zero_mul, zero_add, hAu, hD_eq]
    unfold dPhi_star
    have ⟨hd1, _⟩ := D_star_bounds
    have hu0' : u_star ≠ 0 := by linarith
    have hd0' : D_star ≠ 0 := by linarith
    field_simp [hu0', hd0']; ring
  have hd1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (dF τ) τ := by
    intro τ hτ
    have hD_pos := (hseg τ hτ).2.2.2.2.2
    have hN := hasDerivAt_N_tu_line t_star u_star dt du τ
    have hD := hasDerivAt_D_tu_line t_star u_star dt du τ
    have hq := hN.div (hD.const_mul 12) (by positivity)
    have hq' : HasDerivAt (fun x => N_tu (t_star + x * dt) (u_star + x * du) / (12 * D_tu (t_star + x * dt) (u_star + x * du)))
        (((N_t_fn (t_star + τ * dt) (u_star + τ * du) * dt + N_u_fn (t_star + τ * dt) (u_star + τ * du) * du) *
            D_tu (t_star + τ * dt) (u_star + τ * du) -
          N_tu (t_star + τ * dt) (u_star + τ * du) *
            (D_t_fn (t_star + τ * dt) (u_star + τ * du) * dt + D_u_fn (t_star + τ * dt) (u_star + τ * du) * du)) /
          (12 * (D_tu (t_star + τ * dt) (u_star + τ * du)) ^ 2)) τ :=
      hq.congr_deriv (by
        have hD0 : D_tu (t_star + τ * dt) (u_star + τ * du) ≠ 0 := ne_of_gt hD_pos
        field_simp [hD0])
    have hlin : HasDerivAt (fun x => dPhi_star * (x * du)) (dPhi_star * du) τ := by
      simpa [mul_assoc] using ((hasDerivAt_id τ).mul_const du).const_mul dPhi_star
    have hsq1 : HasDerivAt (fun x => 1 / 10 * (x * dt) ^ 2) (1 / 5 * τ * dt ^ 2) τ :=
      ((((hasDerivAt_id τ).mul_const dt).pow 2).const_mul (1 / 10)).congr_deriv (by norm_num; ring)
    have hsq2 : HasDerivAt (fun x => 1 / 12 * (x * du) ^ 2) (1 / 6 * τ * du ^ 2) τ :=
      ((((hasDerivAt_id τ).mul_const du).pow 2).const_mul (1 / 12)).congr_deriv (by norm_num; ring)
    exact ((((hq'.sub_const Phi_star).sub hlin).sub hsq1).sub hsq2)
  have hd2_nonneg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, HasDerivAt dF d2 τ ∧ 0 ≤ d2 := by
    intro τ hτ
    obtain ⟨huu0, huu1, htt_lo, htt_hi, htt1, hD_pos⟩ := hseg τ hτ
    set tt := t_star + τ * dt
    set uu := u_star + τ * du
    set s := tt / uu
    have hs_lo : 1 / 2 ≤ s := by dsimp [s]; rw [le_div_iff₀ huu0]; linarith
    have hs_hi : s ≤ 4 / 5 := by dsimp [s]; rw [div_le_iff₀ huu0]; linarith
    have hsu : s * uu = tt := div_mul_cancel₀ tt (ne_of_gt huu0)
    have hN := hasDerivAt_N_tu_line t_star u_star dt du τ
    have hD := hasDerivAt_D_tu_line t_star u_star dt du τ
    have hNp := hasDerivAt_Np_line t_star u_star dt du τ
    have hDp := hasDerivAt_Dp_line t_star u_star dt du τ
    set aN := N_tu tt uu; set aD := D_tu tt uu
    set aNp := N_t_fn tt uu * dt + N_u_fn tt uu * du
    set aDp := D_t_fn tt uu * dt + D_u_fn tt uu * du
    set aNpp := N_tt_fn tt uu * dt ^ 2 + 2 * N_td_fn tt uu * dt * du + N_uu_fn tt uu * du ^ 2
    set aDpp := D_tt_fn tt uu * dt ^ 2 + 2 * D_td_fn tt uu * dt * du + D_uu_fn tt uu * du ^ 2
    have hnum : HasDerivAt (fun x =>
        (N_t_fn (t_star + x * dt) (u_star + x * du) * dt + N_u_fn (t_star + x * dt) (u_star + x * du) * du) *
          D_tu (t_star + x * dt) (u_star + x * du) -
        N_tu (t_star + x * dt) (u_star + x * du) *
          (D_t_fn (t_star + x * dt) (u_star + x * du) * dt + D_u_fn (t_star + x * dt) (u_star + x * du) * du))
        (aNpp * aD - aN * aDpp) τ :=
      ((hNp.mul hD).sub (hN.mul hDp)).congr_deriv (by dsimp [aN, aD, aNp, aDp, aNpp, aDpp]; ring)
    have hden : HasDerivAt (fun x => 12 * (D_tu (t_star + x * dt) (u_star + x * du)) ^ 2)
        (24 * aD * aDp) τ :=
      ((hD.pow 2).const_mul 12).congr_deriv (by dsimp [aD, aDp]; norm_num; ring)
    have hq := hnum.div hden (by positivity)
    have hlin1 : HasDerivAt (fun x => 1 / 5 * x * dt ^ 2) (1 / 5 * dt ^ 2) τ :=
      (((hasDerivAt_id τ).const_mul (1 / 5)).mul_const (dt ^ 2)).congr_deriv (by ring)
    have hlin2 : HasDerivAt (fun x => 1 / 6 * x * du ^ 2) (1 / 6 * du ^ 2) τ :=
      (((hasDerivAt_id τ).const_mul (1 / 6)).mul_const (du ^ 2)).congr_deriv (by ring)
    have htot := ((hq.sub_const (dPhi_star * du)).sub hlin1).sub hlin2
    have ⟨hBtt, hBtu, hBuu⟩ := B_hess_eq_C_polys s uu
    rw [hsu] at hBtt hBtu hBuu
    have hD_eq : aD = uu * eval2D D_hat_poly s uu := by
      show D_tu tt uu = uu * eval2D D_hat_poly s uu
      rw [eval2D_D_hat]; unfold D_tu; rw [← hsu]; ring
    have hDhat_pos : 0 < eval2D D_hat_poly s uu := by
      have hmul : 0 < uu * eval2D D_hat_poly s uu := by rw [← hD_eq]; exact hD_pos
      exact pos_of_mul_pos_right hmul (le_of_lt huu0)
    have hbox3 := cert_box3_H_tt_pos s uu hs_lo hs_hi (le_of_lt huu0) huu1
    have hbox4 := cert_box4_Q_det5_pos s uu hs_lo hs_hi (le_of_lt huu0) huu1
    rw [eval2D_H_tt_shift] at hbox3
    have hdet := eval2D_det5_factor s uu
    set Htt := 5 * eval2D C_tt_poly s uu - 12 * (eval2D D_hat_poly s uu) ^ 3
    set Ctu := eval2D C_tu_poly s uu
    set Huu := eval2D C_uu_poly s uu - 2 * (eval2D D_hat_poly s uu) ^ 3
    set d2_val : ℝ :=
      ((Htt * dt + 5 * Ctu * du) ^ 2 / 5 + eval2D D_hat_poly s uu * eval2D Q_det5_poly s uu * du ^ 2) /
      (12 * (eval2D D_hat_poly s uu) ^ 3 * Htt)
    have hd2_nn : 0 ≤ d2_val := by dsimp [d2_val]; positivity
    refine ⟨d2_val, htot.congr_deriv ?_, hd2_nn⟩
    have hquad : (aNpp * aD - aN * aDpp) * aD - 2 * (aNp * aD - aN * aDp) * aDp =
        uu ^ 3 * (eval2D C_tt_poly s uu * dt ^ 2 + 2 * Ctu * dt * du + eval2D C_uu_poly s uu * du ^ 2) := by
      dsimp [aN, aD, aNp, aDp, aNpp, aDpp, Ctu]
      linear_combination dt ^ 2 * hBtt + 2 * dt * du * hBtu + du ^ 2 * hBuu
    have hq_simp : ((aNpp * aD - aN * aDpp) * (12 * aD ^ 2) - (aNp * aD - aN * aDp) * (24 * aD * aDp)) /
        (12 * aD ^ 2) ^ 2 =
        (eval2D C_tt_poly s uu * dt ^ 2 + 2 * Ctu * dt * du + eval2D C_uu_poly s uu * du ^ 2) /
        (12 * (eval2D D_hat_poly s uu) ^ 3) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have hfac : (aNpp * aD - aN * aDpp) * (12 * aD ^ 2) - (aNp * aD - aN * aDp) * (24 * aD * aDp) =
          12 * aD * ((aNpp * aD - aN * aDpp) * aD - 2 * (aNp * aD - aN * aDp) * aDp) := by ring
      rw [hfac, hquad, hD_eq]; ring
    change ((aNpp * aD - aN * aDpp) * (12 * aD ^ 2) - (aNp * aD - aN * aDp) * (24 * aD * aDp)) /
        (12 * aD ^ 2) ^ 2 - 1 / 5 * dt ^ 2 - 1 / 6 * du ^ 2 = d2_val
    rw [hq_simp]
    have hstep2 :
        (eval2D C_tt_poly s uu * dt ^ 2 + 2 * Ctu * dt * du + eval2D C_uu_poly s uu * du ^ 2) /
          (12 * (eval2D D_hat_poly s uu) ^ 3) - 1 / 5 * dt ^ 2 - 1 / 6 * du ^ 2 =
        (Htt * dt ^ 2 / 5 + 2 * Ctu * dt * du + Huu * du ^ 2) /
          (12 * (eval2D D_hat_poly s uu) ^ 3) := by
      dsimp [Htt, Huu]
      have hDh0 : eval2D D_hat_poly s uu ≠ 0 := ne_of_gt hDhat_pos
      field_simp [hDh0]; ring
    rw [hstep2]
    dsimp [d2_val]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have hdet' : Htt * Huu - 5 * Ctu ^ 2 = eval2D D_hat_poly s uu * eval2D Q_det5_poly s uu := hdet
    linear_combination 12 * (eval2D D_hat_poly s uu) ^ 3 * du ^ 2 * hdet'
  have hdF_mono : MonotoneOn dF (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun τ hτ => (hd2_nonneg τ hτ).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun τ hτ => (hd2_nonneg τ (interior_subset hτ)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro τ hτ
      obtain ⟨d2, hd2_has, hd2_nn⟩ := hd2_nonneg τ (interior_subset hτ)
      rw [hd2_has.deriv]; exact hd2_nn
  have hF_mono : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun τ hτ => (hd1 τ hτ).continuousAt.continuousWithinAt
    · exact fun τ hτ => (hd1 τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := interior_subset hτ
      rw [(hd1 τ hτ').deriv]
      have := hdF_mono ⟨le_refl _, by norm_num⟩ hτ' hτ'.1
      linarith [hdF0]
  have hF1 : 0 ≤ F 1 := by
    have := hF_mono ⟨le_refl _, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num)
    linarith [hF0]
  have hpsi1 : N_tu t u / (12 * D_tu t u) = Psi t u :=
    (Psi_eq_N_div_12D t u hu0 (by linarith) (by linarith)).symm
  have hF1' : Phi_star + dPhi_star * (u - u_star) + 1 / 10 * (t - t_star) ^ 2 + 1 / 12 * (u - u_star) ^ 2 ≤ Psi t u := by
    dsimp [F, dt, du] at hF1
    simp only [one_mul, add_sub_cancel] at hF1
    rw [hpsi1] at hF1
    linarith
  -- Combine with `arcsin_quad_upper_on_half`!
  have harcsin := arcsin_quad_upper_on_half u (le_of_lt hu0) hu1
  have hphi_eq : phi_log (Real.log u) = Phi_star + lam_abs * (Real.arcsin u - Real.pi / 10) := by
    rw [phi_log_eq_arcsin, Real.exp_log hu0]
  have ⟨hl1, hl2⟩ := lam_abs_bounds
  have ⟨hs1, _⟩ := s_star_bounds
  have hlam_dPhi : lam_abs * ((u - u_star) / s_star) = dPhi_star * (u - u_star) := by
    unfold lam_abs
    have hs0 : s_star ≠ 0 := by linarith
    calc s_star * dPhi_star * ((u - u_star) / s_star)
        = (s_star / s_star) * (dPhi_star * (u - u_star)) := by ring
      _ = dPhi_star * (u - u_star) := by rw [div_self hs0, one_mul]
  have hphi_ub : phi_log (Real.log u) ≤
      Phi_star + dPhi_star * (u - u_star) + 1 / 20 * (u - u_star) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left harcsin (by linarith : 0 ≤ lam_abs)
    have hcoeff : lam_abs * (2 / 5) ≤ 1 / 20 := by linarith
    nlinarith [sq_nonneg (u - u_star)]
  linarith

lemma hasDerivAt_Psi_t (u τ : ℝ) (hu : 0 < u) (_hτ0 : 0 ≤ τ) (hτu : τ ≤ u) (hτ1 : τ < 1) :
    HasDerivAt (fun x => N_tu x u / (12 * D_tu x u))
      (-3 * u * (1 - τ) ^ 3 * (2 + τ) * P_tu τ u / (12 * (D_tu τ u) ^ 2)) τ := by
  have hN : HasDerivAt (fun x => N_tu x u) (N_t_fn τ u) τ := by
    simpa using hasDerivAt_N_tu_line 0 u 1 0 τ
  have hD : HasDerivAt (fun x => D_tu x u) (D_t_fn τ u) τ := by
    simpa using hasDerivAt_D_tu_line 0 u 1 0 τ
  have hD_pos : 0 < D_tu τ u := by
    unfold D_tu
    have h1 : 0 < 1 - τ := by linarith
    have h2 : 0 ≤ u - τ := by linarith
    positivity
  have hq := hN.div (hD.const_mul 12) (by positivity)
  refine hq.congr_deriv ?_
  have hfac : N_t_fn τ u * D_tu τ u - N_tu τ u * D_t_fn τ u =
      -3 * u * (1 - τ) ^ 3 * (2 + τ) * P_tu τ u := by
    unfold N_t_fn N_tu D_t_fn D_tu P_tu; ring
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 144 * (D_tu τ u) ^ 2 * hfac

/-- Full minorant property on `u ∈ (0, 1/2]`: `psi_minorant (log u) ≤ Psi t u` for all `t ∈ [0, 1)`,
    with strict inequality whenever `(t, u) ≠ (t_star, u_star)`. -/
theorem Psi_ge_psi_minorant_on_half (t u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    psi_minorant (Real.log u) ≤ Psi t u ∧
    ((t ≠ t_star ∨ u ≠ u_star) → psi_minorant (Real.log u) < Psi t u) := by
  have hlog_le : Real.log u ≤ -Real.log 2 := by
    rw [← Real.log_inv]; exact Real.log_le_log hu0 (by norm_num; linarith)
  have hpsi_eq : psi_minorant (Real.log u) = phi_log (Real.log u) := by
    unfold psi_minorant; exact if_pos hlog_le
  rw [hpsi_eq]
  by_cases hT : u / 2 ≤ t ∧ t ≤ 4 * u / 5
  · have hq := Psi_quad_stability_on_T t u hu0 hu1 hT.1 hT.2
    refine ⟨by nlinarith [sq_nonneg (t - t_star), sq_nonneg (u - u_star)], fun hne => ?_⟩
    rcases hne with htne | hune
    · have : 0 < (t - t_star) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htne)
      nlinarith [sq_nonneg (u - u_star)]
    · have : 0 < (u - u_star) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hune)
      nlinarith [sq_nonneg (t - t_star)]
  · have hlt_imp : phi_log (Real.log u) < Psi t u := by
      by_cases hlow : t < u / 2
      · have hanti : StrictAntiOn (fun x => N_tu x u / (12 * D_tu x u)) (Set.Icc 0 (u / 2)) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc 0 (u / 2))
          · exact fun x hx => (hasDerivAt_Psi_t u x hu0 hx.1 (by linarith [hx.2]) (by linarith [hx.2])).continuousAt.continuousWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            rw [(hasDerivAt_Psi_t u x hu0 (le_of_lt hx.1) (by linarith [hx.2]) (by linarith [hx.2])).deriv]
            have hP_pos : 0 < P_tu x u := by
              have hs0 : 0 ≤ x / u := div_nonneg (le_of_lt hx.1) (le_of_lt hu0)
              have hs1 : x / u ≤ 1 / 2 := (div_le_iff₀ hu0).mpr (by linarith [hx.2])
              have hb := cert_box1_P_su_pos (x / u) u hs0 hs1 (le_of_lt hu0) hu1
              have heq : P_tu x u = u ^ 2 * eval2D P_su_poly (x / u) u := by
                rw [eval2D_P_su]; unfold P_tu; field_simp [ne_of_gt hu0]
              rw [heq]; positivity
            have h1x : 0 < 1 - x := by linarith [hx.2]
            have h2x : 0 < 2 + x := by linarith [hx.1]
            have hDpos : 0 < D_tu x u := by
              unfold D_tu; have hux : 0 ≤ u - x := by linarith [hx.2]
              positivity
            have hprod : 0 < 3 * u * (1 - x) ^ 3 * (2 + x) * P_tu x u := by positivity
            exact div_neg_of_neg_of_pos (by linarith) (by positivity)
        have hcmp := hanti ⟨ht0, le_of_lt hlow⟩ ⟨by linarith, le_refl _⟩ hlow
        dsimp only at hcmp
        rw [← Psi_eq_N_div_12D t u hu0 (by linarith) ht1,
            ← Psi_eq_N_div_12D (u / 2) u hu0 (by linarith) (by linarith)] at hcmp
        have hq := Psi_quad_stability_on_T (u / 2) u hu0 hu1 (le_refl _) (by linarith)
        nlinarith [sq_nonneg (u / 2 - t_star), sq_nonneg (u - u_star)]
      · have hhi : 4 * u / 5 < t := by push Not at hT hlow; exact hT hlow
        have hmono : StrictMonoOn (fun x => N_tu x u / (12 * D_tu x u)) (Set.Icc (4 * u / 5) u) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc (4 * u / 5) u)
          · exact fun x hx => (hasDerivAt_Psi_t u x hu0 (by linarith [hx.1]) hx.2 (by linarith [hx.2])).continuousAt.continuousWithinAt
          · intro x hx
            rw [interior_Icc] at hx
            rw [(hasDerivAt_Psi_t u x hu0 (by linarith [hx.1]) (le_of_lt hx.2) (by linarith [hx.2])).deriv]
            have hP_neg : P_tu x u < 0 := by
              have hs0 : 4 / 5 ≤ x / u := (le_div_iff₀ hu0).mpr (by linarith [hx.1])
              have hs1 : x / u ≤ 1 := (div_le_one hu0).mpr (le_of_lt hx.2)
              have hb := cert_box2_P_su_neg (x / u) u hs0 hs1 (le_of_lt hu0) hu1
              have heq : P_tu x u = u ^ 2 * eval2D P_su_poly (x / u) u := by
                rw [eval2D_P_su]; unfold P_tu; field_simp [ne_of_gt hu0]
              rw [heq]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hu0) hb
            have h1x : 0 < 1 - x := by linarith [hx.2]
            have h2x : 0 < 2 + x := by linarith [hx.1]
            have hDpos : 0 < D_tu x u := by
              unfold D_tu; have hux : 0 ≤ u - x := by linarith [hx.2]
              positivity
            have hPn : 0 < -P_tu x u := by linarith
            have hprod : 0 < 3 * u * (1 - x) ^ 3 * (2 + x) * (-P_tu x u) := by positivity
            exact div_pos (by linarith) (by positivity)
        have hq := Psi_quad_stability_on_T (4 * u / 5) u hu0 hu1 (by linarith) (le_refl _)
        by_cases htu : t ≤ u
        · have hcmp := hmono ⟨le_refl _, by linarith⟩ ⟨le_of_lt hhi, htu⟩ hhi
          dsimp only at hcmp
          rw [← Psi_eq_N_div_12D (4 * u / 5) u hu0 (by linarith) (by linarith),
              ← Psi_eq_N_div_12D t u hu0 htu ht1] at hcmp
          nlinarith [sq_nonneg (4 * u / 5 - t_star), sq_nonneg (u - u_star)]
        · have hcmp := hmono ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith : 4 * u / 5 < u)
          dsimp only at hcmp
          rw [← Psi_eq_N_div_12D (4 * u / 5) u hu0 (by linarith) (by linarith),
              ← Psi_eq_N_div_12D u u hu0 (le_refl _) (by linarith)] at hcmp
          have hgt : Psi u u < Psi t u := by
            unfold Psi
            rw [if_neg (by linarith), if_neg (by linarith)]
            have h1 : max (u - u) 0 = 0 := by simp
            have h2 : max (u - t) 0 = 0 := max_eq_right (by linarith)
            simp only [h1, h2, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_div, add_zero]
            have h1u : 0 < 1 - u := by linarith
            have h1t : 0 < 1 - t := by linarith
            have h1' : (1 - u) ^ 4 * (2 + u) ^ 2 / (12 * (1 - u) ^ 3) = (1 - u) * (2 + u) ^ 2 / 12 := by
              field_simp [ne_of_gt h1u]
            have h2' : (1 - t) ^ 4 * (2 + t) ^ 2 / (12 * (1 - t) ^ 3) = (1 - t) * (2 + t) ^ 2 / 12 := by
              field_simp [ne_of_gt h1t]
            rw [h1', h2']
            have hcub : (1 - u) * (2 + u) ^ 2 - (1 - t) * (2 + t) ^ 2 =
                (t - u) * (t ^ 2 + t * u + u ^ 2 + 3 * (t + u)) := by ring
            have hpos : 0 < (t - u) * (t ^ 2 + t * u + u ^ 2 + 3 * (t + u)) := by
              have htu' : 0 < t - u := by linarith
              have hpol : 0 < t ^ 2 + t * u + u ^ 2 + 3 * (t + u) := by positivity
              positivity
            linarith
          nlinarith [sq_nonneg (4 * u / 5 - t_star), sq_nonneg (u - u_star)]
    exact ⟨le_of_lt hlt_imp, fun _ => hlt_imp⟩

/-- Global directed `L_1` lower bound: for any cyclic edge angles `δ : Fin 5 → ℝ` summing to `2π`,
    positive radii `r : Fin 5 → ℝ`, and negative biases `t : Fin 5 → ℝ` in `[0, 1)`, the 10-half-vertex
    directed lower bound is `≥ 5 * Phi_star`, with strict inequality unless every edge is acute and
    every `(t_i, u_i^±) = (t_star, u_star)` (hence equal radii and `δ_e = 2π/5`). -/
theorem pentagon_L1_global_lower_bound (δ r t : Fin 5 → ℝ)
    (hδ0 : ∀ e, 0 ≤ δ e) (hδsum : ∑ e : Fin 5, δ e = 2 * Real.pi)
    (hr : ∀ i, 0 < r i) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1) :
    let u_plus := fun i : Fin 5 => (r (i + 1) / r i) * Real.cos (δ i)
    let u_minus := fun i : Fin 5 => (r i / r (i + 1)) * Real.cos (δ i)
    5 * Phi_star ≤ ∑ e : Fin 5,
      ((if 0 < u_plus e then Psi (t e) (u_plus e) else 0) +
       (if 0 < u_minus e then Psi (t (e + 1)) (u_minus e) else 0)) / 2 := by
  intro u_plus u_minus
  -- First show each half-vertex satisfies `Psi(t, u) ≥ psi_minorant(log u)` for `u ∈ (0, 5/2]`
  have hPsi_ge : ∀ (tv uv : ℝ), 0 ≤ tv → tv < 1 → 0 < uv → uv ≤ 5 / 2 →
      psi_minorant (Real.log uv) ≤ Psi tv uv := by
    intro tv uv htv0 htv1 huv0 huv2
    by_cases h1 : uv ≤ 1 / 2
    · exact (Psi_ge_psi_minorant_on_half tv uv huv0 h1 htv0 htv1).1
    · by_cases h2 : uv ≤ 1
      · have hpsi_eq : psi_minorant (Real.log uv) = phi_half + alpha_slope * Real.log (2 * uv) := by
          have hgt : -Real.log 2 < Real.log uv := by
            rw [← Real.log_inv]; exact Real.log_lt_log (by norm_num) (by linarith)
          unfold psi_minorant; rw [if_neg (by linarith), Real.log_mul (by norm_num) (ne_of_gt huv0)]; ring
        rw [hpsi_eq]
        by_cases htu : tv ≤ uv
        · exact le_of_lt (Psi_gt_psi_on_half_one tv uv (by linarith) h2 htv0 htu htv1)
        · have huv1 : uv < 1 := by linarith
          have hlt := Psi_gt_psi_on_half_one uv uv (by linarith) h2 (by linarith) (le_refl _) huv1
          have hmono_t : Psi uv uv ≤ Psi tv uv := by
            unfold Psi
            rw [if_neg (by linarith), if_neg (by linarith)]
            have h1 : max (uv - uv) 0 = 0 := by simp
            have h2' : max (uv - tv) 0 = 0 := max_eq_right (by linarith)
            simp only [h1, h2', zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_div, add_zero]
            have h1u : 0 < 1 - uv := by linarith
            have h1t : 0 < 1 - tv := by linarith
            have hu_eq : (1 - uv) ^ 4 * (2 + uv) ^ 2 / (12 * (1 - uv) ^ 3) = (1 - uv) * (2 + uv) ^ 2 / 12 := by
              field_simp [ne_of_gt h1u]
            have ht_eq : (1 - tv) ^ 4 * (2 + tv) ^ 2 / (12 * (1 - tv) ^ 3) = (1 - tv) * (2 + tv) ^ 2 / 12 := by
              field_simp [ne_of_gt h1t]
            rw [hu_eq, ht_eq]
            have hcub : (1 - uv) * (2 + uv) ^ 2 - (1 - tv) * (2 + tv) ^ 2 =
                (tv - uv) * (tv ^ 2 + tv * uv + uv ^ 2 + 3 * (tv + uv)) := by ring
            have hnn : 0 ≤ (tv - uv) * (tv ^ 2 + tv * uv + uv ^ 2 + 3 * (tv + uv)) := by
              have htu' : 0 ≤ tv - uv := by linarith
              have hpol : 0 ≤ tv ^ 2 + tv * uv + uv ^ 2 + 3 * (tv + uv) := by positivity
              positivity
            linarith
          linarith
      · exact le_of_lt (Psi_gt_psi_on_one_to_five_halves tv uv (by linarith) huv2 htv0 htv1)
  -- Also `Psi(t, u) ≥ 0` always (from `Psi_ge_zero` or direct proof)
  have hPsi_nn : ∀ (tv uv : ℝ), 0 ≤ tv → tv < 1 → 0 < uv → 0 ≤ Psi tv uv := by
    intro tv uv htv0 htv1 huv0
    have hD : 0 < (1 - tv) ^ 3 + 2 * (max (uv - tv) 0) ^ 3 / uv := by
      have h1 : 0 < 1 - tv := by linarith
      have h2 : 0 ≤ max (uv - tv) 0 := le_max_right _ _
      positivity
    unfold Psi
    rw [if_neg (by linarith)]
    dsimp only
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    have h1 : (1 - tv) ^ 4 * (2 + tv) ^ 2 ≤ 4 * (1 - tv) ^ 3 := by
      have hfac : 4 * (1 - tv) ^ 3 - (1 - tv) ^ 4 * (2 + tv) ^ 2 =
          (1 - tv) ^ 3 * tv ^ 2 * (3 + tv) := by ring
      have : 0 ≤ (1 - tv) ^ 3 * tv ^ 2 * (3 + tv) := by
        have h1a : 0 < 1 - tv := by linarith
        have h1b : 0 < 3 + tv := by linarith
        positivity
      linarith
    have h2 : 0 ≤ 2 * (max (uv - tv) 0) ^ 3 / uv := by positivity
    nlinarith
  -- Case 1: if any directed `u_plus e > 5/2` or `u_minus e > 5/2`, that single term exceeds `5 * Phi_star`!
  by_cases hbig : ∃ e : Fin 5, 5 / 2 < u_plus e ∨ 5 / 2 < u_minus e
  · obtain ⟨e0, he0⟩ := hbig
    have h5phi : 5 * Phi_star < Phi_sat (5 / 2) / 2 := by
      have ⟨hp1, hp2⟩ := Phi_star_bounds; unfold Phi_sat; norm_num at *; linarith
    have hterm_nn : ∀ e : Fin 5, 0 ≤ ((if 0 < u_plus e then Psi (t e) (u_plus e) else 0) +
        (if 0 < u_minus e then Psi (t (e + 1)) (u_minus e) else 0)) / 2 := by
      intro e
      have ha : 0 ≤ if 0 < u_plus e then Psi (t e) (u_plus e) else 0 := by
        split_ifs with h; exact hPsi_nn _ _ (ht0 e) (ht1 e) h; exact le_refl _
      have hb : 0 ≤ if 0 < u_minus e then Psi (t (e + 1)) (u_minus e) else 0 := by
        split_ifs with h; exact hPsi_nn _ _ (ht0 (e + 1)) (ht1 (e + 1)) h; exact le_refl _
      linarith
    have he0_ge : Phi_sat (5 / 2) / 2 ≤ ((if 0 < u_plus e0 then Psi (t e0) (u_plus e0) else 0) +
        (if 0 < u_minus e0 then Psi (t (e0 + 1)) (u_minus e0) else 0)) / 2 := by
      rcases he0 with hp | hm
      · have h1 := Psi_ge_Phi_sat_of_ge_one (t e0) (u_plus e0) (ht0 e0) (ht1 e0) (by linarith)
        have h2 : Phi_sat (5 / 2) ≤ Phi_sat (u_plus e0) := by
          unfold Phi_sat; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have hpos : 0 < u_plus e0 := by linarith
        have hb : 0 ≤ if 0 < u_minus e0 then Psi (t (e0 + 1)) (u_minus e0) else 0 := by
          split_ifs with h; exact hPsi_nn _ _ (ht0 (e0 + 1)) (ht1 (e0 + 1)) h; exact le_refl _
        rw [if_pos hpos]; linarith
      · have h1 := Psi_ge_Phi_sat_of_ge_one (t (e0 + 1)) (u_minus e0) (ht0 (e0 + 1)) (ht1 (e0 + 1)) (by linarith)
        have h2 : Phi_sat (5 / 2) ≤ Phi_sat (u_minus e0) := by
          unfold Phi_sat; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have hpos : 0 < u_minus e0 := by linarith
        have ha : 0 ≤ if 0 < u_plus e0 then Psi (t e0) (u_plus e0) else 0 := by
          split_ifs with h; exact hPsi_nn _ _ (ht0 e0) (ht1 e0) h; exact le_refl _
        rw [if_pos hpos]; linarith
    have hle_sum := Finset.single_le_sum (fun e _ => hterm_nn e) (Finset.mem_univ e0)
    linarith
  · -- Case 2: every directed parameter is `≤ 5/2`. Apply per-edge Jensen + `phi_pi_half_neg`!
    push Not at hbig
    have hedge : ∀ e : Fin 5,
        Phi_star + lam * (δ e - 2 * Real.pi / 5) ≤
        ((if 0 < u_plus e then Psi (t e) (u_plus e) else 0) +
         (if 0 < u_minus e then Psi (t (e + 1)) (u_minus e) else 0)) / 2 := by
      intro e
      by_cases hacute : δ e < Real.pi / 2
      · have hcos : 0 < Real.cos (δ e) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ0 e, Real.pi_pos], hacute⟩
        have hup : 0 < u_plus e := mul_pos (div_pos (hr (e + 1)) (hr e)) hcos
        have hum : 0 < u_minus e := mul_pos (div_pos (hr e) (hr (e + 1))) hcos
        rw [if_pos hup, if_pos hum]
        have hp1 := hPsi_ge (t e) (u_plus e) (ht0 e) (ht1 e) hup (hbig e).1
        have hm1 := hPsi_ge (t (e + 1)) (u_minus e) (ht0 (e + 1)) (ht1 (e + 1)) hum (hbig e).2
        have hj := psi_minorant_convex.2 (Set.mem_univ (Real.log (u_plus e)))
          (Set.mem_univ (Real.log (u_minus e))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hj
        have hprod : u_plus e * u_minus e = (Real.cos (δ e)) ^ 2 := by
          dsimp [u_plus, u_minus]
          have hr1 : r e ≠ 0 := ne_of_gt (hr e)
          have hr2 : r (e + 1) ≠ 0 := ne_of_gt (hr (e + 1))
          field_simp [hr1, hr2]
        have hmid : 1 / 2 * Real.log (u_plus e) + 1 / 2 * Real.log (u_minus e) = Real.log (Real.cos (δ e)) := by
          have hadd : Real.log (u_plus e) + Real.log (u_minus e) = Real.log ((Real.cos (δ e)) ^ 2) := by
            rw [← Real.log_mul (ne_of_gt hup) (ne_of_gt hum), hprod]
          rw [Real.log_pow] at hadd; norm_num at hadd; linarith
        rw [hmid] at hj
        have hlog_le : Real.log (Real.cos (δ e)) ≤ 0 :=
          Real.log_nonpos (le_of_lt hcos) (Real.cos_le_one _)
        have hge_phi := psi_minorant_ge_phi_log hlog_le
        have hphi_eq : phi_log (Real.log (Real.cos (δ e))) = Phi_star + lam * (δ e - 2 * Real.pi / 5) := by
          unfold phi_log; rw [Real.exp_log hcos, Real.arccos_cos (hδ0 e) (by linarith [Real.pi_pos])]
        linarith
      · push Not at hacute
        have ha : 0 ≤ if 0 < u_plus e then Psi (t e) (u_plus e) else 0 := by
          split_ifs with h; exact hPsi_nn _ _ (ht0 e) (ht1 e) h; exact le_refl _
        have hb : 0 ≤ if 0 < u_minus e then Psi (t (e + 1)) (u_minus e) else 0 := by
          split_ifs with h; exact hPsi_nn _ _ (ht0 (e + 1)) (ht1 (e + 1)) h; exact le_refl _
        have hlam_neg : lam < 0 := by unfold lam; have ⟨hl1, _⟩ := lam_abs_bounds; linarith
        have hneg := phi_pi_half_neg
        nlinarith
    have hsum := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hedge e)
    have hlhs : ∑ e : Fin 5, (Phi_star + lam * (δ e - 2 * Real.pi / 5)) = 5 * Phi_star := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, hδsum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    linarith

/-- Exact closed-form loss of the 4+1 square-plus-dead-feature competitor for all `p ∈ (0, 1)`. -/
theorem sq4_plus_1_exact_loss (p : ℝ) :
    4 * p ^ 2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (x - max (x - y) 0) ^ 2) +
    (p * (∫ x in (0 : ℝ)..1, x ^ 2) - (p / 2) ^ 2) = p / 3 + 5 / 12 * p ^ 2 := by
  have h_inner : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, (x - max (x - y) 0) ^ 2) = x ^ 2 - 2 / 3 * x ^ 3 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := x) (c := 1) (μ := MeasureTheory.volume)
      (f := fun y => (x - max (x - y) 0) ^ 2)
      ((by fun_prop : Continuous fun y => (x - max (x - y) 0) ^ 2).intervalIntegrable 0 x)
      ((by fun_prop : Continuous fun y => (x - max (x - y) 0) ^ 2).intervalIntegrable x 1)).symm
    rw [hsplit]
    have h1 : (∫ y in (0 : ℝ)..x, (x - max (x - y) 0) ^ 2) = ∫ y in (0 : ℝ)..x, y ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy; rw [Set.uIcc_of_le hx.1] at hy
      dsimp only; rw [max_eq_left (by linarith [hy.2])]; ring
    have h2 : (∫ y in x..1, (x - max (x - y) 0) ^ 2) = ∫ _ in x..1, x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy; rw [Set.uIcc_of_le hx.2] at hy
      dsimp only; rw [max_eq_right (by linarith [hy.1])]; ring
    rw [h1, h2, integral_pow, intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring
  have h_double : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (x - max (x - y) 0) ^ 2) = 1 / 6 := by
    rw [intervalIntegral.integral_congr h_inner]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
  have hx2 : (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by rw [integral_pow]; norm_num
  rw [h_double, hx2]; ring

end PentagonGlobalL1

/-!
## Part 5: Exact C₅ Fourier Hessian Blocks and Transverse Sylvester Positivity (`H₁|_{v_rot⊥} ≻ (1/3) I₁₄`)
-/

section PentagonHessianPositivity

def v_star : ℝ := -1 / 2 - u_star
def s2_star : ℝ := Real.sqrt (1 - v_star ^ 2)

def Da_star : ℝ := 2 * a_star / 3 + b_star - 2 / 3 - b_star ^ 3 / (3 * a_star ^ 2) - 2 * b_star ^ 3 / (3 * a_star ^ 3)
def Daa_star : ℝ := 2 / 3 + 2 * b_star ^ 3 / (3 * a_star ^ 3) + 2 * b_star ^ 3 / a_star ^ 4
def Dab_star : ℝ := 1 - b_star ^ 2 / a_star ^ 2 - 2 * b_star ^ 2 / a_star ^ 3
def Dbb_star : ℝ := 2 + 2 * b_star / a_star + 2 * b_star / a_star ^ 2
def Cg_star : ℝ := (-b_star + 2 * g_star) * (b_star + g_star) ^ 2 / (3 * g_star ^ 2)
def Cgg_star : ℝ := 2 / 3 + 2 * b_star ^ 3 / (3 * g_star ^ 3)
def Cgb_star : ℝ := 1 - b_star ^ 2 / g_star ^ 2
def Cbb_star : ℝ := 2 + 2 * b_star / g_star

def H_00 (ck : ℝ) : ℝ := 2 * Da_star + 4 * a_star * Daa_star + 4 * Cg_star * u_star * ck + 4 * Cgg_star * a_star * u_star ^ 2 * (1 + ck)
def H_11 (ck : ℝ) : ℝ := 2 * Da_star + 4 * Cg_star * u_star * ck + 4 * Cgg_star * a_star * s_star ^ 2 * (1 - ck)
def H_22 : ℝ := Dbb_star + 2 * Cbb_star
def H_01 (sk : ℝ) : ℝ := 4 * Cg_star * s_star * sk + 4 * Cgg_star * a_star * u_star * s_star * sk
def H_02 (ck : ℝ) : ℝ := 2 * r_star * Dab_star + 2 * Cgb_star * r_star * u_star * (1 + ck)
def H_12 (sk : ℝ) : ℝ := 2 * Cgb_star * r_star * s_star * sk

lemma a_star_bounds : (13698 / 10000 : ℝ) < a_star ∧ a_star < 13701 / 10000 := by
  have ⟨ht1, ht2⟩ := t_star_bounds
  have ⟨hd1, hd2⟩ := D_star_bounds
  unfold a_star
  have h1t_lo : (793939 / 1000000 : ℝ) < 1 - t_star := by linarith
  have h1t_hi : 1 - t_star < 793940 / 1000000 := by linarith
  have hsq_lo : (793939 / 1000000 : ℝ) ^ 2 < (1 - t_star) ^ 2 := by nlinarith
  have hsq_hi : (1 - t_star) ^ 2 < (793940 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hnum_lo : (793939 / 1000000 : ℝ) ^ 2 * (2206060 / 1000000) < (1 - t_star) ^ 2 * (2 + t_star) := by nlinarith
  have hnum_hi : (1 - t_star) ^ 2 * (2 + t_star) < (793940 / 1000000 : ℝ) ^ 2 * (2206061 / 1000000) := by nlinarith
  norm_num at hnum_lo hnum_hi
  have hDpos : 0 < 2 * D_star := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hDpos]; nlinarith
  · rw [div_lt_div_iff₀ hDpos (by norm_num)]; nlinarith

lemma r_star_bounds : (11703 / 10000 : ℝ) < r_star ∧ r_star < 11706 / 10000 := by
  have ⟨ha1, ha2⟩ := a_star_bounds
  unfold r_star; constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith

lemma s2_star_bounds : (5877 / 10000 : ℝ) < s2_star ∧ s2_star < 5878 / 10000 := by
  have ⟨hu1, hu2⟩ := u_star_bounds
  unfold s2_star v_star
  have hv_lo : (-809016995 / 1000000000 : ℝ) < -1 / 2 - u_star := by linarith
  have hv_hi : -1 / 2 - u_star < -809016994 / 1000000000 := by linarith
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

lemma hess_deriv_bounds :
    ((-260 / 10000 : ℝ) < Da_star ∧ Da_star < -256 / 10000) ∧
    ((6480 / 10000 : ℝ) < Daa_star ∧ Daa_star < 6481 / 10000) ∧
    ((8955 / 10000 : ℝ) < Dab_star ∧ Dab_star < 8956 / 10000) ∧
    ((12870 / 10000 : ℝ) < Dbb_star ∧ Dbb_star < 12871 / 10000) ∧
    ((417 / 10000 : ℝ) < Cg_star ∧ Cg_star < 418 / 10000) ∧
    ((4689 / 10000 : ℝ) < Cgg_star ∧ Cgg_star < 4690 / 10000) ∧
    ((5553 / 10000 : ℝ) < Cgb_star ∧ Cgb_star < 5554 / 10000) ∧
    ((6663 / 10000 : ℝ) < Cbb_star ∧ Cbb_star < 6664 / 10000) := by
  have ⟨ha1, ha2⟩ := a_star_bounds
  have ⟨ht1, ht2⟩ := t_star_bounds
  have ⟨hu1, hu2⟩ := u_star_bounds
  have ha0 : a_star ≠ 0 := by linarith
  have hu0 : u_star ≠ 0 := by linarith
  have htsq_lo : (206060 / 1000000 : ℝ) ^ 2 < t_star ^ 2 := by nlinarith
  have htsq_hi : t_star ^ 2 < (206061 / 1000000 : ℝ) ^ 2 := by nlinarith
  have htcu_lo : (206060 / 1000000 : ℝ) ^ 3 < t_star ^ 3 := by nlinarith
  have htcu_hi : t_star ^ 3 < (206061 / 1000000 : ℝ) ^ 3 := by nlinarith
  have husq_lo : (309016994 / 1000000000 : ℝ) ^ 2 < u_star ^ 2 := by nlinarith
  have husq_hi : u_star ^ 2 < (309016995 / 1000000000 : ℝ) ^ 2 := by nlinarith
  have hucu_lo : (309016994 / 1000000000 : ℝ) ^ 3 < u_star ^ 3 := by nlinarith
  have hucu_hi : u_star ^ 3 < (309016995 / 1000000000 : ℝ) ^ 3 := by nlinarith
  norm_num at htsq_lo htsq_hi htcu_lo htcu_hi husq_lo husq_hi hucu_lo hucu_hi
  have hDa : Da_star = 2 * a_star / 3 - a_star * t_star - 2 / 3 + a_star * t_star ^ 3 / 3 + 2 * t_star ^ 3 / 3 := by
    unfold Da_star b_star; field_simp [ha0]; ring
  have hDaa : Daa_star = 2 / 3 - 2 * t_star ^ 3 / 3 - 2 * t_star ^ 3 / a_star := by
    unfold Daa_star b_star; field_simp [ha0]; ring
  have hDab : Dab_star = 1 - t_star ^ 2 - 2 * t_star ^ 2 / a_star := by
    unfold Dab_star b_star; field_simp [ha0]
  have hDbb : Dbb_star = 2 - 2 * t_star - 2 * t_star / a_star := by
    unfold Dbb_star b_star; field_simp [ha0]; ring
  have hCg : Cg_star = a_star * (t_star + 2 * u_star) * (u_star - t_star) ^ 2 / (3 * u_star ^ 2) := by
    unfold Cg_star b_star g_star; field_simp [ha0, hu0]; ring
  have hCgg : Cgg_star = 2 / 3 - 2 * t_star ^ 3 / (3 * u_star ^ 3) := by
    unfold Cgg_star b_star g_star; field_simp [ha0, hu0]; ring
  have hCgb : Cgb_star = 1 - t_star ^ 2 / u_star ^ 2 := by
    unfold Cgb_star b_star g_star; field_simp [ha0, hu0]
  have hCbb : Cbb_star = 2 - 2 * t_star / u_star := by
    unfold Cbb_star b_star g_star; field_simp [ha0, hu0]; ring
  have ht3a_lo : 2 * t_star ^ 3 / a_star > 2 * (206060 / 1000000 : ℝ) ^ 3 / (13701 / 10000) := by
    rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by linarith only [ha1])]; norm_num; nlinarith only [htcu_lo, ha2]
  have ht3a_hi : 2 * t_star ^ 3 / a_star < 2 * (206061 / 1000000 : ℝ) ^ 3 / (13698 / 10000) := by
    rw [div_lt_div_iff₀ (by linarith only [ha1]) (by norm_num)]; norm_num; nlinarith only [htcu_hi, ha1]
  have ht2a_lo : 2 * t_star ^ 2 / a_star > 2 * (206060 / 1000000 : ℝ) ^ 2 / (13701 / 10000) := by
    rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by linarith only [ha1])]; norm_num; nlinarith only [htsq_lo, ha2]
  have ht2a_hi : 2 * t_star ^ 2 / a_star < 2 * (206061 / 1000000 : ℝ) ^ 2 / (13698 / 10000) := by
    rw [div_lt_div_iff₀ (by linarith only [ha1]) (by norm_num)]; norm_num; nlinarith only [htsq_hi, ha1]
  have hta_lo : 2 * t_star / a_star > 2 * (206060 / 1000000 : ℝ) / (13701 / 10000) := by
    rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by linarith only [ha1])]; norm_num; nlinarith only [ht1, ha2]
  have hta_hi : 2 * t_star / a_star < 2 * (206061 / 1000000 : ℝ) / (13698 / 10000) := by
    rw [div_lt_div_iff₀ (by linarith only [ha1]) (by norm_num)]; norm_num; nlinarith only [ht2, ha1]
  have htu3_lo : 2 * t_star ^ 3 / (3 * u_star ^ 3) > 2 * (206060 / 1000000 : ℝ) ^ 3 / (3 * (309016995 / 1000000000) ^ 3) := by
    rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by linarith only [hucu_lo])]; norm_num; nlinarith only [htcu_lo, hucu_hi]
  have htu3_hi : 2 * t_star ^ 3 / (3 * u_star ^ 3) < 2 * (206061 / 1000000 : ℝ) ^ 3 / (3 * (309016994 / 1000000000) ^ 3) := by
    rw [div_lt_div_iff₀ (by linarith only [hucu_lo]) (by norm_num)]; norm_num; nlinarith only [htcu_hi, hucu_lo]
  have htu2_lo : t_star ^ 2 / u_star ^ 2 > (206060 / 1000000 : ℝ) ^ 2 / (309016995 / 1000000000) ^ 2 := by
    rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by linarith only [husq_lo])]; norm_num; nlinarith only [htsq_lo, husq_hi]
  have htu2_hi : t_star ^ 2 / u_star ^ 2 < (206061 / 1000000 : ℝ) ^ 2 / (309016994 / 1000000000) ^ 2 := by
    rw [div_lt_div_iff₀ (by linarith only [husq_lo]) (by norm_num)]; norm_num; nlinarith only [htsq_hi, husq_lo]
  have htu_lo : 2 * t_star / u_star > 2 * (206060 / 1000000 : ℝ) / (309016995 / 1000000000) := by
    rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by linarith only [hu1])]; norm_num; nlinarith only [ht1, hu2]
  have htu_hi : 2 * t_star / u_star < 2 * (206061 / 1000000 : ℝ) / (309016994 / 1000000000) := by
    rw [div_lt_div_iff₀ (by linarith only [hu1]) (by norm_num)]; norm_num; nlinarith only [ht2, hu1]
  have hCg_b : (417 / 10000 : ℝ) < Cg_star ∧ Cg_star < 418 / 10000 := by
    rw [hCg]
    have hdiff_lo : (102955 / 1000000 : ℝ) < u_star - t_star := by linarith only [hu1, ht2]
    have hdiff_hi : u_star - t_star < 102957 / 1000000 := by linarith only [hu2, ht1]
    have hd2_lo : (102955 / 1000000 : ℝ) ^ 2 < (u_star - t_star) ^ 2 := by nlinarith only [hdiff_lo]
    have hd2_hi : (u_star - t_star) ^ 2 < (102957 / 1000000 : ℝ) ^ 2 := by nlinarith only [hdiff_lo, hdiff_hi]
    have hsum_lo : (824093 / 1000000 : ℝ) < t_star + 2 * u_star := by linarith only [ht1, hu1]
    have hsum_hi : t_star + 2 * u_star < 824095 / 1000000 := by linarith only [ht2, hu2]
    have hnum_lo : (13698 / 10000 : ℝ) * (824093 / 1000000) * (102955 / 1000000) ^ 2 <
        a_star * (t_star + 2 * u_star) * (u_star - t_star) ^ 2 := by
      have h1 : (13698 / 10000 : ℝ) * (824093 / 1000000) < a_star * (t_star + 2 * u_star) := by nlinarith only [ha1, hsum_lo]
      nlinarith only [h1, hd2_lo]
    have hnum_hi : a_star * (t_star + 2 * u_star) * (u_star - t_star) ^ 2 <
        (13701 / 10000 : ℝ) * (824095 / 1000000) * (102957 / 1000000) ^ 2 := by
      have h1 : a_star * (t_star + 2 * u_star) < (13701 / 10000 : ℝ) * (824095 / 1000000) := by nlinarith only [ha1, ha2, hsum_lo, hsum_hi]
      nlinarith only [h1, hd2_lo, hd2_hi]
    norm_num at hnum_lo hnum_hi
    constructor
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith only [husq_lo])]; nlinarith only [hnum_lo, husq_hi]
    · rw [div_lt_div_iff₀ (by linarith only [husq_lo]) (by norm_num)]; nlinarith only [hnum_hi, husq_lo]
  norm_num at ht3a_lo ht3a_hi ht2a_lo ht2a_hi hta_lo hta_hi htu3_lo htu3_hi htu2_lo htu2_hi htu_lo htu_hi
  refine ⟨⟨?_, ?_⟩, ⟨by linarith only [hDaa, htcu_hi, ht3a_hi], by linarith only [hDaa, htcu_lo, ht3a_lo]⟩,
    ⟨by linarith only [hDab, htsq_hi, ht2a_hi], by linarith only [hDab, htsq_lo, ht2a_lo]⟩,
    ⟨by linarith only [hDbb, ht2, hta_hi], by linarith only [hDbb, ht1, hta_lo]⟩,
    hCg_b, ⟨by linarith only [hCgg, htu3_hi], by linarith only [hCgg, htu3_lo]⟩,
    ⟨by linarith only [hCgb, htu2_hi], by linarith only [hCgb, htu2_lo]⟩,
    ⟨by linarith only [hCbb, htu_hi], by linarith only [hCbb, htu_lo]⟩⟩
  · rw [hDa]; nlinarith only [ha1, ha2, ht1, ht2, htcu_lo, htcu_hi]
  · rw [hDa]; nlinarith only [ha1, ha2, ht1, ht2, htcu_lo, htcu_hi]

/-- All 8 Sylvester leading principal minors of `H₀_red - (1/3)I`, `H₁ - (1/3)I`, and `H₂ - (1/3)I`
    are strictly positive, certifying `∇² L₁(W*, b*)|_{v_rot⊥} ≻ (1/3) I₁₄`. -/
theorem pentagon_hessian_sylvester_pos :
    let m01 := H_00 1 - 1 / 3
    let m02 := (H_00 1 - 1 / 3) * (H_22 - 1 / 3) - (H_02 1) ^ 2
    let a00 := H_00 u_star - 1 / 3; let a11 := H_11 u_star - 1 / 3; let a22 := H_22 - 1 / 3
    let a01 := H_01 s_star; let a02 := H_02 u_star; let a12 := H_12 s_star
    let d1_1 := a00
    let d2_1 := a00 * a11 - a01 ^ 2
    let d3_1 := a00 * (a11 * a22 - a12 ^ 2) - a01 * (a01 * a22 - a12 * a02) + a02 * (a01 * a12 - a11 * a02)
    let b00 := H_00 v_star - 1 / 3; let b11 := H_11 v_star - 1 / 3; let b22 := H_22 - 1 / 3
    let b01 := H_01 s2_star; let b02 := H_02 v_star; let b12 := H_12 s2_star
    let d1_2 := b00
    let d2_2 := b00 * b11 - b01 ^ 2
    let d3_2 := b00 * (b11 * b22 - b12 ^ 2) - b01 * (b01 * b22 - b12 * b02) + b02 * (b01 * b12 - b11 * b02)
    0 < m01 ∧ 0 < m02 ∧ 0 < d1_1 ∧ 0 < d2_1 ∧ 0 < d3_1 ∧ 0 < d1_2 ∧ 0 < d2_2 ∧ 0 < d3_2 := by
  have ⟨ha1, ha2⟩ := a_star_bounds
  have ⟨hr1, hr2⟩ := r_star_bounds
  have ⟨hu1, hu2⟩ := u_star_bounds
  have ⟨hs1, hs2⟩ := s_star_bounds
  have ⟨hs2_1, hs2_2⟩ := s2_star_bounds
  have hv1 : (-809017 / 1000000 : ℝ) < v_star := by unfold v_star; linarith
  have hv2 : v_star < -809016 / 1000000 := by unfold v_star; linarith
  obtain ⟨⟨hDa1, hDa2⟩, ⟨hDaa1, hDaa2⟩, ⟨hDab1, hDab2⟩, ⟨hDbb1, hDbb2⟩,
          ⟨hCg1, hCg2⟩, ⟨hCgg1, hCgg2⟩, ⟨hCgb1, hCgb2⟩, ⟨hCbb1, hCbb2⟩⟩ := hess_deriv_bounds
  have husq1 : (309016 / 1000000 : ℝ) ^ 2 < u_star ^ 2 := by nlinarith only [hu1]
  have husq2 : u_star ^ 2 < (309018 / 1000000 : ℝ) ^ 2 := by nlinarith only [hu1, hu2]
  have hssq1 : (951056 / 1000000 : ℝ) ^ 2 < s_star ^ 2 := by nlinarith only [hs1]
  have hssq2 : s_star ^ 2 < (951057 / 1000000 : ℝ) ^ 2 := by nlinarith only [hs1, hs2]
  have hH22 : (2619 / 1000 : ℝ) < H_22 ∧ H_22 < 2620 / 1000 := by unfold H_22; constructor <;> linarith only [hDbb1, hDbb2, hCbb1, hCbb2]
  -- Pre-bound common products cleanly so each block bound is fast!
  have hADaa : (8876 / 10000 : ℝ) < a_star * Daa_star ∧ a_star * Daa_star < 8880 / 10000 := by constructor <;> nlinarith only [ha1, ha2, hDaa1, hDaa2]
  have hCgU : (1288 / 100000 : ℝ) < Cg_star * u_star ∧ Cg_star * u_star < 1292 / 100000 := by constructor <;> nlinarith only [hCg1, hCg2, hu1, hu2]
  have hCggA : (6422 / 10000 : ℝ) < Cgg_star * a_star ∧ Cgg_star * a_star < 6426 / 10000 := by constructor <;> nlinarith only [hCgg1, hCgg2, ha1, ha2]
  have hCggAU2 : (613 / 10000 : ℝ) < Cgg_star * a_star * u_star ^ 2 ∧ Cgg_star * a_star * u_star ^ 2 < 614 / 10000 := by
    constructor <;> nlinarith only [hCggA.1, hCggA.2, husq1, husq2]
  have hCggAS2 : (5808 / 10000 : ℝ) < Cgg_star * a_star * s_star ^ 2 ∧ Cgg_star * a_star * s_star ^ 2 < 5813 / 10000 := by
    constructor <;> nlinarith only [hCggA.1, hCggA.2, hssq1, hssq2]
  have hRDab : (10480 / 10000 : ℝ) < r_star * Dab_star ∧ r_star * Dab_star < 10484 / 10000 := by constructor <;> nlinarith only [hr1, hr2, hDab1, hDab2]
  have hCgbR : (6498 / 10000 : ℝ) < Cgb_star * r_star ∧ Cgb_star * r_star < 6502 / 10000 := by constructor <;> nlinarith only [hCgb1, hCgb2, hr1, hr2]
  have hCgbRU : (2007 / 10000 : ℝ) < Cgb_star * r_star * u_star ∧ Cgb_star * r_star * u_star < 2010 / 10000 := by
    constructor <;> nlinarith only [hCgbR.1, hCgbR.2, hu1, hu2]
  have hCgbRS : (6179 / 10000 : ℝ) < Cgb_star * r_star * s_star ∧ Cgb_star * r_star * s_star < 6184 / 10000 := by
    constructor <;> nlinarith only [hCgbR.1, hCgbR.2, hs1, hs2]
  have hH01_fac : (912 / 1000 : ℝ) < 4 * Cg_star * s_star + 4 * Cgg_star * a_star * u_star * s_star ∧
      4 * Cg_star * s_star + 4 * Cgg_star * a_star * u_star * s_star < 915 / 1000 := by
    have h1 : (396 / 10000 : ℝ) < Cg_star * s_star := by nlinarith only [hCg1, hs1]
    have h2 : Cg_star * s_star < 398 / 10000 := by nlinarith only [hCg1, hCg2, hs1, hs2]
    have h3 : (1984 / 10000 : ℝ) < Cgg_star * a_star * u_star := by nlinarith only [hCggA.1, hu1]
    have h4 : Cgg_star * a_star * u_star < 1986 / 10000 := by nlinarith only [hCggA.1, hCggA.2, hu1, hu2]
    have h5 : (1886 / 10000 : ℝ) < Cgg_star * a_star * u_star * s_star := by nlinarith only [h3, hs1]
    have h6 : Cgg_star * a_star * u_star * s_star < 1889 / 10000 := by nlinarith only [h3, h4, hs1, hs2]
    constructor <;> linarith only [h1, h2, h5, h6]
  -- Block 0 bounds
  have h0_00 : (4040 / 1000 : ℝ) < H_00 1 ∧ H_00 1 < 4045 / 1000 := by
    unfold H_00; constructor <;> linarith only [hDa1, hDa2, hADaa.1, hADaa.2, hCgU.1, hCgU.2, hCggAU2.1, hCggAU2.2]
  have h0_02 : (2898 / 1000 : ℝ) < H_02 1 ∧ H_02 1 < 2902 / 1000 := by
    unfold H_02; constructor <;> linarith only [hRDab.1, hRDab.2, hCgbRU.1, hCgbRU.2]
  -- Block 1 bounds
  have h1_00 : (3834 / 1000 : ℝ) < H_00 u_star ∧ H_00 u_star < 3840 / 1000 := by
    unfold H_00; constructor <;> nlinarith only [hDa1, hDa2, hADaa.1, hADaa.2, hCgU.1, hCgU.2, hCggAU2.1, hCggAU2.2, hu1, hu2]
  have h1_11 : (1568 / 1000 : ℝ) < H_11 u_star ∧ H_11 u_star < 1573 / 1000 := by
    unfold H_11; constructor <;> nlinarith only [hDa1, hDa2, hCgU.1, hCgU.2, hCggAS2.1, hCggAS2.2, hu1, hu2]
  have h1_01 : (867 / 1000 : ℝ) < H_01 s_star ∧ H_01 s_star < 871 / 1000 := by
    have heq : H_01 s_star = (4 * Cg_star * s_star + 4 * Cgg_star * a_star * u_star * s_star) * s_star := by unfold H_01; ring
    rw [heq]; constructor <;> nlinarith only [hH01_fac.1, hH01_fac.2, hs1, hs2]
  have h1_02 : (2621 / 1000 : ℝ) < H_02 u_star ∧ H_02 u_star < 2624 / 1000 := by
    unfold H_02; constructor <;> nlinarith only [hRDab.1, hRDab.2, hCgbRU.1, hCgbRU.2, hu1, hu2]
  have h1_12 : (1175 / 1000 : ℝ) < H_12 s_star ∧ H_12 s_star < 1177 / 1000 := by
    have heq : H_12 s_star = 2 * (Cgb_star * r_star * s_star) * s_star := by unfold H_12; ring
    rw [heq]; constructor <;> nlinarith only [hCgbRS.1, hCgbRS.2, hs1, hs2]
  -- Block 2 bounds
  have h2_00 : (3502 / 1000 : ℝ) < H_00 v_star ∧ H_00 v_star < 3507 / 1000 := by
    unfold H_00; constructor <;> nlinarith only [hDa1, hDa2, hADaa.1, hADaa.2, hCgU.1, hCgU.2, hCggAU2.1, hCggAU2.2, hv1, hv2]
  have h2_11 : (4108 / 1000 : ℝ) < H_11 v_star ∧ H_11 v_star < 4114 / 1000 := by
    unfold H_11; constructor <;> nlinarith only [hDa1, hDa2, hCgU.1, hCgU.2, hCggAS2.1, hCggAS2.2, hv1, hv2]
  have h2_01 : (535 / 1000 : ℝ) < H_01 s2_star ∧ H_01 s2_star < 539 / 1000 := by
    have heq : H_01 s2_star = (4 * Cg_star * s_star + 4 * Cgg_star * a_star * u_star * s_star) * s2_star := by unfold H_01; ring
    rw [heq]; constructor <;> nlinarith only [hH01_fac.1, hH01_fac.2, hs2_1, hs2_2]
  have h2_02 : (2172 / 1000 : ℝ) < H_02 v_star ∧ H_02 v_star < 2175 / 1000 := by
    unfold H_02; constructor <;> nlinarith only [hRDab.1, hRDab.2, hCgbRU.1, hCgbRU.2, hv1, hv2]
  have h2_12 : (726 / 1000 : ℝ) < H_12 s2_star ∧ H_12 s2_star < 728 / 1000 := by
    have heq : H_12 s2_star = 2 * (Cgb_star * r_star * s_star) * s2_star := by unfold H_12; ring
    rw [heq]; constructor <;> nlinarith only [hCgbRS.1, hCgbRS.2, hs2_1, hs2_2]
  -- Certify all 8 Sylvester minors!
  dsimp only
  refine ⟨by linarith only [h0_00.1], by nlinarith only [h0_00.1, hH22.1, h0_02.1, h0_02.2],
    by linarith only [h1_00.1], by nlinarith only [h1_00.1, h1_11.1, h1_01.1, h1_01.2], ?_,
    by linarith only [h2_00.1], by nlinarith only [h2_00.1, h2_11.1, h2_01.1, h2_01.2], ?_⟩
  · -- d3 of H1 - (1/3)I
    have hA : (1435 / 1000 : ℝ) < (H_11 u_star - 1 / 3) * (H_22 - 1 / 3) - (H_12 s_star) ^ 2 := by
      nlinarith only [h1_11.1, hH22.1, h1_12.1, h1_12.2]
    have hB : (H_01 s_star) * ((H_01 s_star) * (H_22 - 1 / 3) - (H_12 s_star) * (H_02 u_star)) < -940 / 1000 := by
      have hsub : (H_01 s_star) * (H_22 - 1 / 3) - (H_12 s_star) * (H_02 u_star) < -1085 / 1000 := by
        nlinarith only [h1_01.1, h1_01.2, hH22.1, hH22.2, h1_12.1, h1_02.1]
      nlinarith only [h1_01.1, hsub]
    have hC : (-5870 / 1000 : ℝ) < (H_02 u_star) * ((H_01 s_star) * (H_12 s_star) - (H_11 u_star - 1 / 3) * (H_02 u_star)) := by
      have hsub : (-2236 / 1000 : ℝ) < (H_01 s_star) * (H_12 s_star) - (H_11 u_star - 1 / 3) * (H_02 u_star) := by
        nlinarith only [h1_01.1, h1_12.1, h1_11.1, h1_11.2, h1_02.1, h1_02.2]
      nlinarith only [h1_02.1, h1_02.2, hsub]
    nlinarith only [h1_00.1, hA, hB, hC]
  · -- d3 of H2 - (1/3)I
    have hA : (8090 / 1000 : ℝ) < (H_11 v_star - 1 / 3) * (H_22 - 1 / 3) - (H_12 s2_star) ^ 2 := by
      nlinarith only [h2_11.1, hH22.1, h2_12.1, h2_12.2]
    have hB : (H_01 s2_star) * ((H_01 s2_star) * (H_22 - 1 / 3) - (H_12 s2_star) * (H_02 v_star)) < -180 / 1000 := by
      have hsub : (H_01 s2_star) * (H_22 - 1 / 3) - (H_12 s2_star) * (H_02 v_star) < -340 / 1000 := by
        nlinarith only [h2_01.1, h2_01.2, hH22.1, hH22.2, h2_12.1, h2_02.1]
      nlinarith only [h2_01.1, hsub]
    have hC : (-17100 / 1000 : ℝ) < (H_02 v_star) * ((H_01 s2_star) * (H_12 s2_star) - (H_11 v_star - 1 / 3) * (H_02 v_star)) := by
      have hsub : (-7860 / 1000 : ℝ) < (H_01 s2_star) * (H_12 s2_star) - (H_11 v_star - 1 / 3) * (H_02 v_star) := by
        nlinarith only [h2_01.1, h2_12.1, h2_11.1, h2_11.2, h2_02.1, h2_02.2]
      nlinarith only [h2_02.1, h2_02.2, hsub]
    nlinarith only [h2_00.1, hA, hB, hC]

end PentagonHessianPositivity

end MaisO40
