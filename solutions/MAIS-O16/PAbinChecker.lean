import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# The PA comparison certificate for the chosen expansion function

The derivation uses equality reflexivity, K, MP and generalization. This
small checker covers that fragment of the Hilbert grammar. The independent
proof-term verifier and the uniform expansion proof are in ExpansionAndPBL.
-/
namespace PAComparison

inductive Term where
  | zero | var (i : ℕ) | succ (x : Term) | add (x y : Term) | mul (x y : Term)
  deriving DecidableEq

inductive Formula where
  | eq (x y : Term) | neg (a : Formula) | imp (a b : Formula) | all (i : ℕ) (a : Formula)
  deriving DecidableEq

open Formula

def two := Term.succ (.succ .zero)
def t := Term.add (.mul two (.var 0)) two

/-- `a ≤ b` abbreviates `a = b ∨ ∃ z, a + S z = b`, with `z` fresh.
Use `X ∨ Y = (¬ Y → X)` and `∃ z, P = ¬ ∀ z, ¬ P`. -/
def extra (a b : Term) : Formula := .neg (.all 1 (.neg (.eq (.add a (.succ (.var 1))) b)))
def le (a b : Term) : Formula := .imp (.neg (extra a b)) (.eq a b)
def goal : Formula := .all 0 (le t t)

inductive Record where
  | axiomLine (a : Formula)
  | mp (i j : ℕ) (a : Formula)
  | gen (i v : ℕ) (a : Formula)

def Record.result : Record → Formula
  | .axiomLine a | .mp _ _ a | .gen _ _ a => a

/-- A recognizer of two axiom schemata. -/
def isAx : Formula → Bool
  | .eq a b => decide (a = b)
  | .imp a (.imp _ c) => decide (a = c)
  | _ => false

def valid (ctx : List Formula) : Record → Bool
  | .axiomLine a => isAx a
  | .mp i j a => match ctx[i]? with
      | some f => decide (ctx[j]? = some (.imp f a))
      | none => false
  | .gen i v (.all u a) => decide (u = v ∧ ctx[i]? = some a)
  | .gen _ _ _ => false

def verify (ctx : List Formula) : List Record → Option Formula
  | [] => ctx.getLast?
  | r :: rs => if valid ctx r then verify (ctx ++ [r.result]) rs else none

def certificate : List Record :=
  [.axiomLine (.eq t t), .axiomLine (.imp (.eq t t) (le t t)),
   .mp 0 1 (le t t), .gen 2 0 goal]

theorem comparison_checked : verify [] certificate = some goal := by decide

/-- Semantic interpretation of the actual numeral and term in the file. -/
def Term.eval (ρ : ℕ → ℕ) : Term → ℕ
  | .zero => 0
  | .var i => ρ i
  | .succ a => a.eval ρ + 1
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

def holds (ρ : ℕ → ℕ) : Formula → Prop
  | .eq a b => a.eval ρ = b.eval ρ
  | .neg a => ¬holds ρ a
  | .imp a b => holds ρ a → holds ρ b
  | .all i a => ∀ v, holds (Function.update ρ i v) a

theorem term_denotes (ρ : ℕ → ℕ) : t.eval ρ = 2 * ρ 0 + 2 := by rfl

theorem comparison_graph (ρ : ℕ → ℕ) (b : Term) (h : ∀ n, b.eval (Function.update ρ 1 n) = b.eval ρ) :
    holds ρ (le t b) ↔ 2 * ρ 0 + 2 ≤ b.eval ρ := by
  simp only [le, extra, holds, Term.eval, term_denotes, h, Function.update_self,
    Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
  constructor
  · intro hle
    by_contra! hgt
    have he := hle (by intro hf; apply hf; intro n; omega)
    omega
  · intro he f
    by_contra ne
    apply f
    intro hn
    exact hn (b.eval ρ - (2 * ρ 0 + 2) - 1) (by omega)

/-- Physical spelling for the indices 0, 1, 2 used in this file. -/
def bin (i : ℕ) : List Char :=
  if _h : i = 0 then ['.'] else
    let a := bin (i / 2)
    a.dropLast ++ [if i % 2 = 0 then '0' else '1', '.']
termination_by i
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by omega)

def par (c : Char) (l : List Char) : List Char := ['(',c,' '] ++ l ++ [')']
def name (i : ℕ) := 'v' :: bin i

def Term.text : Term → List Char
  | .zero => ['0']
  | .var i => name i
  | .succ x => par 'S' x.text
  | .add x y => par '+' (x.text ++ [' '] ++ y.text)
  | .mul x y => par '*' (x.text ++ [' '] ++ y.text)

def Formula.text : Formula → List Char
  | .eq x y => par '=' (x.text ++ [' '] ++ y.text)
  | .neg a => par '~' a.text
  | .imp a b => par '>' (a.text ++ [' '] ++ b.text)
  | .all i a => par '@' (name i ++ [' '] ++ a.text)

def Record.text (r : Record) : List Char :=
  let tag := match r with
    | .axiomLine _ => ['a','x','i','o','m']
    | .mp i j _ => ['m','p',' '] ++ bin i ++ [' '] ++ bin j
    | .gen i v _ => ['g','e','n',' '] ++ bin i ++ [' '] ++ name v
  tag ++ [' '] ++ r.result.text ++ ['\n']

def fileSize := 4 + 8 * ((certificate.flatMap Record.text).length + goal.text.length)

theorem file_size : fileSize = 6820 := by
  have h0 : bin 0 = ['.'] := by rw [bin]; simp
  have h1 : bin 1 = ['1','.'] := by rw [bin]; simp [h0]
  have h2 : bin 2 = ['1','0','.'] := by rw [bin]; simp [h1]
  simp only [fileSize, certificate, List.flatMap_cons, List.flatMap_nil, Record.text,
    List.length_append, Record.result, goal, le, extra, Formula.text, t, two, Term.text,
    par, name, h0, h1, h2]
  rfl

end PAComparison
#print axioms PAComparison.comparison_checked
#print axioms PAComparison.term_denotes
#print axioms PAComparison.comparison_graph
#print axioms PAComparison.file_size
