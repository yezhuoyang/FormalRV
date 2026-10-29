import FormalRV.QParamQEC.Syntax
import FormalRV.Verifier.ProofGate

/-!
# Normalization of natural-index sums

This module normalizes natural-index sums of `IdxExpr`: `normalize` splits a sum into its `terms`, collects
the coefficients of equal symbolic terms in first-occurrence order (`collect`), and rebuilds the sum with one
trailing literal (`rebuild`, `assemble`). Subtraction nodes remain intact. `normalize_correct` proves that the
normalized expression evaluates to the same value under every environment and array table; `sum_correct` does
the same for the normalizing addition `sum`.
-/

namespace FormalRV.Compile.IndexNormalization

open FormalRV.QEC.Parametric (IdxExpr)

def terms : IdxExpr → List IdxExpr
  | .add a b => terms a ++ terms b
  | e => [e]

def values (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) (xs : List IdxExpr) : Nat :=
  (xs.map fun e ↦ e.eval env arrays).sum

theorem values_append (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) (xs ys) :
    values env arrays (xs ++ ys) = values env arrays xs + values env arrays ys := by
  simp [values]

theorem terms_correct (e : IdxExpr) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    values env arrays (terms e) = e.eval env arrays := by
  induction e <;> simp_all [terms, values_append, values, nexpr_eval]

def insert (e : IdxExpr) (k : Nat) : List (IdxExpr × Nat) → List (IdxExpr × Nat)
  | [] => [(e, k)]
  | (a, c) :: rest => if e = a then (a, c + k) :: rest else (a, c) :: insert e k rest

def weighted (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) : List (IdxExpr × Nat) → Nat
  | [] => 0
  | (e, k) :: rest => e.eval env arrays * k + weighted env arrays rest

theorem insert_correct (e : IdxExpr) (k : Nat) (xs) (env : String → Nat)
    (arrays : FormalRV.Symbolic.ArrEnv) :
    weighted env arrays (insert e k xs) = weighted env arrays xs + e.eval env arrays * k := by
  induction xs with
  | nil => simp [insert, weighted]
  | cons x xs ih =>
    rcases x with ⟨a, c⟩
    simp only [insert]
    split <;> simp_all [weighted, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def collect : List IdxExpr → List (IdxExpr × Nat) → Nat → List (IdxExpr × Nat) × Nat
  | [], xs, n => (xs, n)
  | e :: rest, xs, n => match e with
    | .lit k => collect rest xs (n + k)
    | .mul a (.lit k) => collect rest (insert a k xs) n
    | .mul (.lit k) a => collect rest (insert a k xs) n
    | a => collect rest (insert a 1 xs) n

theorem collect_correct (es xs n) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    weighted env arrays (collect es xs n).1 + (collect es xs n).2 =
      weighted env arrays xs + n + values env arrays es := by
  induction es generalizing xs n with
  | nil => simp [collect, values]
  | cons e es ih =>
    simp only [collect]
    split <;> rw [ih] <;>
      simp [insert_correct, values, nexpr_eval, Nat.mul_comm, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc]

def rebuild : List (IdxExpr × Nat) → List IdxExpr
  | [] => []
  | (a, k) :: rest =>
    if k = 0 then rebuild rest
    else if k = 1 then a :: rebuild rest else .mul a (.lit k) :: rebuild rest

theorem rebuild_correct (xs) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    values env arrays (rebuild xs) = weighted env arrays xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a, k⟩
    simp only [rebuild]
    split <;> simp_all [values, weighted, nexpr_eval]
    split <;> simp_all [values, weighted, nexpr_eval]

def assemble (xs : List IdxExpr) (n : Nat) : IdxExpr :=
  match xs with
  | [] => .lit n
  | a :: rest =>
    let body := rest.foldl IdxExpr.add a
    if n = 0 then body else .add body (.lit n)

theorem fold_correct (xs) (e : IdxExpr) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    (xs.foldl IdxExpr.add e).eval env arrays = e.eval env arrays + values env arrays xs := by
  induction xs generalizing e with
  | nil => simp [values]
  | cons a xs ih => simp [List.foldl, ih, nexpr_eval, values, Nat.add_assoc]

theorem assemble_correct (xs n) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    (assemble xs n).eval env arrays = values env arrays xs + n := by
  cases xs with
  | nil => simp [assemble, values, nexpr_eval]
  | cons a xs =>
    simp only [assemble]
    split <;> simp_all [fold_correct, nexpr_eval, values]

def sum (a b : IdxExpr) : IdxExpr :=
  let result := collect (terms a ++ terms b) [] 0
  assemble (rebuild result.1) result.2

theorem sum_correct (a b : IdxExpr) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    (sum a b).eval env arrays = a.eval env arrays + b.eval env arrays := by
  simp only [sum, assemble_correct, rebuild_correct, collect_correct, weighted,
    Nat.zero_add, values_append, terms_correct]

def normalize : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var x => .var x
  | .add a b => sum (normalize a) (normalize b)
  | .sub a b => .sub (normalize a) (normalize b)
  | .mul a b => .mul (normalize a) (normalize b)
  | .pow a b => .pow (normalize a) (normalize b)
  | .div a b => .div (normalize a) (normalize b)
  | .mod a b => .mod (normalize a) (normalize b)
  | .arr x a => .arr x (normalize a)
  | .tableMax x a => .tableMax x (normalize a)
  -- the one carrier's two other constructors (a `.qec` index never writes them): rebuilt with
  -- their sub-expressions normalised, like a table read
  | .ifLt x y a b => .ifLt (normalize x) (normalize y) (normalize a) (normalize b)
  | .recBand lo hi st => .recBand (normalize lo) (normalize hi) (normalize st)

theorem normalize_correct (e : IdxExpr) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    (normalize e).eval env arrays = e.eval env arrays := by
  induction e <;> simp_all [normalize, sum_correct, nexpr_eval]

#verify_clean terms_correct
#verify_clean insert_correct
#verify_clean collect_correct
#verify_clean rebuild_correct
#verify_clean fold_correct
#verify_clean assemble_correct
#verify_clean sum_correct
#verify_clean normalize_correct

end FormalRV.Compile.IndexNormalization
