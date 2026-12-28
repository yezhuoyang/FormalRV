import FormalRV.Compile.Index.IndexNormalization

/-!
# Conservative inequality checker for natural-index sums

This module defines `check`, a conservative inequality checker for natural sums of `IdxExpr`: after
normalization, matching symbolic terms of the left side are consumed from the right side with their
multiplicities (`consume`, `consumeAll`); subtraction, table lookups and powers remain opaque.
`check_sound` proves that an accepted pair satisfies `a.eval ≤ b.eval` under every environment,
which handles repeated recursive resource summaries without assuming their values.
-/

namespace FormalRV.Compile.IndexSumBounds
open FormalRV.QEC.Parametric (IdxExpr)
open IndexNormalization

def consume (e : IdxExpr) (k : Nat) : List (IdxExpr × Nat) → Option (List (IdxExpr × Nat))
  | [] => none
  | (a, n) :: rest =>
      if e = a then
        if k ≤ n then some ((a, n - k) :: rest) else none
      else ((a, n) :: ·) <$> consume e k rest

theorem consume_sound (accepted : consume e k xs = some ys)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    weighted env arrays xs = e.eval env arrays * k + weighted env arrays ys := by
  induction xs generalizing ys with
  | nil => simp [consume] at accepted
  | cons x xs ih =>
    rcases x with ⟨a, n⟩
    by_cases same : e = a
    · subst a
      by_cases enough : k ≤ n
      · simp [consume, enough] at accepted
        subst ys
        simp only [weighted, Nat.mul_sub_left_distrib]
        have bound := Nat.mul_le_mul_left (e.eval env arrays) enough
        omega
      · simp [consume, enough] at accepted
    · simp only [consume, ite_eq_right same] at accepted
      cases found : consume e k xs with
      | none => simp [found] at accepted
      | some rest =>
        simp [found] at accepted
        subst ys
        simp only [weighted, ih found]
        omega

def consumeAll : List (IdxExpr × Nat) → List (IdxExpr × Nat) → Option (List (IdxExpr × Nat))
  | [], ys => some ys
  | (e, k) :: xs, ys => do consumeAll xs (← consume e k ys)

theorem consumeAll_sound (accepted : consumeAll xs ys = some rest)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    weighted env arrays xs ≤ weighted env arrays ys := by
  induction xs generalizing ys with
  | nil => simp [weighted]
  | cons x xs ih =>
    rcases x with ⟨e, k⟩
    cases found : consume e k ys with
    | none => simp [consumeAll, found] at accepted
    | some remaining =>
      have tail : consumeAll xs remaining = some rest := by
        simpa [consumeAll, found] using accepted
      have head := consume_sound found env arrays
      have bound := ih tail
      simp only [weighted]
      omega

def check (a b : IdxExpr) : Bool :=
  let left := collect (terms a) [] 0
  let right := collect (terms b) [] 0
  left.2 ≤ right.2 && (consumeAll left.1 right.1).isSome

theorem check_sound (accepted : check a b = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) :
    a.eval env arrays ≤ b.eval env arrays := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨rest, found⟩ := Option.isSome_iff_exists.mp accepted.2
  have bound := consumeAll_sound found env arrays
  have left := collect_correct (terms a) [] 0 env arrays
  have right := collect_correct (terms b) [] 0 env arrays
  simp only [weighted, Nat.zero_add, terms_correct] at left right
  omega

#verify_clean consume_sound
#verify_clean consumeAll_sound
#verify_clean check_sound
end FormalRV.Compile.IndexSumBounds
