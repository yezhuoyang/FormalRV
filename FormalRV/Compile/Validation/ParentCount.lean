import FormalRV.Compile.Validation.TranslationValidation
import Mathlib.Data.Finset.Card

/-!
# Distinct-parent arithmetic for merged measurements

This module verifies the distinct-parent arithmetic used by R1: each operand contributes one exactly when
no earlier operand has the same family and block (`key`, `equalIndex`, `first`, `count`, with
`equalIndex_eval`, `first_eval` and `count_eval`). Logical indices and Pauli axes do not distinguish
parents. Expressions are shown before the OCaml arithmetic simplifier; every valuation is covered.
`exact_count` and `count_bound` relate the count to the number of distinct parents.
-/

namespace FormalRV.Compile.ParentCount

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation

def key (env : Environment) (f : LFactor) : String × Nat := (f.lfam, env.eval f.patch)

def equalIndex (a b : IdxExpr) : IdxExpr :=
  .sub (.lit 1) (.add (.sub a b) (.sub b a))

theorem equalIndex_eval (env : Environment) (a b : IdxExpr) :
    env.eval (equalIndex a b) = if env.eval a = env.eval b then 1 else 0 := by
  change 1 - ((env.eval a - env.eval b) + (env.eval b - env.eval a)) = _
  split <;> omega

def first (f : LFactor) : List LFactor → IdxExpr
  | [] => .lit 1
  | g :: seen => if f.lfam = g.lfam then
      .mul (first f seen) (.sub (.lit 1) (equalIndex f.patch g.patch))
    else first f seen

theorem first_eval (env : Environment) (f : LFactor) (seen : List LFactor) :
    env.eval (first f seen) = if key env f ∈ seen.map (key env) then 0 else 1 := by
  induction seen with
  | nil => simp [first, Environment.eval, nexpr_eval]
  | cons g seen ih =>
      by_cases family : f.lfam = g.lfam
      · by_cases block : env.eval f.patch = env.eval g.patch
        · rw [first, ite_eq_left family]
          change env.eval (first f seen) * (1 - env.eval (equalIndex f.patch g.patch)) = _
          rw [equalIndex_eval, ite_eq_left block]
          have same : key env f = key env g := Prod.ext family block
          simp [same]
        · have distinct : key env f ≠ key env g := by simpa [key, family] using! block
          change env.eval (if f.lfam = g.lfam then _ else _) = _
          rw [ite_eq_left family]
          change env.eval (first f seen) * (1 - env.eval (equalIndex f.patch g.patch)) = _
          rw [ih, equalIndex_eval, ite_eq_right block]
          simp [distinct]
      · have distinct : key env f ≠ key env g := by
          intro h
          exact family (congrArg Prod.fst h)
        simp [first, family, ih, distinct]

def count (seen : List LFactor) : List LFactor → IdxExpr
  | [] => .lit 0
  | f :: rest => .add (first f seen) (count (f :: seen) rest)

theorem count_eval (env : Environment) (seen target : List LFactor) :
    env.eval (count seen target) + (seen.map (key env)).toFinset.card =
      ((target ++ seen).map (key env)).toFinset.card := by
  induction target generalizing seen with
  | nil => simp [count, Environment.eval, nexpr_eval]
  | cons f rest ih =>
      have h := ih (f :: seen)
      change env.eval (first f seen) + env.eval (count (f :: seen) rest) + _ = _
      rw [first_eval]
      have reorder : ((rest ++ f :: seen).map (key env)).toFinset =
          (((f :: rest) ++ seen).map (key env)).toFinset := by
        ext x
        simp only [List.map_append, List.map_cons, List.toFinset_append,
          List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        tauto
      rw [reorder] at h
      by_cases member : key env f ∈ seen.map (key env)
      · simpa [member] using! h
      · have absentSet : key env f ∉ (seen.map (key env)).toFinset := by
          simpa only [List.mem_toFinset] using! member
        simp only [List.map_cons, List.toFinset_cons,
          Finset.card_insert_of_notMem absentSet] at h
        simpa [member, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using! h

theorem dedup_loop_card {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (xs acc : List α) (nodup : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) xs acc).length =
      (xs.toFinset ∪ acc.toFinset).card := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDupsBy.loop, List.toFinset_card_of_nodup nodup]
  | cons x xs ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · next h =>
        have member : x ∈ acc := by simpa using! h
        rw [ih acc nodup]
        simp [List.toFinset_cons, Finset.insert_union, member]
      · next h =>
        have absent : x ∉ acc := by
          intro hx
          have yes : (acc.any fun x2 ↦ x == x2) = true :=
            List.any_eq_true.mpr ⟨x, hx, by simp⟩
          rw [h] at yes
          cases yes
        rw [ih (x :: acc) (List.nodup_cons.mpr ⟨absent, nodup⟩)]
        simp [List.toFinset_cons, Finset.insert_union, Finset.union_insert]

theorem exact_count (env : Environment) (target : LTarget) :
    env.eval (count [] target) = (parents env target).length := by
  have h := count_eval env [] target
  have dedup := dedup_loop_card (target.map (key env)) [] (by simp)
  simpa [parents, key, List.eraseDups, List.eraseDupsBy] using! h.trans (by simpa using! dedup.symm)

theorem count_bound (env : Environment) (target : LTarget) :
    env.eval (count [] target) ≤ target.length := by
  have h := count_eval env [] target
  have bound : (target.map (key env)).toFinset.card ≤ (target.map (key env)).length :=
    List.toFinset_card_le _
  calc
    env.eval (count [] target) = (target.map (key env)).toFinset.card := by simpa using! h
    _ ≤ target.length := by simpa using! bound

#verify_clean equalIndex_eval
#verify_clean first_eval
#verify_clean count_eval
#verify_clean dedup_loop_card
#verify_clean exact_count
#verify_clean count_bound

end FormalRV.Compile.ParentCount
