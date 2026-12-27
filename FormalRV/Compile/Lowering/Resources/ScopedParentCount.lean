import FormalRV.Compile.Validation.ParentCount

/-!
# Scoped parent counting before logical relocation

This module counts R1 parents before logical allocation scopes are relocated: `count` keys a parent by its
`Origin` and index (`origin`, `key`), with `count_eval`, `exact_count` and `count_bound`. Equal temporary
indices in distinct logical scopes are different parents (`scopes_distinct`), where the unscoped counter sees
one (`temporary_alias`). The unscoped counter remains the semantics of final addressed QEC factors, so scope
separation must be justified when relocating a body; `relocated_pair` shows that a fresh allocation band makes
the scoped distinction true there.
-/

namespace FormalRV.Compile.ScopedParentCount

open FormalRV.QParamQEC.Syntax (LFactor LTarget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ParentCount (equalIndex equalIndex_eval)

abbrev Origin := String × Nat

def origin (f : LFactor) : Origin :=
  (f.lfam, if f.lfam = "LogicalAncilla" then f.boundDepth else 0)

def key (env : Environment) (f : LFactor) : Origin × Nat := (origin f, env.eval f.patch)

theorem origin_eq (f g : LFactor) : origin f = origin g ↔
    f.lfam = g.lfam ∧ (f.lfam = "LogicalAncilla" → f.boundDepth = g.boundDepth) := by
  by_cases family : f.lfam = g.lfam
  · by_cases logical : g.lfam = "LogicalAncilla" <;> simp [origin, family, logical]
  · simp [origin, family]

def first (f : LFactor) : List LFactor → IdxExpr
  | [] => .lit 1
  | g :: seen => if origin f = origin g then
      .mul (first f seen) (.sub (.lit 1) (equalIndex f.patch g.patch))
    else first f seen

theorem first_eval (env : Environment) (f : LFactor) (seen : List LFactor) :
    env.eval (first f seen) = if key env f ∈ seen.map (key env) then 0 else 1 := by
  induction seen with
  | nil => simp [first, Environment.eval, nexpr_eval]
  | cons g seen ih =>
      by_cases family : origin f = origin g
      · by_cases block : env.eval f.patch = env.eval g.patch
        · rw [first, ite_eq_left family]
          change env.eval (first f seen) * (1 - env.eval (equalIndex f.patch g.patch)) = _
          rw [equalIndex_eval, ite_eq_left block]
          have same : key env f = key env g := Prod.ext family block
          simp [same]
        · have distinct : key env f ≠ key env g := by simpa [key, family] using! block
          change env.eval (if origin f = origin g then _ else _) = _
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

theorem exact_count (env : Environment) (target : LTarget) :
    env.eval (count [] target) = (target.map (key env)).toFinset.card := by
  simpa using! count_eval env [] target

theorem count_bound (env : Environment) (target : LTarget) :
    env.eval (count [] target) ≤ target.length := by
  rw [exact_count]
  exact (List.toFinset_card_le _).trans (by simp)

def logical (depth : Nat) (patch : IdxExpr) : LFactor :=
  ⟨"LogicalAncilla", patch, .lit 0, .z, depth⟩

theorem scopes_distinct (env : Environment) (a b : IdxExpr) (first second : Nat)
    (different : first ≠ second) :
    env.eval (count [] [logical first a, logical second b]) = 2 := by
  have different : origin (logical second b) ≠ origin (logical first a) := by
    simp [origin, logical, Ne.symm different]
  simp [count, ScopedParentCount.first, different, Environment.eval, nexpr_eval]

theorem temporary_alias :
    ({} : Environment).eval (ParentCount.count [] [logical 0 (.lit 0), logical 1 (.lit 0)]) = 1 ∧
    ({} : Environment).eval (count [] [logical 0 (.lit 0), logical 1 (.lit 0)]) = 2 := by
  decide +kernel

/-- A fresh allocation band makes the scoped distinction true in final addressed QEC. -/
theorem relocated_pair (env : Environment) (base old fresh : Nat) (reserved : old < base) :
    env.eval (ParentCount.count []
      [logical 0 (.lit old), logical 1 (.lit (base + fresh))]) = 2 := by
  simp [ParentCount.count, ParentCount.first, logical, ParentCount.equalIndex,
    Environment.eval, nexpr_eval]
  omega

#verify_clean origin_eq
#verify_clean first_eval
#verify_clean count_eval
#verify_clean exact_count
#verify_clean count_bound
#verify_clean scopes_distinct
#verify_clean temporary_alias
#verify_clean relocated_pair

end FormalRV.Compile.ScopedParentCount
