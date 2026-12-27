import FormalRV.Compile.Lowering.Calls.RecordFamilySubstitution
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordBinderContext

/-!
# Capture-checked substitution in recursive record summaries

This module defines capture-checked substitution through a complete recursive record summary: `checked` tests
for capture and `substitute` applies the substitution. Loop bounds use the outer substitution, and loop bodies
drop shadowed keys. Every represented write and its position in the history is preserved, including optional
writes and nested retained families (`scalar`, `represents`, `execution`).
-/

namespace FormalRV.Compile.RecursiveRecordSubstitution

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Represents)

def checked (args : List (String × IdxExpr)) : Summary → Bool
  | .empty => true
  | .barrier _ => true
  | .leaf (.scalar _) => true
  | .leaf (.loop family) => CallBinderSubstitution.free family.binder args
  | .seq a b => checked args a && checked args b
  | .range binder _ _ body => CallBinderSubstitution.free binder args &&
      checked (CallBinderSubstitution.under binder args) body
  | .optional body => checked args body
  | .shift _ body => checked args body

def substitute (args : List (String × IdxExpr)) : Summary → Summary
  | .empty => .empty
  | .barrier registers => .barrier registers
  | .leaf (.scalar row) => .leaf (.scalar (RecordFamilySubstitution.record args row))
  | .leaf (.loop family) => .leaf (.loop (RecordFamilySubstitution.rebase args family))
  | .seq a b => .seq (substitute args a) (substitute args b)
  | .range binder lo hi body => .range binder (CallSubstitution.index args lo)
      (CallSubstitution.index args hi)
      (substitute (CallBinderSubstitution.under binder args) body)
  | .optional body => .optional (substitute args body)
  | .shift base body => .shift (CallSubstitution.index args base) (substitute args body)

theorem scalar (env : Environment) (args : List (String × IdxExpr))
    (row : SymbolicRecordLookup.Entry)
    (valid : RecordFamilies.Represents (CallSubstitution.bind env args) (.scalar row) actual) :
    RecordFamilies.Represents env (.scalar (RecordFamilySubstitution.record args row)) actual := by
  obtain ⟨taken, known, same⟩ := valid
  refine ⟨taken, known, ?_⟩
  rw [same]
  cases active : taken 0 0 <;>
    simp [RecordFamilies.writes, SymbolicRecordLookup.writes, active,
      RecordFamilySubstitution.record, FormalRV.QParamQEC.Syntax.Band.at,
      CallSubstitution.index_eval]

theorem represents (env : Environment) (args : List (String × IdxExpr)) (summary : Summary)
    (safe : checked args summary = true)
    (valid : Represents (CallSubstitution.bind env args) summary actual) :
    Represents env (substitute args summary) actual := by
  induction summary generalizing env args actual with
  | empty => cases valid; exact .empty
  | barrier registers => cases valid with
    | barrier allowed => exact .barrier allowed
  | leaf entry =>
      cases valid with
      | leaf valid =>
          cases entry with
          | scalar row => exact .leaf (scalar env args row valid)
          | loop family => exact .leaf (RecordFamilySubstitution.represented env args family safe
              valid)
  | seq a b ia ib =>
      obtain ⟨sa, sb⟩ := Bool.and_eq_true_iff.mp safe
      cases valid with
      | seq left right => exact .seq (ia _ _ sa left) (ib _ _ sb right)
  | optional body ih =>
      cases valid with
      | taken inside => exact .taken (ih _ _ safe inside)
      | skipped => exact .skipped
  | shift base body ih =>
      cases valid with
      | shift inside =>
          simpa only [substitute, CallSubstitution.index_eval] using!
            Represents.shift (base := CallSubstitution.index args base) (ih _ _ safe inside)
  | range binder lo hi body ih =>
      obtain ⟨free, safe⟩ := Bool.and_eq_true_iff.mp safe
      cases valid with
      | range chunks steps =>
          simp only [substitute]
          rw [← CallSubstitution.index_eval env args hi, ← CallSubstitution.index_eval env args lo]
          apply Represents.range chunks
          intro i inside
          simp only [CallSubstitution.index_eval] at inside ⊢
          have moved := RecursiveContextTransport.represents
            (CallBinderSubstitution.commute env binder
              ((CallSubstitution.bind env args).eval lo + i) args free).symm (steps i inside)
          exact ih _ _ safe moved

theorem execution (env : Environment) (args : List (String × IdxExpr)) (summary : Summary)
    (safe : checked args summary = true)
    (valid : RecursiveRecordHistory.Execution (CallSubstitution.bind env args) summary before
      after) :
    RecursiveRecordHistory.Execution env (substitute args summary) before after := by
  obtain ⟨actual, represented, same⟩ := valid
  exact ⟨actual, represents env args summary safe represented, same⟩

#verify_clean scalar
#verify_clean represents
#verify_clean execution

end FormalRV.Compile.RecursiveRecordSubstitution
