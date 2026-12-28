import FormalRV.Compile.Lowering.Calls.CallBinderSubstitution
import FormalRV.Compile.Lowering.Calls.CallReturn
import FormalRV.Compile.Lowering.Records.RecordFamilies

/-!
# Capture-safe substitution of retained record families

This module defines capture-safe simultaneous substitution of retained record families (`record`,
`rebase`): outer bounds, pitch and base are evaluated before the iteration variable is bound, and
body substitutions drop shadowed formals. `entry`, `cell`, `known`, `writes` and `represented` prove
that the same outcomes produce exactly the same writes, including their order and bands.
-/

namespace FormalRV.Compile.RecordFamilySubstitution

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open RecordFamilies (Family)

def record (args : List (String × IdxExpr)) (row : SymbolicRecordLookup.Entry) :=
  { row with
    index := CallSubstitution.index args row.index
    band := ⟨CallSubstitution.index args row.band.lo, CallSubstitution.index args row.band.hi⟩ }

def rebase (args : List (String × IdxExpr)) (family : Family) : Family :=
  { binder := family.binder
    lower := CallSubstitution.index args family.lower
    upper := CallSubstitution.index args family.upper
    pitch := CallSubstitution.index args family.pitch
    base := CallSubstitution.index args family.base
    body := family.body.map
      (record (CallBinderSubstitution.under family.binder args)) }

theorem entry (args : List (String × IdxExpr)) (family : Family) (site : Nat) :
    (rebase args family).entry site =
      record (CallBinderSubstitution.under family.binder args)
        (family.entry site) := by
  simp only [rebase, Family.entry, List.getElem?_map]
  cases family.body[site]? <;> rfl

theorem cell (env : Environment) (args : List (String × IdxExpr)) (family : Family)
    (checked : CallBinderSubstitution.free family.binder args = true)
    (taken : RecordFamilies.Outcomes) (i site : Nat) :
    SymbolicLoopRecords.cell ((rebase args family).context env)
        (rebase args family).entry taken i site =
      SymbolicLoopRecords.cell (family.context (CallSubstitution.bind env args))
        family.entry taken i site := by
  have evals (e : IdxExpr) := CallBinderSubstitution.index_bound env family.binder
    ((CallSubstitution.bind env args).eval family.lower + i) args checked e
  simp only [CallBinderSubstitution.bound_eval] at evals
  simp only [SymbolicLoopRecords.cell, SymbolicLoopRecords.pairs, entry]
  simp only [rebase, Family.context, CallSubstitution.index_eval, record]
  simp only [evals]

theorem known (env : Environment) (args : List (String × IdxExpr)) (family : Family)
    (taken : RecordFamilies.Outcomes) :
    RecordFamilies.Known env (.loop (rebase args family)) taken ↔
      RecordFamilies.Known (CallSubstitution.bind env args) (.loop family) taken := by
  simp only [RecordFamilies.Known, entry, record]
  simp only [Family.sites, rebase, List.length_map, Family.context, CallSubstitution.index_eval]

theorem writes (env : Environment) (args : List (String × IdxExpr)) (family : Family)
    (checked : CallBinderSubstitution.free family.binder args = true)
    (taken : RecordFamilies.Outcomes) :
    RecordFamilies.writes env (.loop (rebase args family)) taken =
      RecordFamilies.writes (CallSubstitution.bind env args) (.loop family) taken := by
  simp only [RecordFamilies.writes]
  have cells := funext (fun i ↦ funext (fun site ↦ cell env args family checked taken i site))
  rw [cells]
  simp only [rebase, Family.context, Family.sites, List.length_map,
    CallSubstitution.index_eval]

theorem represented (env : Environment) (args : List (String × IdxExpr)) (family : Family)
    (checked : CallBinderSubstitution.free family.binder args = true)
    (valid : RecordFamilies.Represents (CallSubstitution.bind env args) (.loop family) actual) :
    RecordFamilies.Represents env (.loop (rebase args family)) actual := by
  obtain ⟨taken, certain, same⟩ := valid
  exact ⟨taken, (known env args family taken).mpr certain,
    same.trans (writes env args family checked taken).symm⟩

#verify_clean entry
#verify_clean cell
#verify_clean known
#verify_clean writes
#verify_clean represented

end FormalRV.Compile.RecordFamilySubstitution
