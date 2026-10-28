import FormalRV.Compile.Lowering.Records.RecordFamilyRebase
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopRecordReturn

/-!
# Retagging an escaping record family at the caller depth

This module retags an escaping record family at the caller depth without applying relocation twice
(`unplaced`, `origin`, `context`, `relocation`, `returned`). When the caller will move, it stores unplaced
body rows and moves the family base; when the caller will not move, it retains the already placed body rows.
The free-offset check prevents capture by the retained loop binder.
-/

namespace FormalRV.Compile.ScopedLoopFamilyOrigins

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open ScopedSequenceRecords (State)
open GuardedPreparationCursor (Cursor)

def unplaced (binder : String) (lo hi : IdxExpr) (before after : State) : RecordFamilies.Family :=
  ⟨binder, lo, hi, .lit 0, .lit 0, ScopedScalarHistory.rows before after⟩

def origin (binder : String) (lo hi : IdxExpr) (offset : ProgramRelocation.Offsets)
    (above depth returnDepth : Nat) (before after : State) : ScopedRecordOrigins.Export :=
  ⟨.loop (if above < returnDepth then unplaced binder lo hi before after
    else ScopedLoopRecordReturn.family binder lo hi offset above depth before after), returnDepth⟩

def context (binder : String) (lo hi : IdxExpr) (offset : ProgramRelocation.Offsets)
    (above depth returnDepth : Nat) (before after : State)
    (caller : ScopedRecordContext.Context entries) :
    ScopedRecordContext.Context
      ((origin binder lo hi offset above depth returnDepth before after).entry :: entries) :=
  ⟨origin binder lo hi offset above depth returnDepth before after :: caller.exports,
    by change _ :: ScopedRecordOrigins.erase caller.exports = _; rw [caller.erasure]⟩

theorem relocation (env : Environment) (binder : String) (lo hi : IdxExpr)
    (offset : ProgramRelocation.Offsets) (above depth returnDepth : Nat) (before after : State)
    (ordered : returnDepth ≤ depth) (unused : IndexScope.absent binder offset.record = true)
    (actual : List RecordLedger.Write) :
    RecordFamilies.Represents env
      (.loop (ScopedLoopRecordReturn.family binder lo hi offset above depth before after))
      actual ↔ RecordFamilies.Represents env
        (ScopedRecordOrigins.move offset.record above
          (origin binder lo hi offset above depth returnDepth before after)).entry actual := by
  by_cases moved : above < returnDepth
  · have fresh : above < depth := lt_of_lt_of_le moved ordered
    have rows : ScopedRecordWrites.positioned offset.record above depth =
        RecordFamilyRebase.row offset.record := by
      funext row
      simp [ScopedRecordWrites.positioned, fresh, RecordFamilyRebase.row]
    simpa [origin, ScopedRecordOrigins.move, ScopedRecordOrigins.shift, moved,
      ScopedLoopRecordReturn.family, ScopedScalarHistory.placed, rows,
      RecordFamilyRebase.body, RecordFamilyRebase.base, unplaced]
      using RecordFamilyRebase.represents env offset.record
        (unplaced binder lo hi before after) unused actual
  · simp [origin, ScopedRecordOrigins.move, moved]

theorem returned (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (binder : String) (lo hi : IdxExpr)
    (offset : ProgramRelocation.Offsets) (above returnDepth : Nat) (cursors : Nat → List Cursor)
    (steps : ∀ i < env.eval hi - env.eval lo,
      ScopedRecordHistory.Branches (ScopedLoopIterations.environment env binder (env.eval lo) i)
        offset.record above before.records.exports output.after.records.exports
        (cursors i) (cursors (i + 1)))
    (caller : ScopedRecordContext.Context entries) (ordered : returnDepth ≤ depth)
    (unused : IndexScope.absent binder offset.record = true)
    (initial : ∀ c ∈ cursors 0,
      ScopedRecordContext.Tracks env offset.record above caller c.records) :
    ∀ final ∈ cursors (env.eval hi - env.eval lo), ScopedRecordContext.Tracks env offset.record
      above (context binder lo hi offset above depth returnDepth before output.after caller)
        final.records := by
  intro final member
  have tracked := ScopedLoopRecordReturn.returned d env binder lo hi offset above cursors steps
    (ScopedRecordContext.placed offset.record above caller) initial final member
  exact RecordFamilyRebase.tracks_head
    (fun actual ↦ (relocation env binder lo hi offset above depth returnDepth before output.after
      ordered unused actual).mp) tracked

#verify_clean context
#verify_clean relocation
#verify_clean returned

end FormalRV.Compile.ScopedLoopFamilyOrigins
