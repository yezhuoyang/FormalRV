import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordHistory
import FormalRV.Compile.Lowering.Scoped.Placed.PlacedRecursiveHistory

/-!
# Recursive record summaries from canonical replay

Accepted common lowering generates recursive record-summary executions directly from its canonical replay
histories. The adapter `summary` includes every export in the new prefix and uses no scalar-only filtering or
externally supplied measurement history; `delta` and `correct` prove the executions.
-/

namespace FormalRV.Compile.ScopedRecursiveRecordSummary

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedSequenceRecords (State)
open RecursiveRecordHistory (Execution)

def summary (offset : ProgramRelocation.Offsets) (above : Nat) (before after : State) :=
  RecursiveRecordHistory.fromScoped offset.record above (ScopedGuardReturn.records before after)

theorem delta
    (inside : ScopedRecordHistory.Delta env offset.record above before.records.exports
      after.records.exports input output)
    (shape : after.records.exports = newer ++ before.records.exports) :
    Execution env (summary offset above before after) input output := by
  unfold summary
  rw [ScopedGuardReturn.records_prefix shape]
  exact RecursiveRecordHistory.scoped_delta inside shape

theorem correct
    (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context)
    (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset before c)
    (ready : PlacedAllocation.Ready env offset.logical above before.position.bindings)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) (names : ChoiceSpine.Fresh env) :
    ∃ after, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after ∧
      (∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ∀ final ∈ after, ∃ initial ∈ inputs,
        Execution env (summary offset above before output.after) initial.records final.records := by
  obtain ⟨after, replay, validAfter, floorsAfter, histories, _⟩ :=
    PlacedRecursiveHistory.correct_histories d env ctx inputs nonempty valid floors ready fresh
      data positive rounds conditions names (gadgets := gadgets) (fuel := fuel)
  obtain ⟨newer, shape⟩ := d.records
  refine ⟨after, replay, validAfter, floorsAfter, ?_⟩
  intro final member
  obtain ⟨initial, present, inside⟩ := histories final member
  exact ⟨initial, present, delta inside shape⟩

#verify_clean delta
#verify_clean correct

end FormalRV.Compile.ScopedRecursiveRecordSummary
