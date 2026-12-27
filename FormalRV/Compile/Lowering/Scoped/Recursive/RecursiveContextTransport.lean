import FormalRV.Compile.Lowering.Scoped.SourceReplayTransport
import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordExtension
import FormalRV.Compile.Lowering.Scoped.ScopedEnvironment

/-!
# Environment transport for recursive record histories

This module transports recursive histories and source-facing scoped invariants across an administrative
environment equivalence. Exact record extensions and all nested family outcomes survive the transport:
`binder`, `represents`, `tracks`, `execution` and `extension` cover the record summaries, and `checked` and
`scoped_cursor` cover the checked and scoped cursor invariants.
-/

namespace FormalRV.Compile.RecursiveContextTransport

open TranslationValidation (Environment)
open EnvironmentTransport (Equivalent bind)
open RecursiveRecordSummary (Represents Tracks)
open RecursiveRecordHistory (Execution)
open RecursiveRecordExtension (Extension)

theorem binder (same : Equivalent a b) (name : String) (value : Nat) :
    Equivalent (bind a name value) (bind b name value) := by
  refine ⟨?_, same.arrays, same.physical, same.syndrome, same.record⟩
  funext key
  by_cases equal : key = name
  · subst key; simp [EnvironmentTransport.bind]
  · simpa [EnvironmentTransport.bind, List.lookup, equal, beq_eq_false_iff_ne.mpr equal] using!
      congrFun same.scalars key

theorem represents (same : Equivalent a b) (valid : Represents a summary actual) :
    Represents b summary actual := by
  induction valid generalizing b with
  | empty => exact .empty
  | barrier allowed => exact .barrier allowed
  | leaf valid => exact .leaf ((same.family_represents _).mp valid)
  | seq left right ia ib => exact .seq (ia same) (ib same)
  | @range a name lo hi body chunks steps ih =>
      simp only [same.eval] at *
      apply Represents.range chunks
      intro i inside
      have bound := binder same name (b.eval lo + i)
      exact ih i inside bound
  | taken valid ih => exact .taken (ih same)
  | skipped => exact .skipped
  | @shift a body actual base valid ih =>
      rw [same.eval]
      exact .shift (ih same)

theorem tracks (same : Equivalent a b) (valid : Tracks a summary records) :
    Tracks b summary records := by
  obtain ⟨actual, initial, represented, sameRecords⟩ := valid
  exact ⟨actual, initial, represents same represented, sameRecords⟩

theorem execution (same : Equivalent a b) (valid : Execution a summary before after) :
    Execution b summary before after := by
  obtain ⟨actual, represented, sameRecords⟩ := valid
  exact ⟨actual, represents same represented, sameRecords⟩

theorem extension (same : Equivalent a b) (valid : Extension a before after input output) :
    Extension b before after input output := by
  induction valid with
  | same => exact .same
  | push previous added ih => exact .push ih (execution same added)

theorem checked (same : Equivalent a b) (offset : a.dataOffset = b.dataOffset) :
    SourceContextTransport.Equivalent (CheckedExecution.sourceContext a)
      (CheckedExecution.sourceContext b) := by
  refine ⟨?_, same.arrays, ?_⟩
  · intro name
    simpa only [CheckedExecution.sourceContext, SourceScope.scalar_lookup] using!
      congrFun same.scalars name
  · simp only [CheckedExecution.sourceContext, offset]

theorem scoped_cursor (same : SourceContextTransport.Equivalent a b)
    (valid : ScopedSparseReplay.Invariant cfg offset above env a state cursor) :
    ScopedSparseReplay.Invariant cfg offset above env b state cursor := by
  refine ⟨valid.bound, ⟨⟨?_, same.arrays.symm.trans valid.exact.scope.arrays, ?_,
    valid.exact.scope.ports⟩, valid.exact.records, valid.exact.reserved,
    valid.exact.family, valid.exact.data⟩⟩
  · exact (funext same.scalars).symm.trans valid.exact.scope.scalars
  · simpa only [AffinePlacement.AtBase, same.placement] using! valid.exact.scope.placement

#verify_clean binder
#verify_clean represents
#verify_clean tracks
#verify_clean execution
#verify_clean extension
#verify_clean checked
#verify_clean scoped_cursor

end FormalRV.Compile.RecursiveContextTransport
