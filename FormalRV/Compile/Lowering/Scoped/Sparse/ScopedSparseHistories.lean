import FormalRV.Compile.Lowering.Scoped.Placed.PlacedControlHistories

/-!
# Exact histories under sparse scoped replay

Sparse refinement changes reservation counters without changing active maps or record stores. This module
proves `correct_histories`: accepted control lowering supplies both the exact record history and the exact
active-port history for every canonical exit.
-/

namespace FormalRV.Compile.ScopedSparseReplay

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

theorem correct_histories (d : ScopedControlLowering.Lowered cfg depth before source output)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, Invariant cfg offset above env ctx before c)
    (floors : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    ∃ after, SparseReplay.Derivation cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source)
      (DynamicPreparationMatch.spine (d.tree offset above env)) after ∧
      (∀ c ∈ after, Invariant cfg offset above env ctx output.after c) ∧
      (∀ c ∈ after, ScopedResourceContext.Invariant cfg env offset output.after c) ∧
      ScopedRecordHistory.Branches env offset.record above before.records.exports
        output.after.records.exports cursors after ∧
      ScopedPortHistory.Branches env offset.logical above before.position.bindings.ports
        output.after.position.bindings.ports cursors after := by
  exact PlacedControlHistories.correct_histories d cursors nonempty valid floors
    (PlacedAllocation.of_scoped allocated imports fresh) fresh data positive rounds conditions

#verify_clean correct_histories

end FormalRV.Compile.ScopedSparseReplay
