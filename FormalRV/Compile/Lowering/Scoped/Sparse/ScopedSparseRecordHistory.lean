import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseHistories

/-!
# Exact record histories under sparse scoped replay

Sparse refinement changes reservation counters without changing record stores. This module proves
`correct_records`: accepted scoped control lowering therefore supplies exact record histories for every
canonical sparse exit.
-/

namespace FormalRV.Compile.ScopedSparseReplay

open FormalRV.QParamPPM
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

theorem correct_records (d : ScopedControlLowering.Lowered cfg depth before source output)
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
        output.after.records.exports cursors after := by
  obtain ⟨after, replay, validAfter, floorsAfter, records, _⟩ := correct_histories d cursors
    nonempty valid floors allocated imports fresh data positive rounds conditions
    (gadgets := gadgets) (fuel := fuel)
  exact ⟨after, replay, validAfter, floorsAfter, records⟩

#verify_clean correct_records

end FormalRV.Compile.ScopedSparseReplay
