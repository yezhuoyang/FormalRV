import FormalRV.Compile.Lowering.Scoped.Placed.PlacedSequenceReplay

/-!
# Source replay of accepted scoped sequence lowering

Accepted sequence lowering constructs its source replay `Lowered.replay` from initial context invariants, and
`Lowered.replay_accepted` states that the replay is accepted. All intermediate cursors, allocations, record
histories and emitted actions are generated.
-/

namespace FormalRV.Compile.ScopedSequenceRecords

open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open DynamicPreparationMatch (spine)

noncomputable def Lowered.replay (d : Lowered cfg depth before source output)
    (cursors : List Cursor)
    (valid : ∀ c ∈ cursors, ScopedCursorContext.Invariant cfg offset above env ctx before c)
    (resources : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    SourceComposition.Derivation cfg.code decls gadgets fuel ctx source cursors
      (spine (d.tree offset above env)) (cursors.map (d.execute offset above env)) :=
  PlacedSequenceReplay.replay d cursors valid resources
    (PlacedAllocation.of_scoped allocated imports fresh) fresh data positive rounds conditions

#verify_clean Lowered.replay

theorem Lowered.replay_accepted (d : Lowered cfg depth before source output)
    (cursors : List Cursor) (nonempty : cursors ≠ [])
    (valid : ∀ c ∈ cursors, ScopedCursorContext.Invariant cfg offset above env ctx before c)
    (resources : ∀ c ∈ cursors, ScopedResourceContext.Invariant cfg env offset before c)
    (allocated : ScopedAllocationContext.Allocated env above depth before.position.bindings)
    (imports : OriginAllocationLedger.Imports env above offset.logical
      before.position.bindings.ledger)
    (fresh : above < depth) (data : cfg.dataFamily ≠ "LogicalAncilla")
    (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (conditions : d.Conditions env offset above decls) :
    (DynamicReplayProducer.certifyAll cfg.code decls cursors
      (SourceExecution.expand gadgets fuel ctx source) (d.tree offset above env)).isSome = true :=
  DynamicReplayProducer.certifyAll_complete
    (d.replay cursors valid resources allocated imports fresh data positive rounds conditions).plan
    nonempty

#verify_clean Lowered.replay_accepted

end FormalRV.Compile.ScopedSequenceRecords
