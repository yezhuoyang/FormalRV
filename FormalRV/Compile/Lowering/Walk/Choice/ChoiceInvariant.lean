import FormalRV.Compile.Lowering.Walk.Choice.ChoiceContext

/-!
# Sparse invariant at a parameter-choice join

This module derives the sparse invariant at a parameter-choice join from its constructed relative
history: `second_entry` establishes it at the second arm's entry and `joined` at the join. Resource
ceilings advance to the end of both arms; source bindings still describe only the selected
execution.
-/

namespace FormalRV.Compile.ChoiceContext

open LocalLowering (Config State bases)
open GuardedPreparationCursor (Cursor)
open HierarchicalLowering (SparseInvariant staticCursor)
open ReservationTraversal (Ordered)

theorem second_entry (valid : SparseInvariant cfg env ctx before cursor)
    (ordered : Ordered (bases env before) (bases env left)) :
    SparseInvariant cfg env ctx (secondEntry before left) cursor := by
  refine ⟨valid.bound.trans ordered.2.2.2, ?_⟩
  refine ⟨⟨⟨valid.exact.bindings.scope.scalars, valid.exact.bindings.scope.arrays,
    valid.exact.bindings.scope.placement, valid.exact.bindings.scope.ports⟩,
    valid.exact.bindings.records, rfl⟩, valid.exact.family, valid.exact.dataFamily,
    ?_, ?_, ?_, ?_, valid.exact.names⟩
  · intro pair member
    exact (valid.exact.recordCeiling pair member).trans ordered.2.1
  · intro pair member
    exact (valid.exact.physicalFloor pair member).trans ordered.1
  · intro pair member
    exact (valid.exact.syndromeFloor pair member).trans ordered.2.2.1
  · intro pair member
    exact (valid.exact.recordFloor pair member).trans ordered.2.1

theorem joined (entry : SparseInvariant cfg env ctx before input)
    (selected : SparseInvariant cfg env ctx branch output)
    (delta : ContextHistory.Delta env before after input output)
    (ordered : Ordered (bases env branch) (bases env after)) :
    SparseInvariant cfg env ctx after output := by
  obtain ⟨history, h⟩ := delta
  refine ⟨selected.bound.trans ordered.2.2.2, ?_⟩
  refine ⟨⟨⟨selected.exact.bindings.scope.scalars, selected.exact.bindings.scope.arrays,
    selected.exact.bindings.scope.placement, ?_⟩, ?_, rfl⟩,
    selected.exact.family, selected.exact.dataFamily, ?_, ?_, ?_, ?_, selected.exact.names⟩
  · change SymbolicPorts.Tracks env output.family after.bindings.ports output.addressing.ancilla
    rw [h.family, h.ports, h.addressing]
    exact SymbolicPorts.Tracks.prepend env input.family before.bindings.ports
      input.addressing.ancilla entry.exact.bindings.scope.ports history.ports h.valid.ports
  · obtain ⟨old, initial, shape, known, same⟩ := entry.exact.bindings.records
    refine ⟨history.records ++ old, initial, ?_, ?_, ?_⟩
    · simp only [List.map_append, shape, h.records]
    · intro item member
      rcases List.mem_append.mp member with member | member
      · exact h.valid.records item member
      · exact known item member
    · change output.records.lookup = _
      rw [h.ledger]
      simp only [SymbolicRecordLookup.history, List.flatMap_append, RecordLedger.apply_append]
      exact RecordComposition.apply_lookup_congr _ _ _ same
  · intro pair member
    exact (selected.exact.recordCeiling pair member).trans ordered.2.1
  · intro pair member
    exact (selected.exact.physicalFloor pair member).trans ordered.1
  · intro pair member
    exact (selected.exact.syndromeFloor pair member).trans ordered.2.2.1
  · intro pair member
    exact (selected.exact.recordFloor pair member).trans ordered.2.1

#verify_clean second_entry
#verify_clean joined

end FormalRV.Compile.ChoiceContext
