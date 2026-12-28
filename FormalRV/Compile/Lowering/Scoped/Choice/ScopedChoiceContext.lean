import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay

/-!
# Contexts of parameter-choice arms

This module gives the contexts of parameter-choice arms: both retain the incoming active bindings
and reserve consecutive static bands (`secondEntry`, `second_entry`, `second_allocated`,
`allocated`, `resources_advance`). Their common return `join` keeps both origin-tagged export
prefixes but weakens uncertain writes (`ports_insert`, `records_insert`, `placed_ports`,
`placed_records`, `left_return`, `right_return`); the selected arm supplies actual histories and the
other arm empty histories.
-/

namespace FormalRV.Compile.ScopedChoiceContext

open ScopedSequenceRecords (State)
open ScopedGuardReturn (port record ports records)
open ScopedSparseReplay (Invariant boundary staticCursor)
open ScopedResourceWindows (bases position)
open ReservationTraversal (Ordered)

def secondEntry (before left : State) : State :=
  let bindings := { left.position.bindings with
    ports := before.position.bindings.ports
    records := before.position.bindings.records }
  ⟨⟨bindings, left.position.position⟩, before.records⟩

def join (before left right : State) : State :=
  let returnedPorts := (ports before left).map port ++
    (ports before right).map port ++ before.position.bindings.ports
  let returnedRecords := (records before left).map record ++
    (records before right).map record ++ before.records.exports
  let bindings := { right.position.bindings with
    ports := returnedPorts
    records := ScopedRecordOrigins.erase returnedRecords }
  ⟨⟨bindings, right.position.position⟩, ⟨returnedRecords, rfl⟩⟩

theorem ports_insert (skipped : List SymbolicPorts.Export)
    (tracked : SymbolicPorts.Tracks env family (newer ++ older) active) :
    SymbolicPorts.Tracks env family (newer ++ skipped.map GuardExports.port ++ older) active := by
  obtain ⟨actual, initial, shape, valid, same⟩ := tracked
  let front := actual.take newer.length
  let tail := actual.drop newer.length
  let empty := skipped.map (fun entry ↦ (GuardExports.port entry, ([] : List PortHistory.Write)))
  have frontShape : front.map Prod.fst = newer := by simp [front, List.map_take, shape]
  have tailShape : tail.map Prod.fst = older := by simp [tail, List.map_drop, shape]
  have emptyHistory : SymbolicPorts.history empty = [] := by
    induction skipped <;> simp_all [empty, SymbolicPorts.history]
  refine ⟨front ++ empty ++ tail, initial, ?_, ?_, ?_⟩
  · simp [empty, List.map_append, frontShape, tailShape, List.map_map, Function.comp_def]
  · intro item member
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · exact valid item (List.mem_of_mem_take member)
      · obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
        exact GuardExports.port_empty entry
    · exact valid item (List.mem_of_mem_drop member)
  · have unchanged : SymbolicPorts.history (front ++ empty ++ tail) =
        SymbolicPorts.history actual := by
      simp only [SymbolicPorts.history, List.flatMap_append] at emptyHistory ⊢
      rw [emptyHistory, List.append_nil, ← List.flatMap_append]
      simp [front, tail]
    rw [unchanged]
    exact same

theorem records_insert (skipped : List RecordFamilies.Export)
    (tracked : RecordFamilies.Tracks env (newer ++ older) active) :
    RecordFamilies.Tracks env (newer ++ skipped.map RecordFamilyGuards.weaken ++ older) active := by
  obtain ⟨actual, initial, shape, valid, same⟩ := tracked
  let front := actual.take newer.length
  let tail := actual.drop newer.length
  let empty := skipped.map (fun entry ↦
    (RecordFamilyGuards.weaken entry, ([] : List RecordLedger.Write)))
  have frontShape : front.map Prod.fst = newer := by simp [front, List.map_take, shape]
  have tailShape : tail.map Prod.fst = older := by simp [tail, List.map_drop, shape]
  have emptyHistory : RecordFamilies.history empty = [] := by
    induction skipped <;> simp_all [empty, RecordFamilies.history]
  refine ⟨front ++ empty ++ tail, initial, ?_, ?_, ?_⟩
  · simp [empty, List.map_append, frontShape, tailShape, List.map_map, Function.comp_def]
  · intro item member
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · exact valid item (List.mem_of_mem_take member)
      · obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
        exact RecordFamilyGuards.empty env entry
    · exact valid item (List.mem_of_mem_drop member)
  · have unchanged : RecordFamilies.history (front ++ empty ++ tail) =
        RecordFamilies.history actual := by
      simp only [RecordFamilies.history, List.flatMap_append] at emptyHistory ⊢
      rw [emptyHistory, List.append_nil, ← List.flatMap_append]
      simp [front, tail]
    rw [unchanged]
    exact same

theorem placed_ports (before left right : State) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (above : Nat) :
    ScopedPortRelocation.erase ((join before left right).position.bindings.ports.map
      (ScopedPortRelocation.move offset above)) =
        (ScopedPortRelocation.erase ((ports before left).map
          (ScopedPortRelocation.move offset above))).map GuardExports.port ++
        (ScopedPortRelocation.erase ((ports before right).map
          (ScopedPortRelocation.move offset above))).map GuardExports.port ++
        ScopedPortRelocation.erase (before.position.bindings.ports.map
          (ScopedPortRelocation.move offset above)) := by
  simp only [join, ScopedPortRelocation.erase, List.map_append, List.map_map,
    Function.comp_def, ScopedGuardReturn.port_move]
  rfl

theorem placed_records (before left right : State) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (above : Nat) :
    ScopedRecordContext.placed offset above (join before left right).records =
      (ScopedRecordOrigins.erase ((records before left).map
        (ScopedRecordOrigins.move offset above))).map RecordFamilyGuards.weaken ++
      (ScopedRecordOrigins.erase ((records before right).map
        (ScopedRecordOrigins.move offset above))).map RecordFamilyGuards.weaken ++
      ScopedRecordContext.placed offset above before.records := by
  simp only [join, ScopedRecordContext.placed, ScopedRecordOrigins.erase, List.map_append,
    List.map_map, Function.comp_def, ScopedGuardReturn.record_move]
  rfl

theorem second_entry (valid : Invariant cfg offset above env ctx before cursor)
    (ordered : boundary env offset before ≤ boundary env offset left) :
    Invariant cfg offset above env ctx (secondEntry before left) cursor := by
  refine ⟨valid.bound.trans ordered, ?_⟩
  exact ⟨⟨valid.exact.scope.scalars, valid.exact.scope.arrays, valid.exact.scope.placement,
    valid.exact.scope.ports⟩, valid.exact.records, rfl, valid.exact.family, valid.exact.data⟩

theorem left_return (valid : Invariant cfg offset above env ctx left cursor)
    (portShape : left.position.bindings.ports = newerPorts ++ before.position.bindings.ports)
    (recordShape : left.records.exports = newerRecords ++ before.records.exports)
    (ordered : boundary env offset left ≤ boundary env offset right) :
    Invariant cfg offset above env ctx (join before left right) cursor := by
  refine ⟨valid.bound.trans ordered, ?_⟩
  refine ⟨⟨valid.exact.scope.scalars, valid.exact.scope.arrays, valid.exact.scope.placement, ?_⟩,
    ?_, rfl, valid.exact.family, valid.exact.data⟩
  · change SymbolicPorts.Tracks env cursor.family _ cursor.addressing.ancilla
    rw [placed_ports, ScopedGuardReturn.ports_prefix portShape]
    apply ports_insert
    apply GuardExports.ports_taken
    simpa only [portShape, List.map_append, ScopedPortRelocation.erase]
      using! valid.exact.scope.ports
  · unfold ScopedRecordContext.Tracks
    rw [placed_records, ScopedGuardReturn.records_prefix recordShape]
    apply records_insert
    apply RecordFamilyGuards.taken
    simpa only [ScopedRecordContext.Tracks, ScopedRecordContext.placed, recordShape,
      List.map_append, ScopedRecordOrigins.erase] using! valid.exact.records

theorem right_return (valid : Invariant cfg offset above env ctx right cursor)
    (portShape : right.position.bindings.ports = newerPorts ++ before.position.bindings.ports)
    (recordShape : right.records.exports = newerRecords ++ before.records.exports) :
    Invariant cfg offset above env ctx (join before left right) cursor := by
  refine ⟨valid.bound, ?_⟩
  refine ⟨⟨valid.exact.scope.scalars, valid.exact.scope.arrays, valid.exact.scope.placement, ?_⟩,
    ?_, rfl, valid.exact.family, valid.exact.data⟩
  · change SymbolicPorts.Tracks env cursor.family _ cursor.addressing.ancilla
    rw [placed_ports, ScopedGuardReturn.ports_prefix portShape, List.append_assoc]
    apply GuardExports.ports_skipped
    apply GuardExports.ports_taken
    simpa only [portShape, List.map_append, ScopedPortRelocation.erase]
      using! valid.exact.scope.ports
  · unfold ScopedRecordContext.Tracks
    rw [placed_records, ScopedGuardReturn.records_prefix recordShape, List.append_assoc]
    apply RecordFamilyGuards.skipped
    apply RecordFamilyGuards.taken
    simpa only [ScopedRecordContext.Tracks, ScopedRecordContext.placed, recordShape,
      List.map_append, ScopedRecordOrigins.erase] using! valid.exact.records

theorem second_allocated
    (valid : ScopedAllocationContext.Allocated env above depth left.position.bindings)
    (shape : left.position.bindings.ports = newer ++ before.position.bindings.ports) :
    ScopedAllocationContext.Allocated env above depth (secondEntry before left).position.bindings :=
  ⟨fun source patch origin member ↦ valid.covered source patch origin
    (by rw [shape]; exact List.mem_append_right _ member), valid.separated, valid.room⟩

theorem allocated
    (valid : ScopedAllocationContext.Allocated env above depth right.position.bindings)
    (shape : right.position.bindings.ports = newer ++ before.position.bindings.ports) :
    ScopedAllocationContext.Allocated env above depth
      (join before left right).position.bindings := by
  refine ⟨?_, valid.separated, valid.room⟩
  intro source patch origin member
  change _ ∈ _ ++ _ ++ before.position.bindings.ports at member
  rcases List.mem_append.mp member with member | member
  · rcases List.mem_append.mp member with member | member <;>
      obtain ⟨item, _, equal⟩ := List.mem_map.mp member <;>
      have impossible := congrArg ScopedPortRelocation.Export.entry equal <;>
      cases h : item.entry <;> simp [port, GuardExports.port, h] at impossible
  · exact valid.covered source patch origin (by rw [shape]; exact List.mem_append_right _ member)

theorem resources_advance (valid : ScopedResourceContext.Invariant cfg env offset before cursor)
    (ordered : Ordered (bases env offset (position before)) (bases env offset (position after))) :
    ScopedResourceContext.Invariant cfg env offset after cursor :=
  ⟨fun pair member ↦ (valid.recordCeiling pair member).trans ordered.2.1,
    fun pair member ↦ (valid.physicalFloor pair member).trans ordered.1,
    fun pair member ↦ (valid.recordFloor pair member).trans ordered.2.1,
    fun pair member ↦ (valid.syndromeFloor pair member).trans ordered.2.2.1, valid.names⟩

#verify_clean ports_insert
#verify_clean records_insert
#verify_clean placed_ports
#verify_clean placed_records
#verify_clean second_entry
#verify_clean left_return
#verify_clean right_return
#verify_clean second_allocated
#verify_clean allocated
#verify_clean resources_advance

end FormalRV.Compile.ScopedChoiceContext
