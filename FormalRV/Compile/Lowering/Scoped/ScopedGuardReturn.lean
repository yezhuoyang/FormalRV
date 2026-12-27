import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceReplay
import FormalRV.Compile.Lowering.Walk.RecordFamilyGuards

/-!
# Runtime guard return in scoped lowering

This module defines the runtime guard return (`port`, `record`, `ports`, `records`, `close`), which retains
resource reservations and producer origins while weakening only the body's new exports. Incoming records,
families and active ports remain visible (`ports_prefix`, `records_prefix`, `port_move`, `record_move`,
`placed_ports`, `placed_records`), and `taken`, `skipped` and `allocated` cover both guard outcomes.
-/

namespace FormalRV.Compile.ScopedGuardReturn

open ScopedSequenceRecords (State)
open TranslationValidation (Environment)

def port (item : ScopedPortRelocation.Export) : ScopedPortRelocation.Export :=
  { item with entry := GuardExports.port item.entry }

def record (item : ScopedRecordOrigins.Export) : ScopedRecordOrigins.Export :=
  { item with entry := RecordFamilyGuards.weaken item.entry }

def ports (before after : State) : List ScopedPortRelocation.Export :=
  after.position.bindings.ports.take
    (after.position.bindings.ports.length - before.position.bindings.ports.length)

def records (before after : State) : List ScopedRecordOrigins.Export :=
  after.records.exports.take (after.records.exports.length - before.records.exports.length)

def close (before after : State) : State :=
  let returnedPorts := (ports before after).map port ++ before.position.bindings.ports
  let returnedRecords := (records before after).map record ++ before.records.exports
  let bindings := { after.position.bindings with
    ports := returnedPorts
    records := ScopedRecordOrigins.erase returnedRecords }
  ⟨⟨bindings, after.position.position⟩, ⟨returnedRecords, rfl⟩⟩

theorem ports_prefix (shape : after.position.bindings.ports =
    newer ++ before.position.bindings.ports) : ports before after = newer := by simp [ports, shape]

theorem records_prefix (shape : after.records.exports = newer ++ before.records.exports) :
    records before after = newer := by simp [records, shape]

theorem port_move (offset : FormalRV.QEC.Parametric.IdxExpr) (above : Nat)
    (item : ScopedPortRelocation.Export) :
    ScopedPortRelocation.move offset above (port item) =
      port (ScopedPortRelocation.move offset above item) := by
  obtain ⟨item, depth⟩ := item
  cases item <;> simp [port, GuardExports.port, ScopedPortRelocation.move]

theorem record_move (offset : FormalRV.QEC.Parametric.IdxExpr) (above : Nat)
    (item : ScopedRecordOrigins.Export) :
    ScopedRecordOrigins.move offset above (record item) =
      record (ScopedRecordOrigins.move offset above item) := by
  obtain ⟨item, depth⟩ := item
  cases item <;> by_cases h : above < depth <;>
    simp [record, RecordFamilyGuards.weaken, ScopedRecordOrigins.move,
      ScopedRecordOrigins.shift, GuardExports.record, h]

theorem placed_ports (before after : State) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (above : Nat) :
    ScopedPortRelocation.erase ((close before after).position.bindings.ports.map
      (ScopedPortRelocation.move offset above)) =
        (ScopedPortRelocation.erase ((ports before after).map
          (ScopedPortRelocation.move offset above))).map GuardExports.port ++
            ScopedPortRelocation.erase (before.position.bindings.ports.map
              (ScopedPortRelocation.move offset above)) := by
  simp only [close, ScopedPortRelocation.erase, List.map_append, List.map_map,
    Function.comp_def, port_move]
  rfl

theorem placed_records (before after : State) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (above : Nat) :
    ScopedRecordContext.placed offset above (close before after).records =
      (ScopedRecordOrigins.erase ((records before after).map
        (ScopedRecordOrigins.move offset above))).map RecordFamilyGuards.weaken ++
          ScopedRecordContext.placed offset above before.records := by
  simp only [close, ScopedRecordContext.placed, ScopedRecordOrigins.erase, List.map_append,
    List.map_map, Function.comp_def, record_move]
  rfl

theorem taken (valid : ScopedCursorContext.Invariant cfg offset above env ctx after cursor)
    (portShape : after.position.bindings.ports = newerPorts ++ before.position.bindings.ports)
    (recordShape : after.records.exports = newerRecords ++ before.records.exports) :
    ScopedCursorContext.Invariant cfg offset above env ctx (close before after) cursor := by
  refine ⟨⟨valid.scope.scalars, valid.scope.arrays, valid.scope.placement, ?_⟩,
    ?_, valid.reserved, valid.family, valid.data⟩
  · rw [placed_ports, ports_prefix portShape]
    apply GuardExports.ports_taken
    simpa only [portShape, List.map_append, ScopedPortRelocation.erase]
      using! valid.scope.ports
  · unfold ScopedRecordContext.Tracks
    rw [placed_records, records_prefix recordShape]
    apply RecordFamilyGuards.taken
    simpa only [ScopedRecordContext.Tracks, ScopedRecordContext.placed, recordShape,
      List.map_append, ScopedRecordOrigins.erase] using! valid.records

theorem skipped (valid : ScopedCursorContext.Invariant cfg offset above env ctx before cursor)
    (count : Nat)
    (reserved : env.eval after.position.bindings.next =
      env.eval before.position.bindings.next + count) :
    ScopedCursorContext.Invariant cfg offset above env ctx (close before after)
      (DynamicPreparationMatch.reserve cursor count) := by
  refine ⟨⟨valid.scope.scalars, valid.scope.arrays, valid.scope.placement, ?_⟩,
    ?_, ?_, valid.family, valid.data⟩
  · rw [placed_ports]
    exact GuardExports.ports_skipped _ valid.scope.ports
  · unfold ScopedRecordContext.Tracks
    rw [placed_records]
    exact RecordFamilyGuards.skipped _ valid.records
  · change env.eval offset.logical + env.eval after.position.bindings.next = cursor.reserved + count
    rw [reserved, ← valid.reserved]
    omega

theorem allocated
    (valid : ScopedAllocationContext.Allocated env above depth after.position.bindings)
    (shape : after.position.bindings.ports = newer ++ before.position.bindings.ports) :
    ScopedAllocationContext.Allocated env above depth (close before after).position.bindings := by
  refine ⟨?_, valid.separated, valid.room⟩
  intro source patch origin member
  change _ ∈ (ports before after).map port ++ before.position.bindings.ports at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨item, _, equal⟩ := List.mem_map.mp member
    have impossible := congrArg ScopedPortRelocation.Export.entry equal
    cases h : item.entry <;> simp [port, GuardExports.port, h] at impossible
  · exact valid.covered source patch origin (by rw [shape]; exact List.mem_append_right _ member)

#verify_clean ports_prefix
#verify_clean records_prefix
#verify_clean port_move
#verify_clean record_move
#verify_clean placed_ports
#verify_clean placed_records
#verify_clean taken
#verify_clean skipped
#verify_clean allocated

end FormalRV.Compile.ScopedGuardReturn
