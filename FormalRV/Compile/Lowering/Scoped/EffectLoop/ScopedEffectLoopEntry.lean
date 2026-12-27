import FormalRV.Compile.Lowering.Walk.Effect.EffectRecordFamilies
import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay
import FormalRV.Compile.Lowering.Scoped.Placed.PlacedAllocation

/-!
# Effect-based loop reentry with producer origins

This module defines effect-based loop reentry (`entry`, with `port` and `record` masking), which retains
producer origins and allocation reservations. Only possibly overwritten imports are weakened, while resource
positions and the actual cursor's active ports, records and reservation history remain those of the executed
branch (`port_move`, `record_move`, `placed_ports`, `placed_records`, `restore`, `allocated`, `ready`). The
masking is idempotent (`port_twice`, `record_twice`, `entry_idempotent`).
-/

namespace FormalRV.Compile.ScopedEffectLoopEntry

open TranslationValidation (Environment)
open SourceEffects (Flags Keeps)
open ScopedSequenceRecords (State)
open GuardedPreparationCursor (Cursor)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)

def port (effects : Flags) (item : ScopedPortRelocation.Export) : ScopedPortRelocation.Export :=
  if effects.ports then ScopedGuardReturn.port item else item

def record (effects : Flags) (item : ScopedRecordOrigins.Export) : ScopedRecordOrigins.Export :=
  ⟨EffectRecordFamilies.mask effects item.entry, item.depth⟩

def entry (effects : Flags) (imports position : State) : State :=
  let returned := imports.records.exports.map (record effects)
  let bindings := { position.position.bindings with
    ports := imports.position.bindings.ports.map (port effects)
    records := ScopedRecordOrigins.erase returned }
  ⟨⟨bindings, position.position.position⟩, ⟨returned, rfl⟩⟩

theorem port_move (effects : Flags) (offset : FormalRV.QEC.Parametric.IdxExpr) (above : Nat)
    (item : ScopedPortRelocation.Export) :
    ScopedPortRelocation.move offset above (port effects item) =
      port effects (ScopedPortRelocation.move offset above item) := by
  cases changed : effects.ports <;> simp [port, changed, ScopedGuardReturn.port_move]

theorem record_move (effects : Flags) (offset : FormalRV.QEC.Parametric.IdxExpr) (above : Nat)
    (item : ScopedRecordOrigins.Export) :
    ScopedRecordOrigins.move offset above (record effects item) =
      record effects (ScopedRecordOrigins.move offset above item) := by
  obtain ⟨item, depth⟩ := item
  cases item with
  | scalar item =>
      cases changed : effects.record item.reg <;> by_cases moved : above < depth <;>
        simp [record, ScopedRecordOrigins.move, ScopedRecordOrigins.shift,
          EffectRecordFamilies.mask, EffectLoopEntry.record, LoopEntry.record, changed, moved]
  | loop family =>
      by_cases moved : above < depth <;>
        simp [record, ScopedRecordOrigins.move, ScopedRecordOrigins.shift,
          EffectRecordFamilies.mask, moved]

theorem placed_ports (effects : Flags) (imports next : State)
    (offset : FormalRV.QEC.Parametric.IdxExpr) (above : Nat) :
    ScopedPortRelocation.erase ((entry effects imports next).position.bindings.ports.map
      (ScopedPortRelocation.move offset above)) =
        EffectLoopEntry.ports effects (ScopedPortRelocation.erase
          (imports.position.bindings.ports.map (ScopedPortRelocation.move offset above))) := by
  simp only [entry, ScopedPortRelocation.erase, List.map_map, Function.comp_def, port_move]
  cases changed : effects.ports <;> simp only [port, EffectLoopEntry.ports, changed,
    Bool.false_eq_true, ite_false, ite_true, List.map_map, Function.comp_def]
  all_goals rfl

theorem placed_records (effects : Flags) (imports next : State)
    (offset : FormalRV.QEC.Parametric.IdxExpr) (above : Nat) :
    ScopedRecordContext.placed offset above (entry effects imports next).records =
      (ScopedRecordContext.placed offset above imports.records).map
        (EffectRecordFamilies.mask effects) := by
  simp only [entry, ScopedRecordContext.placed, ScopedRecordOrigins.erase,
    List.map_map, Function.comp_def, record_move]
  rfl

theorem port_twice (effects : Flags) (item : ScopedPortRelocation.Export) :
    port effects (port effects item) = port effects item := by
  cases changed : effects.ports <;> cases shape : item.entry <;>
    simp [port, changed, ScopedGuardReturn.port, GuardExports.port, shape]

theorem record_twice (effects : Flags) (item : ScopedRecordOrigins.Export) :
    record effects (record effects item) = record effects item := by
  simp only [record, EffectRecordFamilies.mask_twice]

theorem entry_idempotent (effects : Flags) (imports previous next : State) :
    entry effects (entry effects imports previous) next = entry effects imports next := by
  have hp (xs : List ScopedPortRelocation.Export) :
      (xs.map (port effects)).map (port effects) = xs.map (port effects) := by
    simp [List.map_map, Function.comp_def, port_twice]
  have hr (xs : List ScopedRecordOrigins.Export) :
      (xs.map (record effects)).map (record effects) = xs.map (record effects) := by
    simp [List.map_map, Function.comp_def, record_twice]
  let build (ps : List ScopedPortRelocation.Export)
      (rs : List ScopedRecordOrigins.Export) : State :=
    ⟨⟨{ next.position.bindings with ports := ps, records := ScopedRecordOrigins.erase rs },
        next.position.position⟩, ⟨rs, rfl⟩⟩
  change build ((imports.position.bindings.ports.map (port effects)).map (port effects))
      ((imports.records.exports.map (record effects)).map (record effects)) =
    build (imports.position.bindings.ports.map (port effects))
      (imports.records.exports.map (record effects))
  rw [hp, hr]

theorem restore (cfg : LocalLowering.Config) (env : Environment)
    (ctx : FormalRV.QParamPPM.Instrument.Context) (effects : Flags)
    (offset : ProgramRelocation.Offsets) (above : Nat) (imports allocated next : State)
    (input output : Cursor)
    (incoming : Invariant cfg offset above env ctx imports input)
    (exiting : Invariant cfg offset above env ctx allocated output)
    (floors : ScopedResourceContext.Invariant cfg env offset allocated output)
    (kept : Keeps effects input.matching output.matching)
    (ordered : ReservationTraversal.Ordered (bases env offset (position allocated))
      (bases env offset (position next))) :
    Invariant cfg offset above env ctx (entry effects imports next) output ∧
      ScopedResourceContext.Invariant cfg env offset (entry effects imports next) output := by
  refine ⟨⟨exiting.bound.trans ordered.2.2.2, ?_⟩, ?_⟩
  · refine ⟨⟨exiting.exact.scope.scalars, exiting.exact.scope.arrays,
      exiting.exact.scope.placement, ?_⟩, ?_, rfl, exiting.exact.family, exiting.exact.data⟩
    · rw [placed_ports]
      have branches : SourceEffects.Branches effects [input] [output] := by
        intro c member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨input, by simp, kept⟩
      exact EffectLoopEntry.preserved_ports env effects _ branches
        (by intro c member; obtain rfl := List.mem_singleton.mp member
            exact incoming.exact.scope.ports) output (by simp)
    · change RecordFamilies.Tracks env
        (ScopedRecordContext.placed offset.record above (entry effects imports next).records)
        output.records
      rw [placed_records]
      exact EffectRecordFamilies.reenter env effects _ input output kept incoming.exact.records
  · refine ⟨?_, ?_, ?_, ?_, floors.names⟩
    · intro pair member
      exact (floors.recordCeiling pair member).trans ordered.2.1
    · intro pair member
      exact (floors.physicalFloor pair member).trans ordered.1
    · intro pair member
      exact (floors.recordFloor pair member).trans ordered.2.1
    · intro pair member
      exact (floors.syndromeFloor pair member).trans ordered.2.2.1

theorem allocated (valid : ScopedAllocationContext.Allocated env above depth next.position.bindings)
    (shape : next.position.bindings.ports = newer ++ imports.position.bindings.ports) :
    ScopedAllocationContext.Allocated env above depth
      (entry effects imports next).position.bindings := by
    refine ⟨?_, valid.separated, valid.room⟩
    intro source patch origin member
    obtain ⟨item, member, equal⟩ := List.mem_map.mp member
    cases changed : effects.ports with
    | false =>
        have equal : item = ⟨.prepared source patch, origin⟩ := by
          simpa [port, changed] using! equal
        subst item
        exact valid.covered source patch origin
          (by rw [shape]; exact List.mem_append_right _ member)
    | true =>
        have impossible := congrArg ScopedPortRelocation.Export.entry equal
        cases h : item.entry <;> simp [port, changed, ScopedGuardReturn.port, GuardExports.port, h]
          at impossible

theorem ready (valid : PlacedAllocation.Ready env base above next.position.bindings)
    (shape : next.position.bindings.ports = newer ++ imports.position.bindings.ports)
    (fresh : above < depth) :
    PlacedAllocation.Ready env base above (entry effects imports next).position.bindings :=
  ⟨(allocated (valid.allocated fresh) shape).covered, valid.separated, valid.room⟩

#verify_clean ready

#verify_clean port_move
#verify_clean record_move
#verify_clean placed_ports
#verify_clean placed_records
#verify_clean port_twice
#verify_clean record_twice
#verify_clean entry_idempotent
#verify_clean restore
#verify_clean allocated

end FormalRV.Compile.ScopedEffectLoopEntry
