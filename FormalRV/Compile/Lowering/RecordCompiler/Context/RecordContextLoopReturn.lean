import FormalRV.Compile.Lowering.RecordCompiler.Context.RecordContextLoopLowering
import FormalRV.Compile.Lowering.RecordCompiler.Context.RecordContextPorts

/-!
# Return of a retained recursive loop to its caller

This module returns a retained recursive loop to its caller with exact active-port and recursive record
histories: `core` and `after` give the returned state, and `positions`, `ready`, `tracked_ports`, `leave` and
`correct` prove it. The flat record cache is cleared; nested records live in the recursive summary used by
subsequent record-context lowering, without a false scalar projection.
-/

namespace FormalRV.Compile.RecordContextLoopReturn

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open RecordContextLowering (State)
open RecordContextLoopLowering (Result)
open ScopedLoopIterations (environment)
open ScopedResourceWindows (bases position)
open EnvironmentTransport (bind)

def core (binder : String) (lo hi pitch : IdxExpr) (returnDepth : Nat)
    (caller before after : ScopedSequenceRecords.State) : ScopedSequenceRecords.State :=
  let allocation := ScopedLoopReservation.close caller.position.bindings returnDepth lo hi pitch
    before after
  ⟨⟨{ allocation with records := [] },
    { LoopExitPosition.close binder lo hi (position before) with
      serial := after.position.position.serial }⟩, ⟨[], rfl⟩⟩

def after (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi
    source) (returnDepth : Nat) : State :=
  ⟨core binder lo hi result.budget.logical.bound.upper returnDepth caller.core result.entry.core
    result.body.after.core, .seq caller.records result.summary⟩

theorem positions (env : Environment) (binder : String) (lo hi pitch : IdxExpr)
    (offset : ProgramRelocation.Offsets) (returnDepth : Nat)
    (caller before after : ScopedSequenceRecords.State)
    (free : ScopedLoopExitState.offsetFree binder offset = true)
    (layout : ScopedLoopExitState.layout binder lo pitch caller before = true) :
    bases env offset (position (core binder lo hi pitch returnDepth caller before after)) =
      bases (bind env binder (env.eval lo + (env.eval hi - env.eval lo))) offset
        (position before) :=
  ScopedLoopExitState.positions env binder lo hi pitch offset 0 0 returnDepth caller before after
    free layout

theorem ready (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi
    source) (returnDepth : Nat) (env : Environment) (fresh : above < returnDepth)
    (valid : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings) :
    PlacedAllocation.Ready env offset.logical above
      (after result returnDepth).core.position.bindings :=
  let returned := ScopedLoopReservation.ready valid fresh lo hi result.budget.logical.bound.upper
    result.entry.core result.body.after.core
  ⟨returned.covered, returned.separated, returned.room⟩

theorem tracked_ports {after : List ScopedPortRelocation.Export}
    (delta : ScopedPortHistory.Relates env offset above before after input output)
    (tracked : SymbolicPorts.Tracks env input.family
      (ScopedPortRelocation.erase (before.map (ScopedPortRelocation.move offset above)))
      input.addressing.ancilla) :
    SymbolicPorts.Tracks env output.family
      (ScopedPortRelocation.erase (after.map (ScopedPortRelocation.move offset above)))
      output.addressing.ancilla := by
  obtain ⟨family, actual, shape, valid, same⟩ := delta
  let placed := actual.map (fun item ↦ ((ScopedPortRelocation.move offset above item.1).entry,
    item.2))
  have represented : ∀ item ∈ placed, SymbolicPorts.Represents env input.family item.1 item.2 := by
    intro item member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    exact valid original present
  have appended := tracked.prepend env input.family _ _ placed represented
  rw [family, same, shape]
  simpa only [placed, ScopedPortRelocation.erase, List.map_append, List.map_map,
    SymbolicPorts.history, ScopedPortHistory.writes, List.flatMap_map, Function.comp_def]
    using appended

theorem leave (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi
    source) (returnDepth : Nat) (env : Environment) (ctx : Instrument.Context) (cursor : Cursor)
    (scalars : LoopSourceContext.Scalars env ctx) (arrays : ctx.aenv = env.arrays)
    (valid : ScopedSparseReplay.Invariant cfg offset above
      (bind env binder (env.eval lo + (env.eval hi - env.eval lo)))
      (LoopSourceContext.bind ctx binder (env.eval lo + (env.eval hi - env.eval lo)))
      result.entry.core cursor)
    (floors : ScopedResourceContext.Invariant cfg
      (bind env binder (env.eval lo + (env.eval hi - env.eval lo))) offset result.entry.core cursor)
    (ports : SymbolicPorts.Tracks env cursor.family
      (ScopedLoopBinderContext.ports offset above (after result returnDepth).core)
      cursor.addressing.ancilla) :
    ScopedSparseReplay.Invariant cfg offset above env ctx (after result returnDepth).core cursor ∧
      ScopedResourceContext.Invariant cfg env offset (after result returnDepth).core cursor := by
  have same := positions env binder lo hi result.budget.logical.bound.upper offset returnDepth
    caller.core result.entry.core result.body.after.core result.budget.offsetFree
    result.budget.returnLayout
  have logical := congrArg ReservationTraversal.Bases.logical same
  have physical := congrArg ReservationTraversal.Bases.physical same
  have record := congrArg ReservationTraversal.Bases.record same
  have syndrome := congrArg ReservationTraversal.Bases.syndrome same
  refine ⟨⟨valid.bound.trans (le_of_eq logical.symm), ?_⟩, ?_⟩
  · exact ⟨⟨scalars, arrays, by
      simpa only [LoopBinderContext.eval_free env binder _ cfg.base result.baseFree] using
        valid.exact.scope.placement, ports⟩, RecordFamilies.Tracks.empty _ _, rfl,
      valid.exact.family, valid.exact.data⟩
  · exact ⟨fun pair member ↦ record.symm ▸ floors.recordCeiling pair member,
      fun pair member ↦ physical.symm ▸ floors.physicalFloor pair member,
      fun pair member ↦ record.symm ▸ floors.recordFloor pair member,
      fun pair member ↦ syndrome.symm ▸ floors.syndromeFloor pair member, floors.names⟩

theorem correct
    (result : Result cfg scope offset above depth serial caller gadgets decls binder lo hi
    source) (env : Environment) (ctx : Instrument.Context)
    (sourceLo sourceHi : FormalRV.Shor.Program.GateLang.GExpr)
    (loweredLo : SourceIndex.lower sourceLo = some lo)
    (loweredHi : SourceIndex.lower sourceHi = some hi)
    (ready : PlacedAllocation.Ready env offset.logical above caller.core.position.bindings)
    (data : cfg.dataFamily ≠ "LogicalAncilla") (positive : 0 < cfg.code.k) (rounds : 0 < cfg.code.d)
    (held : SymbolicSelectorRange.Holds env scope) (names : ChoiceSpine.Fresh env)
    (inputs : List Cursor) (nonempty : inputs ≠ []) (returnDepth : Nat)
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx caller.core c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset caller.core c)
    (tracked : ∀ c ∈ inputs, RecursiveRecordSummary.Tracks env caller.records c.records)
    (fuel : Nat) :
    ∃ outputs, SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx (.forRange binder sourceLo sourceHi source))
      (DynamicPreparationMatch.spine (result.tree env)) outputs ∧
      (∀ c ∈ outputs, ScopedSparseReplay.Invariant cfg offset above env ctx
        (after result returnDepth).core c) ∧
      (∀ c ∈ outputs, ScopedResourceContext.Invariant cfg env offset
        (after result returnDepth).core c) ∧
      (∀ final ∈ outputs, ∃ initial ∈ inputs,
        RecursiveRecordHistory.Execution env result.summary initial.records final.records) ∧
      (∀ c ∈ outputs,
        RecursiveRecordSummary.Tracks env (after result returnDepth).records c.records) ∧
      ScopedPortHistory.Branches env offset.logical above caller.core.position.bindings.ports
        (after result returnDepth).core.position.bindings.ports inputs outputs := by
  have entered := fun c member ↦ result.initial_context env ctx c (valid c member)
    (floors c member) (tracked c member)
  have lexical := ScopedLoopEnvironment.iteration env binder lo hi scope result.hygiene
    result.budget.logical.lowerFree held names
  have iterationReady := PlacedLoopAdmission.iterations env binder lo offset.logical
    caller.core.position.bindings.next result.budget.logical.bound.upper above
    result.entry.core.position.bindings result.admission result.budget.logical.lowerFree
    result.budget.logical.initialFree result.budget.logical.bound.upper_free
    result.budget.logical.layout (result.initial_ready env ready)
  obtain ⟨cursors, origin, invariants, steps⟩ := RecordContextLoopExecution.histories result.lowered
    env ctx binder (env.eval lo) (env.eval hi - env.eval lo) result.unused result.recordFree
    result.baseFree (fun i _ ↦ iterationReady i) result.fresh data positive rounds
    (fun i inside ↦ (lexical i inside).1) (fun i inside ↦ (lexical i inside).2) fuel
    (fun i inside ↦ result.budget.ordered env i inside) inputs nonempty
    (fun c member ↦ (entered c member).1) (fun c member ↦ (entered c member).2.1)
    (fun c member ↦ (entered c member).2.2)
  have portSteps (i : Nat) (inside : i < env.eval hi - env.eval lo) :=
    RecordContextPorts.of_replay result.lowered (environment env binder (env.eval lo) i)
      (LoopSourceContext.iteration ctx binder (env.eval lo) i) (cursors i)
      (invariants i (Nat.le_of_lt inside)).1
      (fun c member ↦ ((invariants i (Nat.le_of_lt inside)).2 c member).1)
      (fun c member ↦ ((invariants i (Nat.le_of_lt inside)).2 c member).2.1)
      (fun c member ↦ ((invariants i (Nat.le_of_lt inside)).2 c member).2.2)
      (iterationReady i) result.fresh data positive rounds (lexical i inside).1
      (lexical i inside).2 fuel (steps i inside).1
  have ports := ScopedLoopPortHistory.returned
    (fun i ↦ environment env binder (env.eval lo) i) env result.entry.core result.body.after.core
    offset.logical above returnDepth lo hi cursors portSteps caller.core.position.bindings.ports
  obtain ⟨input, member⟩ := List.exists_mem_of_ne_nil inputs nonempty
  have replay := RecordContextLoopExecution.source_range result.lowered env ctx
    (valid input member).exact.scope.scalars (valid input member).exact.scope.arrays binder
    sourceLo sourceHi lo hi loweredLo loweredHi fuel cursors (fun i inside ↦ (steps i inside).1)
  have histories := RecordContextLoopExecution.range_records env binder lo hi
    (RecursiveRecordExtension.since result.entry.records result.body.after.records) cursors
    (fun i inside ↦ (steps i inside).2)
  rw [origin] at replay ports histories
  have returned (c : Cursor) (member : c ∈ cursors (env.eval hi - env.eval lo)) :
      ScopedSparseReplay.Invariant cfg offset above env ctx (after result returnDepth).core c ∧
        ScopedResourceContext.Invariant cfg env offset (after result returnDepth).core c := by
    obtain ⟨initial, present, delta⟩ := ports c member
    exact leave result returnDepth env ctx c (valid input ‹input ∈ inputs›).exact.scope.scalars
      (valid input ‹input ∈ inputs›).exact.scope.arrays
      ((invariants _ le_rfl).2 c member).1 ((invariants _ le_rfl).2 c member).2.1
      (tracked_ports delta (valid initial present).exact.scope.ports)
  refine ⟨_, replay, fun c member ↦ (returned c member).1,
    (fun c member ↦ (returned c member).2), histories, ?_, ports⟩
  intro c member
  obtain ⟨initial, present, execution⟩ := histories c member
  exact execution.tracks (tracked initial present)

#verify_clean positions
#verify_clean ready
#verify_clean tracked_ports
#verify_clean leave
#verify_clean correct

end FormalRV.Compile.RecordContextLoopReturn
