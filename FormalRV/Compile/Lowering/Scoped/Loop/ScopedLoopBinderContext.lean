import FormalRV.Compile.Lowering.Walk.RecordFamilyBinderContext
import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay
import FormalRV.Compile.Lowering.Calls.LoopSourceContext

/-!
# Scoped cursor transport between loop iterations

This module transports the actual scoped cursor across reentry between retained loop iterations
(`transfer`, `transfer_context`, `enter`, `enter_context`). Imported record families and ports are
checked for binder independence (`ports`, `records`, `free`), while resource cursors may advance; no
new record history or allocation witness is an input to this transport.
-/

namespace FormalRV.Compile.ScopedLoopBinderContext

open TranslationValidation (Environment)
open ScopedSequenceRecords (State)
open GuardedPreparationCursor (Cursor)
open EnvironmentTransport (bind)
open ScopedSparseReplay (Invariant)
open ScopedResourceWindows (bases position)

def ports (offset : ProgramRelocation.Offsets) (above : Nat) (state : State) :=
  ScopedPortRelocation.erase
    (state.position.bindings.ports.map (ScopedPortRelocation.move offset.logical above))

def records (offset : ProgramRelocation.Offsets) (above : Nat) (state : State) :=
  ScopedRecordContext.placed offset.record above state.records

def free (binder : String) (offset : ProgramRelocation.Offsets) (above : Nat) (state : State) :
    Bool :=
  (ports offset above state).all (LoopBinderContext.portFree binder) &&
    (records offset above state).all (RecordFamilyBinderContext.free binder)

theorem transfer_context (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context) (binder :
    String) (first second : Nat)
    (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets) (above : Nat)
    (state next : State) (cursor : Cursor)
    (samePorts : ports offset above next = ports offset above state)
    (sameRecords : records offset above next = records offset above state)
    (unused : free binder offset above state = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (valid : Invariant cfg offset above (bind env binder first)
      (LoopSourceContext.bind ctx binder first) state cursor)
    (floors : ScopedResourceContext.Invariant cfg (bind env binder first) offset state cursor)
    (ordered : ReservationTraversal.Ordered
      (bases (bind env binder first) offset (position state))
      (bases (bind env binder second) offset (position next))) :
    Invariant cfg offset above (bind env binder second)
      (LoopSourceContext.bind ctx binder second) next cursor ∧
      ScopedResourceContext.Invariant cfg (bind env binder second) offset next cursor := by
  obtain ⟨portFree, recordFree⟩ := Bool.and_eq_true_iff.mp unused
  refine ⟨⟨valid.bound.trans ordered.2.2.2, ?_⟩, ?_⟩
  · refine ⟨⟨?_, valid.exact.scope.arrays, ?_, ?_⟩, ?_, rfl, valid.exact.family, valid.exact.data⟩
    · exact LoopSourceContext.scalars_rebind env ctx binder first second
        valid.exact.scope.scalars
    · simpa only [LoopBinderContext.eval_free env binder _ cfg.base baseFree] using!
        valid.exact.scope.placement
    · change SymbolicPorts.Tracks _ cursor.family (ports offset above next)
        cursor.addressing.ancilla
      rw [samePorts]
      exact LoopBinderContext.ports env binder first second _ _ _ portFree valid.exact.scope.ports
    · change RecordFamilies.Tracks _ (records offset above next) cursor.records
      rw [sameRecords]
      exact (RecordFamilyBinderContext.tracks env binder second _ _ recordFree).mpr
        ((RecordFamilyBinderContext.tracks env binder first _ _ recordFree).mp valid.exact.records)
  · refine ⟨?_, ?_, ?_, ?_, floors.names⟩
    · intro pair member
      exact (floors.recordCeiling pair member).trans ordered.2.1
    · intro pair member
      exact (floors.physicalFloor pair member).trans ordered.1
    · intro pair member
      exact (floors.recordFloor pair member).trans ordered.2.1
    · intro pair member
      exact (floors.syndromeFloor pair member).trans ordered.2.2.1

theorem transfer (env : Environment) (binder : String) (first second : Nat)
    (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets) (above : Nat)
    (state next : State) (cursor : Cursor)
    (samePorts : ports offset above next = ports offset above state)
    (sameRecords : records offset above next = records offset above state)
    (unused : free binder offset above state = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (valid : Invariant cfg offset above (bind env binder first)
      (CheckedExecution.sourceContext (bind env binder first)) state cursor)
    (floors : ScopedResourceContext.Invariant cfg (bind env binder first) offset state cursor)
    (ordered : ReservationTraversal.Ordered
      (bases (bind env binder first) offset (position state))
      (bases (bind env binder second) offset (position next))) :
    Invariant cfg offset above (bind env binder second)
      (CheckedExecution.sourceContext (bind env binder second)) next cursor ∧
      ScopedResourceContext.Invariant cfg (bind env binder second) offset next cursor := by
  exact transfer_context env (CheckedExecution.sourceContext env) binder first second cfg offset
    above state next cursor samePorts sameRecords unused baseFree valid floors ordered

theorem enter_context (env : Environment) (ctx : FormalRV.QParamPPM.Instrument.Context) (binder :
    String) (value : Nat)
    (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets) (above : Nat)
    (state next : State) (cursor : Cursor)
    (samePorts : ports offset above next = ports offset above state)
    (sameRecords : records offset above next = records offset above state)
    (unused : free binder offset above state = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (valid : Invariant cfg offset above env ctx state cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset state cursor)
    (ordered : ReservationTraversal.Ordered (bases env offset (position state))
      (bases (bind env binder value) offset (position next))) :
    Invariant cfg offset above (bind env binder value)
      (LoopSourceContext.bind ctx binder value) next cursor ∧
      ScopedResourceContext.Invariant cfg (bind env binder value) offset next cursor := by
  obtain ⟨portFree, recordFree⟩ := Bool.and_eq_true_iff.mp unused
  have equivalent := EnvironmentTransport.bind_equivalent env binder
    ((env.vars.lookup binder).getD 0) rfl
  refine ⟨⟨valid.bound.trans ordered.2.2.2, ?_⟩, ?_⟩
  · refine ⟨⟨?_, valid.exact.scope.arrays, ?_, ?_⟩, ?_, rfl, valid.exact.family, valid.exact.data⟩
    · exact LoopSourceContext.scalars_bind valid.exact.scope.scalars binder value
    · simpa only [LoopBinderContext.eval_free env binder _ cfg.base baseFree] using!
        valid.exact.scope.placement
    · change SymbolicPorts.Tracks _ cursor.family (ports offset above next)
        cursor.addressing.ancilla
      rw [samePorts]
      exact LoopBinderContext.ports env binder _ value _ _ _ portFree
        (equivalent.ports.mpr valid.exact.scope.ports)
    · change RecordFamilies.Tracks _ (records offset above next) cursor.records
      rw [sameRecords]
      exact (RecordFamilyBinderContext.tracks env binder value _ _ recordFree).mpr
        valid.exact.records
  · exact ⟨fun pair member ↦ (floors.recordCeiling pair member).trans ordered.2.1,
      fun pair member ↦ (floors.physicalFloor pair member).trans ordered.1,
      fun pair member ↦ (floors.recordFloor pair member).trans ordered.2.1,
      fun pair member ↦ (floors.syndromeFloor pair member).trans ordered.2.2.1, floors.names⟩

theorem enter (env : Environment) (binder : String) (value : Nat)
    (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets) (above : Nat)
    (state next : State) (cursor : Cursor)
    (samePorts : ports offset above next = ports offset above state)
    (sameRecords : records offset above next = records offset above state)
    (unused : free binder offset above state = true)
    (baseFree : IndexScope.absent binder cfg.base = true)
    (valid : Invariant cfg offset above env (CheckedExecution.sourceContext env) state cursor)
    (floors : ScopedResourceContext.Invariant cfg env offset state cursor)
    (ordered : ReservationTraversal.Ordered (bases env offset (position state))
      (bases (bind env binder value) offset (position next))) :
    Invariant cfg offset above (bind env binder value)
      (CheckedExecution.sourceContext (bind env binder value)) next cursor ∧
      ScopedResourceContext.Invariant cfg (bind env binder value) offset next cursor := by
  exact enter_context env (CheckedExecution.sourceContext env) binder value cfg offset above
    state next cursor samePorts sameRecords unused baseFree valid floors ordered

#verify_clean transfer_context
#verify_clean enter_context
#verify_clean transfer
#verify_clean enter

end FormalRV.Compile.ScopedLoopBinderContext
