import FormalRV.Compile.System.Protocol.SystemSelectors
import FormalRV.Compile.System.Physical.SystemPhysicalInstrument
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentTrace
import FormalRV.QParamSpecSys.Machine.DecodeBatching

/-! Explicit classical-only selector reads reuse the existing frame service. Quantum identity
does not erase their duration, bandwidth or decoded-input obligations. Guard selection remains
the existing entry-snapshot operation, following completion of this separately timed read. -/
namespace FormalRV.Compile.SystemGuardRead

set_option autoImplicit false
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument

def operation (bands : List RecordBand) (start : Time) : SysOp :=
  { kind := .pauliFrameUpdate, qubits := [], startAt := start, reads := bands }

theorem read {n : Nat} (arena : SystemEncoder.Block n) (env : Environment)
    (bands : List RecordBand) (start : Time) (physical : arena.reg ≠ .patch)
    (valid : Protocol.bandsValid env bands = true) :
    SystemPhysicalInstrument.read env arena (operation bands start) = some .service := by
  simp [SystemPhysicalInstrument.read, operation, SystemSurgery.annotationsValid,
    Lifetimes.validSites, Lifetimes.keysOf, valid, physical]
  rfl

theorem identity {n : Nat} (arena : SystemEncoder.Block n) (env : Environment)
    (bands : List RecordBand) (start : Time) (physical : arena.reg ≠ .patch)
    (valid : Protocol.bandsValid env bands = true) (offset : Nat)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    SystemPhysicalInstrument.leaf arena env offset (operation bands start) state = .ok [state] := by
  unfold SystemPhysicalInstrument.leaf
  rw [read arena env bands start physical valid]
  rfl

/-- Adding the explicit service leaves the actual quantum guard predicate unchanged. -/
theorem guarded_execution {n : Nat} (arena : SystemEncoder.Block n) (env : Environment)
    (bands : List RecordBand) (start : Time) (physical : arena.reg ≠ .patch)
    (valid : Protocol.bandsValid env bands = true) (offset : Nat)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) (body : SysProg)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset
      (.seq (.op (operation bands start)) (.guard bands body)) state =
      run (SystemPhysicalInstrument.leaf arena) calls env offset (.guard bands body) state := by
  change follow (SystemPhysicalInstrument.leaf arena env offset (operation bands start) state)
    (run (SystemPhysicalInstrument.leaf arena) calls env offset (.guard bands body)) = _
  rw [identity arena env bands start physical valid]
  simp only [follow, collect]
  cases run (SystemPhysicalInstrument.leaf arena) calls env offset (.guard bands body) state <;>
    simp

/-- Even a skipped body leaves its selector service in the trace. -/
theorem skipped_trace {n : Nat} (arena : SystemEncoder.Block n) (env : Environment)
    (bands : List RecordBand) (start : Time) (physical : arena.reg ≠ .patch)
    (valid : Protocol.bandsValid env bands = true) (offset : Nat)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ ×
      List SystemInstrumentTrace.Event)) (body : SysProg)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (disabled : selected env bands state.records = false) :
    run (SystemInstrumentTrace.leaf (SystemPhysicalInstrument.leaf arena)) calls env offset
      (.seq (.op (operation bands start)) (.guard bands body))
      (SystemInstrumentTrace.attach [] state) =
      .ok [SystemInstrumentTrace.attach [⟨env, offset, operation bands start⟩] state] := by
  simp [run, SystemInstrumentTrace.leaf, SystemInstrumentTrace.record,
    SystemInstrumentTransport.stateMap, SystemInstrumentTrace.attach,
    identity arena env bands start physical valid, disabled, follow, collect, pureStep]

theorem duration (timing : SysParams) (env : Environment) (bands : List RecordBand) (start : Time) :
    opHoldNsAt timing env (operation bands start).kind = timing.frameUpdateNs := rfl

theorem bandwidth (timing : SysParams) (env : Environment)
    (bands : List RecordBand) (start : Time) :
    MachineContract.weight timing env .classical (operation bands start) =
      MachineContract.ratePerUs (bandBits env bands) timing.frameUpdateNs := by
  simp [MachineContract.weight, operation, opHoldNsAt, opHoldNs, bandBits]

theorem bandwidth_iff (timing : SysParams) (env : Environment)
    (bands : List RecordBand) (start : Time) (capacity : Nat)
    (positive : 0 < timing.frameUpdateNs) :
    MachineContract.weight timing env .classical (operation bands start) ≤ capacity ↔
      bandBits env bands * 1000 ≤ capacity * timing.frameUpdateNs := by
  rw [bandwidth]
  exact ⟨DecodeBatching.rate_work positive, DecodeBatching.rate_fits positive⟩

theorem decoded_inputs (timing : SysParams) (env : Environment)
    (bands : List RecordBand) (start : Time) (before after : Protocol.State)
    (executed : Protocol.step timing env before (operation bands start) = some after)
    (key : Protocol.RecordKey) (used : key ∈ Protocol.recordKeys env bands) :
    ∃ record ∈ before.records, record.key = key ∧ record.readyAt ≤ start.toNs env ∧
      ∃ doneAt, record.decodedAt = some doneAt ∧ doneAt ≤ start.toNs env := by
  exact Protocol.frame_inputs_are_decoded executed rfl used

/-- Source-linked grouped parity is unchanged by charging the selector before the guard. -/
theorem source_guard {n : Nat} (arena : SystemEncoder.Block n) (env : Environment)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector)
    (bands : List RecordBand) (groups : List (List Protocol.RecordKey)) (start : Time)
    (physical : arena.reg ≠ .patch) (valid : Protocol.bandsValid env bands = true)
    (linked : SystemSelectors.check env seam source bands = true)
    (resolved : SystemSelectors.expectedGroups env seam source = some groups) (offset : Nat)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) (body : SysProg)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset
      (.seq (.op (operation bands start)) (.guard bands body)) state =
      if SystemSelectors.observed state.records groups then
        run (SystemPhysicalInstrument.leaf arena) calls env offset body state
      else .ok [state] := by
  rw [guarded_execution arena env bands start physical valid]
  exact SystemSelectors.checked_guard env seam source bands groups linked resolved
    (SystemPhysicalInstrument.leaf arena) calls offset body state

#verify_clean read
#verify_clean identity
#verify_clean guarded_execution
#verify_clean skipped_trace
#verify_clean duration
#verify_clean bandwidth
#verify_clean bandwidth_iff
#verify_clean decoded_inputs
#verify_clean source_guard

end FormalRV.Compile.SystemGuardRead
