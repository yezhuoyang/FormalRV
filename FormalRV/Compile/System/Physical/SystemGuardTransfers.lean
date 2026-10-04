import FormalRV.Compile.System.Physical.SystemGuardOptional
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths

/-! Parallel classical reads keep their individual syscall boundaries. Shared records across
groups are allowed; every individual transfer is still validated strictly. The source guard's
parity groups are never normalized into a union of records. -/
namespace FormalRV.Compile.SystemGuardTransfers

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentTrace SystemInstrumentPaths
set_option autoImplicit false

def operations (bands : List RecordBand) (start : Time) : List SysOp :=
  bands.map (fun band ↦ SystemGuardRead.operation [band] start)

def before (bands : List RecordBand) (start : Time) (body : SysProg) : SysProg :=
  bands.foldr (fun band rest ↦ .seq (.op (SystemGuardRead.operation [band] start)) rest) body

def events (env : Environment) (offset : Nat) (bands : List RecordBand) (start : Time) :
    List Event := (operations bands start).map (fun op ↦ ⟨env, offset, op⟩)

/-- Local validity is required for each read, not for their concatenation. -/
theorem execution {n : Nat} (arena : SystemEncoder.Block n) (physical : arena.reg ≠ .patch)
    (env : Environment) (bands : List RecordBand) (start : Time)
    (valid : ∀ band ∈ bands, Protocol.bandsValid env [band] = true)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (body : SysProg)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset (before bands start body) state =
      run (SystemPhysicalInstrument.leaf arena) calls env offset body state := by
  induction bands with
  | nil => rfl
  | cons band bands ih =>
    change run _ _ _ _ (.seq (.op _) (before bands start body)) _ = _
    rw [SystemGuardOptional.prepend_identity (SystemPhysicalInstrument.leaf arena)
      calls env offset (.op (SystemGuardRead.operation [band] start)) _ state
      (SystemGuardRead.identity arena env [band] start physical
        (valid band (by simp)) offset state)]
    exact ih (fun b member ↦ valid b (by simp [member]))

/-- Every executed path retains every read occurrence, followed by exactly one caller path. -/
theorem paths_before (calls : CallLanguages) (env : Environment) (offset : Nat)
    (bands : List RecordBand) (start : Time) (body : SysProg) (trace : List Event) :
    paths calls env offset (before bands start body) trace ↔
      ∃ tail, paths calls env offset body tail ∧ trace = events env offset bands start ++ tail := by
  induction bands generalizing trace with
  | nil => simp [before, events, operations]
  | cons band bands ih =>
    simp only [before, List.foldr_cons, paths, append]
    constructor
    · rintro ⟨a, b, rfl, allowed, rfl⟩
      obtain ⟨tail, permitted, rfl⟩ := (ih b).mp allowed
      exact ⟨tail, permitted, rfl⟩
    · rintro ⟨tail, permitted, rfl⟩
      exact ⟨_, _, rfl, (ih _).mpr ⟨tail, permitted, rfl⟩, rfl⟩

theorem original_traffic (env : Environment) (bands : List RecordBand) (start : Time) :
    ((operations bands start).flatMap (fun op ↦ Protocol.recordKeys env op.reads)) =
      Protocol.recordKeys env bands := by
  induction bands with
  | nil => rfl
  | cons band bands ih =>
    simpa [operations, SystemGuardRead.operation, Protocol.recordKeys] using
      congrArg (Protocol.bandKeys env band ++ ·) ih

/-- Capacity cannot deduplicate a record that appears in two separate transfers. -/
theorem instantaneous_classical (timing : SysParams) (env : Environment)
    (bands : List RecordBand) (start : Time) (positive : 0 < timing.frameUpdateNs) :
    Laws.loadAt (MachineContract.weight timing env .classical)
      (MachineContract.traceWindows timing env (operations bands start)) (start.toNs env) =
      (bands.map (fun band ↦ MachineContract.ratePerUs (band.lenOf env)
        timing.frameUpdateNs)).sum := by
  simp [Laws.loadAt, Laws.covers, MachineContract.traceWindows, operations,
    SystemGuardRead.operation, List.filter_map, Function.comp_def, MachineContract.weight, bandBits,
    opHoldNsAt, opHoldNs, positive]

theorem admitted_bandwidth (timing : SysParams) (env : Environment)
    (bands : List RecordBand) (start : Time) (supply : MachineContract.Supply) (qubits : Nat)
    (positive : 0 < timing.frameUpdateNs)
    (accepted : MachineContract.check timing env supply qubits (operations bands start) = true) :
    (bands.map (fun band ↦ MachineContract.ratePerUs (band.lenOf env)
      timing.frameUpdateNs)).sum ≤ supply.classicalBitsPerUs := by
  rw [← instantaneous_classical timing env bands start positive]
  exact MachineContract.check_service_bound timing env supply qubits _ accepted .classical _

theorem source_guard {n : Nat} (arena : SystemEncoder.Block n) (physical : arena.reg ≠ .patch)
    (env : Environment) (seam : Option RecordBand) (source : List SystemSelectors.Selector)
    (transfers predicate : List RecordBand) (groups : List (List Protocol.RecordKey)) (start : Time)
    (valid : ∀ band ∈ transfers, Protocol.bandsValid env [band] = true)
    (linked : SystemSelectors.check env seam source predicate = true)
    (resolved : SystemSelectors.expectedGroups env seam source = some groups)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (body : SysProg)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset
      (before transfers start (.guard predicate body)) state =
      if SystemSelectors.observed state.records groups then
        run (SystemPhysicalInstrument.leaf arena) calls env offset body state
      else .ok [state] := by
  rw [execution arena physical env transfers start valid calls offset (.guard predicate body) state]
  exact SystemSelectors.checked_guard env seam source predicate groups linked resolved
    (SystemPhysicalInstrument.leaf arena) calls offset body state

/-- Reusable straight-line prefix assembly for the existing scoped path semantics. -/
theorem paths_ops (calls : CallLanguages) (env : Environment) (offset : Nat)
    (ops : List SysOp) (body : SysProg) (trace : List Event) :
    paths calls env offset (ops.foldr (fun op rest ↦ .seq (.op op) rest) body) trace ↔
      ∃ tail, paths calls env offset body tail ∧
        trace = ops.map (fun op ↦ (⟨env, offset, op⟩ : Event)) ++ tail := by
  induction ops generalizing trace with
  | nil => simp
  | cons op ops ih =>
    simp only [List.foldr_cons, paths, append]
    constructor
    · rintro ⟨a, b, rfl, allowed, rfl⟩
      obtain ⟨tail, permitted, rfl⟩ := (ih b).mp allowed
      exact ⟨tail, permitted, rfl⟩
    · rintro ⟨tail, permitted, rfl⟩
      exact ⟨_, _, rfl, (ih _).mpr ⟨tail, permitted, rfl⟩, rfl⟩

#verify_clean execution
#verify_clean paths_before
#verify_clean original_traffic
#verify_clean instantaneous_classical
#verify_clean admitted_bandwidth
#verify_clean source_guard
#verify_clean paths_ops

end FormalRV.Compile.SystemGuardTransfers
