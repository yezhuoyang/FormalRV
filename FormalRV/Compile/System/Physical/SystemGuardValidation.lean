import FormalRV.Compile.System.Physical.SystemGuardRead
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.QParamSpecSys.Instrument.SystemScheduleFloor

/-! Validate the actual R2 guard boundary without identifying predicate bands with transfer
bands. Empty parity groups stay in the predicate; the compiler omits their empty transfers.
The validator checks the entire selector instruction, including absence of quantum effects.
Body simulation, timestamp dependencies and machine admission remain separate obligations. -/
namespace FormalRV.Compile.SystemGuardValidation

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument

def serviceCheck (env : Environment) (bands : List RecordBand) (op : SysOp) : Bool :=
  decide (op = SystemGuardRead.operation op.reads op.startAt) &&
    decide (Protocol.recordKeys env op.reads = Protocol.recordKeys env bands) &&
    Protocol.bandsValid env op.reads

def check (env : Environment) (seam : Option RecordBand)
    (source : List SystemSelectors.Selector) : SysProg → Bool
  | .seq (.op op) (.guard bands _) =>
      SystemSelectors.check env seam source bands && serviceCheck env bands op
  | _ => false

theorem service_shape (env : Environment) (bands : List RecordBand) (op : SysOp)
    (accepted : serviceCheck env bands op = true) :
    op = SystemGuardRead.operation op.reads op.startAt := by
  simp only [serviceCheck, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.1.1

theorem service_reads (env : Environment) (bands : List RecordBand) (op : SysOp)
    (accepted : serviceCheck env bands op = true) :
    Protocol.recordKeys env op.reads = Protocol.recordKeys env bands := by
  simp only [serviceCheck, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.1.2

theorem service_valid (env : Environment) (bands : List RecordBand) (op : SysOp)
    (accepted : serviceCheck env bands op = true) :
    Protocol.bandsValid env op.reads = true := by
  simp only [serviceCheck, Bool.and_eq_true] at accepted
  exact accepted.2

/-- Successful source validation fixes the original grouped XOR predicate and service shape. -/
theorem checked_shape (env : Environment) (seam : Option RecordBand)
    (source : List SystemSelectors.Selector) (target : SysProg)
    (accepted : check env seam source target = true) :
    ∃ op bands body, target = .seq (.op op) (.guard bands body) ∧
      SystemSelectors.check env seam source bands = true ∧ serviceCheck env bands op = true := by
  cases target <;> try contradiction
  rename_i first second
  cases first <;> try contradiction
  cases second <;> try contradiction
  simp only [check, Bool.and_eq_true] at accepted
  exact ⟨_, _, _, rfl, accepted⟩

theorem service_identity {n : Nat} (arena : SystemEncoder.Block n) (env : Environment)
    (bands : List RecordBand) (op : SysOp) (physical : arena.reg ≠ .patch)
    (accepted : serviceCheck env bands op = true) (offset : Nat)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    SystemPhysicalInstrument.leaf arena env offset op state = .ok [state] := by
  have identity := SystemGuardRead.identity arena env op.reads op.startAt physical
    (service_valid env bands op accepted) offset state
  rwa [← service_shape env bands op accepted] at identity

/-- All outcomes, errors and the entry snapshot are retained. No body proof is duplicated. -/
theorem checked_execution {n : Nat} (arena : SystemEncoder.Block n) (env : Environment)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector)
    (op : SysOp) (bands : List RecordBand) (body : SysProg)
    (groups : List (List Protocol.RecordKey)) (physical : arena.reg ≠ .patch)
    (accepted : check env seam source (.seq (.op op) (.guard bands body)) = true)
    (resolved : SystemSelectors.expectedGroups env seam source = some groups)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) (offset : Nat)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls env offset
      (.seq (.op op) (.guard bands body)) state =
      if SystemSelectors.observed state.records groups then
        run (SystemPhysicalInstrument.leaf arena) calls env offset body state else .ok [state] := by
  simp only [check, Bool.and_eq_true] at accepted
  change follow (SystemPhysicalInstrument.leaf arena env offset op state) _ = _
  rw [service_identity arena env bands op physical accepted.2]
  have predicate := SystemSelectors.checked_guard env seam source bands groups accepted.1
    resolved (SystemPhysicalInstrument.leaf arena) calls offset body state
  simp only [follow, collect]
  rw [predicate]
  split <;> simp_all

/-- Machine bandwidth charges exactly the source selector payload, even for a skipped guard. -/
theorem service_bandwidth (timing : SysParams) (env : Environment)
    (bands : List RecordBand) (op : SysOp) (accepted : serviceCheck env bands op = true)
    (capacity : Nat) (positive : 0 < timing.frameUpdateNs) :
    MachineContract.weight timing env .classical op ≤ capacity ↔
      (Protocol.recordKeys env bands).length * 1000 ≤ capacity * timing.frameUpdateNs := by
  have bound := SystemGuardRead.bandwidth_iff timing env op.reads op.startAt capacity positive
  rw [← service_shape env bands op accepted] at bound
  rw [← IdentityTransport.record_count, service_reads env bands op accepted] at bound
  exact bound

/-- Every requested key must already be decoded; the predicate being false does not waive this. -/
theorem service_decoded (timing : SysParams) (env : Environment)
    (bands : List RecordBand) (op : SysOp) (accepted : serviceCheck env bands op = true)
    (before after : Protocol.State) (executed : Protocol.step timing env before op = some after)
    (key : Protocol.RecordKey) (used : key ∈ Protocol.recordKeys env bands) :
    ∃ record ∈ before.records, record.key = key ∧ record.readyAt ≤ op.startAt.toNs env ∧
      ∃ doneAt, record.decodedAt = some doneAt ∧ doneAt ≤ op.startAt.toNs env := by
  have kind : op.kind = .pauliFrameUpdate :=
    congrArg SysOp.kind (service_shape env bands op accepted)
  apply Protocol.frame_inputs_are_decoded executed kind
  rwa [service_reads env bands op accepted]

/-- The transfer is linked to the QEC selector itself, not merely to another target field. -/
theorem source_reads (env : Environment) (seam : Option RecordBand)
    (source : List SystemSelectors.Selector) (op : SysOp) (bands : List RecordBand)
    (body : SysProg) (groups : List (List Protocol.RecordKey))
    (accepted : check env seam source (.seq (.op op) (.guard bands body)) = true)
    (resolved : SystemSelectors.expectedGroups env seam source = some groups) :
    Protocol.recordKeys env op.reads = groups.flatten := by
  simp only [check, Bool.and_eq_true] at accepted
  have same := SystemSelectors.check_sound env seam source bands accepted.1
  rw [resolved] at same
  rw [Option.some.inj same, service_reads env bands op accepted.2]
  simp [Protocol.recordKeys, List.flatMap_def]

/-- A proved body remains opaque: lift its one local contract across the validated boundary. -/
theorem body_contract {n : Nat} (arena : SystemEncoder.Block n) (env : Environment)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector)
    (op : SysOp) (bands : List RecordBand) (body : SysProg)
    (groups : List (List Protocol.RecordKey)) (physical : arena.reg ≠ .patch)
    (accepted : check env seam source (.seq (.op op) (.guard bands body)) = true)
    (resolved : SystemSelectors.expectedGroups env seam source = some groups)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) (offset : Nat)
    (inv : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ) → Prop)
    (sourceBody : Step (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (proved : StepContract inv sourceBody
      (run (SystemPhysicalInstrument.leaf arena) calls env offset body)) :
    StepContract inv (fun state ↦ if SystemSelectors.observed state.records groups then
      sourceBody state else pureStep state)
      (run (SystemPhysicalInstrument.leaf arena) calls env offset
        (.seq (.op op) (.guard bands body))) := by
  intro state valid
  rw [checked_execution arena env seam source op bands body groups physical accepted resolved]
  dsimp only
  split
  · exact proved state valid
  · exact pureStep_contract inv state valid

/-- Check the explicit selector's duration and the entire body's earliest-start fence.
Opaque children are checked at their call entry; their internal proofs remain local. -/
def scheduledCheck (timing : SysParams) (env : Environment) (offset : Nat)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector) (target : SysProg) : Bool :=
  check env seam source target && match target with
  | .seq (.op op) (.guard _ body) => MachineContract.timed timing env op &&
      SystemScheduleFloor.check (offset + op.startAt.toNs env + timing.frameUpdateNs)
        env offset body
  | _ => false

theorem scheduled_source (timing : SysParams) (env : Environment) (offset : Nat)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector) (target : SysProg)
    (accepted : scheduledCheck timing env offset seam source target = true) :
    check env seam source target = true := by
  simp only [scheduledCheck, Bool.and_eq_true] at accepted
  exact accepted.1

theorem scheduled_fence (timing : SysParams) (env : Environment) (offset : Nat)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector)
    (op : SysOp) (bands : List RecordBand) (body : SysProg)
    (accepted : scheduledCheck timing env offset seam source
      (.seq (.op op) (.guard bands body)) = true) :
    0 < timing.frameUpdateNs ∧
      SystemScheduleFloor.check (offset + op.startAt.toNs env + timing.frameUpdateNs)
        env offset body = true := by
  have linked := scheduled_source timing env offset seam source _ accepted
  simp only [check, Bool.and_eq_true] at linked
  have kind : op.kind = .pauliFrameUpdate := congrArg SysOp.kind
    (service_shape env bands op linked.2)
  simp only [scheduledCheck, Bool.and_eq_true] at accepted
  refine ⟨?_, accepted.2.2⟩
  simpa [MachineContract.timed, kind, opHoldNsAt, opHoldNs] using accepted.2.1

/-- A reached body trace respects the selector finish, through arbitrary nested loops/calls. -/
theorem scheduled_trace (timing : SysParams) (env : Environment) (offset : Nat)
    (seam : Option RecordBand) (source : List SystemSelectors.Selector)
    (op : SysOp) (bands : List RecordBand) (body : SysProg)
    (accepted : scheduledCheck timing env offset seam source
      (.seq (.op op) (.guard bands body)) = true)
    (original : Leaf α) (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (state : State α) (outputs : List (State (α × List SystemInstrumentTrace.Event)))
    (success : execute (SystemInstrumentTrace.leaf original) gadgets globals fuel env offset
      body (SystemInstrumentTrace.attach [] state) = .ok outputs) :
    ∀ next ∈ outputs,
      SystemScheduleFloor.After (offset + op.startAt.toNs env + timing.frameUpdateNs) next := by
  apply SystemScheduleFloor.checked_trace _ original gadgets globals fuel env offset body
    (scheduled_fence timing env offset seam source op bands body accepted).2
    (SystemInstrumentTrace.attach [] state) _ outputs success
  intro event member
  cases member

#verify_clean service_shape
#verify_clean service_reads
#verify_clean service_valid
#verify_clean checked_shape
#verify_clean service_identity
#verify_clean checked_execution
#verify_clean service_bandwidth
#verify_clean service_decoded
#verify_clean source_reads
#verify_clean body_contract
#verify_clean scheduled_source
#verify_clean scheduled_fence
#verify_clean scheduled_trace

end FormalRV.Compile.SystemGuardValidation
