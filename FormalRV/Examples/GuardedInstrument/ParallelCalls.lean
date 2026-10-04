import FormalRV.Examples.GuardedInstrument.FixedInterfaces
import FormalRV.QParamSpecSys.Guarded.GuardedScheduledResources
import FormalRV.QParamSpecSys.Services.BandwidthVolume
import FormalRV.QParamSpecSys.Execution.InterleavingMerge
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA

/-! Two opaque measured/decoded/guarded calls overlap. Each branch is proved locally; the global
lifetime and protocol runs follow from disjoint interleaving, not whole-program evaluation.
Full call reservations and exact source instantiation are checked separately. -/
namespace FormalRV.Examples.GuardedInstrument.ParallelCalls
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open SystemInstrumentPaths SystemInstrumentTrace GadgetServices GuardedCallInterface
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_def source from "FormalRV/Examples/GuardedInstrument/parallel_calls.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GuardedInstrument/parallel_calls.sysprog"
sys_contract_fields specFields "spec" from
  "FormalRV/Examples/GuardedInstrument/parallel_calls.sysprog"

def timing := DynamicPaths.FF.timing
def env : String → Nat := Materialize.envOf []
def supply : MachineContract.Supply :=
  { DynamicPaths.FF.supply with qubits := 2, decoders := 2, gates := 2, classicalBitsPerUs := 8 }
def port (right : Bool) : Nat := if right then 1 else 0
def quantum (right : Bool) : List Lifetimes.Key := [(.data, port right)]
def classical (right : Bool) : List Protocol.RecordKey := [(.c, port right)]
def profile : Profile := ⟨1, 0, 1, 4, 0, 0⟩
def window : Reservation := ⟨0, 2400, profile⟩
def parent : Reservation := ⟨0, 2400, ⟨2, 0, 2, 8, 0, 0⟩⟩

def measured : SysOp :=
  { kind := .measure 1, qubits := [Site.dataAt (.var "q")],
    writes := [⟨.var "q", .var "q", .c⟩], startAt := ⟨.lit 0, .ns⟩ }
def decoded : SysOp :=
  { kind := .decodeSyndrome (.lit 1), qubits := [], reads := measured.writes,
    startAt := ⟨.lit 500, .ns⟩ }
def frame : SysOp := SystemGuardRead.operation measured.writes ⟨.lit 2000, .ns⟩
def pulse : SysOp :=
  { kind := .gate1q 0, qubits := measured.qubits, startAt := ⟨.lit 2250, .ns⟩ }
def chosen (bit : Bool) : List SysOp := [measured, decoded, frame] ++ if bit then [pulse] else []
def body : SysProg :=
  .seq (.op measured) (.seq (.op decoded) (.seq (.op frame) (.guard measured.writes (.op pulse))))
def ops (right bit : Bool) : List SysOp :=
  (chosen bit).map (Materialize.instantiateOp [("q", port right)] 0)
def events (right bit : Bool) : List SystemInstrumentTrace.Event :=
  (chosen bit).map (fun op ↦ ⟨Materialize.envOf [("q", port right)], 0, op⟩)

theorem source_shape :
    (source.gadgets.get ⟨0, by decide +kernel⟩).body = body ∧
    source.body = .seq (.call "probe" [.lit 0] ⟨.lit 0, .ns⟩)
      (.call "probe" [.lit 1] ⟨.lit 0, .ns⟩) := by decide +kernel

theorem reifies (right bit : Bool) : Reifies (events right bit) (ops right bit) :=
  reifies_map [("q", port right)] 0 (chosen bit) (by cases right <;> cases bit <;> decide +kernel)

theorem gadget_paths (right : Bool) (trace : List SystemInstrumentTrace.Event)
    (allowed : paths BranchResources.noCalls (Materialize.envOf [("q", port right)]) 0
      (source.gadgets.get ⟨0, by decide +kernel⟩).body trace) :
    ∃ bit : Bool, trace = events right bit := by
  rw [source_shape.1] at allowed
  rcases allowed with ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, (rfl | rfl), rfl⟩, rfl⟩, rfl⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

def interface (right : Bool) : Interface where
  reservation := window
  ordered := by decide +kernel
  borrowed := quantum right
  privateKeys := []
  privateSlots := 0

def implementation (right bit : Bool) : Implementation timing env
    (VerifiedResources.factoryDemand []) (interface right) (Protocol.initial [])
    (events right bit) where
  body := {
    ops := ops right bit
    reifies := reifies right bit
    execution := {
      memoryAfter := (Lifetimes.run timing env (ops right bit)
        (Lifetimes.initial (quantum right))).getD (Lifetimes.initial [])
      protocolAfter := (Protocol.run timing env (ops right bit)
        (Protocol.initial [])).getD (Protocol.initial [])
      lifetime := by cases right <;> cases bit <;> decide +kernel
      protocol := by cases right <;> cases bit <;> decide +kernel
      peakBound := by cases right <;> cases bit <;> decide +kernel } }
  services := by cases right <;> cases bit <;> decide +kernel
  footprint := by cases right <;> cases bit <;> decide +kernel
  noBorrowedRelease := by cases right <;> cases bit <;> decide +kernel
  validReturn := by cases right <;> cases bit <;> decide +kernel

def service (right bit : Bool) :
    GuardedServiceAssembly.Implementation timing env [] window (events right bit) where
  ops := ops right bit
  reifies := reifies right bit
  services := (implementation right bit).services
  supported := by cases right <;> cases bit <;> decide +kernel
  factoryFits := by cases right <;> cases bit <;> decide +kernel
  timed := by cases right <;> cases bit <;> decide +kernel

def combinedService (a b : Bool) : GuardedServiceAssembly.Implementation timing env [] parent
    (events false a ++ events true b) :=
  GuardedScheduledResources.parallelServices (service false a) (service true b) parent
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro axis; cases axis <;> decide +kernel)

def raw (a b : Bool) := ops false a ++ ops true b
def order (a b : Bool) : List Nat :=
  let n := (ops false a).length
  [0, n, 1, n + 1, 2, n + 2] ++ (if a then [3] else []) ++ (if b then [n + 3] else [])
def schedule (a b : Bool) : IndexedSchedule.Witness env (raw a b) :=
  (IndexedSchedule.read env (raw a b) (order a b)).get
    (by cases a <;> cases b <;> decide +kernel)
def ordered (a b : Bool) := IndexedSchedule.select (raw a b) (schedule a b).order

theorem automatic_order (a b : Bool) :
    ordered a b = InterleavingMerge.merge env (ops false a) (ops true b) := by
  cases a <;> cases b <;> decide +kernel

theorem weave (a b : Bool) :
    LifetimeInterleaving.Weave (ops false a) (ops true b) (ordered a b) := by
  rw [automatic_order]
  exact InterleavingMerge.merge_weave _ _ _

theorem named_order_preserved (a b : Bool) :
    ScheduledResources.preservesNamedOrder env (raw a b) (schedule a b) = true := by
  cases a <;> cases b <;> decide +kernel

theorem ssa_preserved (a b : Bool) : WholeTraceSSA.check env (ordered a b) = true := by
  apply WholeTraceSSA.reordered_checked (schedule a b).ops_perm.symm
  apply WholeTraceSSA.complete
  cases a <;> cases b <;> decide +kernel

theorem declared_ports (a b : Bool) :
    (ordered a b).all (VerifiedResources.withinDeclarations env
      (source.totals.get (by decide +kernel))) = true := by
  cases a <;> cases b <;> decide +kernel

/-- Only the two local runs are evaluated. The root's exact returns come from composition. -/
theorem composed (a b : Bool) :
    ∃ result : ExecutionComposition.Certificate timing env (ordered a b)
      (Lifetimes.initial (VerifiedResources.dataInputs 2)) (Protocol.initial []) 2,
      result.memoryAfter.live.Perm
        ((implementation false a).body.execution.memoryAfter.live ++
         (implementation true b).body.execution.memoryAfter.live) ∧
      result.protocolAfter.records.Perm
        ((implementation false a).body.execution.protocolAfter.records ++
         (implementation true b).body.execution.protocolAfter.records) ∧
      result.protocolAfter.routes.Perm
        ((implementation false a).body.execution.protocolAfter.routes ++
         (implementation true b).body.execution.protocolAfter.routes) := by
  apply ExecutionComposition.parallel
    (leftQ := quantum false) (rightQ := quantum true)
    (leftC := classical false) (rightC := classical true)
    (implementation false a).body.execution (implementation true b).body.execution
    (by simp [quantum, port]) (by simp [classical, port]) (weave a b)
  all_goals
    cases a <;> cases b
    all_goals
      first
      | unfold LifetimeInterleaving.covers; decide +kernel
      | unfold LifetimeInterleaving.within; decide +kernel
      | unfold ProtocolInterleaving.Covers; decide +kernel
      | unfold ProtocolInterleaving.Within; decide +kernel
      | decide +kernel

/-- Every combination of local paths has a canonical scheduled resource certificate. -/
theorem certified (a b : Bool) :
    ∃ result : VerifiedResources.Certificate timing env supply [] 2
      (Materialize.asProgram (ordered a b)),
      result.ledger.peak ≤ 2 ∧ TextResourceAudit.completionNs timing env (ordered a b) ≤ 2400 := by
  obtain ⟨state, memory, records, _⟩ := composed a b
  have closed : VerifiedResources.closed state.memoryAfter = true := by
    unfold VerifiedResources.closed
    rw [memory.all_eq]
    cases a <;> cases b <;> decide +kernel
  have complete : Protocol.complete state.protocolAfter = true := by
    unfold Protocol.complete
    rw [records.all_eq]
    cases a <;> cases b <;> decide +kernel
  let result := GuardedScheduledResources.certify
    (reifies_append (reifies false a) (reifies true b)) (schedule a b) state
    (combinedService a b) closed complete (supply := supply) (by decide +kernel)
    (by intro axis; cases axis <;> decide +kernel)
  exact ⟨result, state.peakBound, GuardedScheduledResources.completion_bound
    (reifies_append (reifies false a) (reifies true b)) (schedule a b) (combinedService a b)⟩

theorem authored_contracts :
    AuthoredResourceSpec.machineBinds machineFields source timing supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨2, 2400⟩ ∧
    AuthoredResourceSpec.readBudget specFields "probe_" = some ⟨1, 2400⟩ ∧
    GadgetServiceSpec.readProfile specFields "probe" = some profile := by decide +kernel

theorem opaque_memory_admitted (a b : Bool) :
    (CallMemory.certify timing env
      [.call (implementation false a).summary, .call (implementation true b).summary]
      (VerifiedResources.dataInputs 2)).isSome = true := by
  cases a <;> cases b <;> decide +kernel

def intruder : SysOp :=
  { kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 800, .ns⟩ }

theorem idle_borrow_cannot_be_reused :
    (CallMemory.certify timing env
      [.call (implementation false false).summary,
       .primitive intruder]
      (VerifiedResources.dataInputs 2)).isSome = false := by decide +kernel

theorem skipped_services_still_reserved :
    ReservationAdmission.fits [(implementation false false).group,
      (implementation true false).group] (MachineContract.capacity supply) = true ∧
    ReservationAdmission.fits [(implementation false false).group,
      (implementation true false).group]
      (MachineContract.capacity { supply with gates := 1 }) = false := by decide +kernel

theorem physical_horizon (a b : Bool) :
    TextResourceAudit.completionNs timing env (ordered a b) =
      if a || b then 2400 else 2250 := by cases a <;> cases b <;> decide +kernel

/-- These bounds quantify over any independently admitted retiming on any machine supply.
Two decoder jobs take 3000 decoder-ns; measurement, decode and selection transfer six bits. -/
theorem every_schedule_floors (a b : Bool) {machine : MachineContract.Supply}
    {program : SysProg} (candidate : VerifiedResources.Certificate timing env machine [] 2 program)
    (same : ProgramResourceBounds.SameInstructions (raw a b) candidate.ops) (finish : Nat)
    (ends : TextResourceAudit.completionNs timing env candidate.ops ≤ finish) :
    2 ≤ candidate.ledger.peak ∧ 3000 ≤ machine.decoders * finish ∧
      6000 ≤ machine.classicalBitsPerUs * finish := by
  have decoderWork : ProgramResourceBounds.work timing env [] .decoders (raw a b) = 3000 := by
    cases a <;> cases b <;> decide +kernel
  have traffic : ((raw a b).map (MachineContract.transferUnits env .classical)).sum = 6 := by
    cases a <;> cases b <;> decide +kernel
  have windows := (TextResourceAudit.completion_le_iff _ _ _ _).mp ends
  have decoderBound := ProgramResourceBounds.every_schedule_work_floor
    (raw a b) candidate same .decoders finish windows
  have transferBound := MachineContract.every_schedule_transfer_floor
    (raw a b) candidate same .classical finish windows
  rw [decoderWork] at decoderBound
  rw [traffic] at transferBound
  exact ⟨ProgramResourceBounds.data_qubit_floor candidate, decoderBound, transferBound⟩

def callee {α : Type*} (original : SystemInstrument.Leaf α) (right : Bool) :=
  SystemInstrument.execute original source.gadgets [] 0
    (Materialize.envOf [("q", port right)]) 0 body

theorem source_execution {α : Type*} (original : SystemInstrument.Leaf α) :
    SystemInstrument.execute original source.gadgets [] 1 source.env 0 source.body =
      fun state ↦ FormalRV.QParamPPM.Instrument.follow
        (callee original false state) (callee original true) := rfl

theorem callee_produces {α : Type*} (original : SystemInstrument.Leaf α) (right : Bool) :
    Produces (fun trace ↦ ∃ bit : Bool, trace = events right bit)
      (callee (SystemInstrumentTrace.leaf original) right) := by
  apply produces_mono (execute_produces original source.gadgets [] 0 BranchResources.noCalls
    (fun _ _ _ _ _ impossible ↦ by cases impossible)
    (Materialize.envOf [("q", port right)]) 0 body)
  intro trace permitted
  exact gadget_paths right trace (source_shape.1 ▸ permitted)

theorem source_produces {α : Type*} (original : SystemInstrument.Leaf α) :
    Produces (fun trace ↦ ∃ a b : Bool, trace = events false a ++ events true b)
      (SystemInstrument.execute (SystemInstrumentTrace.leaf original)
        source.gadgets [] 1 source.env 0 source.body) := by
  rw [source_execution]
  apply produces_mono (sequence_produces (callee_produces original false)
    (callee_produces original true))
  rintro trace ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, rfl⟩
  exact ⟨a, b, rfl⟩

def supported : SystemInstrument.Environment → Nat → SysOp → Bool :=
  fun scope _ op ↦ (SystemPhysicalInstrument.read scope GuardRead.arena op).isSome

theorem callee_succeeds (right : Bool) : SystemInstrumentSequence.Succeeds
    (callee (SystemPhysicalInstrument.leaf GuardRead.arena) right) := by
  apply SystemInstrumentSuccess.execute_checked _ source.gadgets [] 0 supported
    (fun _ _ _ ↦ false) (SystemPhysicalSuccess.leaf_succeeds GuardRead.arena)
    (fun _ _ _ impossible ↦ by cases impossible)
  cases right <;> decide +kernel

/-- Successful execution of the original retained-guard file supplies every scoped resource path.
The resource theorem is about the indexed schedule of that exact path. Quantum equivalence of
source and interleaved execution remains a separate commutation obligation. -/
theorem actual_source_resources
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ outputs : List (FormalRV.QParamPPM.Instrument.State
      (Matrix (Fin 4) (Fin 4) ℂ × List SystemInstrumentTrace.Event)),
      SystemInstrument.execute (SystemInstrumentTrace.leaf
        (SystemPhysicalInstrument.leaf GuardRead.arena)) source.gadgets [] 1 source.env 0
        source.body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ a b : Bool, next.quantum.2 = events false a ++ events true b ∧
        ∃ result : VerifiedResources.Certificate timing env supply [] 2
          (Materialize.asProgram (ordered a b)),
          result.ledger.peak ≤ 2 ∧
            TextResourceAudit.completionNs timing env (ordered a b) ≤ 2400 := by
  have succeeds : SystemInstrumentSequence.Succeeds
      (SystemInstrument.execute (SystemPhysicalInstrument.leaf GuardRead.arena)
        source.gadgets [] 1 source.env 0 source.body) := by
    rw [source_execution]
    exact SystemInstrumentSuccess.sequence (callee_succeeds false) (callee_succeeds true)
  obtain ⟨physical, ran⟩ := succeeds state
  obtain ⟨outputs, traced, _⟩ := execution_success (SystemPhysicalInstrument.leaf GuardRead.arena)
    source.gadgets [] 1 source.env 0 source.body (attach [] state) physical ran
  refine ⟨outputs, traced, ?_⟩
  intro next member
  obtain ⟨delta, ⟨a, b, equal⟩, history⟩ := source_produces
    (SystemPhysicalInstrument.leaf GuardRead.arena) _ _ traced next member
  refine ⟨a, b, ?_, certified a b⟩
  simpa only [attach, List.nil_append, equal] using history

#verify_clean source_shape
#verify_clean reifies
#verify_clean gadget_paths
#verify_clean implementation
#verify_clean service
#verify_clean combinedService
#verify_clean schedule
#verify_clean automatic_order
#verify_clean weave
#verify_clean named_order_preserved
#verify_clean ssa_preserved
#verify_clean declared_ports
#verify_clean composed
#verify_clean certified
#verify_clean authored_contracts
#verify_clean opaque_memory_admitted
#verify_clean idle_borrow_cannot_be_reused
#verify_clean skipped_services_still_reserved
#verify_clean physical_horizon
#verify_clean every_schedule_floors
#verify_clean source_execution
#verify_clean callee_produces
#verify_clean source_produces
#verify_clean callee_succeeds
#verify_clean actual_source_resources
end FormalRV.Examples.GuardedInstrument.ParallelCalls
