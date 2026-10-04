import FormalRV.Examples.StreamingMaintenance.SourceTiming
import FormalRV.QParamSpecSys.Closed.ClosedFamilyResources
import FormalRV.QParamSpecSys.Relocation.RegisterOffsetAdmission

/-! Six local contracts cover all positive batch sizes of the three emitted maintenance files.
Each base is materialized from the actual file at a single-batch witness. Caller relocation
reuses canonical identity transport, including measurement records and route capabilities.
-/
namespace FormalRV.Examples.StreamingMaintenance.LocalBatches
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamSys.Parser
open SourceTiming (Variant output capacity latency parameter)
open Materialize GadgetServices ClosedExecutionEpoch ClosedExecutionFamilies
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_contract_fields oneMachine "machine"
  from "FormalRV/Examples/StreamingMaintenance/rv_maint_round.sysprog"
sys_contract_fields twoMachine "machine"
  from "FormalRV/Examples/StreamingMaintenance/rv_maint_decode.sysprog"
sys_contract_fields threeMachine "machine"
  from "FormalRV/Examples/StreamingMaintenance/ordinary.sysprog"

def machine : Variant → List (String × Nat)
  | .one => oneMachine | .two => twoMachine | .three => threeMachine
def timing (v : Variant) := (HeaderTiming.read (output v).header).get
  (by cases v <;> decide +kernel)
def supply (v : Variant) := (MachineContract.supplyOf (machine v)).toOption.get
  (by cases v <;> decide +kernel)
def env : String → Nat := fun _ ↦ 0

sys_trace one1 := materialize 256 [(parameter .one, 1)] [] (output .one).body
sys_trace two1 := materialize 256 [(parameter .two, 1)] [] (output .two).body
sys_trace two2 := materialize 256 [(parameter .two, 2)] [] (output .two).body
sys_trace three1 := materialize 256 [(parameter .three, 1)] [] (output .three).body
sys_trace three2 := materialize 256 [(parameter .three, 2)] [] (output .three).body
sys_trace three3 := materialize 256 [(parameter .three, 3)] [] (output .three).body

def base (v : Variant) (size : Nat) : List SysOp := match v with
  | .one => one1
  | .two => if size = 1 then two1 else two2
  | .three => if size = 1 then three1 else if size = 2 then three2 else three3

def valid (v : Variant) (size : Nat) := 0 < size ∧ size ≤ capacity v
def duration (v : Variant) (size : Nat) := size * 7700 + latency v
def inputs := VerifiedResources.dataInputs 4
def profile : Profile := ⟨1, 0, 1, 2, 5, 1⟩

def localResult (v : Variant) (size : Nat) := do
  let memory ← Lifetimes.run (timing v) env (base v size) (Lifetimes.initial inputs)
  let protocol ← Protocol.run (timing v) env (base v size) (Protocol.initial [])
  if memory.peak ≤ 5 then some (memory, protocol) else none

theorem local_checked (v : Variant) (size : Nat) (good : valid v size) :
    (localResult v size).isSome = true := by
  cases v <;> rcases good with ⟨positive, bounded⟩ <;>
    simp only [capacity] at bounded <;> interval_cases size <;> decide +kernel

def saved (v : Variant) (size : Nat) (good : valid v size) :
    ExecutionComposition.Certificate (timing v) env (base v size)
      (Lifetimes.initial inputs) (Protocol.initial []) 5 := by
  have checked := local_checked v size good
  cases memory : Lifetimes.run (timing v) env (base v size) (Lifetimes.initial inputs) with
  | none => simp [localResult, memory] at checked
  | some finalMemory =>
    cases protocol : Protocol.run (timing v) env (base v size) (Protocol.initial []) with
    | none => simp [localResult, memory, protocol] at checked
    | some finalProtocol =>
      exact ⟨finalMemory, finalProtocol, memory, protocol,
        by simpa [localResult, memory, protocol] using checked⟩

theorem returned (v : Variant) (size : Nat) (good : valid v size) :
    Boundary inputs (duration v size) 5 (saved v size good).memoryAfter
      (saved v size good).protocolAfter := by
  cases v <;> rcases good with ⟨positive, bounded⟩ <;>
    simp only [capacity] at bounded <;> interval_cases size <;>
    constructor <;> decide +kernel +revert

def group (v : Variant) (size : Nat) (good : valid v size) :
    CertifiedGroup (timing v) env (VerifiedResources.factoryDemand []) :=
  ⟨⟨0, duration v size, profile⟩, base v size, by
    cases v <;> rcases good with ⟨positive, bounded⟩ <;>
      simp only [capacity] at bounded <;> interval_cases size <;> decide +kernel⟩

theorem static (v : Variant) (size : Nat) (good : valid v size) :
    (base v size).all (VerifiedResources.supported env) = true ∧
      (base v size).all (VerifiedResources.factoryFits (timing v) env []) = true ∧
      (base v size).all (MachineContract.timed (timing v) env) = true ∧
      base v size ≠ [] := by
  cases v <;> rcases good with ⟨positive, bounded⟩ <;>
    simp only [capacity] at bounded <;> interval_cases size <;> decide +kernel +revert

theorem record_range (v : Variant) (size : Nat) (good : valid v size) :
    ((saved v size good).protocolAfter.records.map Protocol.Record.key) =
      (List.range (2 * size)).map (fun i ↦ (.syndrome, i)) ∧
      (base v size).all (fun op ↦ (ProtocolFraming.traffic env op).all
        (fun key ↦ decide (key.1 = .syndrome ∧ key.2 < 2 * size))) = true := by
  cases v <;> rcases good with ⟨positive, bounded⟩ <;>
    simp only [capacity] at bounded <;> interval_cases size <;> decide +kernel +revert

theorem machine_fits (v : Variant) :
    5 ≤ (supply v).qubits ∧
      ∀ axis, profile.capacity axis ≤ MachineContract.capacity (supply v) axis := by
  cases v <;> constructor
  all_goals first | decide +kernel | (intro axis; cases axis <;> decide +kernel)

#verify_clean local_checked
#verify_clean saved
#verify_clean returned
#verify_clean group
#verify_clean static
#verify_clean record_range
#verify_clean machine_fits
end FormalRV.Examples.StreamingMaintenance.LocalBatches
