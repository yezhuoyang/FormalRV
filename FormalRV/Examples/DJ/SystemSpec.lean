import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec

/-!
Machine, gadget and program declarations in the existing DJ system artifact. All budgets are
authored targets. Only the surfaceRound instance below has its resource postcondition proved here;
it returns pending syndrome records to its caller, so it is not a closed program certificate.
-/

namespace FormalRV.Examples.DJ.SystemSpec

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open AuthoredResourceSpec VerifiedResources

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

#sys_roundtrip "FormalRV/Examples/DJ/DJ.sysprog"
sys_def dj from "FormalRV/Examples/DJ/DJ.sysprog"
sys_contract_fields machineFields "machine" from "FormalRV/Examples/DJ/DJ.sysprog"
sys_contract_fields specFields "spec" from "FormalRV/Examples/DJ/DJ.sysprog"

def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def timing := (HeaderTiming.read dj.header).get (by decide +kernel)
def programBudget := (readBudget specFields).get (by decide +kernel)
def factory := (readFactory specFields 0).get (by decide +kernel)

/-- Retain the emitted test timings; no independent cycle parameter is declared. -/
theorem machine_matches_schedule :
    supply = ⟨9739, 1, 1, 5, 64, 16, 64⟩ ∧
    required machineFields "cycle_ns" = none ∧ dj.header.cycleNs = none ∧
    dj.header.factories = some supply.factories ∧
    [("gate1q_ns", timing.gate1qNs), ("gate2q_ns", timing.gate2qNs),
      ("measure_ns", timing.measureNs), ("reset_ns", timing.resetNs),
      ("route_latency_ns", timing.routeLatencyNs),
      ("decoder_latency_ns", timing.decoderLatencyNs),
      ("magic_state_latency_ns", timing.magicLatencyNs),
      ("pauli_frame_update_ns", timing.frameUpdateNs)].all
        (fun field ↦ required machineFields field.1 == some field.2) = true := by decide +kernel

theorem parameter_point_declared : StructuredResources.witnessDeclared dj = true ∧
    dj.witness = [("theta", 0), ("phaseNum", 0), ("phaseDen", 1), ("n", 2), ("a", 1)] := by
  decide +kernel

/-- Coverage is checked against every actual gadget name, not a separately copied name list. -/
theorem every_gadget_has_a_budget : dj.gadgets.length = 14 ∧
    dj.gadgets.all (fun gadget ↦ (readBudget specFields (gadget.name ++ "_")).isSome) = true := by
  decide +kernel

theorem authored_program_target : programBudget = ⟨9739, 1000000000⟩ := by decide +kernel
theorem factory_assumption : factory = ⟨0, 9, 819, 135000, ⟨1, 1, 8, 2⟩⟩ := by decide +kernel

def roundGadget := (dj.gadgets.find? (fun g ↦ g.name == "surfaceRound")).get (by decide +kernel)
def roundBudget := (readBudget specFields "surfaceRound_").get (by decide +kernel)
def roundBindings := [("dbase", 0), ("abase", 0), ("cbase", 0)] ++ dj.witness
def roundEnv := Materialize.envOf roundBindings
def roundOps := (Lifetimes.flatten roundGadget.body).get (by decide +kernel)
def roundLedger :=
  (Lifetimes.run timing roundEnv roundOps (Lifetimes.initial (dataInputs 9))).get
    (by decide +kernel)
def roundProtocol :=
  (Protocol.run timing roundEnv roundOps (Protocol.initial [])).get (by decide +kernel)

theorem round_operands_are_bound :
    roundOps.all (Materialize.opClosed roundBindings) = true := by decide +kernel

theorem round_budget_and_return : roundLedger.peak = roundBudget.qubits ∧
    roundBudget = ⟨10, 15700⟩ ∧ roundLedger.live.map Lifetimes.Lease.key = dataInputs 9 ∧
    (MachineContract.traceWindows timing roundEnv roundOps).all
      (fun w ↦ decide (w.2.1 ≤ roundBudget.runtimeNs)) = true := by decide +kernel

theorem round_machine_admission :
    MachineContract.check timing roundEnv supply roundLedger.peak roundOps = true := by
  decide +kernel

theorem round_service_bound (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing roundEnv axis)
      (MachineContract.traceWindows timing roundEnv roundOps) time ≤
        MachineContract.capacity supply axis :=
  MachineContract.check_service_bound timing roundEnv supply roundLedger.peak roundOps
    round_machine_admission axis time

/-- The caller must decode these eight outputs; gadget return does not invent a decode syscall. -/
theorem round_pending_syndromes :
    required specFields "surfaceRound_pending_syndrome_bits" = some roundProtocol.records.length ∧
    roundProtocol.records.length = 8 ∧
    roundProtocol.records.all (fun record ↦ record.decodedAt.isNone) = true ∧
    Protocol.complete roundProtocol = false ∧
    required specFields "surfaceRound_returned_ancilla_qubits" =
      some (roundLedger.live.filter (fun lease ↦ lease.key.1 == .anc)).length := by decide +kernel

#verify_clean machine_matches_schedule
#verify_clean parameter_point_declared
#verify_clean every_gadget_has_a_budget
#verify_clean authored_program_target
#verify_clean factory_assumption
#verify_clean roundLedger
#verify_clean roundProtocol
#verify_clean round_operands_are_bound
#verify_clean round_budget_and_return
#verify_clean round_machine_admission
#verify_clean round_service_bound
#verify_clean round_pending_syndromes

end FormalRV.Examples.DJ.SystemSpec
