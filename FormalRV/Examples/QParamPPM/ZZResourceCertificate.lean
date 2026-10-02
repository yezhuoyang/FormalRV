import FormalRV.QParamSpecSys.ResourceReflection

/-!
The compiled Surface-d3 joint-Z measurement and conditional X frame at a=0, b=1.
All 411 operations are materialized from the checked-in sysprog, with its own machine and
program budget. This is a resource/protocol proof; code-distance and quantum semantics require
the separate canonical-product instrument theorem. No factory is requested by this program.
-/

namespace FormalRV.Examples.QParamPPM.ZZResourceCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open AuthoredResourceSpec VerifiedResources

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

#sys_roundtrip "FormalRV/Examples/QParamPPM/ZZmerge.sysprog"
sys_def program from "FormalRV/Examples/QParamPPM/ZZmerge.sysprog"
sys_contract_fields machineFields "machine" from "FormalRV/Examples/QParamPPM/ZZmerge.sysprog"
sys_contract_fields specFields "spec" from "FormalRV/Examples/QParamPPM/ZZmerge.sysprog"

def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def budget := (readBudget specFields).get (by decide +kernel)
sys_trace ops := Materialize.materialize 2048 program.witness program.gadgets program.body
sys_ledger ledger := Lifetimes.run timing program.env ops (Lifetimes.initial (dataInputs 18))

theorem materialized :
    Materialize.materialize 2048 program.witness program.gadgets program.body = some ops := by
  decide +kernel
#verify_clean materialized

theorem lifetime_checked :
    Lifetimes.run timing program.env ops (Lifetimes.initial (dataInputs 18)) = some ledger := by
  decide +kernel
#verify_clean lifetime_checked

def region : VerifiedResources.Certificate timing program.env supply [] 18
    (Materialize.asProgram ops) where
  ops := ops
  exactTrace := Materialize.flatten_asProgram ops
  supportedTrace := by decide +kernel
  factoryContracts := by decide +kernel
  ledger := ledger
  lifetime := lifetime_checked
  protocol := by decide +kernel
  returned := by decide +kernel
  capacity := by decide +kernel
#verify_clean region

def execution : StructuredResources.FileCertificate timing supply [] program where
  totals := (program.totals).get (by decide +kernel)
  declared := by decide +kernel
  parameterPoint := by decide +kernel
  widthsClosed := by decide +kernel
  timingDeclared := by decide +kernel
  fuel := 2048
  ops := ops
  materialized := materialized
  region := region
  bounds := by decide +kernel

def certificate : ProgramResourceBounds.Certificate machineFields specFields program where
  timing := timing
  supply := supply
  factories := []
  budget := budget
  machine := by decide +kernel
  factorySpecs := by simp
  budgetSpec := by decide +kernel
  execution := execution
  accepted := by decide +kernel

theorem actual_machine : supply = ⟨9739, 1, 1, 5, 128, 16, 64⟩ ∧
    timing = ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ ∧
    program.witness = [("a", 0), ("b", 1)] := by decide +kernel

theorem authored_budget_value : budget = ⟨9739, 1000000000⟩ := by decide +kernel

theorem actual_execution : execution.ops.length = 411 ∧ execution.region.ledger.peak = 26 ∧
    execution.region.ledger.live.map Lifetimes.Lease.key = dataInputs 18 := by decide +kernel

theorem reflected_peak_tampering_refused :
    Lifetimes.run timing program.env ops (Lifetimes.initial (dataInputs 18)) ≠
      some {ledger with peak := 25} := by
  rw [lifetime_checked]
  intro equality
  have impossible := congrArg Lifetimes.Ledger.peak (Option.some.inj equality)
  change 26 = 25 at impossible
  omega

theorem reflected_trace_erasure_refused :
    Materialize.materialize 2048 program.witness program.gadgets program.body ≠ some [] := by
  rw [materialized]
  intro equality
  have impossible := congrArg List.length (Option.some.inj equality)
  change 411 = 0 at impossible
  omega

theorem cycle_mismatch_refused :
    machineBinds (("cycle_ns", 1) :: machineFields.filter (fun field ↦ field.1 != "cycle_ns"))
      program timing supply = false := by decide +kernel

theorem duplicate_cycle_refused :
    machineBinds (("cycle_ns", 1000) :: machineFields) program timing supply = false := by
  decide +kernel

theorem actual_completion :
    (MachineContract.traceWindows timing program.env execution.ops).all
      (fun window ↦ window.2.1 ≤ 125950) = true ∧
    (MachineContract.traceWindows timing program.env execution.ops).any
      (fun window ↦ window.2.1 == 125950) = true := by decide +kernel

theorem routing_work : ProgramResourceBounds.work timing program.env [] .routing execution.ops =
    222000 := by decide +kernel

/-- The quantified lower-bound hypotheses have the emitted, admitted execution as a witness. -/
theorem lower_bound_witness : ProgramResourceBounds.SameInstructions execution.ops region.ops ∧
    ∀ window ∈ MachineContract.traceWindows timing program.env region.ops,
      window.2.1 ≤ 125950 := by
  refine ⟨List.Perm.refl _, ?_⟩
  simpa only [List.all_eq_true, decide_eq_true_eq] using actual_completion.1

theorem authored_spec_proved : execution.region.ledger.peak ≤ budget.qubits ∧
    ∀ window ∈ MachineContract.traceWindows timing program.env execution.region.ops,
      window.2.1 ≤ budget.runtimeNs := ProgramResourceBounds.upper_bounds certificate

theorem all_services_fit (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis (extra := factoryDemand []))
      (MachineContract.traceWindows timing program.env execution.ops) time ≤
      MachineContract.capacity supply axis :=
  ProgramResourceBounds.all_machine_services certificate axis time

theorem every_prefix_fits (before after : List SysOp)
    (split : execution.ops = before ++ after) (mid : Lifetimes.Ledger)
    (run : Lifetimes.run timing program.env before
      (Lifetimes.initial (dataInputs 18)) = some mid) : mid.live.length ≤ supply.qubits := by
  exact StructuredResources.prefix_qubits_fit execution before after split mid run

theorem old_bandwidth_refused :
    MachineContract.check timing program.env {supply with classicalBitsPerUs := 64}
      execution.region.ledger.peak execution.ops = false := by decide +kernel

theorem missing_decode_refused :
    (Protocol.check timing program.env [] (Materialize.asProgram (execution.ops.filter fun op ↦
      match op.kind with | .decodeSyndrome _ => false | _ => true))).isNone = true := by
  decide +kernel

theorem missing_release_refused :
    (VerifiedResources.certify timing program.env supply [] 18
      (Materialize.asProgram (execution.ops.filter fun op ↦
        match op.kind with | .releaseAncilla _ => false | _ => true))).isNone = true := by
  decide +kernel

/-- This lower bound permits arbitrary reordering and retiming, provided admission succeeds. -/
theorem every_schedule_qubit_floor {candidateSupply : MachineContract.Supply} {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env candidateSupply [] 18 body) :
    18 ≤ candidate.ledger.peak := ProgramResourceBounds.data_qubit_floor candidate

theorem every_schedule_time_constraint {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 18 body)
    (same : ProgramResourceBounds.SameInstructions execution.ops candidate.ops)
    (finish : Nat) (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing program.env [] axis execution.ops ≤
      MachineContract.capacity supply axis * finish :=
  ProgramResourceBounds.every_schedule_work_floor execution.ops candidate same axis finish ends

theorem every_schedule_runtime_floor {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 18 body)
    (same : ProgramResourceBounds.SameInstructions execution.ops candidate.ops)
    (finish : Nat) (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 13875 ≤ finish := by
  have area := every_schedule_time_constraint candidate same finish ends .routing
  rw [routing_work] at area
  change 222000 ≤ 16 * finish at area
  omega

#verify_clean execution
#verify_clean certificate
#verify_clean actual_machine
#verify_clean authored_budget_value
#verify_clean actual_execution
#verify_clean reflected_peak_tampering_refused
#verify_clean reflected_trace_erasure_refused
#verify_clean cycle_mismatch_refused
#verify_clean duplicate_cycle_refused
#verify_clean actual_completion
#verify_clean routing_work
#verify_clean lower_bound_witness
#verify_clean authored_spec_proved
#verify_clean all_services_fit
#verify_clean every_prefix_fits
#verify_clean old_bandwidth_refused
#verify_clean missing_decode_refused
#verify_clean missing_release_refused
#verify_clean every_schedule_qubit_floor
#verify_clean every_schedule_time_constraint
#verify_clean every_schedule_runtime_floor

end FormalRV.Examples.QParamPPM.ZZResourceCertificate
