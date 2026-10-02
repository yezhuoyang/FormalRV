import FormalRV.QParamSpecSys.ResourceCertificateCommand

/-! Actual compiled program at its printed witness. The reusable command builds the canonical
strict resource certificate; numerical observations and retiming bounds below are kernel checked.
This is a resource/protocol result, not a source quantum-semantic preservation theorem. -/

namespace FormalRV.Examples.SystemResources.GadgetLoop

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open AuthoredResourceSpec VerifiedResources

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

sys_certify_resources from "FormalRV/Examples/QParamPPM/GadgetLoop.sysprog"

theorem actual : totals.data.eval program.env = 18 ∧ ops.length = 411 ∧
    ledger.peak = 26 ∧ ledger.live.map Lifetimes.Lease.key = dataInputs 18 ∧
    (MachineContract.traceWindows timing program.env ops).all
      (fun window ↦ window.2.1 ≤ 125950) = true ∧
    (MachineContract.traceWindows timing program.env ops).any
      (fun window ↦ window.2.1 == 125950) = true := by decide +kernel

theorem spec_proved : execution.region.ledger.peak ≤ budget.qubits ∧
    ∀ window ∈ MachineContract.traceWindows timing program.env execution.region.ops,
      window.2.1 ≤ budget.runtimeNs := ProgramResourceBounds.upper_bounds certificate

theorem all_services_fit (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis (extra := factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
      MachineContract.capacity supply axis :=
  ProgramResourceBounds.all_machine_services certificate axis time

theorem lower_bound_witness : ProgramResourceBounds.SameInstructions ops region.ops ∧
    ∀ window ∈ MachineContract.traceWindows timing program.env region.ops,
      window.2.1 ≤ 125950 := by
  refine ⟨List.Perm.refl _, ?_⟩
  simpa only [List.all_eq_true, decide_eq_true_eq] using actual.2.2.2.2.1

theorem routing_work : ProgramResourceBounds.work timing program.env factories .routing ops =
    222000 := by decide +kernel

theorem every_schedule_lower_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 18 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat) (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 18 ≤ candidate.ledger.peak ∧ 13875 ≤ finish := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have area := ProgramResourceBounds.every_schedule_work_floor
    ops candidate same .routing finish ends
  rw [routing_work] at area
  change 222000 ≤ 16 * finish at area
  omega

#verify_clean routing_work

#verify_clean actual
#verify_clean spec_proved
#verify_clean all_services_fit
#verify_clean lower_bound_witness
#verify_clean every_schedule_lower_bounds

end FormalRV.Examples.SystemResources.GadgetLoop
