import FormalRV.QParamSpecSys.ResourceCertificateCommand

/-! Actual compiled program at its printed witness. The reusable command builds the canonical
strict resource certificate; numerical observations and retiming bounds below are kernel checked.
This is a resource/protocol result, not a source quantum-semantic preservation theorem. -/

namespace FormalRV.Examples.SystemResources.Readout

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open AuthoredResourceSpec VerifiedResources

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

sys_certify_resources from "FormalRV/Examples/QParamPPM/DJ.sysprog"

theorem actual : totals.data.eval program.env = 9 ∧ ops.length = 222 ∧
    ledger.peak = 17 ∧ ledger.live.map Lifetimes.Lease.key = dataInputs 9 ∧
    (MachineContract.traceWindows timing program.env ops).all
      (fun window ↦ window.2.1 ≤ 78400) = true ∧
    (MachineContract.traceWindows timing program.env ops).any
      (fun window ↦ window.2.1 == 78400) = true := by decide +kernel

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
      window.2.1 ≤ 78400 := by
  refine ⟨List.Perm.refl _, ?_⟩
  simpa only [List.all_eq_true, decide_eq_true_eq] using actual.2.2.2.2.1

theorem routing_work : ProgramResourceBounds.work timing program.env factories .routing ops =
    117000 := by decide +kernel

theorem every_schedule_lower_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 9 body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat) (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 9 ≤ candidate.ledger.peak ∧ 7313 ≤ finish := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have area := ProgramResourceBounds.every_schedule_work_floor
    ops candidate same .routing finish ends
  rw [routing_work] at area
  change 117000 ≤ 16 * finish at area
  omega

#verify_clean routing_work

#verify_clean actual
#verify_clean spec_proved
#verify_clean all_services_fit
#verify_clean lower_bound_witness
#verify_clean every_schedule_lower_bounds

/-- Parent syndrome decoders remain present: only the merge-check c decoder is removed. -/
theorem missing_classical_decode_refused :
    (VerifiedResources.certify timing program.env supply factories 9
      (Materialize.asProgram (ops.filter fun op ↦ match op.kind with
        | .decodeSyndrome _ => !(op.reads.any fun band ↦ band.reg == .c)
        | _ => true))).isNone = true := by decide +kernel

#verify_clean missing_classical_decode_refused

end FormalRV.Examples.SystemResources.Readout
