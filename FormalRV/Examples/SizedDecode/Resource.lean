import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Decode.SizedDecode

/-! Full finite admission of the emitted decoder forms on two machines. Lower bounds are
separate statements over all admitted candidates; the optimized upper uses the actual schedule.
-/
namespace FormalRV.Examples.SizedDecode.Resource
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Fast
sys_certify_scheduled_resources from "FormalRV/Examples/SizedDecode/fast_scheduled.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 3 4200 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 3 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 3700 := by decide +kernel

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 3 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    3 ≤ candidate.ledger.peak ∧
      3700 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .classical _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .classical raw = 7400 := by
    decide +kernel
  rw [amount] at bound
  change 7400 ≤ 2 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

theorem actual_payload_lower :
    DecoderInputTime.finish 3 supply.classicalBitsPerUs timing.decoderLatencyNs ≤
      opHoldNsAt timing program.env (ops.get ⟨3, by decide +kernel⟩).kind := by
  exact FormalRV.QParamSpecSys.SizedDecode.certificate_lower region
    (ops.get ⟨3, by decide +kernel⟩)
    (by decide +kernel) (.lit 27) (.lit 1500) (by decide +kernel) (by decide +kernel)

#verify_clean upper
#verify_clean written_lower
#verify_clean realized
#verify_clean lower
#verify_clean actual_payload_lower
end Fast

namespace Slow
sys_certify_scheduled_resources from "FormalRV/Examples/SizedDecode/slow_scheduled.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 3 7300 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 3 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 7300 := by decide +kernel

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 3 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    3 ≤ candidate.ledger.peak ∧
      7300 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .classical _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .classical raw = 7300 := by
    decide +kernel
  rw [amount] at bound
  change 7300 ≤ 1 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  simpa only [Nat.one_mul] using bound

#verify_clean upper
#verify_clean written_lower
#verify_clean realized
#verify_clean lower
end Slow

namespace Parallel
sys_certify_scheduled_resources from "FormalRV/Examples/SizedDecode/parallel.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 6 6700 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 6 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 6700 := by decide +kernel

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 6 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    6 ≤ candidate.ledger.peak ∧
      6700 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .classical _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .classical raw = 13400 := by
    decide +kernel
  rw [amount] at bound
  change 13400 ≤ 2 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean upper
#verify_clean written_lower
#verify_clean realized
#verify_clean lower
#verify_clean all_services
end Parallel
end FormalRV.Examples.SizedDecode.Resource
