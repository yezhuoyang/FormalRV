import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Machine.RoutingLadder

namespace FormalRV.Examples.RoutingLadder
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Two
sys_certify_scheduled_resources from "FormalRV/Examples/RoutingLadder/two.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 28 29160 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 28 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 27000 := by decide +kernel

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 28 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    28 ≤ candidate.ledger.peak ∧
      27000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .routing _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .routing raw = 54000 := by
    decide +kernel
  rw [amount] at bound
  change 54000 ≤ 2 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

#verify_clean upper
#verify_clean written_lower
#verify_clean realized
#verify_clean lower
end Two

namespace Three
sys_certify_scheduled_resources from "FormalRV/Examples/RoutingLadder/three.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 28 16160 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 28 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 13667 := by decide +kernel

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 28 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    28 ≤ candidate.ledger.peak ∧
      13667 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .routing _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .routing raw = 41000 := by
    decide +kernel
  rw [amount] at bound
  change 41000 ≤ 3 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

#verify_clean upper
#verify_clean written_lower
#verify_clean realized
#verify_clean lower
end Three

namespace GE2021
sys_certify_scheduled_resources from "FormalRV/Examples/RoutingLadder/ge2021.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 28 5160 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 28 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 2500 := by decide +kernel

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 28 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    28 ≤ candidate.ledger.peak ∧
      2500 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .routing _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .routing raw = 30000 := by
    decide +kernel
  rw [amount] at bound
  change 30000 ≤ 12 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

#verify_clean upper
#verify_clean written_lower
#verify_clean realized
#verify_clean lower
end GE2021

namespace Latency
sys_certify_scheduled_resources from "FormalRV/Examples/RoutingLadder/latency.sysprog"

theorem upper : TextResourceAudit.ScheduledMatches certificate 28 5160 := by decide +kernel

theorem written_lower :
    AuthoredResourceSpec.required specFields "peak_qubits_min" = some 28 ∧
    AuthoredResourceSpec.required specFields "runtime_ns_min" = some 2500 := by decide +kernel

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem lower {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 28 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    28 ≤ candidate.ledger.peak ∧
      2500 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .routing _
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env [] .routing raw = 30000 := by
    decide +kernel
  rw [amount] at bound
  change 30000 ≤ 12 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  omega

#verify_clean upper
#verify_clean written_lower
#verify_clean realized
#verify_clean lower
end Latency

end FormalRV.Examples.RoutingLadder

