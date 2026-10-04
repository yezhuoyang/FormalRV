import FormalRV.QParamSpecSys.Commands.DeclaredOperationLowerBounds

/-! Full admission of the compiler's actual mixed call/routing schedules. Lower bounds are
read from the same files and quantify over independently admitted permutations and retimings.
The operation floors are conservative; the routing-capacity case has a matching work floor.
-/
namespace FormalRV.Examples.OpaqueRouting
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace disjoint
sys_certify_operation_bounded_resources from
  "FormalRV/Examples/OpaqueRouting/disjoint.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 3 1200 := by decide +kernel

theorem admitted : Nonempty (VMResources.ScheduledCertificate machineFields specFields program) :=
  ⟨vm_certificate⟩

theorem written_lower : DeclaredLowerBounds.readLower specFields = some ⟨3, 1000⟩ := by
  decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 3 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    3 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load vm_certificate.source.services.block.groups axis time ≤
      MachineContract.capacity supply axis := vm_certificate.source.reserved_services axis time

#verify_clean observed
#verify_clean admitted
#verify_clean written_lower
#verify_clean every_schedule
#verify_clean reserved_services
end disjoint

namespace shared
sys_certify_operation_bounded_resources from
  "FormalRV/Examples/OpaqueRouting/shared.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 2 2200 := by decide +kernel

theorem admitted : Nonempty (VMResources.ScheduledCertificate machineFields specFields program) :=
  ⟨vm_certificate⟩

theorem written_lower : DeclaredLowerBounds.readLower specFields = some ⟨2, 1000⟩ := by
  decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 2 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load vm_certificate.source.services.block.groups axis time ≤
      MachineContract.capacity supply axis := vm_certificate.source.reserved_services axis time

#verify_clean observed
#verify_clean admitted
#verify_clean written_lower
#verify_clean every_schedule
#verify_clean reserved_services
end shared

namespace routing_parallel
sys_certify_operation_bounded_resources from
  "FormalRV/Examples/OpaqueRouting/routing_parallel.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 4 1200 := by decide +kernel

theorem admitted : Nonempty (VMResources.ScheduledCertificate machineFields specFields program) :=
  ⟨vm_certificate⟩

theorem written_lower : DeclaredLowerBounds.readLower specFields = some ⟨4, 1000⟩ := by
  decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 4 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load vm_certificate.source.services.block.groups axis time ≤
      MachineContract.capacity supply axis := vm_certificate.source.reserved_services axis time

#verify_clean observed
#verify_clean admitted
#verify_clean written_lower
#verify_clean every_schedule
#verify_clean reserved_services
end routing_parallel

namespace routing_capacity
sys_certify_service_bounded_resources from
  "FormalRV/Examples/OpaqueRouting/routing_capacity.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 4 2000 := by decide +kernel

theorem admitted : Nonempty (VMResources.ScheduledCertificate machineFields specFields program) :=
  ⟨vm_certificate⟩

theorem written_lower : DeclaredLowerBounds.readLower specFields = some ⟨4, 2000⟩ := by
  decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 4 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      2000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load vm_certificate.source.services.block.groups axis time ≤
      MachineContract.capacity supply axis := vm_certificate.source.reserved_services axis time

#verify_clean observed
#verify_clean admitted
#verify_clean written_lower
#verify_clean every_schedule
#verify_clean reserved_services
end routing_capacity

namespace fresh_after_call
sys_certify_operation_bounded_resources from
  "FormalRV/Examples/OpaqueRouting/fresh_after_call.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 4 2200 := by decide +kernel

theorem admitted : Nonempty (VMResources.ScheduledCertificate machineFields specFields program) :=
  ⟨vm_certificate⟩

theorem written_lower : DeclaredLowerBounds.readLower specFields = some ⟨4, 1000⟩ := by
  decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 4 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load vm_certificate.source.services.block.groups axis time ≤
      MachineContract.capacity supply axis := vm_certificate.source.reserved_services axis time

#verify_clean observed
#verify_clean admitted
#verify_clean written_lower
#verify_clean every_schedule
#verify_clean reserved_services
end fresh_after_call

namespace whole_bundle
sys_certify_operation_bounded_resources from
  "FormalRV/Examples/OpaqueRouting/whole_bundle.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 4 2200 := by decide +kernel

theorem admitted : Nonempty (VMResources.ScheduledCertificate machineFields specFields program) :=
  ⟨vm_certificate⟩

theorem written_lower : DeclaredLowerBounds.readLower specFields = some ⟨4, 1000⟩ := by
  decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 4 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load vm_certificate.source.services.block.groups axis time ≤
      MachineContract.capacity supply axis := vm_certificate.source.reserved_services axis time

#verify_clean observed
#verify_clean admitted
#verify_clean written_lower
#verify_clean every_schedule
#verify_clean reserved_services
end whole_bundle

namespace caller_bundle_survives
sys_certify_operation_bounded_resources from
  "FormalRV/Examples/OpaqueRouting/caller_bundle_survives.sysprog"

theorem observed : TextResourceAudit.ScheduledMatches certificate 3 1200 := by decide +kernel

theorem admitted : Nonempty (VMResources.ScheduledCertificate machineFields specFields program) :=
  ⟨vm_certificate⟩

theorem written_lower : DeclaredLowerBounds.readLower specFields = some ⟨3, 1000⟩ := by
  decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 3 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    3 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem reserved_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load vm_certificate.source.services.block.groups axis time ≤
      MachineContract.capacity supply axis := vm_certificate.source.reserved_services axis time

#verify_clean observed
#verify_clean admitted
#verify_clean written_lower
#verify_clean every_schedule
#verify_clean reserved_services
end caller_bundle_survives

end FormalRV.Examples.OpaqueRouting

