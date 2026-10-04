import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.SourceAssembly.ComposedSourceResources
import FormalRV.QParamSpecSys.LowerBounds.PersistentFootprint

namespace FormalRV.Examples.MixedSystemCalls
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000


namespace mixed_two
sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/mixed_two.sysprog"

def complete_certificate : ComposedSourceResources.Certificate machineFields specFields program :=
  ⟨certificate, source_completion, source_ownership, source_services⟩

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 23800 := by
  decide +kernel

theorem released_workspace_and_outputs : ledger.live.length = 2 ∧
    ledger.live.all (fun lease ↦ lease.key.1 == .data) = true := by decide +kernel

theorem reserved_bandwidth_observation :
    GadgetServices.load source_services.block.groups .classical 10200 = 40 := by
  decide +kernel

theorem every_service_fits (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source_services.block.groups axis time ≤
      MachineContract.capacity supply axis ∧
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
      MachineContract.capacity supply axis :=
  ⟨ComposedSourceResources.reserved_services_fit complete_certificate axis time,
    ComposedSourceResources.physical_services_fit complete_certificate axis time⟩

/-- Factory work bounds every legal retiming; emitted loop periods are not a premise. -/
theorem every_schedule_time_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    10000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have ends := (TextResourceAudit.completion_le_iff timing program.env candidate.ops _).mp
    (Nat.le_refl (TextResourceAudit.completionNs timing program.env candidate.ops))
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .factories _ ends
  have amount : ProgramResourceBounds.work timing program.env factories .factories raw = 10000 := by
    decide +kernel
  rw [amount] at bound
  change 10000 ≤ 1 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  simpa only [Nat.one_mul] using bound

/-- Two persistent inputs, one magic output, and two workspace qubits must coexist. -/
theorem every_schedule_qubit_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    5 ≤ candidate.ledger.peak := by
  have bound := PersistentFootprint.every_schedule_floor
    (VerifiedResources.dataInputs 2) candidate same (fun _ h ↦ h)
    (by decide +kernel) (raw.get ⟨17, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel)
  change 5 ≤ candidate.ledger.peak at bound
  exact bound

#verify_clean complete_certificate
#verify_clean hand_observation
#verify_clean released_workspace_and_outputs
#verify_clean reserved_bandwidth_observation
#verify_clean every_service_fits
#verify_clean every_schedule_time_lower
#verify_clean every_schedule_qubit_lower
end mixed_two


namespace mixed_three
sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/mixed_three.sysprog"

def complete_certificate : ComposedSourceResources.Certificate machineFields specFields program :=
  ⟨certificate, source_completion, source_ownership, source_services⟩

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 35700 := by
  decide +kernel

theorem released_workspace_and_outputs : ledger.live.length = 2 ∧
    ledger.live.all (fun lease ↦ lease.key.1 == .data) = true := by decide +kernel

theorem reserved_bandwidth_observation :
    GadgetServices.load source_services.block.groups .classical 10200 = 40 := by
  decide +kernel

theorem every_service_fits (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source_services.block.groups axis time ≤
      MachineContract.capacity supply axis ∧
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
      MachineContract.capacity supply axis :=
  ⟨ComposedSourceResources.reserved_services_fit complete_certificate axis time,
    ComposedSourceResources.physical_services_fit complete_certificate axis time⟩

/-- Factory work bounds every legal retiming; emitted loop periods are not a premise. -/
theorem every_schedule_time_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    15000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have ends := (TextResourceAudit.completion_le_iff timing program.env candidate.ops _).mp
    (Nat.le_refl (TextResourceAudit.completionNs timing program.env candidate.ops))
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .factories _ ends
  have amount : ProgramResourceBounds.work timing program.env factories .factories raw = 15000 := by
    decide +kernel
  rw [amount] at bound
  change 15000 ≤ 1 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  simpa only [Nat.one_mul] using bound

/-- Two persistent inputs, one magic output, and two workspace qubits must coexist. -/
theorem every_schedule_qubit_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    5 ≤ candidate.ledger.peak := by
  have bound := PersistentFootprint.every_schedule_floor
    (VerifiedResources.dataInputs 2) candidate same (fun _ h ↦ h)
    (by decide +kernel) (raw.get ⟨17, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel)
  change 5 ≤ candidate.ledger.peak at bound
  exact bound

#verify_clean complete_certificate
#verify_clean hand_observation
#verify_clean released_workspace_and_outputs
#verify_clean reserved_bandwidth_observation
#verify_clean every_service_fits
#verify_clean every_schedule_time_lower
#verify_clean every_schedule_qubit_lower
end mixed_three


namespace bandwidth_tradeoff
sys_certify_scheduled_resources from "FormalRV/Examples/MixedSystemCalls/bandwidth_tradeoff.sysprog"

def complete_certificate : ComposedSourceResources.Certificate machineFields specFields program :=
  ⟨certificate, source_completion, source_ownership, source_services⟩

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 23900 := by
  decide +kernel

theorem released_workspace_and_outputs : ledger.live.length = 2 ∧
    ledger.live.all (fun lease ↦ lease.key.1 == .data) = true := by decide +kernel

theorem reserved_bandwidth_observation :
    GadgetServices.load source_services.block.groups .classical 1000 = 21 := by
  decide +kernel

theorem every_service_fits (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load source_services.block.groups axis time ≤
      MachineContract.capacity supply axis ∧
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
      MachineContract.capacity supply axis :=
  ⟨ComposedSourceResources.reserved_services_fit complete_certificate axis time,
    ComposedSourceResources.physical_services_fit complete_certificate axis time⟩

/-- Factory work bounds every legal retiming; emitted loop periods are not a premise. -/
theorem every_schedule_time_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    10000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have ends := (TextResourceAudit.completion_le_iff timing program.env candidate.ops _).mp
    (Nat.le_refl (TextResourceAudit.completionNs timing program.env candidate.ops))
  have bound := ProgramResourceBounds.every_schedule_work_floor raw candidate same .factories _ ends
  have amount : ProgramResourceBounds.work timing program.env factories .factories raw = 10000 := by
    decide +kernel
  rw [amount] at bound
  change 10000 ≤ 1 * TextResourceAudit.completionNs timing program.env candidate.ops at bound
  simpa only [Nat.one_mul] using bound

/-- Two persistent inputs, one magic output, and two workspace qubits must coexist. -/
theorem every_schedule_qubit_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    5 ≤ candidate.ledger.peak := by
  have bound := PersistentFootprint.every_schedule_floor
    (VerifiedResources.dataInputs 2) candidate same (fun _ h ↦ h)
    (by decide +kernel) (raw.get ⟨17, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel)
  change 5 ≤ candidate.ledger.peak at bound
  exact bound

#verify_clean complete_certificate
#verify_clean hand_observation
#verify_clean released_workspace_and_outputs
#verify_clean reserved_bandwidth_observation
#verify_clean every_service_fits
#verify_clean every_schedule_time_lower
#verify_clean every_schedule_qubit_lower
end bandwidth_tradeoff

end FormalRV.Examples.MixedSystemCalls
