import FormalRV.Examples.ResourceComposition.Physical
import FormalRV.Compile.SystemDeliveryPorts
import FormalRV.QParamSpecSys.ResourceCertificateCommand
import FormalRV.QParamSpecSys.ComposedSourceResources

/-! The actual LP2/CCZ file crosses the QEC/system resource boundary. The authored illustrative
factory contract is an implementation assumption. Its private qubits and all six service axes
are included; this preparation-only example does not assert a distillation or injection proof. -/
namespace FormalRV.Examples.ResourceComposition.System
open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/ResourceComposition/MultiLogical.sysprog"

noncomputable def composed : ComposedSourceResources.Certificate machineFields specFields program :=
  ⟨certificate, source_completion, source_ownership, source_services⟩

noncomputable abbrev code := Physical.multiLogicalCertificate.allocation.header.code

/-- The exact certified QEC body requests one CCZ, with three encoded output blocks. -/
theorem qec_request : MultiLogical.target.body.spine =
    SystemMagicPreparation.sourcePair .cczState (.lit 1) ⟨.lit 0, .lit 3⟩ := by decide +kernel

def deliveries : List SysOp := ops.filter (fun op ↦ match op.kind with
  | .requestMagic _ => true
  | _ => false)

/-- The system data width uses packing, while CCZ preserves three full code blocks. -/
theorem source_units_and_output :
    program.totals.map (fun totals ↦ totals.data.eval program.env) = some 12 ∧
    deliveries.map SysOp.kind = [.requestMagic 1] ∧
    deliveries.map (fun op ↦ Lifetimes.keysOf program.env 1 op.qubits) =
      [siteKeysAt program.env 1 (SystemDeliveryPorts.port code .cczState (.lit 0) (.lit 0))] := by
  decide +kernel

/-- Adding the declared five private factory qubits to the certified QEC reservation is exact. -/
theorem qec_to_system_peak : certificate.execution.region.ledger.peak =
    QecPhysicalCapacity.reservedQubits Physical.multiLogicalCertificate.allocation + 5 := by
  decide +kernel

theorem exact_resources : TextResourceAudit.ScheduledMatches certificate 35 6000 := by
  decide +kernel

/-- Resource work uses the existing service semantics, including all internal factory fields.
The first three entries are slot-nanoseconds; bandwidth entries are rate times nanoseconds. -/
theorem complete_service_work :
    MachineContract.Axis.all.map (fun axis ↦
      ProgramResourceBounds.work timing program.env factories axis ops) =
      [5000, 5000, 5000, 5000, 5000, 23000] := by decide +kernel

theorem services_fit_at_every_time (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
      MachineContract.capacity supply axis :=
  ComposedSourceResources.physical_services_fit composed axis time

/-- A QEC-only bound is insufficient for this selected factory implementation. -/
theorem private_workspace_cannot_be_omitted :
    MachineContract.check timing program.env {supply with qubits := 30}
      certificate.execution.region.ledger.peak ops
      (VerifiedResources.factoryDemand factories) = false := by decide +kernel

/-- Deleting the emitted factory workspace fails the same contract used by admission. -/
theorem truncated_factory_rejected :
    deliveries.all (fun op ↦ VerifiedResources.factoryFits timing program.env factories
      {op with work := []}) = false := by decide +kernel

#verify_clean composed
#verify_clean qec_request
#verify_clean source_units_and_output
#verify_clean qec_to_system_peak
#verify_clean exact_resources
#verify_clean complete_service_work
#verify_clean services_fit_at_every_time
#verify_clean private_workspace_cannot_be_omitted
#verify_clean truncated_factory_rejected
end FormalRV.Examples.ResourceComposition.System
