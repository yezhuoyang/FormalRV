import FormalRV.Compile.Extraction.ExtractionTargets
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.SpecificationInput
import FormalRV.QParamSpecSys.Materialize.ParameterScope
import FormalRV.Examples.ExtractionTargets.Source

namespace FormalRV.Examples.ExtractionTargets.ancilla1000
open FormalRV.Compile FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/ExtractionTargets/ancilla1000.sysprog"
sys_contract_fields machineInput "machine"
  from "FormalRV/Examples/ExtractionTargets/ancilla1000.machine"
sys_specification_input specificationInput
  from "FormalRV/Examples/ExtractionTargets/ancilla1000.sysspec"
  against "FormalRV/Examples/ExtractionTargets/ancilla1000.sysprog"
artifact_text_def qecText from "FormalRV/Examples/ExtractionTargets/ancilla1000.qec"

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

theorem machine_agrees : machineInput.Perm machineFields := by decide +kernel
theorem specification_agrees : specificationInput.Perm specFields := by decide +kernel

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 5500 := by
  decide +kernel

theorem parameter_scope : ParameterScope.checkFile program.params program.gadgets program.body
    (program.totals.getD {}) = true := by decide +kernel

theorem allocation_ssa : (raw.flatMap (Lifetimes.allocationKeys program.env)).Nodup := by
  decide +kernel

theorem record_ssa :
    (raw.flatMap (fun op ↦ Protocol.recordKeys program.env op.writes)).Nodup := by
  decide +kernel

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

#verify_clean source_text
#verify_clean machine_agrees
#verify_clean specification_agrees
#verify_clean hand_observation
#verify_clean parameter_scope
#verify_clean allocation_ssa
#verify_clean record_ssa
#verify_clean every_service
end FormalRV.Examples.ExtractionTargets.ancilla1000
