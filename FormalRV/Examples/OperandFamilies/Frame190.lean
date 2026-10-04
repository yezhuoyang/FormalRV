import FormalRV.Compile.Admission.QecOperandFamilies
import FormalRV.Compile.System.Physical.DirectFrame
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.SpecificationInput

namespace FormalRV.Examples.OperandFamilies.Frame190
open FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from "FormalRV/Examples/OperandFamilies/frame190.sysprog"
sys_contract_fields machineInput "machine" from "FormalRV/Examples/OperandFamilies/frame190.machine"
sys_specification_input specificationInput from "FormalRV/Examples/OperandFamilies/frame190.sysspec"
  against "FormalRV/Examples/OperandFamilies/frame190.sysprog"
artifact_text_def qecText from "FormalRV/Examples/OperandFamilies/frame190.qec"
artifact_qec_def source := ArtifactRead.target qecText

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

def code := source.codes[0]'(by decide +kernel)

theorem families : QecOperandFamilies.checkFile source = true := by decide +kernel
def all_operands := QecOperandFamilies.checked_program families

def receipt : DirectFrame.Receipt code program.env source.body raw :=
  (DirectFrame.certify code program.env source.body raw).get (by decide +kernel)

def quantum := receipt.correct

theorem machine_agrees : machineInput.Perm machineFields := by decide +kernel
theorem specification_agrees : specificationInput.Perm specFields := by decide +kernel
theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 5 190 := by decide +kernel

#verify_clean source_text
#verify_clean families
#verify_clean all_operands
#verify_clean receipt
#verify_clean quantum
#verify_clean machine_agrees
#verify_clean specification_agrees
#verify_clean hand_observation
end FormalRV.Examples.OperandFamilies.Frame190

