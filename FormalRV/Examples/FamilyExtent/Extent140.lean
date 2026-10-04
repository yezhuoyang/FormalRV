import FormalRV.Compile.Admission.QecFamilyExtent
import FormalRV.Compile.System.Physical.DirectFrame
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.SpecificationInput

namespace FormalRV.Examples.FamilyExtent.Extent140
open FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/FamilyExtent/extent140.sysprog"
sys_contract_fields machineInput "machine" from "FormalRV/Examples/FamilyExtent/extent140.machine"
sys_specification_input specificationInput from "FormalRV/Examples/FamilyExtent/extent140.sysspec"
  against "FormalRV/Examples/FamilyExtent/extent140.sysprog"
artifact_text_def qecText from "FormalRV/Examples/FamilyExtent/extent140.qec"
artifact_qec_def qecSource := ArtifactRead.target qecText

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines qecSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText qecSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

def code := qecSource.codes[0]'(by decide +kernel)
def callee := qecSource.gadgets[0]'(by decide +kernel)
theorem family_admitted : QecFamilyExtent.check code.name qecSource = true := by decide +kernel

theorem complete_call : qecSource.body =
    .call "touchSized" [.var "LogicData", .lit 2] ∧
    program.body = .call "touchSized" [.lit 2, .lit 0] ⟨.lit 0, .ns⟩ := by decide +kernel

def boundSource := QecCallProjection.sourceEnvironment {} callee.gformals
  [.var "LogicData", .lit 2]
def calleeEnv : String → Nat := fun name ↦ boundSource.eval (.var name)
def frameReceipt : DirectFrame.Receipt code calleeEnv callee.gbody raw :=
  (DirectFrame.certify code calleeEnv callee.gbody raw).get (by decide +kernel)
def quantum := frameReceipt.correct

theorem machine_agrees : machineInput.Perm machineFields := by decide +kernel
theorem specification_agrees : specificationInput.Perm specFields := by decide +kernel
theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 15 140 := by decide +kernel

#verify_clean source_text
#verify_clean family_admitted
#verify_clean complete_call
#verify_clean frameReceipt
#verify_clean quantum
#verify_clean machine_agrees
#verify_clean specification_agrees
#verify_clean hand_observation
end FormalRV.Examples.FamilyExtent.Extent140
