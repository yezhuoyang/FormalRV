import FormalRV.Compile.Admission.QecScalarScope
import FormalRV.Compile.Admission.QecFamilyExtent
import FormalRV.Compile.System.Physical.DirectFrame
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.SpecificationInput

namespace FormalRV.Examples.ScalarScope.Scope170
open FormalRV.Compile
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_scheduled_resources from "FormalRV/Examples/ScalarScope/scope170.sysprog"
sys_contract_fields machineInput "machine" from "FormalRV/Examples/ScalarScope/scope170.machine"
sys_specification_input specificationInput from "FormalRV/Examples/ScalarScope/scope170.sysspec"
  against "FormalRV/Examples/ScalarScope/scope170.sysprog"
artifact_text_def qecText from "FormalRV/Examples/ScalarScope/scope170.qec"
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
theorem scope_admitted : QecScalarScope.checkFile qecSource = true := by decide +kernel
def all_bodies_scoped := QecScalarScope.every_declared_body scope_admitted
def callee_scoped := QecScalarScope.checked_gadget scope_admitted
  (g := callee) (by decide +kernel)
theorem family_admitted : QecFamilyExtent.check code.name qecSource = true := by decide +kernel

def actual : FormalRV.QEC.Parametric.IdxExpr := .var "k"
theorem complete_call : qecSource.body = .call "touchSized" [.var "LogicData", actual] := by
  decide +kernel

theorem complete_emitted_call :
    program.body = .call "touchSized" [.var "k", .lit 0] ⟨.lit 0, .ns⟩ := by decide +kernel

def boundSource := QecCallProjection.sourceEnvironment { vars := [("k", 3)] }
  callee.gformals [.var "LogicData", actual]
def calleeEnv : String → Nat := fun name ↦ boundSource.eval (.var name)
def frameReceipt : DirectFrame.Receipt code calleeEnv callee.gbody raw :=
  (DirectFrame.certify code calleeEnv callee.gbody raw).get (by decide +kernel)
def quantum := frameReceipt.correct

theorem machine_agrees : machineInput.Perm machineFields := by decide +kernel
theorem specification_agrees : specificationInput.Perm specFields := by decide +kernel
theorem hand_observation : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 15 170 := by decide +kernel

#verify_clean source_text
#verify_clean scope_admitted
#verify_clean all_bodies_scoped
#verify_clean callee_scoped
#verify_clean family_admitted
#verify_clean complete_call
#verify_clean complete_emitted_call
#verify_clean frameReceipt
#verify_clean quantum
#verify_clean machine_agrees
#verify_clean specification_agrees
#verify_clean hand_observation
end FormalRV.Examples.ScalarScope.Scope170
