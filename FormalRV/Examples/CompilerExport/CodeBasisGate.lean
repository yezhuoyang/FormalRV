import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.CompilerExport.CodeRankControls

/-! Actual pre-fix native outputs accepted invalid declared codes. Reuse the existing
logical-basis and signed-dependency checks to expose precisely the missing OCaml gates. -/
namespace FormalRV.CompilerExportTests.CodeBasisGate

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax
open CodeInterpretation CodeRankCertificate

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

artifact_text_def basisSource from "compiler/test/fixtures/translation/AnticommutingLogicalX.qppm"
artifact_text_def basisBytes from "FormalRV/Examples/CompilerExport/AnticommutingLogicalXBefore.qec"
artifact_text_def signedSource from "compiler/test/fixtures/translation/InconsistentSignedCode.qppm"
artifact_text_def signedBytes from
  "FormalRV/Examples/CompilerExport/InconsistentSignedCodeBefore.qec"
artifact_qec_def basisTarget := ArtifactRead.target basisBytes
artifact_qec_def signedTarget := ArtifactRead.target signedBytes

def basisCode : CodeBlock := basisTarget.codes[0]
def signedCode : CodeBlock := signedTarget.codes[0]

theorem basis_read : ArtifactRead.target basisBytes = some basisTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars basisBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem signed_read : ArtifactRead.target signedBytes = some signedTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars signedBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem basis_source_code :
    (ArtifactRead.source basisSource).map (·.codes) = some [basisCode] := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars basisSource
  simp only [String.toList_ofList]
  decide +kernel

theorem signed_source_code :
    (ArtifactRead.source signedSource).map (·.codes) = some [signedCode] := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars signedSource
  simp only [String.toList_ofList]
  decide +kernel

-- This is precisely the old native gate's cross-axis table, not a valid basis check.
def crossOnly (code : CodeBlock) : Bool :=
  (List.range code.k).all fun i ↦ (List.range code.k).all fun j ↦
    match selectedLogical code .x i, selectedLogical code .z j with
    | some x, some z => x.commutes z == decide (i ≠ j)
    | _, _ => false

theorem old_cross_check_accepts : crossOnly basisCode = true := by decide +kernel

theorem logical_x_anticommutes :
    ((selectedLogical basisCode .x 0).get (by decide)).commutes
      ((selectedLogical basisCode .x 1).get (by decide)) = false := by decide +kernel

theorem basis_rejected : checkCode basisCode = false := by decide +kernel

theorem no_basis_certificate (c : Certificate basisCode) : False := by
  have h := c.accepted
  simp [check, basis_rejected] at h

theorem signed_is_existing_counterexample :
    signedCode = FormalRV.Examples.CompilerExport.CodeRankControls.inconsistent := rfl

theorem unsigned_structure_accepts : checkCode signedCode = true := by decide +kernel

theorem signed_dependency_rejected : ¬ SignedConsistent signedCode :=
  FormalRV.Examples.CompilerExport.CodeRankControls.inconsistent_signed_refusal

theorem no_signed_certificate (c : Certificate signedCode) : False :=
  FormalRV.Examples.CompilerExport.CodeRankControls.inconsistent_no_certificate c

#verify_clean basis_read
#verify_clean signed_read
#verify_clean basis_source_code
#verify_clean signed_source_code
#verify_clean old_cross_check_accepts
#verify_clean logical_x_anticommutes
#verify_clean basis_rejected
#verify_clean no_basis_certificate
#verify_clean signed_is_existing_counterexample
#verify_clean unsigned_structure_accepts
#verify_clean signed_dependency_rejected
#verify_clean no_signed_certificate

end FormalRV.CompilerExportTests.CodeBasisGate
