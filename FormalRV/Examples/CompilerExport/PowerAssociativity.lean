import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.Examples.CompilerExport.PowerAssociativityFixture

/-! The native parser formerly compiled the right-associated power 2^3^2 as a 64-trip loop.
Read the source and both actual emitted files independently, without expanding their loops. -/
namespace FormalRV.CompilerExportTests.PowerAssociativity

open FormalRV.Compile
open FormalRV.QParamQEC.Syntax (File)
open FormalRV.Shor.Program.GateLang (GExpr)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/PowerAssociativity.qppm"
artifact_text_def targetBytes from
  "FormalRV/Examples/CompilerExport/PowerAssociativityFixture.qec"
artifact_text_def beforeBytes from "FormalRV/Examples/CompilerExport/PowerAssociativityBefore.qec"
artifact_qec_def parsedTarget := ArtifactRead.target targetBytes
artifact_qec_def parsedBefore := ArtifactRead.target beforeBytes

theorem source_read : ArtifactRead.source sourceBytes = some PowerAssociativityFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some parsedTarget := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem before_read : ArtifactRead.target beforeBytes = some parsedBefore := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars beforeBytes
  simp only [String.toList_ofList]
  decide +kernel

theorem symbolic_power : ArtifactRead.sourceExpr "a^b^c".toList =
    some (.pow (.var "a") (.pow (.var "b") (.var "c"))) := by rfl

theorem symbolic_value (vars arrays) :
    (ArtifactRead.sourceExpr "a^b^c".toList).map (fun e ↦ e.eval vars arrays) =
      some ((GExpr.var "a").eval vars arrays ^
        ((GExpr.var "b").eval vars arrays ^ (GExpr.var "c").eval vars arrays)) := by rfl

def sourceTrips : Option Nat := do
  let source ← ArtifactRead.source sourceBytes
  let .forRange _ lo hi _ ← source.progBody | none
  return hi.eval [] [] - lo.eval [] []

def targetTrips (file : File) : Option Nat :=
  match file.body with
  | .forRange _ lo hi _ => some (hi.eval (fun (_ : String) ↦ 0) [] - lo.eval (fun (_ : String) ↦ 0) [])
  | _ => none

theorem source_iterations : sourceTrips = some 512 := by rw [sourceTrips, source_read]; rfl

theorem emitted_iterations :
    (ArtifactRead.target targetBytes).bind targetTrips = some 512 := by rw [target_read]; rfl

theorem former_iterations :
    (ArtifactRead.target beforeBytes).bind targetTrips = some 64 := by rw [before_read]; rfl

theorem former_loop_changes_source :
    (ArtifactRead.target beforeBytes).bind targetTrips ≠ sourceTrips := by
  rw [former_iterations, source_iterations]
  decide

theorem record_capacity : parsedTarget.progC = some (.lit 1024) := rfl

#verify_clean source_read
#verify_clean target_read
#verify_clean before_read
#verify_clean symbolic_power
#verify_clean symbolic_value
#verify_clean source_iterations
#verify_clean emitted_iterations
#verify_clean former_iterations
#verify_clean former_loop_changes_source
#verify_clean record_capacity

end FormalRV.CompilerExportTests.PowerAssociativity
