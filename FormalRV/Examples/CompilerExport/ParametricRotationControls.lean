import FormalRV.Examples.CompilerExport.ParametricRotationScope
import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.QParamQEC.StringPrefix

/-! Text association and deliberate reservation-overlap mutations of actual compiler output. -/
namespace FormalRV.CompilerExportTests.ParametricRotationControls

open FormalRV.Compile ParametricRotationCertificate

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem surface_loop : ArtifactSurface.checkTarget ParametricRotationLoop.qecText
    ParametricRotationLoop.target = true := by
  have bytes : ParametricRotationLoop.qecChars = ParametricRotationLoop.qecText := by rfl
  rw [← bytes]
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta ParametricRotationLoop.qecChars
  simp only [String.toList_ofList, String.toList_append]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, ArtifactSurface.gadgetLines, ArtifactSurface.callName,
    FormalRV.QParamQEC.StringPrefix.startsWith,
    ArtifactSurface.combineSum, ArtifactSurface.appendSum, ArtifactSurface.coefficient,
    String.join, String.intercalate, List.foldl, String.toList_append,
    ParametricRotationLoop.target]
  all_goals rfl

theorem surface_nested : ArtifactSurface.checkTarget ParametricRotationNested.qecText
    ParametricRotationNested.target = true := by
  have bytes : ParametricRotationNested.qecChars = ParametricRotationNested.qecText := by rfl
  rw [← bytes]
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta ParametricRotationNested.qecChars
  simp only [String.toList_ofList, String.toList_append]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, ArtifactSurface.gadgetLines, ArtifactSurface.callName,
    FormalRV.QParamQEC.StringPrefix.startsWith,
    ArtifactSurface.combineSum, ArtifactSurface.appendSum, ArtifactSurface.coefficient,
    String.join, String.intercalate, List.foldl, String.toList_append,
    ParametricRotationNested.target]
  all_goals rfl

theorem surface_call : ArtifactSurface.checkTarget ParametricRotationCall.qecText
    ParametricRotationCall.target = true := by
  have bytes : ParametricRotationCall.qecChars = ParametricRotationCall.qecText := by rfl
  rw [← bytes]
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta ParametricRotationCall.qecChars
  simp only [String.toList_ofList, String.toList_append]
  simp [ArtifactSurface.targetLines, ArtifactSurface.codeLines, ArtifactSurface.mergedLine,
    ArtifactSurface.program, ArtifactSurface.statement, ArtifactSurface.codeOperator,
    ArtifactSurface.band, ArtifactSurface.target, ArtifactSurface.factor, ArtifactSurface.indent,
    ArtifactSurface.formal, ArtifactSurface.index, ArtifactSurface.foldIndex,
    ArtifactSurface.resourceLine, ArtifactSurface.comma, ArtifactSurface.count,
    ArtifactSurface.countStatement, ArtifactSurface.address, ArtifactSurface.proven,
    ArtifactSurface.selectors, ArtifactSurface.selector, ArtifactSurface.creg,
    ArtifactSurface.kind, ArtifactSurface.gadgetLines, ArtifactSurface.callName,
    FormalRV.QParamQEC.StringPrefix.startsWith,
    ArtifactSurface.combineSum, ArtifactSurface.appendSum, ArtifactSurface.coefficient,
    String.join, String.intercalate, List.foldl, String.toList_append,
    ParametricRotationCall.target]
  all_goals rfl

def checkScope (target : FormalRV.QParamQEC.Syntax.File) (count exponent : Nat) :
    Except String Bool := do
  let result ← GuardedTargetExecution.expand target.gadgets 256 8
    (CheckedExecution.targetContext (environment count exponent)) target.body.spine
  return DynamicFileScope.check source target (environment count exponent)
    (expanded count exponent) result

theorem original_scoped (count exponent : Nat) : checkScope target count exponent = .ok true := by
  simp [checkScope, target_expanded, scope]

theorem ancilla_overlap_refused : checkScope ParametricRotationOverlap.target 2 3 = .ok false := by
  decide +kernel

theorem record_overlap_refused :
    checkScope ParametricRotationRecordOverlap.target 2 3 = .ok false := by decide +kernel

#verify_clean surface_loop
#verify_clean surface_nested
#verify_clean surface_call
#verify_clean original_scoped
#verify_clean ancilla_overlap_refused
#verify_clean record_overlap_refused

end FormalRV.CompilerExportTests.ParametricRotationControls
