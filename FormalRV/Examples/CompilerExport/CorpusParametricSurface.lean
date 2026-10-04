import FormalRV.Examples.CompilerExport.CorpusParametricFixtures
import FormalRV.Compile.Artifact.ArtifactSurface
import FormalRV.QParamQEC.StringPrefix

/-! Printed QEC association for the real corpus loop and gadget fixtures. -/
namespace FormalRV.CompilerExportTests.CorpusParametricSurface

open FormalRV.Compile

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem surface_loop : ArtifactSurface.checkTarget CorpusLoopMerge.qecText
    CorpusLoopMerge.target = true := by
  have bytes : CorpusLoopMerge.qecChars = CorpusLoopMerge.qecText := by rfl
  rw [← bytes]
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta CorpusLoopMerge.qecChars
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
    CorpusLoopMerge.target]
  all_goals rfl

theorem surface_gadget : ArtifactSurface.checkTarget CorpusGadgetLoop.qecText
    CorpusGadgetLoop.target = true := by
  have bytes : CorpusGadgetLoop.qecChars = CorpusGadgetLoop.qecText := by rfl
  rw [← bytes]
  unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
  delta CorpusGadgetLoop.qecChars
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
    CorpusGadgetLoop.target]
  all_goals rfl

#verify_clean surface_loop
#verify_clean surface_gadget

end FormalRV.CompilerExportTests.CorpusParametricSurface
