import FormalRV.Examples.CompilerExport.ArtifactEncodedRead
import FormalRV.Examples.CompilerExport.ArtifactPreparationRead

namespace FormalRV.CompilerArtifactTests.ReadControls

open FormalRV.Compile
open ArtifactText
open FormalRV.QEC.Parametric (IdxExpr)

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem plus_preparation_required :
    (ArtifactRead.target (ArtifactSurface.replaceText targetBytes "prepare |+>" "prepare |0>")).isNone = true := by
  simp only [ArtifactRead.target, ArtifactRead.source, ArtifactRead.lines,
    ArtifactSurface.significantChars, ArtifactSurface.replaceText, sourceBytes, targetBytes,
    String.toList_ofList, String.toList_append]
  rfl
theorem merged_preparation_required :
    (ArtifactRead.target (ArtifactSurface.replaceText targetBytes "check_prepare=|+>" "check_prepare=|0>")).isNone = true := by
  simp only [ArtifactRead.target, ArtifactRead.source, ArtifactRead.lines,
    ArtifactSurface.significantChars, ArtifactSurface.replaceText, sourceBytes, targetBytes,
    String.toList_ofList, String.toList_append]
  rfl
theorem malformed_indentation_refused :
    (ArtifactRead.source (ArtifactSurface.replaceText sourceBytes "    measure" "     measure")).isNone = true := by
  simp only [ArtifactRead.target, ArtifactRead.source, ArtifactRead.lines,
    ArtifactSurface.significantChars, ArtifactSurface.replaceText, sourceBytes, targetBytes,
    String.toList_ofList, String.toList_append]
  rfl
theorem unsupported_source_refused :
    (ArtifactRead.source (ArtifactSurface.replaceText sourceBytes "measure Z data[0]" "unsupported Z data[0]")).isNone = true := by
  simp only [ArtifactRead.target, ArtifactRead.source, ArtifactRead.lines,
    ArtifactSurface.significantChars, ArtifactSurface.replaceText, sourceBytes, targetBytes,
    String.toList_ofList, String.toList_append]
  rfl
theorem extra_target_instruction_refused :
    (ArtifactRead.target (targetBytes ++ "\n  skip\n")).isNone = true := by
  simp only [ArtifactRead.target, ArtifactRead.source, ArtifactRead.lines,
    ArtifactSurface.significantChars, ArtifactSurface.replaceText, sourceBytes, targetBytes,
    String.toList_ofList, String.toList_append]
  rfl
theorem resource_mismatch_refused :
    (ArtifactRead.target (ArtifactSurface.replaceText targetBytes "merges: 1" "merges: 2")).isNone = true := by
  simp only [ArtifactRead.target, ArtifactRead.source, ArtifactRead.lines,
    ArtifactSurface.significantChars, ArtifactSurface.replaceText, sourceBytes, targetBytes,
    String.toList_ofList, String.toList_append]
  rfl

def monus : IdxExpr := .sub (.var "a") (.add (.var "b") (.lit 1))
def leftMonus : IdxExpr := .add (.sub (.var "a") (.var "b")) (.lit 1)

theorem nested_monus_roundtrip : ArtifactIndexParse.checkRaw monus = true := by rfl
theorem left_monus_roundtrip : ArtifactIndexParse.checkRaw leftMonus = true := by rfl
theorem monus_does_not_collide : ArtifactRead.equal monus.pretty leftMonus.pretty = false := by rfl
theorem decimal_roundtrip : ArtifactIndexParse.checkRaw (.lit 1000203) = true := by rfl

#verify_clean plus_preparation_required
#verify_clean merged_preparation_required
#verify_clean malformed_indentation_refused
#verify_clean unsupported_source_refused
#verify_clean extra_target_instruction_refused
#verify_clean resource_mismatch_refused
#verify_clean nested_monus_roundtrip
#verify_clean left_monus_roundtrip
#verify_clean monus_does_not_collide
#verify_clean decimal_roundtrip

end FormalRV.CompilerArtifactTests.ReadControls



