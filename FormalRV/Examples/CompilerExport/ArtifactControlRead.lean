import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.CompilerExport.RecursivePortPreservationFixture
import FormalRV.Examples.CompilerExport.ControlNamesFixture
import FormalRV.Examples.CompilerExport.DescendingCallFixture
import FormalRV.Examples.CompilerExport.EmbeddedScopeFixture

/-! Independent parsing of the actual recursive, parameter-choice, descending-call and
embedded-preparation sources. Equalities retain symbolic parameters; no witness is evaluated.
These are file/AST associations, not new whole-compiler correctness claims. -/
namespace FormalRV.CompilerExportTests.ArtifactControlRead

open FormalRV.Compile

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def recursiveBytes from
  "compiler/test/fixtures/translation/RecursivePortPreservation.qppm"
artifact_text_def choiceBytes from "compiler/test/fixtures/translation/ControlNames.qppm"
artifact_text_def descendingBytes from "compiler/test/fixtures/translation/DescendingCall.qppm"
artifact_text_def embeddedBytes from "compiler/test/fixtures/translation/EmbeddedScope.qppm"

theorem recursive_read :
    ArtifactRead.source recursiveBytes = some RecursivePortPreservationFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars recursiveBytes
  simp only [String.toList_ofList]
  rfl

theorem choices_read : ArtifactRead.source choiceBytes = some ControlNamesFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars choiceBytes
  simp only [String.toList_ofList]
  rfl

theorem descending_read :
    ArtifactRead.source descendingBytes = some DescendingCallFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars descendingBytes
  simp only [String.toList_ofList]
  rfl

theorem embedded_read : ArtifactRead.source embeddedBytes = some EmbeddedScopeFixture.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars embeddedBytes
  simp only [String.toList_ofList]
  rfl

-- These two spellings occur together in the actual Grover source.
theorem inverse_call :
    ArtifactRead.readSourceCall "uncompute andChain(n, anc) @ id()".toList =
      some (.call "!rev!andChain" [.var "n", .var "anc"] (.gen (.var "#i"))) := by rfl

theorem inverse_declaration :
    ArtifactRead.readSourceGadget "gadget !rev!andChain(n, anc):".toList =
      some ("!rev!andChain", ["n", "anc"]) := by rfl

theorem inverse_target_call :
    ArtifactRead.readTargetCall "uncompute andChain(n, anc)".toList =
      some (.call "!rev!andChain" [.var "n", .var "anc"]) := by rfl

theorem inverse_target_declaration :
    ((ArtifactRead.readGadgetHeader
      "gadget !rev!andChain[LogicData: 1, c: 0, ancilla: 0](n, anc):".toList
      DescendingCallFixture.target).map (·.gname)) = some "!rev!andChain" := by rfl

theorem empty_target_argument_rejected :
    ["touch(1,)", "uncompute andChain(n,)"].all
      (fun text ↦ (ArtifactRead.readTargetCall text.toList).isNone) = true := by
  decide +kernel

theorem headfirst_read :
    ArtifactRead.readSourceBlock 8 2
      [(2, "for 1 <= j < n headfirst:".toList), (4, "skip".toList)] =
      some ([.forRangeH "j" (.lit 1) (.var "n") .nop], []) := by rfl

theorem negated_bit_predicate :
    ArtifactRead.readSourcePredicate 8 "not (x >> k) % 2 = 0".toList =
      some (.testBit (.var "x") (.var "k"), false) := by rfl

theorem empty_else_rejected :
    (ArtifactRead.source
      "program[q: 1, c: 1]:\n  if n = 0:\n    skip\n  else:\n").isNone = true := by
  decide +kernel

theorem orphan_else_rejected :
    (ArtifactRead.source "program[q: 1, c: 1]:\n  else:\n    skip\n").isNone = true := by
  decide +kernel

#verify_clean recursive_read
#verify_clean choices_read
#verify_clean descending_read
#verify_clean embedded_read
#verify_clean inverse_call
#verify_clean inverse_declaration
#verify_clean inverse_target_call
#verify_clean inverse_target_declaration
#verify_clean empty_target_argument_rejected
#verify_clean headfirst_read
#verify_clean negated_bit_predicate
#verify_clean empty_else_rejected
#verify_clean orphan_else_rejected

end FormalRV.CompilerExportTests.ArtifactControlRead
