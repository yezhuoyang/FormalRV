import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.CompilerExport.ArtifactParsedFixtures

/-!
# Reading the guarded-overwrite artifact

The saved source and target texts of the guarded-overwrite example read back to the parsed
fixtures (`source_read`, `target_read`). The reader of selectors and guarded blocks is checked on
small inputs: an accepted selector list, three refused forms and a guard inside a loop.
-/

namespace FormalRV.CompilerArtifactTests.GuardedRead

open FormalRV.Compile
open ArtifactText
open FormalRV.QParamQEC.Syntax

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

artifact_text_def sourceBytes from "compiler/test/fixtures/translation/ArtifactGuardedOverwrite.qppm"
artifact_text_def targetBytes from "compiler/test/fixtures/translation/ArtifactGuardedOverwrite.qec"

theorem source_read : ArtifactRead.source sourceBytes = some Parsed.GuardedOverwrite.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars sourceBytes
  simp only [String.toList_ofList]
  rfl

theorem target_read : ArtifactRead.target targetBytes = some Parsed.GuardedOverwrite.target := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars targetBytes
  simp only [String.toList_ofList]
  rfl

theorem selector_list : ArtifactRead.readSelectors 8 2 "c[0,2), syndrome[3,5), seam".toList =
    some [.bits .cRec ⟨.lit 0, .lit 2⟩ 2, .bits .cSyn ⟨.lit 3, .lit 5⟩ 2, .seam] := rfl

theorem trailing_selector_refused :
    ArtifactRead.readSelectors 8 0 "c[0,2),".toList = none := rfl

theorem missing_selector_refused :
    ArtifactRead.readTargetBlock 10 0 0 [] [(0, "when :".toList), (2, "alloc ancilla[0,1)".toList)] =
      none := rfl

theorem empty_guard_refused :
    ArtifactRead.readTargetBlock 10 0 0 [] [(0, "when c[0,2):".toList)] = none := rfl

theorem loop_guard_depth :
    ArtifactRead.readTargetBlock 20 0 0 []
      [(0, "for 0 <= i < 1:".toList), (2, "when c[0,2):".toList),
        (4, "frame on c[0,2) Z[LogicalAncilla[0][0]]".toList)] =
      some ([.forRange "i" (.lit 0) (.lit 1)
        (.guard [.bits .cRec ⟨.lit 0, .lit 2⟩ 1]
          (.stmt (.condFrame [.bits .cRec ⟨.lit 0, .lit 2⟩ 1]
            [⟨"LogicalAncilla", .lit 0, .lit 0, .z, 0⟩])))], [], []) := by rfl

#verify_clean source_read
#verify_clean target_read
#verify_clean selector_list
#verify_clean trailing_selector_refused
#verify_clean missing_selector_refused
#verify_clean empty_guard_refused
#verify_clean loop_guard_depth

end FormalRV.CompilerArtifactTests.GuardedRead
