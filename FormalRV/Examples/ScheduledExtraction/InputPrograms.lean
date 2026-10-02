import FormalRV.Examples.ScheduledExtraction.QecInputs

/-! The independent QEC reader now reads the complete six small compiler inputs, including
their extraction/decoder instructions and explicit syndrome/ancilla bands. Printer-erased
resource metadata is reconstructed by the reader; it is not asserted to equal an OCaml cache.
-/
namespace FormalRV.Examples.ScheduledExtraction.InputPrograms
open FormalRV.Compile FormalRV.QParamQEC.Syntax QecInputs
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def expected (code : CodeBlock) (rounds checks : Nat) : File :=
  let band : Band := ⟨.lit 0, .lit (rounds * checks)⟩
  { params := [], witness := [], codes := [code], mergedDecls := [], gadgets := []
    progFormals := [.fam code.name (.lit 1) "LogicData"]
    progQ := some (.lit 1), progC := some (.lit 0), progAnc := some band.hi
    ftotals := ⟨.lit 0, band.hi, .lit 1⟩
    body := .seq
      (.stmt (.extract (.lit rounds) (some
        ⟨⟨"LogicData", .lit 0, .lit 0⟩, band, 1, some band,
          some [⟨"LogicData", .lit 0, .lit 0, .z, 0⟩]⟩)))
      (.stmt (.decode (.lit rounds) (some (.cSyn, band)))) }

theorem lp2_one : ArtifactRead.target lp2One = some (expected lp2.sourceCode 1 4) := by
  unfold ArtifactRead.target
  rw [lp2One_lines]
  decide +kernel

theorem lp2_two : ArtifactRead.target lp2Two = some (expected lp2.sourceCode 2 4) := by
  unfold ArtifactRead.target
  rw [lp2Two_lines]
  decide +kernel

theorem lp2_slow : ArtifactRead.target lp2Slow = some (expected lp2.sourceCode 1 4) := by
  unfold ArtifactRead.target
  rw [lp2Slow_lines]
  decide +kernel

theorem steane_one : ArtifactRead.target steaneOne = some (expected steane.sourceCode 1 6) := by
  unfold ArtifactRead.target
  rw [steaneOne_lines]
  decide +kernel

theorem steane_two : ArtifactRead.target steaneTwo = some (expected steane.sourceCode 2 6) := by
  unfold ArtifactRead.target
  rw [steaneTwo_lines]
  decide +kernel

theorem steane_slow : ArtifactRead.target steaneSlow = some (expected steane.sourceCode 1 6) := by
  unfold ArtifactRead.target
  rw [steaneSlow_lines]
  decide +kernel

theorem undeclared_family_refused : ArtifactRead.readTargetLeafWithFamilies ["Other"] 0 []
    "extract LogicData[0][0] rounds=1 using ancilla[0,4) -> syndrome[0,4)".toList = none := by
  decide +kernel

theorem supplied_resource_still_checked :
    ArtifactRead.resourceMatches "resource { extracts: 0 }".toList
      (expected lp2.sourceCode 1 4) = false := by decide +kernel

#verify_clean lp2_one
#verify_clean lp2_two
#verify_clean lp2_slow
#verify_clean steane_one
#verify_clean steane_two
#verify_clean steane_slow
#verify_clean undeclared_family_refused
#verify_clean supplied_resource_still_checked
end FormalRV.Examples.ScheduledExtraction.InputPrograms
