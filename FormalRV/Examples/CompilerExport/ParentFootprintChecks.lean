import FormalRV.Examples.CompilerExport.SharedParentFixture
import FormalRV.Compile.Lowering.Scoped.TargetReplayTransport
import FormalRV.Compile.Artifact.ArtifactText

/-! The actual [[4,2,2]] example exposes a missing allocation observation in the former
replay comparison. Moving only parent-check ancillas preserves local protocol validity but
can violate the emitted file's physical capacity. Such changes must not transport layouts. -/
namespace FormalRV.CompilerExportTests.ParentFootprintChecks

open FormalRV.Compile TranslationValidation

def original : Protocol := (read SharedParentFixture.target.body).get (by decide +kernel)

def code := SharedParentFixture.target.codes[0]
def env : Environment := { vars := [("i", 0), ("j", 1)] }
def decls := SharedParentFixture.target.mergedDecls

def moved : Protocol := { original with extraction :=
  { original.extraction with eanc := some ⟨.lit 17, .lit 25⟩ } }

private def previousFootprint (p : Protocol) : List (Nat × Nat) :=
  [p.allocatedData.at env, p.allocatedChecks.at env, p.extraction.edst.at env,
    p.parentDecodeBand.at env, p.outcomeDecodeBand.at env]

theorem both_locally_valid :
    original.check code decls env = true ∧ moved.check code decls env = true := by
  decide +kernel

theorem previous_comparison_passed :
    original.check code decls env = moved.check code decls env ∧
      groundTarget env original.target = groundTarget env moved.target ∧
      ExecutionMatch.finalPair env original = ExecutionMatch.finalPair env moved ∧
      previousFootprint original = previousFootprint moved := by
  decide +kernel

theorem original_fits : DynamicFileScope.checkBands 17
    (DynamicFileScope.collect [.measurement env original]).physical = true := by
  decide +kernel

theorem moved_exceeds_file : DynamicFileScope.checkBands 17
    (DynamicFileScope.collect [.measurement env moved]).physical = false := by
  decide +kernel

theorem comparison_rejects : ¬ TargetReplayTransport.AtomCompatible code decls
    (.measurement env original) (.measurement env moved) := by
  decide +kernel

artifact_string_def sourceText from "compiler/test/fixtures/translation/SharedParent.qppm"

theorem source_fresh : sourceText = SharedParentFixture.sourceText := rfl

#verify_clean both_locally_valid
#verify_clean previous_comparison_passed
#verify_clean original_fits
#verify_clean moved_exceeds_file
#verify_clean comparison_rejects
#verify_clean source_fresh

end FormalRV.CompilerExportTests.ParentFootprintChecks
