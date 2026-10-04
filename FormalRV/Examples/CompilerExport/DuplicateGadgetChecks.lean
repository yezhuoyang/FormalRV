import FormalRV.Examples.CompilerExport.DuplicateGadgetBefore
import FormalRV.Compile.FileCertificate.ConstructedTraversal
import FormalRV.Compile.Artifact.ArtifactText

/-! Frozen output from the dependency-order bug: source lookup chooses the first declaration,
but lowering selected the second because its body was ready earlier. Corrected OCaml rejects
duplicate declarations at both the parser and public AST entry points. -/
namespace FormalRV.CompilerExportTests.DuplicateGadgetChecks

open FormalRV.Compile
open DuplicateGadgetBefore (source target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem source_names_collide : ¬ (source.gadgets.map (·.name)).Nodup := by
  decide +kernel

theorem actual_wrong_output_rejected :
    (ConstructedTraversal.certify source target {} 3 64).isSome = false := by decide +kernel

artifact_string_def sourceText from "compiler/test/fixtures/translation/DuplicateGadget.qppm"
artifact_string_def targetText from "FormalRV/Examples/CompilerExport/DuplicateGadgetBefore.qec"

theorem source_fresh : sourceText = DuplicateGadgetBefore.sourceText := rfl
theorem target_fresh : targetText = DuplicateGadgetBefore.qecText := rfl

#verify_clean source_names_collide
#verify_clean actual_wrong_output_rejected
#verify_clean source_fresh
#verify_clean target_fresh

end FormalRV.CompilerExportTests.DuplicateGadgetChecks
