import FormalRV.Audit.CainXu2026.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Verifier.ProofGate

/-!
# `CainXuFixedSmallerCode.qppm` is `CainXu2026.qppm`

`CainXuFixedSmallerCode.prog` is Cain–Xu's program, a `use` of `FormalRV/Audit/CainXu2026/CainXu2026.prog` and nothing
else; the study lowers it to the `[[468, 36, 20]]` canonical lifted-product code at the `.qec` stage. Its logical stage `CainXuFixedSmallerCode.qppm` is
`prepare_mapped_qppm --ccx-open` output, the Toffoli form `progc` compiles CainXu2026 with
(`compileKW false .plainOpen`), and its text is CainXu2026's `.qppm` byte for byte.

Every reader below parses the files on disk, and each parse is CainXu2026's own, by `rfl`: the source's
gadgets and program (`source_gadgets_eq`, `source_program_eq`) and the artifact (`artifact_eq`). So every
theorem of `CainXu2026/Semantic` about `cxArtifact` is a theorem about `CainXuFixedSmallerCode.qppm`; the one restated
here is that the artifact is the pass chain's compilation of the source (`artifact_is_the_compilation`).
What differs between the two constructions is below this layer: the code the `.qec` stage is lowered to
and its surgery, which no Lean theorem covers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- the parsed artifact is a deep term; its elaboration needs the larger recursion budget
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXuFixedSmallerCode.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.CainXu2026.Compilation (cxSourceGadgets cxSourceProgram cxArtifact
  gadgets_are_the_compilation program_is_the_compilation)

prog_env scSourceGadgets from "FormalRV/Audit/CainXuFixedSmallerCode/CainXuFixedSmallerCode.prog"
prog_def scSourceProgram from "FormalRV/Audit/CainXuFixedSmallerCode/CainXuFixedSmallerCode.prog"
qppm_file_def scArtifact from "FormalRV/Audit/CainXuFixedSmallerCode/CainXuFixedSmallerCode.qppm"

/-- The source's gadgets are CainXu2026's. -/
theorem source_gadgets_eq : scSourceGadgets = cxSourceGadgets := rfl

/-- The source's program is CainXu2026's. -/
theorem source_program_eq : scSourceProgram = cxSourceProgram := rfl

/-- The parsed artifact is CainXu2026's. -/
theorem artifact_eq : scArtifact = cxArtifact := rfl

/-- `CainXuFixedSmallerCode.qppm` is the pass chain's compilation of `CainXuFixedSmallerCode.prog`, with `S-CCX` and
`S-CCX-OPEN`: every gadget and the program body (CainXu2026's theorems, through the equalities). -/
theorem artifact_is_the_compilation :
    compileGadgetsW false .plainOpen scSourceGadgets = some scArtifact.gadgets ∧
      (compileKW false .plainOpen scSourceProgram).map printed = some scArtifact.prog := by
  rw [source_gadgets_eq, source_program_eq, artifact_eq]
  exact ⟨gadgets_are_the_compilation, program_is_the_compilation⟩

end FormalRV.Audit.CainXuFixedSmallerCode.Compilation

#verify_clean FormalRV.Audit.CainXuFixedSmallerCode.Compilation.source_gadgets_eq
#verify_clean FormalRV.Audit.CainXuFixedSmallerCode.Compilation.source_program_eq
#verify_clean FormalRV.Audit.CainXuFixedSmallerCode.Compilation.artifact_eq
#verify_clean FormalRV.Audit.CainXuFixedSmallerCode.Compilation.artifact_is_the_compilation
