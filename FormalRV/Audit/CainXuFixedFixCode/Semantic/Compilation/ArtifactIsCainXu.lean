import FormalRV.Audit.CainXu2026.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Verifier.ProofGate

/-!
# `CainXuFixedFixCode.qppm` is `CainXu2026.qppm`

`CainXuFixedFixCode.prog` is Cain–Xu's program, a `use` of `FormalRV/Audit/CainXu2026/CainXu2026.prog` and nothing
else; the study lowers it to LP24 with its canonical logical basis at the `.qec` stage. Its logical stage `CainXuFixedFixCode.qppm` is
`prepare_mapped_qppm --ccx-open` output, the Toffoli form `progc` compiles CainXu2026 with
(`compileKW false .plainOpen`), and its text is CainXu2026's `.qppm` byte for byte.

Every reader below parses the files on disk, and each parse is CainXu2026's own, by `rfl`: the source's
gadgets and program (`source_gadgets_eq`, `source_program_eq`) and the artifact (`artifact_eq`). So every
theorem of `CainXu2026/Semantic` about `cxArtifact` is a theorem about `CainXuFixedFixCode.qppm`; the one restated
here is that the artifact is the pass chain's compilation of the source (`artifact_is_the_compilation`).
What differs between the two constructions is below this layer: the code the `.qec` stage is lowered to
and its surgery, which no Lean theorem covers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- the parsed artifact is a deep term; its elaboration needs the larger recursion budget
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXuFixedFixCode.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.CainXu2026.Compilation (cxSourceGadgets cxSourceProgram cxArtifact
  gadgets_are_the_compilation program_is_the_compilation)

prog_env fcSourceGadgets from "FormalRV/Audit/CainXuFixedFixCode/CainXuFixedFixCode.prog"
prog_def fcSourceProgram from "FormalRV/Audit/CainXuFixedFixCode/CainXuFixedFixCode.prog"
qppm_file_def fcArtifact from "FormalRV/Audit/CainXuFixedFixCode/CainXuFixedFixCode.qppm"

/-- The source's gadgets are CainXu2026's. -/
theorem source_gadgets_eq : fcSourceGadgets = cxSourceGadgets := rfl

/-- The source's program is CainXu2026's. -/
theorem source_program_eq : fcSourceProgram = cxSourceProgram := rfl

/-- The parsed artifact is CainXu2026's. -/
theorem artifact_eq : fcArtifact = cxArtifact := rfl

/-- `CainXuFixedFixCode.qppm` is the pass chain's compilation of `CainXuFixedFixCode.prog`, with `S-CCX` and
`S-CCX-OPEN`: every gadget and the program body (CainXu2026's theorems, through the equalities). -/
theorem artifact_is_the_compilation :
    compileGadgetsW false .plainOpen fcSourceGadgets = some fcArtifact.gadgets ∧
      (compileKW false .plainOpen fcSourceProgram).map printed = some fcArtifact.prog := by
  rw [source_gadgets_eq, source_program_eq, artifact_eq]
  exact ⟨gadgets_are_the_compilation, program_is_the_compilation⟩

end FormalRV.Audit.CainXuFixedFixCode.Compilation

#verify_clean FormalRV.Audit.CainXuFixedFixCode.Compilation.source_gadgets_eq
#verify_clean FormalRV.Audit.CainXuFixedFixCode.Compilation.source_program_eq
#verify_clean FormalRV.Audit.CainXuFixedFixCode.Compilation.artifact_eq
#verify_clean FormalRV.Audit.CainXuFixedFixCode.Compilation.artifact_is_the_compilation
