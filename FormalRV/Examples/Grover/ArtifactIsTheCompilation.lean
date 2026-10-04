import FormalRV.Descent.Passes.Printed
import FormalRV.Descent.Passes.Kernel
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm
import FormalRV.QParamSpecPPM.Surface.KernelSyntax

/-!
# `Grover.qppm` is the compilation of `Grover.prog`

The artifact on disk is the output of the verified `.prog` → `.qppm` pass chain
(`Descent/Passes`: `compileK` for the program, `compileGadgets` for the library) on the source on
disk. Both sides are parses of the files: `prog_def`/`prog_env` on the `.prog`,
`qppm_file_def` on the `.qppm`; the kernel checks the two equations.

Until 2026-10-03 this module pinned the artifact to the retired single-traversal compiler
`compilePPM`, which no longer produces the artifacts (the production compiler is the pass chain,
`docs/design/PROG_TO_QPPM_PASSES.md`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Grover.ArtifactIsTheCompilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM

prog_def groverSource from "FormalRV/Examples/Grover/Grover.prog"
prog_env groverGadgets from "FormalRV/Examples/Grover/Grover.prog"
qppm_file_def groverArtifact from "FormalRV/Examples/Grover/Grover.qppm"

/-- The program body of `Grover.qppm` is the pass chain's output on `Grover.prog`. -/
theorem program_is_the_compilation :
    (compileK groverSource).map printed = some groverArtifact.prog := by
  qppm_kernel_rfl

/-- The gadget library of `Grover.qppm`, in order and with its formals, is the pass chain's output
on the library of `Grover.prog`. -/
theorem gadgets_are_the_compilation :
    compileGadgets groverGadgets = some groverArtifact.gadgets := by
  qppm_kernel_rfl

/-- ★ **The pin.** -/
theorem grover_artifact_is_the_compilation :
    (compileK groverSource).map printed = some groverArtifact.prog ∧
      compileGadgets groverGadgets = some groverArtifact.gadgets :=
  ⟨program_is_the_compilation, gadgets_are_the_compilation⟩

#verify_clean program_is_the_compilation
#verify_clean gadgets_are_the_compilation
#verify_clean grover_artifact_is_the_compilation

end FormalRV.Examples.Grover.ArtifactIsTheCompilation
