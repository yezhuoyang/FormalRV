import FormalRV.Examples.DJ.GroundEndpoint

/-!
# `DJ.qppm` is the compilation of `DJ.prog`

The artifact on disk is the output of the verified `.prog` → `.qppm` pass chain
(`Descent/Passes`: `compileK` for the program, `compileGadgets` for the library) on the source on
disk. Both sides are parses of the files: `prog_def`/`prog_env` on the `.prog`,
`qppm_file_def` on the `.qppm`. The kernel checks both equations in
`Examples/DJ/GroundEndpoint.lean`, where the endpoint `dj_artifact_means_source` uses them; this
module states the pin under its own name.

Until 2026-10-03 this module pinned the artifact to the retired single-traversal compiler
`compilePPM`, which no longer produces the artifacts (the production compiler is the pass chain,
`docs/design/PROG_TO_QPPM_PASSES.md`).
-/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.ArtifactIsTheCompilation

open FormalRV.QParamPPM FormalRV.Descent.Passes FormalRV.Examples.DJ.GroundEndpoint

/-- ★ **The pin**: the program and the gadget library of `DJ.qppm` are the pass chain's output on
`DJ.prog`. -/
theorem dj_artifact_is_the_compilation :
    (compileK djSource).map printed = some djArtifact.prog ∧
      compileGadgets djGadgets = some djArtifact.gadgets :=
  ⟨program_is_the_compilation, gadgets_are_the_compilation⟩

#verify_clean dj_artifact_is_the_compilation

end FormalRV.Examples.DJ.ArtifactIsTheCompilation
