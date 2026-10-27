import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm

/-!
# Parsed `.prog` and `.qppm` artifacts of the `primer` library

This module binds `primerProgC`, the `prog_def` parse of `primer.prog`, and `primerQppm`, the
`qppm_file_def` parse of the shipped `primer.qppm`, as the two terms a compilation equation through
`compilePPM` and `railNorm` relates. Because `primer` is a library whose top-level program is `.nop` on both
sides, the whole-program equation would hold vacuously and is deliberately not stated; the gadget-level
equation between these two parses is left open.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Primer.ArtifactIsTheCompilation

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)


prog_def primerProgC from "FormalRV/Examples/Primer/primer.prog"

qppm_file_def primerQppm from "FormalRV/Examples/Primer/primer.qppm"

/-! ## §1 WHY THERE IS NO `primer_artifact_is_the_compilation`

`primer`'s `prog` is `.nop` on BOTH sides, so

    (compilePPM primerProgC).map railNorm = some primerQppm.prog

would hold VACUOUSLY and say nothing about the twelve gadgets that carry the file's content.

IT IS THEREFORE NOT STATED.  A vacuous `rfl` next to real theorems is how a corpus comes to look
uniformly proved — the same trap the emitter labels `library-no-entry-point`, and the same one
`cuccaro`, `gidney` and `modmult` fall into.  The two parses are still bound above, because the
GADGET-LEVEL equation is owed and will be stated over exactly these two terms.

The pair is bound, the obligation is named, and nothing here claims to have discharged it. -/

end FormalRV.Examples.Primer.ArtifactIsTheCompilation
