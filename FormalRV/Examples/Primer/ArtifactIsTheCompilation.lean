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

/-! ## §1 Why there is no `primer_artifact_is_the_compilation`

`primer`'s `prog` is `.nop` on both sides, so

    (compilePPM primerProgC).map railNorm = some primerQppm.prog

would hold vacuously and say nothing about the twelve gadgets that carry the file's content, so it
is not stated (the emitter labels this case `library-no-entry-point`).  The gadget-level equation
over the two parses bound above is not proved here. -/

end FormalRV.Examples.Primer.ArtifactIsTheCompilation
