import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm
import FormalRV.QParamPPM.CallArgs

/-!
# `Lookup.qppm` is the compilation of `Lookup.prog`

This module proves `lookup_artifact_is_the_compilation`: compiling the parse of
`FormalRV/Examples/Lookup/Lookup.prog` (`lookupProgC`) and normalising with `railNorm` gives exactly the program
of the shipped artifact `Lookup.qppm` (`lookupQppm`). `lookup_call_carries_the_physical_record_base` checks that
the artifact's call to `unaryQROMCoh` passes the record base `ctlW + 1`. It says the artifact is the compiler's
output, not that the compiler preserves meaning.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Lookup.ArtifactIsTheCompilation

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)


prog_def lookupProgC from "FormalRV/Examples/Lookup/Lookup.prog"

qppm_file_def lookupQppm from "FormalRV/Examples/Lookup/Lookup.qppm"


theorem lookup_artifact_is_the_compilation :
    (compilePPM lookupProgC).map railNorm = some lookupQppm.prog := by decide

/-! ## §2 The record base in the shipped artifact is the physical one

`cb` is the last formal of `unaryQROMCoh`, so the last argument is the base.  It read `.lit 0` —
the surface spelling — until the emitter was repaired to run `resolveRecArgs`.

The equation above would also hold if a future edit made both sides carry the surface `0`
again — an equation between two things that moved together is not evidence that either is right.
So the resolved base is pinned here directly, as a value that is wrong the moment the emitter
regresses to `parseFile`.

Stated over `lookupQppm`, the parse of the file on disk, so it is a fact about the shipped
bytes rather than about the compiler that produced them. -/

theorem lookup_call_carries_the_physical_record_base :
    (callArgs lookupQppm.prog).map (fun c => (c.1, c.2.getLast?))
        = [("unaryQROMCoh", some (GExpr.add (.var "ctlW") (.lit 1)))] := by decide

end FormalRV.Examples.Lookup.ArtifactIsTheCompilation
