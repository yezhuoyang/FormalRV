import FormalRV.QParamSpecPPM.Surface.PPMCompileNorm
import FormalRV.QParamPPM.CallArgs

/-!
# The shipped `MeasAdder.qppm` is the compilation of `MeasAdder.prog`

This module binds `measAddProgC`, the `prog_def` parse of `MeasAdder.prog` (the program `Proof.lean` proves
its triple about), and `measAddQppm`, the `qppm_file_def` parse of the shipped artifact, and proves
`measAdd_artifact_is_the_compilation`: `compilePPM` followed by the `railNorm` normalisation of
`DJTransport` yields exactly the parsed artifact. It shows that the artifact is the compiler's output, not
that the compiler preserves meaning, which is the separate compiler-correctness argument. It also pins the
record base passed to `gidneyAddMeasured` in the shipped bytes to `3 * n`
(`measAdd_call_carries_the_physical_record_base`).
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.MeasAdder.ArtifactIsTheCompilation

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)


prog_def measAddProgC from "FormalRV/Examples/MeasAdder/MeasAdder.prog"

qppm_file_def measAddQppm from "FormalRV/Examples/MeasAdder/MeasAdder.qppm"


theorem measAdd_artifact_is_the_compilation :
    (compilePPM measAddProgC).map railNorm = some measAddQppm.prog := by decide

/-! ## §2 The record base in the shipped artifact is the physical one

`cb` is the last formal of `gidneyAddMeasured`, so the last argument is the base.  It read
`.lit 0` — the surface spelling — until the emitter was repaired to run `resolveRecArgs`.

The equation above would also hold if a future edit made both sides carry the surface `0`
again — an equation between two things that moved together is not evidence that either is right.
So the resolved base is pinned here directly, as a value that is wrong the moment the emitter
regresses to `parseFile`.

Stated over `measAddQppm`, the parse of the file on disk, so it is a fact about the shipped
bytes rather than about the compiler that produced them. -/

theorem measAdd_call_carries_the_physical_record_base :
    (callArgs measAddQppm.prog).map (fun c => (c.1, c.2.getLast?))
        = [("gidneyAddMeasured", some (GExpr.mul (.lit 3) (.var "n")))] := by decide

end FormalRV.Examples.MeasAdder.ArtifactIsTheCompilation
