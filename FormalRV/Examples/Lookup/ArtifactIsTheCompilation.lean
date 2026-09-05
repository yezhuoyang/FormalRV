/-
  FormalRV.Examples.Lookup.ArtifactIsTheCompilation
  ─────────────────────────────────────────────────
  **`40_Lookup.qppm` IS THE COMPILATION OF `40_Lookup.prog`.**

  ★★ BOTH SIDES ARE PARSES OF FILES ON DISK.  The left is `prog_def`'s parse of the `.prog` that
  this example's `Proof.lean` proves its triple about; the right is `qppm_file_def`'s parse of the
  shipped artifact.  Neither is a Lean transcription, so this is not a theorem about a look-alike.

  ⚠⚠ **WHAT THIS DOES NOT SAY.**  It says the artifact IS the compiler's output.  It does NOT say
  the compiler is correct — that the output means what the input meant.  That is the second half
  (`CompilerCorrect.lean`, `QuarterRotGeneralAxis.lean`), and the two must not be conflated: a
  faithful transcription of a wrong compiler would satisfy every theorem here.

  ⚠ `railNorm` is `DJTransport` §1's normalisation (single-wire `meas`, right-nested `app`), and
  §1b there proves both halves preserve meaning.  `dj_artifact_differs_as_a_raw_term` shows it is
  load-bearing rather than cosmetic — without it the equation is FALSE, because the reader and the
  compiler build the same program with different association.

  ⚠ THE `.prog` PATH IS THE ONE ON DISK TODAY.  A stale path does not fail loudly: it fails at
  `prog_def` elaboration, which is at least a hard error rather than a silent empty parse.

  The cross-example story — which units the sweep closed, which it did not, and the record-base
  defect that refuted two of these equations — is in `FormalRV/Examples/README.md`.
-/

import FormalRV.QParamSpecPPM.PPMCompileNorm
import FormalRV.QParamPPM.CallArgs
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Lookup.ArtifactIsTheCompilation

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)


prog_def lookupProgC from "FormalRV/Examples/Lookup/40_Lookup.prog"

qppm_file_def lookupQppm from "FormalRV/Examples/Lookup/40_Lookup.qppm"


theorem lookup_artifact_is_the_compilation :
    (compilePPM lookupProgC).map railNorm = some lookupQppm.prog := by decide

/-! ## §2 ★★ THE RECORD BASE IN THE SHIPPED ARTIFACT IS THE PHYSICAL ONE

`cb` is the LAST formal of `unaryQROMCoh`, so the last argument is the base.  It read `.lit 0` —
the surface spelling — until the emitter was repaired to run `resolveRecArgs`.

⚠ THE EQUATION ABOVE WOULD ALSO HOLD IF A FUTURE EDIT MADE BOTH SIDES CARRY THE SURFACE `0`
AGAIN — an equation between two things that moved together is not evidence that either is right.
So the resolved base is pinned here directly, as a value that is wrong the moment the emitter
regresses to `parseFile`.

⚠ Stated over `lookupQppm`, the PARSE OF THE FILE ON DISK, so it is a fact about the shipped
bytes rather than about the compiler that produced them. -/

theorem lookup_call_carries_the_physical_record_base :
    (callArgs lookupQppm.prog).map (fun c => (c.1, c.2.getLast?))
        = [("unaryQROMCoh", some (GExpr.add (.var "ctlW") (.lit 1)))] := by decide

end FormalRV.Examples.Lookup.ArtifactIsTheCompilation
