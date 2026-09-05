/-
  FormalRV.Examples.Primer.ArtifactIsTheCompilation
  ─────────────────────────────────────────────────
  **`01_primer` IS A LIBRARY, AND A LIBRARY HAS NO TOP-LEVEL PROGRAM.**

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

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Primer.ArtifactIsTheCompilation

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)


prog_def primerProgC from "FormalRV/Examples/Primer/01_primer.prog"

qppm_file_def primerQppm from "FormalRV/Examples/Primer/01_primer.qppm"

/-! ## §1 ⚠⚠ WHY THERE IS NO `primer_artifact_is_the_compilation`

`01_primer`'s `prog` is `.nop` on BOTH sides, so

    (compilePPM primerProgC).map railNorm = some primerQppm.prog

would hold VACUOUSLY and say nothing about the twelve gadgets that carry the file's content.

★ IT IS THEREFORE NOT STATED.  A vacuous `rfl` next to real theorems is how a corpus comes to look
uniformly proved — the same trap the emitter labels `library-no-entry-point`, and the same one
`cuccaro`, `gidney` and `modmult` fall into.  The two parses are still bound above, because the
GADGET-LEVEL equation is owed and will be stated over exactly these two terms.

The pair is bound, the obligation is named, and nothing here claims to have discharged it. -/

end FormalRV.Examples.Primer.ArtifactIsTheCompilation
