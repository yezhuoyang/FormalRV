/-
  FormalRV.Examples.DJ.ArtifactIsTheCompilation
  ─────────────────────────────────────────────
  **★★★★★ `10_DJ.qppm` IS THE COMPILATION OF `10_DJ.prog` — CHECKED, NOT ASSUMED.**

  ⚠⚠ **DJ WAS THE ONLY EXAMPLE WITHOUT THIS PIN.**  `Grover`, `Lookup`, `MeasAdder` and `Primer`
  each ship one; DJ did not, and nothing said so.  That matters more for DJ than for the others,
  because DJ is the unit the `.qppm` semantic lane is being built around: every theorem in
  `PPMProof.lean` is about `djQppm`, the PARSE OF THE ARTIFACT, and without this file there was no
  machine-checked reason to believe that artifact is what `10_DJ.prog` compiles to.

  ★ BOTH SIDES ARE PARSES OF FILES ON DISK — `prog_def` on the `.prog`, `qppm_file_def` on the
  `.qppm`.  Neither is a Lean transcription, so the theorem cannot be satisfied by a look-alike.

  ⚠ `railNorm` IS NOT COSMETIC.  Without it the equation is FALSE: the reader and the compiler
  associate the `.app` chain differently, so the two terms differ while denoting the same program.
  See [[the-qppm-parser-emits-one-flat-app-chain-not-grouped-statements]].

  ## WHAT THIS DOES AND DOES NOT BUY

  ★ It closes the gap between "the numerics exercise the compiler on a DJ-shaped circuit" and "the
  artifact the proofs talk about".  The numeric harness (`scripts/EmitNumericCases.lean`, cases
  `dj1a0`/`dj1a1`) builds its PPM through `Circ.toQParamPPMAST` from a hand-written `Circ`; this
  theorem is what ties the same compiler's output to the file on disk.

  ⚠⚠ IT IS A SYNTACTIC IDENTITY AND SAYS NOTHING ABOUT SEMANTICS.  "The artifact is the
  compilation" plus "the compiler is correct" would give correctness; the second half is exactly
  Gap 1 and is not proved.  A compiler that is wrong in the same way twice passes this file.
-/
import FormalRV.QParamSpecPPM.PPMCompileNorm
import FormalRV.QParamSpecPPM.FromQppm
import FormalRV.Examples.DJ.ParsedArtifacts
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.ArtifactIsTheCompilation

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)

/-- ★★★★★ **THE PIN.**  Compiling the `.prog` and normalising the `.app` association gives the
`.qppm` on disk, on the nose. -/
theorem dj_artifact_is_the_compilation :
    (compilePPM djProgC).map railNorm = some djQppm.prog := by decide

end FormalRV.Examples.DJ.ArtifactIsTheCompilation
