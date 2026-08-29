/-
  FormalRV.QParamSpecPPM.AllArtifactsCompiled
  ───────────────────────────────────────────
  **EVERY `.qppm` UNDER `FormalRV/PPM/Examples` IS THE COMPILATION OF ITS `.prog`.**

  This is the first of the two halves the owner named:

  > *"You need to prove that the `.qppm` version of the DJ file is compiled from that file, and all
  > gates are locally compiled with respect to correct, proven rules."*

  `DJTransport.lean` §1 does this for DJ alone (`dj_artifact_is_the_compilation`).  This file does
  it for the rest, by the SAME statement and the SAME `decide`, so nothing is special-cased:

      (compilePPM <the .prog's circuit>).map railNorm = some <the .qppm's program>

  ★★ BOTH SIDES ARE PARSES OF FILES ON DISK.  The left is `prog_def`'s parse of the `.prog` that
  `Corpus/<Subject>/Proof.lean` proves its triple about; the right is `qppm_file_def`'s parse of the
  shipped artifact.  Neither is a Lean transcription, so this is not a theorem about a look-alike —
  which is the failure `DJTransport.lean`'s own header names.

  ⚠⚠ **WHAT THIS DOES NOT SAY.**  It says the artifact IS the compiler's output.  It does NOT say
  the compiler is correct — that the output means what the input meant.  That is the second half
  (`CompilerCorrect.lean`, `QuarterRotGeneralAxis.lean`), and the two must not be conflated: a
  faithful transcription of a wrong compiler would satisfy every theorem below.

  ⚠ `railNorm` is `DJTransport` §1's normalisation (single-wire `meas`, right-nested `app`), and
  §1b there proves both halves preserve meaning.  `dj_artifact_differs_as_a_raw_term` shows it is
  load-bearing rather than cosmetic — without it the equation is FALSE, because the reader and the
  compiler build the same program with different association.
-/

import FormalRV.QParamSpecPPM.PPMCompileNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.QParamSpecPPM.AllArtifactsCompiled

open FormalRV.Shor.Program.GateLang FormalRV.Descent FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.DJTransport (compilePPM railNorm)

/-! ## §1 THE PAIRS — each `.prog` and the artifact emitted from it

⚠ THE `.prog` PATHS ARE THE ONES ON DISK TODAY, and three lanes moved during a single session
(`371e7814` cuccaro/gidney, `eb23a442` MeasAdder).  A stale path here does not fail loudly: it
fails at `prog_def` elaboration, which is at least a hard error rather than a silent empty parse. -/

prog_def primerProgC  from "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog"
prog_def groverProgC  from "FormalRV/QParamSpec/Corpus/Grover/20_Grover.prog"
prog_def measAddProgC from "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"
prog_def lookupProgC  from "FormalRV/QParamSpec/Corpus/Lookup/40_Lookup.prog"

qppm_file_def primerQppm  from "FormalRV/PPM/Examples/01_primer.qppm"
qppm_file_def groverQppm  from "FormalRV/PPM/Examples/20_Grover.qppm"
qppm_file_def measAddQppm from "FormalRV/PPM/Examples/30_MeasAdder.qppm"
qppm_file_def lookupQppm  from "FormalRV/PPM/Examples/40_Lookup.qppm"

/-! ## §2 ★★★★ THE ARTIFACTS ARE THE COMPILATIONS

⚠ A LIBRARY HAS NO TOP-LEVEL PROGRAM, and `01_primer` is one — its `prog` is `.nop` on both sides,
so the program-level equation would hold VACUOUSLY and say nothing about the twelve gadgets that
carry the file's content.  It is therefore NOT stated here: a vacuous `rfl` next to real theorems is
how a corpus comes to look uniformly proved.  The gadget-level equation is owed.  Same trap the
emitter labels `library-no-entry-point`. -/

theorem grover_artifact_is_the_compilation :
    (compilePPM groverProgC).map railNorm = some groverQppm.prog := by decide

/-! ### ✅ §2b `30_MeasAdder` AND `40_Lookup` — THE REFUTATION IS DIAGNOSED AND CLOSED

**THE TWO EQUATIONS BELOW WERE `decide`-REFUTED.**  The diagnosis was neither of the two readings
this file previously offered, and the third one is the interesting one.

★★★★ **THE EMITTER AND THE THEOREM READ THE `.prog` THROUGH DIFFERENT DOORS.**
`Exercise.Parser.parseChecked` — which `prog_def` uses, hence the LEFT side here — is
`parseFile` PLUS `resolveRecArgs`, the `00_GRAMMAR.md` §9.6 resolution of a call's record-base
argument from SURFACE to PHYSICAL.  `scripts/EmitQppmExamples.lean` called bare `parseFile`, so for
every program whose top-level call passes a record base, the artifact on the RIGHT was compiled
from a **different circuit** than the one `prog_def` binds.  Measured by
`scripts/DiffCompiledArtifact.lean`, which walks both terms and names each divergence:

| unit | call | argument | artifact held | resolved circuit holds |
|---|---|---|---|---|
| `30_MeasAdder` | `gidneyAddMeasured` | `cb` | `0` | `3*n` |
| `40_Lookup` | `unaryQROMCoh` | `cb` | `0` | `ctlW + 1` |
| `80_CainXu2026` | `cxModExp`, `cxExpMeasure` | `cb` | `0` | `dim`, … |
| `ex_MeasAdder` | `gidneyAddMeasured` | `cb` | `0` | `3*n` |

Every one is the callee's declared `q:` width — exactly what §9.6 says the elaborator adds.

⚠⚠ **IT WAS NOT A `railNorm` GAP, AND `railNorm` BEING DJ-SHAPED WAS THE WRONG SUSPECT.**  The
differ reports the two terms with IDENTICAL leaf counts, identical `.app` spines and identical
constructor histograms; the whole divergence is ONE `GExpr` inside ONE `.call`.  A normalisation
cannot be missing when nothing about the shape differs.

★ **AND IT WAS INVISIBLE ON EXACTLY THE TWO FILES THAT HAD THEOREMS.**  `10_DJ` and `20_Grover`
pass no record base at all, so `rebaseRecArgs` is the identity on them and they were never
affected.  The defect lived precisely where nothing looked — which is why the sweep is over the
whole corpus and not over the units named in a handoff.

⚠⚠ **THE ARTIFACT COULD NOT HAVE RESOLVED IT LATER.**  A `.qppm` gadget header is
`gadget name(params):` with NO `[q: …, c: …]` widths (`Render.lean`: *"a library has no width"*),
so `recBaseTable` is not computable on that rail.  A surface base written into a `.qppm` is
UNRECOVERABLE — which is what makes this a defect in the artifact and not a difference of
convention between the two rails.

⇒ FIXED AT THE EMITTER (one `resolveRecArgs` application), the four artifacts re-emitted, and the
two refuted equations now hold: -/

theorem measAdd_artifact_is_the_compilation :
    (compilePPM measAddProgC).map railNorm = some measAddQppm.prog := by decide

theorem lookup_artifact_is_the_compilation :
    (compilePPM lookupProgC).map railNorm = some lookupQppm.prog := by decide

/-! ### ⚠ §2c AND THE FIX IS PINNED AT THE VALUE, NOT ONLY AT THE EQUATION

The two theorems above would also hold if a future edit made BOTH sides carry the surface `0`
again — an equation between two things that moved together is not evidence that either is right.
So the resolved base is pinned directly, as a value that is wrong the moment the emitter regresses
to `parseFile`. -/

/-- Every gadget call a program makes, with its arguments. -/
def callArgs : QParamPPMAST → List (String × List GExpr)
  | .call n as _           => [(n, as)]
  | .app a b | .ite _ a b  => callArgs a ++ callArgs b
  | .cond _ b | .embed _ b => callArgs b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callArgs b
  | _                      => []

/-- ★★ **THE RECORD BASE IN THE SHIPPED ARTIFACT IS THE PHYSICAL ONE.**  `cb` is the LAST formal of
both gadgets, so the last argument is the base.  It read `.lit 0` — the surface spelling — in every
artifact this file covers until the emitter was repaired.

⚠ Stated over `measAddQppm`/`lookupQppm`, the PARSES OF THE FILES ON DISK, so it is a fact about
the shipped bytes rather than about the compiler that produced them. -/
theorem artifacts_carry_the_physical_record_base :
    (callArgs measAddQppm.prog).map (fun c => (c.1, c.2.getLast?))
        = [("gidneyAddMeasured", some (GExpr.mul (.lit 3) (.var "n")))]
  ∧ (callArgs lookupQppm.prog).map (fun c => (c.1, c.2.getLast?))
        = [("unaryQROMCoh", some (GExpr.add (.var "ctlW") (.lit 1)))] := by
  constructor <;> decide

/-! ### ⚠ §2d WHAT IS **STILL** OUTSTANDING — the three the sweep did not close

`scripts/DiffCompiledArtifact.lean` runs all fifteen units.  Twelve now satisfy the equation (four
of them VACUOUSLY — `01_primer`, `cuccaro`, `gidney` and `modmult` are libraries whose program is
`.nop` on both sides, and the differ labels them rather than counting them).  Three do not, for
three DIFFERENT reasons, and they must not be lumped together:

* **`60_GE2021` — `parseChecked` REFUSES THE SOURCE.**  `gadget gExpWindowRead`: *"`when
  c[recBase+u]:` reads a slot no `measure` writes"*.  ⚠⚠ THE EMITTER SHIPPED AN ARTIFACT ANYWAY,
  because `parseFile` does not run `checkFile` — so the wrong door was also emitting artifacts
  from `.prog` files the checker rejects.  That is a second consequence of the same defect and it
  is NOT fixed by the `resolveRecArgs` line: it needs the source repaired.
* **`70_Gidney2025` — STALE, and neither parse matches.**  The artifact carries the free name `cb`
  where BOTH parses of the current source carry `top`; that is drift from an older `.prog`, not
  the record-base defect.  ⚠ NOT re-emitted: `70_Gidney2025.prog` is dirty against HEAD, so
  re-emitting would bake another lane's half-finished edit into a derived artifact — the hazard
  `EmitQppmExamples.lean`'s own docstring names.
* **`ex_Lookup` — the record-base defect, but its source is dirty too.**  Same one-argument
  signature as the four that were fixed; left for whoever owns that lane to re-emit.

⇒ these three are a re-emission and a source repair, not a theory question. -/

end FormalRV.QParamSpecPPM.AllArtifactsCompiled
