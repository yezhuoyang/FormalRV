/-
  FormalRV.Audit.CainXu2026.PPMTransport
  ──────────────────────────────────────
  **CAIN–XU 2026 AT PPM — AND IT IS THE ONE PAPER WHOSE TWO LAYERS ARE BOTH BOUND.**

  `80_CainXu2026.qppm` (3482 lines, 61 gadgets, 62 spec blocks) sits beside the `.prog` it was
  compiled from and beside `ProgramProof.lean`, which binds that `.prog`.  Read
  `../GidneyEkera2021/PPMTransport.lean` first: this is the same four sections about the third
  paper.

  ## ★★★★ WHAT IS DIFFERENT HERE, AND IT IS THE WHOLE POINT

  For GE2021 and Gidney 2025 the §1 LINCHPIN — *the artifact IS the compilation of the program* —
  cannot be stated, because their `.prog` files do not come through `parseChecked`, so there is no
  `Circ` for the left-hand side.  **CainXu's does.**  `ProgramProof.lean` binds `cxProgC` as the
  parse of `80_CainXu2026.prog`, and this file binds `cxQppm` as the parse of the artifact
  compiled from it — so for this paper, and only this paper, both halves of the equation exist as
  Lean terms today.

  ⚠ §4 says plainly what still stands between that and the linchpin being STATED.

  ## ⚠⚠ WHAT THIS FILE DOES NOT CLAIM

  Not any `assumes`/`ensures` of the artifact.  Not that the two layers agree — see §4.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpecPPM.Census
import FormalRV.QParamSpecPPM.SpecParse

namespace FormalRV.Audit.CainXu2026.PPMTransport

open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Census

-- ⚠ 3482 lines / 61 gadgets — the largest reduction in the corpus, ahead of Gidney 2025's 2351.
--   Raises the ELABORATOR's recursion limit only; the kernel still re-checks every proof term.
--   This is NOT `native_decide`.
set_option maxRecDepth 80000

/-! ## §1 THE ARTIFACT, BOUND WHOLE

⚠ REBUILD MARKER: a `.qppm` is not a Lean dependency, so after re-emitting change THIS file (not
just `touch` it: lake hashes content) or the constants below silently keep the OLD parse.
★ Re-emit with `lake env lean --run scripts/EmitQppmExamples.lean 80_CainXu2026` — the TARGETED
form, so a whole-corpus run cannot bake another session's half-finished `.prog` edit into it. -/

qppm_file_def cxQppm from "FormalRV/Audit/CainXu2026/80_CainXu2026.qppm"

/-- ★ The shape, pinned.  ⚠ **62 spec blocks against the `.prog`'s 32** — and that is not a
discrepancy: the emitter DERIVES a PPM spec for every unit, adding the resource column it counts
off the parametric program, so the artifact carries one per gadget plus one for the program.
The `.prog`'s 32 are the ones a human wrote. -/
theorem cxQppm_shape : cxQppm.gadgets.length = 61 ∧ cxQppm.specs.length = 62 := by
  refine ⟨rfl, rfl⟩

/-! ## §2 ★★★ THE WHOLE-FILE CENSUS

⚠⚠ `fileCensus`, never the per-body walks — `Census.lean` §B′.  Measured
(`scripts/ProbeQppmCensus.lean`) before being written down. -/

/-- ★★★★ **CAIN–XU APPROXIMATES MOST OF ALL THREE — 87 approximating constructors.**
★ Against GE2021's 32 and Gidney 2025's 29.  That is expected rather than alarming: the QCLA
carry-lookahead tree buys DEPTH with ancillas and Toffolis, so it consumes far more distilled
states than the ripple-carry adder it replaces.  ⇒ its PPM `ensures` owes the largest error term
of the three. -/
theorem cx_approximates : fileCensus cxQppm approxSources = 87 := by decide

/-- ★★ **EIGHTY-FOUR DISTILLED STATES** — the QCLA tree's Toffolis. -/
theorem cx_prepares_magic : fileCensus cxQppm prepMagics = 84 := by decide

/-- ⚠⚠ THE ANTI-VACUITY LINE: **369 preparations, of which 84 are magic.**  The other 285 are
`|Y+⟩`, stabiliser states the π/4 measurement gadget prepares exactly, which must NOT be charged
as magic.  ★ And 369 ≠ 215 ≠ 173 — three artifacts, three numbers, one walk.  A blind counter
cannot produce a disagreement. -/
theorem cx_prepares_mostly_stabiliser_states :
    fileCensus cxQppm prepAll = 369 ∧ fileCensus cxQppm prepMagics = 84 := by
  refine ⟨by decide, by decide⟩

/-! ## §3 ★★★ NOTHING IN THIS ARTIFACT IS SILENTLY DELETED ON THE WAY DOWN -/

/-- ★★ **NO CLIFFORD FRAME UPDATE ANYWHERE** — program body and all 61 gadget bodies.
⚠ Non-blind by `Census.frameCs_sees_a_clifford_frame`.  ★ All three papers agree on this one, and
that agreement is a fact about the COMPILER since the π/4 repair, not about any paper. -/
theorem cx_carries_no_clifford_frames : fileCensus cxQppm frameCs = 0 := by decide

/-- ⚠ The `.qppm` rail cannot produce `PPMSymN.meas` — pinned on the fourth artifact. -/
theorem cx_artifact_has_no_bare_meas : hasBareMeas cxQppm.prog = false := by decide

/-! ## §5 ★★★★ FOUR OF CAIN–XU's OBLIGATIONS, AS PARSED LEAN CONSTANTS

Each is `qppm_spec_def` — the artifact's own `spec` lines, read off disk and scope-checked.  A
constant existing here is evidence the block resolves; `qppm_spec_def` refuses one that does not. -/

qppm_spec_def cxInPlace from "FormalRV/Audit/CainXu2026/80_CainXu2026.qppm" for "qclaInPlace"
qppm_spec_def cxOutOfPlace from "FormalRV/Audit/CainXu2026/80_CainXu2026.qppm" for "qclaOutOfPlace"
qppm_spec_def cxCarry from "FormalRV/Audit/CainXu2026/80_CainXu2026.qppm" for "qclaCarry"
qppm_spec_def cxHadamards from "FormalRV/Audit/CainXu2026/80_CainXu2026.qppm" for "hadamards"

/-- ★★ ALL FOUR ARE FULL TRIPLES.  ⚠ `specTriple` reads a missing `ensures` as **False**, so this
is what separates a statable obligation from one nobody could discharge. -/
theorem cx_targets_are_full_triples :
    (cxInPlace.assumes.isSome && cxInPlace.ensures.isSome) = true
  ∧ (cxOutOfPlace.assumes.isSome && cxOutOfPlace.ensures.isSome) = true
  ∧ (cxCarry.assumes.isSome && cxCarry.ensures.isSome) = true
  ∧ (cxHadamards.assumes.isSome && cxHadamards.ensures.isSome) = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- ★ Each bound to the unit it NAMES. -/
theorem cx_targets_name_their_units :
    cxInPlace.unit = "qclaInPlace"
  ∧ cxOutOfPlace.unit = "qclaOutOfPlace"
  ∧ cxCarry.unit = "qclaCarry"
  ∧ cxHadamards.unit = "hadamards" := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## §4 ⚠ THE REMAINDER — and for THIS paper it is shorter than for the other two

`80_CainXu2026.prog` parses (`ProgramProof.lean`), so unlike GE2021 and Gidney 2025 the two sides
of the linchpin both exist as Lean terms.  What is still owed to STATE it:

  1. **The two normalisations.**  `DJTransport.lean` §1 had to quotient by `measNorm` (the reader
     always builds `.measP`, never `.meas`) and `normApp` (`renderBody` FLATTENS `.app`, so the
     compiler's nesting and the reader's differ invisibly in the text).  Both are proved
     denotation-preserving there; both would be reused here, not re-derived.
  2. **The reduction has to fit.**  DJ's linchpin closes by `decide` on a 696-line artifact.  This
     one is 3482 lines, and §2's census already needs `maxRecDepth 80000`.  Whether the linchpin
     `decide` is feasible at this size is **untested** — measure it before promising it.
  3. `qppm_spec_def` gives the STATEMENTS (§5); discharging them needs
     `Obligation.ppmSpecSat_of_denote_eq`, whose (b2) factor is proved only at the single-qubit
     `Z` and `X` axes.  Every QCLA unit contains a `CX`, i.e. a MULTI-FACTOR axis, so all four
     targets above are blocked on that mathematics — not on anything in this file. -/

end FormalRV.Audit.CainXu2026.PPMTransport
