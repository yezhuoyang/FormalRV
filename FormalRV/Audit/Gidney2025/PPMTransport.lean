/-
  FormalRV.Audit.Gidney2025.PPMTransport
  ──────────────────────────────────────────
  **GIDNEY 2025 AT PPM — THE ARTIFACT, BOUND, AND WHAT IT ACTUALLY CONTAINS.**

  `FormalRV/Audit/Gidney2025/70_Gidney2025.qppm` (2351 lines, 50 gadgets, 51 spec blocks) is the
  largest artifact in the corpus, and until now it appeared in **no Lean source at all**.  This
  file binds it.  Read `GE2021Transport.lean` first: this is the same four sections about the
  other paper, and the two together are what make each number a fact about ITS artifact rather
  than a property the corpus happens to have.

  ## ★★ WHY BOTH PAPERS AND NOT ONE

  A census run on a single file cannot distinguish *"GE2021 approximates"* from *"the counter says
  32 whatever you give it"*.  Run on two independent artifacts it separates them: the two files
  agree on `frameCs = 0` (a property of the COMPILER, since the π/4 repair) and disagree on
  `approxSources` — 32 against 29 — and on `prepAll` — 173 against 215.  A blind counter cannot
  produce a disagreement.

  ## ⚠⚠⚠ WHAT THIS FILE DOES **NOT** CLAIM

  Exactly as in `GE2021Transport.lean` §4: **not** that the artifact is the compilation of
  `70_Gidney2025.prog`, because that `.prog` does not parse — `parseChecked` refuses it on
  record-slot defects, so there is no `Circ` for the left-hand side.  And **not** any
  `assumes`/`ensures`: `QppmFile.specs` is raw text, so the 51 spec blocks are comments here.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpecPPM.Census
-- for `qppm_spec_def` (§5).
import FormalRV.QParamSpecPPM.SpecParse

namespace FormalRV.Audit.Gidney2025.PPMTransport

open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Census

-- ⚠ See `GE2021Transport.lean` for why this is required and why it is not a weakening: it raises
--   the ELABORATOR's recursion limit only, and the kernel still re-checks every proof term.
--   2351 lines / 50 gadgets is the largest reduction in the corpus.
set_option maxRecDepth 60000

/-! ## §1 THE ARTIFACT, BOUND WHOLE

⚠ REBUILD MARKER: a `.qppm` is not a Lean dependency, so after re-emitting the corpus change THIS
file (not just `touch` it) or the constants below silently keep the OLD parse. -/

qppm_file_def g25Qppm from "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm"

/-- ★ The shape, pinned.  ⚠ 51 spec blocks against 50 gadgets — the extra one is the PROGRAM's. -/
theorem g25Qppm_shape : g25Qppm.gadgets.length = 50 ∧ g25Qppm.specs.length = 51 := by
  refine ⟨rfl, rfl⟩

/-! ## §2 ★★★ THE WHOLE-FILE CENSUS

⚠⚠ `fileCensus`, never the per-body walks — `Census.lean` §B′.  `approxSources g25Qppm.prog = 0`
is TRUE and MEANINGLESS: Gidney's program body is calls, and no walk has a `.call` arm.  The
numbers below were measured (`scripts/ProbeQppmCensus.lean`) before they were written down. -/

/-- ★★★★ **GIDNEY 2025 APPROXIMATES — 29 approximating constructors across the file.**
⇒ its PPM `ensures` owes an error term, exactly as GE2021's does and DJ's does not. -/
theorem g25_approximates : fileCensus g25Qppm approxSources = 29 := by decide

/-- ★★ **TWENTY-EIGHT DISTILLED STATES.**  The magic enters through the temporary-AND ladder —
`gidneyFirst`, `gidneyInterior`, `gidneyLast` — and through `powerProduct`. -/
theorem g25_prepares_magic : fileCensus g25Qppm prepMagics = 28 := by decide

/-- ⚠⚠ THE ANTI-VACUITY LINE: **215 preparations, of which 28 are magic.**  The other 187 are
`|Y+⟩`, stabiliser states the π/4 measurement gadget prepares exactly and which must NOT be
charged as magic.  ★ And 215 ≠ 173 (GE2021's) — two different artifacts, two different numbers,
from the same walk. -/
theorem g25_prepares_mostly_stabiliser_states :
    fileCensus g25Qppm prepAll = 215 ∧ fileCensus g25Qppm prepMagics = 28 := by
  refine ⟨by decide, by decide⟩

/-! ## §3 ★★★ NOTHING IN THIS ARTIFACT IS SILENTLY DELETED ON THE WAY DOWN -/

/-- ★★ **NO CLIFFORD FRAME UPDATE ANYWHERE IN `70_Gidney2025.qppm`** — program body and all 50
gadget bodies.  ⚠ Non-blind by `Census.frameCs_sees_a_clifford_frame`.

★ THIS IS THE ONE THE π/4 REPAIR WAS FOR.  Before it, `injectT` turned every Clifford into a
`.frameC` and the ground lowering dropped it; on the largest file in the corpus that would have
been the majority of the program. -/
theorem g25_carries_no_clifford_frames : fileCensus g25Qppm frameCs = 0 := by decide

/-- ⚠ The `.qppm` rail cannot produce `PPMSymN.meas` — pinned on the third artifact. -/
theorem g25_artifact_has_no_bare_meas : hasBareMeas g25Qppm.prog = false := by decide

/-! ## §5 ★★★★ **FOUR OF GIDNEY 2025's OBLIGATIONS, AS PARSED LEAN CONSTANTS**

Each is `qppm_spec_def` — the artifact's own `spec` lines, read off disk and scope-checked.  A
constant existing here is evidence the block resolves; `qppm_spec_def` refuses one that does not.

⚠ MEASURED WHILE CHOOSING THESE: `gidneyMeasFirstRev` **cannot** be declared — its block in
`70_Gidney2025.qppm` has **no `requires` line**, and the reader refuses rather than defaulting to
`True`.  A defect in the shipped spec, recorded rather than worked around.  (`60_GE2021.qppm`'s
`cuccaroMAJ` has the same defect.) -/

qppm_spec_def g25ScatterBand from "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm" for "scatterBand"
qppm_spec_def g25CxCascade from "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm" for "cxCascade"
qppm_spec_def g25MxDescending from "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm" for "mxDescending"
qppm_spec_def g25MzDescending from "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm" for "mzDescending"

/-- ★★ **ALL FOUR ARE FULL TRIPLES.**  ⚠ `specTriple` reads a missing `ensures` as **False**, so
this is what separates a statable obligation from one nobody could ever discharge. -/
theorem g25_targets_are_full_triples :
    (g25ScatterBand.assumes.isSome && g25ScatterBand.ensures.isSome) = true
  ∧ (g25CxCascade.assumes.isSome && g25CxCascade.ensures.isSome) = true
  ∧ (g25MxDescending.assumes.isSome && g25MxDescending.ensures.isSome) = true
  ∧ (g25MzDescending.assumes.isSome && g25MzDescending.ensures.isSome) = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- ★ Each bound to the unit it NAMES, so a re-emission that reorders blocks breaks this line. -/
theorem g25_targets_name_their_units :
    g25ScatterBand.unit = "scatterBand"
  ∧ g25CxCascade.unit = "cxCascade"
  ∧ g25MxDescending.unit = "mxDescending"
  ∧ g25MzDescending.unit = "mzDescending" := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠ THE ANTI-VACUITY LINE: the binder prefixes DIFFER.  `scatterBand` opens with no `∀`; the
other three open with one.  A reader returning a default empty block for every unit would satisfy
both theorems above and fail this one.

★ `mxDescending` and `mzDescending` are also the pair that makes §5 non-trivial in a second way:
they are the two MEASURING units of the file, so their obligations are the ones whose `ensures`
has to survive the record rail — which is exactly what §4.1 is blocked on. -/
theorem g25_targets_have_distinct_shapes :
    g25ScatterBand.binders.length = 0
  ∧ g25CxCascade.binders.length = 1
  ∧ g25MxDescending.binders.length = 1
  ∧ g25MzDescending.binders.length = 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## §4 ⚠ THE REMAINDER — identical in shape to `GE2021Transport.lean` §4

  1. `70_Gidney2025.prog` must parse (record-slot repair — a `.prog` job, not a PPM one).
  2. Re-emit the corpus afterwards: it is DERIVED, and only `CheckQppmClauseTransfer` sees drift.
  3. An obligation must exist at PPM at all (`SpecParse.lean` / `Obligation.lean`, another lane).
  4. Then §2's 29 approximating constructors become an error term that means something. -/

end FormalRV.Audit.Gidney2025.PPMTransport
