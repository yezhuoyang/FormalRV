/-
  FormalRV.Audit.GidneyEkera2021.PPMTransport
  ──────────────────────────────────────
  **GIDNEY–EKERÅ 2021 AT PPM — THE ARTIFACT, BOUND, AND WHAT IT ACTUALLY CONTAINS.**

  `FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm` (1764 lines, 35 gadgets, 36 spec blocks) has existed and
  round-tripped for some time, and until now it appeared in **no Lean source at all** — it was a
  text file three scripts read at runtime.  This file binds it, so that statements about it are
  statements about a term the kernel has seen.

  ## ★★ WHAT THIS FILE CLAIMS

  §2 the whole-file census, with the numbers MEASURED before they were written down; §3 that the
  artifact carries no Clifford frame update, i.e. nothing in it is silently deleted on the way to
  the ground layer.

  ## ⚠⚠⚠ WHAT THIS FILE DOES **NOT** CLAIM — read before quoting any of it

  **It does NOT claim the artifact is the compilation of `60_GE2021.prog`.**  That is the linchpin
  (`DJTransport.lean` §1), and it cannot be stated yet for a reason that is worth naming precisely:

      `60_GE2021.prog` DOES NOT PARSE.  `parseChecked` — the only door into the tree, and the one
      `prog_def` goes through — REFUSES it on record-slot defects (a record origin inside a loop
      that does not mention the loop binder; sibling calls whose record bands collide).

  So there is no `Circ` to put on the left of the equation.  Until that is repaired, every
  statement here is about the `.qppm` ALONE, and a spec transported on it would be a theorem about
  a look-alike — which is exactly the trap §1 of `DJTransport` exists to close.

  ⚠ AND IT DOES NOT CLAIM ANY `assumes`/`ensures` OF THIS ARTIFACT.  `QppmFile.specs` is
  `List (String × List String)` — RAW TEXT.  The 36 spec blocks below are COMMENTS as far as this
  file is concerned.  (`SpecParse.lean`/`Obligation.lean`, under construction in another lane, are
  what will change that.)

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpecPPM.Census
-- for `qppm_spec_def` (§5) — the artifact's own `spec` lines AS AN OBLIGATION, not as text.
import FormalRV.QParamSpecPPM.SpecParse

namespace FormalRV.Audit.GidneyEkera2021.PPMTransport

open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Census

-- ⚠⚠ **REQUIRED, AND IT IS NOT A WEAKENING.**  `10_DJ.qppm` is 696 lines and every `decide` in
--   `DJTransport` elaborates at the default depth; `60_GE2021.qppm` is 1764 lines across 35
--   gadgets, and reducing `fileCensus` over it exceeds the ELABORATOR's recursion limit (measured:
--   five `maximum recursion depth has been reached` errors, one per census theorem).
--   ★ This raises the elaborator's own limit only.  The KERNEL still re-checks every proof term,
--   so the theorems below are exactly as strong as DJ's — and in particular this is NOT
--   `native_decide`, which would move the computation OUTSIDE the kernel and is banned in this
--   tree.
set_option maxRecDepth 40000

/-! ## §1 THE ARTIFACT, BOUND WHOLE — gadgets, widths and `spec` blocks, not just the body.

⚠ REBUILD MARKER: editing `60_GE2021.qppm` changes nothing Lake tracks — a `.qppm` is not a Lean
dependency — so after re-emitting the corpus, change THIS file (not just `touch` it: lake hashes
content) or the constants below silently keep the OLD parse. -/

qppm_file_def geQppm from "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm"

/-- ★ The shape, pinned, so a re-emission that drops or adds a unit breaks this file rather than
sliding past it.  ⚠ 36 spec blocks against 35 gadgets: the extra one is the PROGRAM's. -/
theorem geQppm_shape : geQppm.gadgets.length = 35 ∧ geQppm.specs.length = 36 := by
  refine ⟨rfl, rfl⟩

/-! ## §2 ★★★ THE WHOLE-FILE CENSUS

⚠⚠ **STATED WITH `fileCensus`, NOT WITH THE PER-BODY WALKS, AND THAT IS THE POINT.**
`Census.lean` §B′ measures the trap: `approxSources geQppm.prog = 0`, because GE2021's program
body is nothing but gadget CALLS and none of the five walks has a `.call` arm.  Written that way
the line would read as *"the GE2021 artifact is exact"*, which is false — it is the
`magicCount`-`call`-arm defect this tree has already paid for once.

★ The numbers below were MEASURED first (`scripts/ProbeQppmCensus.lean`) and written down second. -/

/-- ★★★★ **GE2021 APPROXIMATES, AND HERE IS BY HOW MUCH.**  Thirty-two approximating constructors
across the file: rotations with no exact Clifford+T form, plus distilled resource states.

⇒ **Unlike DJ, a GE2021 PPM spec cannot claim exactness.**  `DJTransport` §2 proves DJ's error
budget is zero *syntactically*; the same question asked here has the opposite answer, and any
`ensures` transported to this artifact owes an error term. -/
theorem ge2021_approximates : fileCensus geQppm approxSources = 32 := by decide

/-- ★★ **TWENTY-EIGHT DISTILLED STATES** — so a stabiliser semantics does not cover this artifact.
This is the fact that rules out the `StabilizerState` route and forces the channel column. -/
theorem ge2021_prepares_magic : fileCensus geQppm prepMagics = 28 := by decide

/-- ⚠⚠ **AND "173 PREPARATIONS, 28 MAGIC" IS THE ANTI-VACUITY LINE.**  Without it,
`ge2021_prepares_magic` invites the reading *"28 preparations, all magic"*.  The other 145 are
`|Y+⟩` — stabiliser states prepared exactly by a Clifford, which the π/4 measurement gadget emits
and which must NOT be charged as magic.  A species test that answered "magic" for everything would
satisfy the previous theorem too. -/
theorem ge2021_prepares_mostly_stabiliser_states :
    fileCensus geQppm prepAll = 173 ∧ fileCensus geQppm prepMagics = 28 := by
  refine ⟨by decide, by decide⟩

/-! ## §3 ★★★ NOTHING IN THIS ARTIFACT IS SILENTLY DELETED ON THE WAY DOWN

`PPMSymN.events` and `eventsIn` both carry `| .frameC _ => []`.  Before the π/4 repair, `injectT`
turned every Clifford into a `.frameC`, so **every Clifford in the corpus vanished at the ground
layer** — measured on DJ: nine in, zero out, with two shipped counters reporting the program clean.

⇒ `frameCs = 0` over the WHOLE file is the statement that this artifact has nothing of that kind
left in it, and it is the line that breaks if a `frameC` producer is ever reintroduced. -/

/-- ★★ **NO CLIFFORD FRAME UPDATE ANYWHERE IN `60_GE2021.qppm`** — program body and all 35 gadget
bodies.  ⚠ Non-blind by `Census.frameCs_sees_a_clifford_frame`, which shows the same walk
counting one. -/
theorem ge2021_carries_no_clifford_frames : fileCensus geQppm frameCs = 0 := by decide

/-- ⚠ **AND THE `.qppm` RAIL CANNOT PRODUCE `PPMSymN.meas`.**  `File.lean`'s `measure` production
always builds `.measP`, and `Render` prints both as the same line — so the round-trip gate
(`render (parse t) = t`) is structurally unable to see the collapse.  Pinned here on a second
artifact so the asymmetry is a property of the RAIL, not of DJ. -/
theorem ge2021_artifact_has_no_bare_meas : hasBareMeas geQppm.prog = false := by decide

/-! ## §5 ★★★★ **THREE OF GE2021's OBLIGATIONS, AS PARSED LEAN CONSTANTS**

★★ THE STANDING RULE: *"You cannot define any proof obligation in Lean.  All proof obligations are
parsed."*  Each constant below is `qppm_spec_def` — the elaborator reading `60_GE2021.qppm` off
disk, folding THAT artifact's own `amps` and `define` table, parsing THAT artifact's own `spec`
lines.  Nothing here is hand-written and nothing here consults the `.prog`.

⚠ **A CONSTANT EXISTING BELOW IS ITSELF EVIDENCE.**  `qppm_spec_def` REFUSES a block with an
unresolved name (`SpecParse.lean` §3), so declaration is a scope check that passed.

⚠ MEASURED WHILE CHOOSING THESE: `cuccaroMAJ` **cannot** be declared — `60_GE2021.qppm`'s
`cuccaroMAJ` block has **no `requires` line** at all, and the reader refuses it rather than
defaulting to `True`.  That is a defect in the shipped spec, recorded here rather than worked
around; the same is true of `70_Gidney2025.qppm`'s `gidneyMeasFirstRev`. -/

qppm_spec_def geHadamards from "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm" for "hadamards"
qppm_spec_def geHoldCtrl from "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm" for "holdCtrl"
qppm_spec_def geCopyWindowTo from "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm" for "copyWindowTo"

/-- ★★ **ALL THREE ARE FULL TRIPLES.**  ⚠ THIS IS NOT DECORATION: `specTriple` reads a MISSING
`ensures` as **False**, so a block with only an `assumes` is an obligation nobody can discharge
and it would sit in a target list looking like work in progress.  Pinning `isSome` on both halves
is what separates a statable obligation from one that is dead on arrival. -/
theorem ge_targets_are_full_triples :
    (geHadamards.assumes.isSome && geHadamards.ensures.isSome) = true
  ∧ (geHoldCtrl.assumes.isSome && geHoldCtrl.ensures.isSome) = true
  ∧ (geCopyWindowTo.assumes.isSome && geCopyWindowTo.ensures.isSome) = true := by
  refine ⟨rfl, rfl, rfl⟩

/-- ★ …and each is bound to the unit it NAMES, so a re-emission that reorders or renames blocks
breaks this line rather than silently rebinding a constant to a different obligation. -/
theorem ge_targets_name_their_units :
    geHadamards.unit = "hadamards"
  ∧ geHoldCtrl.unit = "holdCtrl"
  ∧ geCopyWindowTo.unit = "copyWindowTo" := by
  refine ⟨rfl, rfl, rfl⟩

/-- ⚠ **AND THE BINDER PREFIXES DIFFER, WHICH IS THE ANTI-VACUITY LINE FOR §5.**  `hadamards` and
`holdCtrl` open with no `∀`; `copyWindowTo` opens with one.  A reader that returned a DEFAULT
empty block for everything would satisfy the two theorems above and fail this one. -/
theorem ge_targets_have_distinct_shapes :
    geHadamards.binders.length = 0
  ∧ geHoldCtrl.binders.length = 0
  ∧ geCopyWindowTo.binders.length = 1 := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## §4 ⚠ THE REMAINDER, INVENTORIED RATHER THAN GUESSED

What stands between this file and a PPM correctness statement for GE2021, in order:

  1. **`60_GE2021.prog` must parse.**  Until `prog_def` accepts it there is no `Circ` term, hence
     no linchpin `(compilePPM geProgC).map railNorm = some geQppm.prog`, hence nothing connecting
     this artifact to anything proved about the circuit.  This is a `.prog` repair, not PPM work.
  2. **The corpus must be re-emitted after that repair.**  The `.qppm` corpus is DERIVED: any
     `.prog` spec or body edit ages it, and only `CheckQppmClauseTransfer` can see the drift.
  3. **An obligation must exist at PPM at all** — `QppmFile.specs` is raw text today.
  4. Only then does an error term computed from §2's 32 approximating constructors mean anything.

★ Steps 1–2 are mechanical; step 3 is the open design work, and it is under way in
`SpecParse.lean` / `Obligation.lean`. -/

end FormalRV.Audit.GidneyEkera2021.PPMTransport
